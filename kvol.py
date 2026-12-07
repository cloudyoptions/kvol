# =============================================================================
# kvol.py — Unified Kraken Multi-Timeframe Screener (Core + Ingest + GUI)
#
# Run modes:
#   python3 kvol.py                  # GUI + embedded 15m-close ingestion
#   python3 kvol.py --viewer-only    # GUI only, ZERO network calls (shared DB)
#   python3 kvol.py --headless       # Headless 15m-close ingestion loop only
#   python3 kvol.py --once           # Single refresh cycle, then exit
#   python3 kvol.py --analyze-score  # Print Liquidity Score validity report & exit
# =============================================================================

import sys
import os
import argparse
import asyncio
import random
import math
import statistics
import json
import pathlib
import logging
import time
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo

import aiohttp
import aiosqlite
import numpy as np
import pyqtgraph as pg
from pyqtgraph import GraphicsObject
from qasync import QEventLoop, asyncSlot

from PySide6.QtWidgets import (
    QApplication, QMainWindow, QVBoxLayout, QWidget, QTabWidget,
    QPushButton, QLabel, QHBoxLayout, QCheckBox, QSpinBox,
    QDoubleSpinBox, QSlider, QGroupBox, QDockWidget, QComboBox,
    QTableWidget, QTableWidgetItem, QHeaderView, QScrollArea,
    QInputDialog, QMessageBox, QFrame,
)
from PySide6.QtCore import QTimer, Qt, QRectF, QPointF
from PySide6.QtGui import QColor, QFont, QPicture, QPainter, QPen, QBrush

logger = logging.getLogger("kvol")

# ================== CONFIG ==================
KRAKEN_API = "https://api.kraken.com/0/public"
TOP_N = 20
PRE_FILTER_TOP = 200
PRE_FILTER_VOL_MARGIN = 0.5
ROLLING_DAYS = 30
CANDLE_15M_SECONDS = 900
CANDLE_CLOSE_BUFFER_SECONDS = 2.0
CANDLE_POLL_INTERVAL_SECONDS = 5.0
CANDLE_WAIT_TIMEOUT_SECONDS = 180.0
REFRESH_SECONDS = CANDLE_15M_SECONDS
MAX_CONCURRENT_REQUESTS = 8

LOOKBACK_1M_FETCH = 720
LOOKBACK_1M_CANDLES = 600
LOOKBACK_1M_RANK = 240
LOOKBACK_5M_CANDLES = 720
LOOKBACK_CURRENT_HOUR = 120

DUMP_CANDLES = True
DUMP_TOP_N = 15

MIN_24H_TVOL_USD: float = 500_000.0
REL_TVOL_HIGHLIGHT_THRESHOLD: float = 500.0

VWAP_RESET_TZ = ZoneInfo("America/Chicago")
VWAP_RESET_HOUR = 19  # 7:00 PM

EXCLUDED_BASES = {
    "USDT", "USDC", "DAI", "BUSD", "TUSD", "USDP", "FRAX",
    "GUSD", "USDD", "PYUSD",
    "EUR", "GBP", "JPY", "AUD", "CAD", "CHF",
    "ZEUR", "ZGBP", "ZJPY", "ZUSD",
}

# ── Liquidity score weights ───────────────────────────────────────────────────
W_VOL_FLOOR = 0.225
W_BODY_RATIO = 0.180
W_VOL_RUN = 0.180
W_VOL_MOVE_DIV = 0.135
W_SPREAD = 0.090
W_BOOK_DEPTH = 0.090
W_TRUE_DELTA = 0.100

C3_ABSOLUTE_CAP = MIN_24H_TVOL_USD * 0.5
C4_MIN_ACTIVE = 5

TRAD_COMBINED_LQ_WEIGHT = 0.60
TRAD_COMBINED_TV_WEIGHT = 0.40
TRAD_TV_CAP = 50_000

CLOSES_STORE_CAP = 720

INTERVAL_ACTUAL_BARS: dict[str, int] = {
    "1min": 720, "3min": 240, "5min": 720, "15min": 720,
    "30min": 720, "1hr": 720, "4hr": 720, "Daily": 720,
}
INTERVAL_MAX_BARS: dict[str, int] = INTERVAL_ACTUAL_BARS

BARS_PER_DAY: dict[str, int] = {
    "1min": 1440, "3min": 480, "5min": 288, "15min": 96,
    "30min": 48, "1hr": 24, "4hr": 6, "Daily": 1,
}

KRAKEN_INTERVAL_MINUTES: dict[str, int] = {
    "1min": 1, "3min": 3, "5min": 5, "15min": 15,
    "30min": 30, "1hr": 60, "4hr": 240, "Daily": 1440,
}

WEEK_LOOKBACK_MAP: dict[str, int] = {
    "1min": 10080, "3min": 3360, "5min": 2016, "15min": 672,
    "30min": 336, "1hr": 168, "4hr": 42, "Daily": 7,
}

INTERVAL_LABELS = ["1min", "3min", "5min", "15min", "30min", "1hr", "4hr", "Daily"]

ATR_SHORT_PERIOD = 14
ATR_LONG_PERIOD = 50

OB_DEPTH_CAP = 500_000.0
OB_SPREAD_TIGHT_THRESHOLD = 0.001
OB_IMBALANCE_ZONE_PCT = 0.01

VP_N_BINS = 50
VP_VALUE_AREA_PCT = 0.70
VP_MAX_PAIRS = 10

PROFILES_JSON = pathlib.Path(__file__).resolve().parent / "profiles.json"
DB_PATH: pathlib.Path = pathlib.Path.home() / ".kvol" / "kvol.db"

FRESHNESS_AGING_MULTIPLIER = 1.0
FRESHNESS_STALE_MULTIPLIER = 2.0

LIQUIDITY_SCORE_MIN_BARS = 20

INTERVAL_CLOSES_KEY: dict[str, str] = {
    "1min": "closes_1m", "3min": "closes_3m", "5min": "closes_5m",
    "15min": "closes_15m", "30min": "closes_30m", "1hr": "closes_1h",
    "4hr": "closes_4h", "Daily": "closes_daily",
}
INTERVAL_PRICE_KEY: dict[str, str] = {
    "1min": "price_1m", "3min": "price_3m", "5min": "price_5m",
    "15min": "price_15m", "30min": "price_30m", "1hr": "price_1h",
    "4hr": "price_4h", "Daily": "price_daily",
}

_DEFAULT_PROFILE: dict = {
    "use_liquidity_floor": False, "min_combined_tradability": 0.50,
    "use_sma1": True, "sma1_period": 200, "sma1_interval": "1hr", "sma1_ma_type": "SMA",
    "use_sma2": True, "sma2_period": 200, "sma2_interval": "15min", "sma2_ma_type": "SMA",
    "use_rsi": True, "rsi_interval": "1min", "rsi_period": 14,
    "rsi_threshold": 41.0, "rsi_lookback": 10, "rsi_operator": "<",
    "use_trend_sma": False, "trend_period": 200, "trend_days": 1.0,
    "trend_interval": "1hr", "trend_ma_type": "SMA",
    "use_vol_24h": True, "min_tvol_24h_M": 2.5,
    "use_vol_8h": True, "min_tvol_8h_M": 0.5,
    "use_atr": False, "atr_interval": "5min", "atr_period": 14, "atr_threshold": 0.5,
    "use_green_candle": False, "green_candle_interval": "15min", "min_green_body_pct": 50.0,
    "use_sma_stack": False, "sma_stack_interval": "1hr", "sma_stack_ma_type": "SMA",
    "sma_stack_periods": [20, 50, 200],
    "use_vwap": False, "vwap_operator": ">",
}


# ================== 15M CANDLE TIMING HELPERS ==================
def get_latest_closed_15m_candle_ts(now_ts: float | None = None) -> int:
    """Return the start timestamp of the most recently closed 15m candle."""
    ts = time.time() if now_ts is None else float(now_ts)
    current_bucket_start = (int(ts) // CANDLE_15M_SECONDS) * CANDLE_15M_SECONDS
    return current_bucket_start - CANDLE_15M_SECONDS


def get_next_15m_close_ts(now_ts: float | None = None) -> int:
    """Return the Unix timestamp when the currently forming 15m candle closes."""
    ts = time.time() if now_ts is None else float(now_ts)
    return ((int(ts) // CANDLE_15M_SECONDS) + 1) * CANDLE_15M_SECONDS


def seconds_until_next_15m_close(
    now_ts: float | None = None,
    buffer_seconds: float = CANDLE_CLOSE_BUFFER_SECONDS,
) -> float:
    """Seconds to sleep until the next 15m candle close (+ small clock buffer)."""
    ts = time.time() if now_ts is None else float(now_ts)
    target = get_next_15m_close_ts(ts) + max(0.0, float(buffer_seconds))
    return max(0.0, target - ts)


def format_utc_hm(ts: int) -> str:
    return datetime.fromtimestamp(int(ts), tz=timezone.utc).strftime("%H:%M:%S UTC")


# ================== CORE HELPERS & INDICATORS ==================
_KNOWN_QUOTE_CODES = (
    "ZUSD", "ZEUR", "ZGBP", "ZJPY", "ZCAD", "ZCHF", "ZAUD",
    "USD", "EUR", "GBP", "JPY", "CAD", "CHF", "AUD",
)


def _split_base_quote(pair: str) -> tuple[str, str]:
    for quote in sorted(_KNOWN_QUOTE_CODES, key=len, reverse=True):
        if pair.endswith(quote) and len(pair) > len(quote):
            base = pair[: -len(quote)]
            break
    else:
        base, quote = pair[:-3], pair[-3:]
    if len(base) == 4 and base.startswith(("X", "Z")):
        base = base[1:]
    if quote.startswith(("X", "Z")) and len(quote) == 4:
        quote = quote[1:]
    return base, quote


def human_readable(pair: str, wsname: str | None = None) -> str:
    if wsname and "/" in wsname:
        return wsname
    base, quote = _split_base_quote(pair)
    return f"{base}/{quote}"


def cleaned_pair(pair: str) -> str:
    base, quote = _split_base_quote(pair)
    return f"{base}{quote}"


def build_10m_from_5m(candles_5m: list) -> list[float]:
    if len(candles_5m) % 2 == 1:
        candles_5m = candles_5m[1:]
    closes: list[float] = []
    for i in range(0, len(candles_5m) - 1, 2):
        closes.append(float(candles_5m[i + 1][4]))
    return closes


def compute_ema(closes: list[float], period: int) -> float | None:
    if len(closes) < period:
        return None
    k = 2.0 / (period + 1)
    ema = sum(closes[:period]) / period
    for price in closes[period:]:
        ema = price * k + ema * (1 - k)
    return ema


def compute_wilders_rsi(closes: list[float], period: int = 14) -> float | None:
    if len(closes) < period + 1:
        return None
    deltas = [closes[i] - closes[i - 1] for i in range(1, len(closes))]
    gains = [max(d, 0.0) for d in deltas]
    losses = [max(-d, 0.0) for d in deltas]
    avg_gain = sum(gains[:period]) / period
    avg_loss = sum(losses[:period]) / period
    for i in range(period, len(gains)):
        avg_gain = (avg_gain * (period - 1) + gains[i]) / period
        avg_loss = (avg_loss * (period - 1) + losses[i]) / period
    if avg_loss == 0:
        return 100.0 if avg_gain > 0 else 50.0
    rs = avg_gain / avg_loss
    return 100.0 - (100.0 / (1.0 + rs))


def compute_combined_tradability(liquidity_score: float, tradability_value: float) -> float:
    tv_norm = min(tradability_value / TRAD_TV_CAP, 1.0) if tradability_value else 0.0
    return round(
        TRAD_COMBINED_LQ_WEIGHT * liquidity_score +
        TRAD_COMBINED_TV_WEIGHT * tv_norm,
        4,
    )


def days_to_candles(days: float, interval_label: str) -> int:
    bpd = BARS_PER_DAY.get(interval_label, 1)
    return max(1, int(math.ceil(days * bpd)))


def validate_trend_lookback(
    days: float, interval_label: str, sma_period: int
) -> tuple[int, str | None]:
    k = days_to_candles(days, interval_label)
    actual_bars = INTERVAL_ACTUAL_BARS.get(interval_label, CLOSES_STORE_CAP)
    total_needed = k + sma_period
    warning: str | None = None
    if total_needed > actual_bars:
        k = max(1, actual_bars - sma_period)
        warning = (
            f"⚠ {days:.2g}d × {BARS_PER_DAY[interval_label]} bars/d + "
            f"SMA({sma_period}) = {total_needed} bars exceeds "
            f"{actual_bars} bars for {interval_label}. K clamped to {k}."
        )
    return k, warning


def compute_spread_friction_pct(
    best_bid: float | None, best_ask: float | None, mid_price: float | None = None
) -> float | None:
    if best_bid is None or best_ask is None:
        return None
    if mid_price is None:
        mid_price = (best_bid + best_ask) / 2.0
    if mid_price <= 0:
        return None
    return (best_ask - best_bid) / mid_price * 100.0


def vwap_session_start(now_utc: datetime) -> datetime:
    now_central = now_utc.astimezone(VWAP_RESET_TZ)
    boundary_central = now_central.replace(
        hour=VWAP_RESET_HOUR, minute=0, second=0, microsecond=0
    )
    if now_central < boundary_central:
        boundary_central -= timedelta(days=1)
    return boundary_central.astimezone(timezone.utc)


def compute_session_vwap(candles_raw: list, session_start_ts: int) -> float | None:
    numerator = 0.0
    denom = 0.0
    for c in candles_raw:
        try:
            ts = int(c[0])
            if ts < session_start_ts:
                continue
            vwap_bar = float(c[5])
            vol_bar = float(c[6])
        except (IndexError, ValueError, TypeError):
            continue
        if vol_bar <= 0:
            continue
        numerator += vwap_bar * vol_bar
        denom += vol_bar
    if denom <= 0:
        return None
    return numerator / denom


def compute_atr(candles_raw: list, period: int) -> float | None:
    if not candles_raw or len(candles_raw) < period + 1:
        return None
    try:
        trs: list[float] = []
        for i in range(1, len(candles_raw)):
            h = float(candles_raw[i][2])
            l = float(candles_raw[i][3])
            prev = float(candles_raw[i - 1][4])
            trs.append(max(h - l, abs(h - prev), abs(l - prev)))
        if len(trs) < period:
            return None
        atr = sum(trs[:period]) / period
        for tr in trs[period:]:
            atr = (atr * (period - 1) + tr) / period
        return atr
    except (IndexError, ValueError, ZeroDivisionError):
        return None


def compute_atr_ratio(candles_raw: list) -> float | None:
    short_atr = compute_atr(candles_raw, ATR_SHORT_PERIOD)
    long_atr = compute_atr(candles_raw, ATR_LONG_PERIOD)
    if short_atr is None or long_atr is None or long_atr == 0:
        return None
    return short_atr / long_atr


def atr_penalty_score(atr_ratio: float | None) -> float:
    if atr_ratio is None:
        return 0.5
    if atr_ratio <= 0.0:
        return 0.0
    if atr_ratio < 0.3:
        return (atr_ratio / 0.3) * 0.5
    if atr_ratio < 0.5:
        return 0.5 + ((atr_ratio - 0.3) / 0.2) * 0.5
    if atr_ratio <= 2.5:
        return 1.0
    if atr_ratio < 4.0:
        return max(0.0, 1.0 - ((atr_ratio - 2.5) / 1.5))
    return 0.0


def compute_volume_profile(candles_raw: list, n_bins: int = VP_N_BINS) -> dict | None:
    if not candles_raw or len(candles_raw) < 10:
        return None
    try:
        highs = [float(c[2]) for c in candles_raw]
        lows = [float(c[3]) for c in candles_raw]
        closes = [float(c[4]) for c in candles_raw]
        vols = [float(c[6]) for c in candles_raw]
        price_min = min(lows)
        price_max = max(highs)
        price_range = price_max - price_min
        if price_range <= 0 or price_min <= 0:
            return None
        bin_width = price_range / n_bins
        bins = [price_min + i * bin_width for i in range(n_bins)]
        volumes = [0.0] * n_bins
        for close, vol in zip(closes, vols):
            if close <= 0 or vol <= 0:
                continue
            idx = int((close - price_min) / bin_width)
            idx = max(0, min(n_bins - 1, idx))
            volumes[idx] += close * vol
        total_volume = sum(volumes)
        if total_volume <= 0:
            return None
        poc_index = volumes.index(max(volumes))
        poc_price = bins[poc_index] + bin_width * 0.5
        va_target = total_volume * VP_VALUE_AREA_PCT
        va_low_index = poc_index
        va_high_index = poc_index
        va_volume = volumes[poc_index]
        while va_volume < va_target:
            can_down = va_low_index > 0
            can_up = va_high_index < n_bins - 1
            if not can_down and not can_up:
                break
            vol_down = volumes[va_low_index - 1] if can_down else -1.0
            vol_up = volumes[va_high_index + 1] if can_up else -1.0
            if vol_down >= vol_up and can_down:
                va_low_index -= 1
                va_volume += volumes[va_low_index]
            elif can_up:
                va_high_index += 1
                va_volume += volumes[va_high_index]
            else:
                va_low_index -= 1
                va_volume += volumes[va_low_index]
        return {
            "bins": bins,
            "bin_width": bin_width,
            "volumes": volumes,
            "poc_index": poc_index,
            "poc_price": poc_price,
            "va_low_index": va_low_index,
            "va_high_index": va_high_index,
            "va_low_price": bins[va_low_index],
            "va_high_price": bins[va_high_index] + bin_width,
            "total_volume": total_volume,
        }
    except (IndexError, ValueError, ZeroDivisionError, TypeError) as exc:
        logger.debug("compute_volume_profile error: %s", exc)
        return None


def compute_liquidity_score(
    candles: list,
    spread_pct: float | None = None,
    book_depth_usd: float | None = None,
    atr_ratio_1m: float | None = None,
    true_delta_score: float | None = None,
) -> float:
    window = candles[-LOOKBACK_1M_RANK:]
    n = len(window)
    if n < LIQUIDITY_SCORE_MIN_BARS:
        return 0.0

    dollar_vols = [float(c[6]) * float(c[4]) for c in window]
    opens = [float(c[1]) for c in window]
    highs = [float(c[2]) for c in window]
    lows = [float(c[3]) for c in window]
    closes = [float(c[4]) for c in window]

    above = sum(1 for v in dollar_vols if v > 0)
    vol_floor_score = above / n

    body_ratios: list[float] = []
    for o, h, l, c in zip(opens, highs, lows, closes):
        rng = h - l
        body_ratios.append(abs(c - o) / rng if rng > 0 else 0.0)
    body_ratio_score = statistics.median(body_ratios) if body_ratios else 0.0

    runs: list[float] = []
    run_vol = dollar_vols[0]
    run_dir = 1 if closes[0] >= opens[0] else -1
    for i in range(1, n):
        direction = 1 if closes[i] >= opens[i] else -1
        if direction == run_dir:
            run_vol += dollar_vols[i]
        else:
            runs.append(run_vol)
            run_vol = dollar_vols[i]
            run_dir = direction
    runs.append(run_vol)
    mean_run_vol = sum(runs) / len(runs) if runs else 0.0
    vol_run_score = min(math.log1p(mean_run_vol) / math.log1p(C3_ABSOLUTE_CAP), 1.0)

    active_idx = [i for i in range(n) if dollar_vols[i] > 0]
    if len(active_idx) < C4_MIN_ACTIVE * 2:
        vol_move_div_score = 0.0
    else:
        active_sorted = sorted(active_idx, key=lambda i: dollar_vols[i])
        cutoff = max(1, int(len(active_sorted) * 0.20))
        low_idx = active_sorted[:cutoff]
        high_idx = active_sorted[-cutoff:]
        if len(low_idx) < C4_MIN_ACTIVE or len(high_idx) < C4_MIN_ACTIVE:
            vol_move_div_score = 0.0
        else:
            def avg_pct_move(indices: list[int]) -> float:
                moves = [abs(closes[i] - opens[i]) / closes[i] for i in indices if closes[i] > 0]
                return sum(moves) / len(moves) if moves else 0.0
            avg_h = avg_pct_move(high_idx)
            avg_l = avg_pct_move(low_idx)
            denom = avg_h + avg_l
            vol_move_div_score = max((avg_h - avg_l) / denom, 0.0) if denom > 0 else 0.0

    if spread_pct is not None and spread_pct >= 0:
        if spread_pct <= OB_SPREAD_TIGHT_THRESHOLD:
            spread_score = 1.0
        elif spread_pct >= OB_SPREAD_TIGHT_THRESHOLD * 3:
            spread_score = 0.0
        else:
            spread_score = 1.0 - (
                (spread_pct - OB_SPREAD_TIGHT_THRESHOLD) /
                (OB_SPREAD_TIGHT_THRESHOLD * 2)
            )
        w_spread = W_SPREAD
    else:
        spread_score = 0.0
        w_spread = 0.0

    if book_depth_usd is not None and book_depth_usd > 0:
        depth_score = min(math.log1p(book_depth_usd) / math.log1p(OB_DEPTH_CAP), 1.0)
        w_depth = W_BOOK_DEPTH
    else:
        depth_score = 0.0
        w_depth = 0.0

    atr_score = atr_penalty_score(atr_ratio_1m)

    if true_delta_score is not None:
        c8_score = float(true_delta_score)
        w_c8 = W_TRUE_DELTA
    else:
        c8_score = 0.0
        w_c8 = 0.0

    missing_w = (W_SPREAD - w_spread) + (W_BOOK_DEPTH - w_depth) + (W_TRUE_DELTA - w_c8)
    base_total = W_VOL_FLOOR + W_BODY_RATIO + W_VOL_RUN + W_VOL_MOVE_DIV
    scale_factor = 1.0 + (missing_w / base_total) if base_total > 0 else 1.0

    base_score = (
        (W_VOL_FLOOR * scale_factor) * vol_floor_score +
        (W_BODY_RATIO * scale_factor) * body_ratio_score +
        (W_VOL_RUN * scale_factor) * vol_run_score +
        (W_VOL_MOVE_DIV * scale_factor) * vol_move_div_score +
        w_spread * spread_score +
        w_depth * depth_score +
        w_c8 * c8_score
    )

    gated_score = base_score * (0.6 + 0.4 * atr_score)
    return round(min(gated_score, 1.0), 4)


# ================== FILTER HELPERS ==================
def _compute_ma(closes: list[float], period: int, ma_type: str = "SMA") -> float | None:
    if ma_type == "EMA":
        return compute_ema(closes, period)
    if not closes or len(closes) < period:
        return None
    return sum(closes[-period:]) / period


def _compute_ma_at(closes: list[float], period: int, offset: int = 0, ma_type: str = "SMA") -> float | None:
    if not closes:
        return None
    sub = closes[:-offset] if offset > 0 else closes
    return _compute_ma(sub, period, ma_type)


def _sma_at(closes: list[float], period: int, offset: int = 0, ma_type: str = "SMA") -> float | None:
    return _compute_ma_at(closes, period, offset, ma_type)


def _sma(closes: list[float], period: int, ma_type: str = "SMA") -> float | None:
    return _sma_at(closes, period, offset=0, ma_type=ma_type)


def _price_above_sma(r: dict, interval_label: str, sma_period: int, ma_type: str = "SMA") -> bool | None:
    closes_key = INTERVAL_CLOSES_KEY.get(interval_label)
    closes = r.get(closes_key) if closes_key else None
    sma_val = _sma(closes, sma_period, ma_type)
    if sma_val is None:
        return None
    if interval_label == "Daily":
        price = closes[-1] if closes else None
    else:
        price_key = INTERVAL_PRICE_KEY.get(interval_label)
        price = r.get(price_key) if price_key else None
    if price is None:
        return None
    return price > sma_val


def _rsi_min_in_window(closes: list[float], rsi_period: int, lookback_bars: int) -> float | None:
    if not closes:
        return None
    vals: list[float] = []
    for k in range(lookback_bars):
        subset = closes[:len(closes) - k] if k > 0 else closes
        v = compute_wilders_rsi(subset, rsi_period)
        if v is not None:
            vals.append(v)
    return min(vals) if vals else None


def _rsi_max_in_window(closes: list[float], rsi_period: int, lookback_bars: int) -> float | None:
    if not closes:
        return None
    vals: list[float] = []
    for k in range(lookback_bars):
        subset = closes[:len(closes) - k] if k > 0 else closes
        v = compute_wilders_rsi(subset, rsi_period)
        if v is not None:
            vals.append(v)
    return max(vals) if vals else None


def _check_sma_trend_rising(closes: list[float], period: int, lookback_k: int, ma_type: str = "SMA") -> bool | None:
    if not closes:
        return None
    required = period + lookback_k
    if len(closes) < required:
        return None
    ma_now = _compute_ma_at(closes, period, offset=0, ma_type=ma_type)
    ma_hist = _compute_ma_at(closes, period, offset=lookback_k, ma_type=ma_type)
    if ma_now is None or ma_hist is None:
        return None
    return ma_now > ma_hist


def _compute_sma_growth_pct(
    closes: list[float], period: int, lookback_k: int, ma_type: str = "SMA"
) -> float | str | None:
    if lookback_k == 0:
        return "N/A"
    if not closes:
        return None
    try:
        ma_c = _sma_at(closes, period, offset=0, ma_type=ma_type)
        ma_h = _sma_at(closes, period, offset=lookback_k, ma_type=ma_type)
        if ma_c is None or ma_h is None or ma_h == 0:
            return None
        return (ma_c - ma_h) / ma_h * 100
    except Exception:
        return None


def _compute_weekly_sma_velocity(
    closes: list[float], period: int, interval_label: str, ma_type: str = "SMA"
) -> float | None:
    if not closes:
        return None
    week_offset = WEEK_LOOKBACK_MAP.get(interval_label)
    if week_offset is None:
        return None
    if len(closes) < period + week_offset:
        return None
    ma_c = _sma_at(closes, period, offset=0, ma_type=ma_type)
    ma_h = _sma_at(closes, period, offset=week_offset, ma_type=ma_type)
    if ma_c is None or ma_h is None or ma_h == 0:
        return None
    return (ma_c - ma_h) / ma_h * 100


def _check_closed_green_candle(
    r: dict, interval_label: str, min_body_pct: float
) -> tuple[bool, str]:
    candle_key_map = {
        "1min": ("candles_1m_raw", 60),
        "3min": ("candles_3m_raw", 180),
        "5min": ("candles_5m_raw", 300),
        "15min": ("candles_15m_raw", 900),
        "30min": ("candles_30m_raw", 1800),
        "1hr": ("candles_1h_raw", 3600),
        "4hr": ("candles_4h_raw", 14400),
        "Daily": ("candles_daily_raw", 86400),
    }
    key, period_sec = candle_key_map.get(interval_label, ("candles_15m_raw", 900))
    candles = r.get(key) or []
    if not candles:
        return False, f"Closed Green ({interval_label}): no candle data"

    now_ts = int(time.time())
    ref_ts = int(r.get("snapshot_ts") or now_ts)
    if (now_ts - ref_ts) > period_sec:
        ref_ts = now_ts

    target = None
    for c_row in reversed(candles):
        try:
            c_ts = int(c_row[0])
        except (IndexError, ValueError, TypeError):
            continue
        close_ts = c_ts if interval_label == "3min" else (c_ts + period_sec)
        if close_ts <= ref_ts:
            target = c_row
            break

    if target is None:
        return False, f"Closed Green ({interval_label}): no closed candle available"

    try:
        o = float(target[1])
        h = float(target[2])
        l = float(target[3])
        c = float(target[4])
    except (IndexError, ValueError, TypeError):
        return False, f"Closed Green ({interval_label}): malformed OHLC values"

    if c <= o:
        return False, (
            f"Closed Green ({interval_label}): candle not green "
            f"(close {c:.5g} <= open {o:.5g})"
        )

    rng = h - l
    body_pct = ((c - o) / rng) * 100.0 if rng > 0 else (100.0 if min_body_pct <= 0 else 0.0)
    if body_pct < min_body_pct:
        return False, (
            f"Closed Green ({interval_label}): body {body_pct:.1f}% < min {min_body_pct:.0f}%"
        )

    return True, ""


def _evaluate_custom_scan(r: dict, params: dict) -> tuple[bool, list[str], int]:
    failures: list[str] = []
    n_enabled = 0

    if params.get("use_liquidity_floor", False):
        n_enabled += 1
        min_score = float(params.get("min_combined_tradability", 0.5))
        score = r.get("combined_tradability", 0.0)
        if score < min_score:
            failures.append(f"Tradability Gate: {score:.3f} < floor {min_score:.3f}")

    if params.get("use_vol_24h", True):
        n_enabled += 1
        tvol = r.get("tvol", 0)
        if tvol < params["min_tvol_24h"]:
            failures.append(f"24H Vol: ${tvol/1e6:.2f}M < floor ${params['min_tvol_24h']/1e6:.2f}M")

    if params.get("use_vol_8h", True):
        n_enabled += 1
        tvol_8h = r.get("tvol_8h", 0)
        if tvol_8h < params["min_tvol_8h"]:
            failures.append(f"8H Vol: ${tvol_8h/1e6:.2f}M < floor ${params['min_tvol_8h']/1e6:.2f}M")

    if params.get("use_sma1", True):
        n_enabled += 1
        ma1_type = params.get("sma1_ma_type", "SMA")
        above1 = _price_above_sma(r, params["sma1_interval"], params["sma1_period"], ma1_type)
        if not above1:
            closes_key = INTERVAL_CLOSES_KEY.get(params["sma1_interval"])
            closes = r.get(closes_key) or []
            price_key = INTERVAL_PRICE_KEY.get(params["sma1_interval"])
            price = r.get(price_key) if price_key else None
            sma_v = _sma(closes, params["sma1_period"], ma1_type)
            if above1 is None:
                failures.append(f"{ma1_type}1 ({params['sma1_period']}@{params['sma1_interval']}): insufficient data")
            else:
                failures.append(f"{ma1_type}1: price {price:.5g} ≤ {params['sma1_period']}-{ma1_type} {sma_v:.5g} on {params['sma1_interval']}")

    if params.get("use_sma2", True):
        n_enabled += 1
        ma2_type = params.get("sma2_ma_type", "SMA")
        above2 = _price_above_sma(r, params["sma2_interval"], params["sma2_period"], ma2_type)
        if not above2:
            closes_key = INTERVAL_CLOSES_KEY.get(params["sma2_interval"])
            closes = r.get(closes_key) or []
            price_key = INTERVAL_PRICE_KEY.get(params["sma2_interval"])
            price = r.get(price_key) if price_key else None
            sma_v = _sma(closes, params["sma2_period"], ma2_type)
            if above2 is None:
                failures.append(f"{ma2_type}2 ({params['sma2_period']}@{params['sma2_interval']}): insufficient data")
            else:
                failures.append(f"{ma2_type}2: price {price:.5g} ≤ {params['sma2_period']}-{ma2_type} {sma_v:.5g} on {params['sma2_interval']}")

    if params.get("use_rsi", True):
        n_enabled += 1
        closes_key = INTERVAL_CLOSES_KEY.get(params["rsi_interval"])
        closes = r.get(closes_key) if closes_key else None
        rsi_operator = params.get("rsi_operator", "<")
        if rsi_operator == ">":
            rsi_sample = _rsi_max_in_window(closes, int(params["rsi_period"]), int(params["rsi_lookback"]))
            rsi_label = "max"
        else:
            rsi_sample = _rsi_min_in_window(closes, int(params["rsi_period"]), int(params["rsi_lookback"]))
            rsi_label = "min"
        threshold = float(params["rsi_threshold"])
        if rsi_sample is None:
            failures.append(f"RSI({params['rsi_period']}@{params['rsi_interval']}): insufficient data")
        elif rsi_operator == "<" and rsi_sample >= threshold:
            failures.append(f"RSI {rsi_label}: {rsi_sample:.1f} ≥ {threshold:.1f} on {params['rsi_interval']} (lookback {params['rsi_lookback']})")
        elif rsi_operator == ">" and rsi_sample <= threshold:
            failures.append(f"RSI {rsi_label}: {rsi_sample:.1f} ≤ {threshold:.1f} on {params['rsi_interval']} (lookback {params['rsi_lookback']})")

    if params.get("use_trend_sma", False):
        n_enabled += 1
        trend_ma_type = params.get("trend_ma_type", "SMA")
        closes_key = INTERVAL_CLOSES_KEY.get(params["trend_interval"])
        closes = r.get(closes_key) if closes_key else None
        trend_ok = _check_sma_trend_rising(closes, int(params["trend_period"]), int(params["trend_lookback"]), trend_ma_type)
        if trend_ok is None:
            need = int(params["trend_period"]) + int(params["trend_lookback"]) + 1
            have = len(closes) if closes else 0
            failures.append(f"Trend {trend_ma_type}({params['trend_period']}@{params['trend_interval']}): insufficient data (need {need}, have {have})")
        elif not trend_ok:
            failures.append(
                f"Trend {trend_ma_type}({params['trend_period']}@{params['trend_interval']}) "
                f"not net-rising over {params['trend_lookback']} bars "
                f"({params.get('trend_days', '?'):.2g}d)"
            )

    if params.get("use_sma_stack", False):
        n_enabled += 1
        stack_ma_type = params.get("sma_stack_ma_type", "SMA")
        sma_stack_interval = params.get("sma_stack_interval", "1hr")
        sma_stack_periods = [int(p) for p in params.get("sma_stack_periods", [20, 50, 200])]
        closes_key = INTERVAL_CLOSES_KEY.get(sma_stack_interval)
        closes = r.get(closes_key) if closes_key else None

        if len(sma_stack_periods) < 2:
            failures.append(f"{stack_ma_type} Stack: need at least 2 periods configured")
        else:
            max_period = max(sma_stack_periods)
            if not closes or len(closes) < max_period:
                have = len(closes) if closes else 0
                periods_str = ">".join(str(p) for p in sma_stack_periods)
                failures.append(
                    f"{stack_ma_type} Stack ({periods_str} @{sma_stack_interval}): insufficient data "
                    f"(need {max_period}, have {have})"
                )
            else:
                sma_vals = [_compute_ma(closes, p, stack_ma_type) for p in sma_stack_periods]
                stacked = all(sma_vals[i] > sma_vals[i + 1] for i in range(len(sma_vals) - 1))
                if not stacked:
                    vals_str = " > ".join(
                        f"{v:.5g} ({p})" for v, p in zip(sma_vals, sma_stack_periods)
                    )
                    failures.append(
                        f"{stack_ma_type} Stack: {vals_str} NOT met on {sma_stack_interval}"
                    )

    if params.get("use_atr", False):
        n_enabled += 1
        atr_interval = params.get("atr_interval", "5min")
        atr_period = int(params.get("atr_period", 14))
        atr_threshold = float(params.get("atr_threshold", 0.5))

        candle_key_map = {
            "1min": "candles_1m_raw", "3min": "candles_3m_raw", "5min": "candles_5m_raw",
            "15min": "candles_15m_raw", "30min": "candles_30m_raw", "1hr": "candles_1h_raw",
            "4hr": "candles_4h_raw", "Daily": "candles_daily_raw",
        }
        candle_key = candle_key_map.get(atr_interval)
        candles = r.get(candle_key) if candle_key else None

        if not candles or len(candles) < atr_period + 1:
            failures.append(f"ATR({atr_period}@{atr_interval}): insufficient data")
        else:
            atr_val = compute_atr(candles, atr_period)
            last_close = float(candles[-1][4])
            if atr_val is None or last_close <= 0:
                failures.append(f"ATR({atr_period}@{atr_interval}): calculation failed")
            else:
                atr_pct = (atr_val / last_close) * 100.0
                if atr_pct < atr_threshold:
                    failures.append(f"ATR: {atr_pct:.3f}% < min threshold {atr_threshold:.2f}% on {atr_interval}")

    if params.get("use_green_candle", False):
        n_enabled += 1
        gc_int = params.get("green_candle_interval", "15min")
        min_body = float(params.get("min_green_body_pct", 50.0))
        ok_gc, reason_gc = _check_closed_green_candle(r, gc_int, min_body)
        if not ok_gc:
            failures.append(reason_gc)

    if params.get("use_vwap", False):
        n_enabled += 1
        vwap_operator = params.get("vwap_operator", ">")
        vwap_val = r.get("session_vwap")
        price = r.get("price_1m")
        if vwap_val is None or price is None:
            failures.append("VWAP (session, resets 7pm CT): insufficient data")
        elif vwap_operator == ">" and not (price > vwap_val):
            failures.append(f"VWAP: price {price:.5g} ≤ session VWAP {vwap_val:.5g}")
        elif vwap_operator == "<" and not (price < vwap_val):
            failures.append(f"VWAP: price {price:.5g} ≥ session VWAP {vwap_val:.5g}")

    return len(failures) == 0, failures, n_enabled


def _compute_velocity_for_result(r: dict, params: dict) -> float | None:
    closes_key = INTERVAL_CLOSES_KEY.get(params["trend_interval"])
    closes = r.get(closes_key) if closes_key else None
    return _compute_weekly_sma_velocity(
        closes, params["trend_period"], params["trend_interval"],
        params.get("trend_ma_type", "SMA"),
    )


def _compute_growth_for_result(r: dict, params: dict) -> float | str | None:
    closes_key = INTERVAL_CLOSES_KEY.get(params["trend_interval"])
    closes = r.get(closes_key) if closes_key else None
    if closes is None:
        return None
    return _compute_sma_growth_pct(
        closes, params["trend_period"], params["trend_lookback"],
        params.get("trend_ma_type", "SMA"),
    )


def classify_data_freshness(age_seconds: float | None, refresh_interval_seconds: float) -> str:
    if age_seconds is None or refresh_interval_seconds <= 0:
        return "unknown"
    if age_seconds < refresh_interval_seconds * FRESHNESS_AGING_MULTIPLIER:
        return "fresh"
    if age_seconds < refresh_interval_seconds * FRESHNESS_STALE_MULTIPLIER:
        return "aging"
    return "stale"


def format_age_seconds(age_seconds: float | None) -> str:
    if age_seconds is None:
        return "—"
    age_seconds = max(0, int(age_seconds))
    if age_seconds < 60:
        return f"{age_seconds}s"
    if age_seconds < 3600:
        return f"{age_seconds // 60}m"
    hours, minutes = divmod(age_seconds // 60, 60)
    return f"{hours}h {minutes}m"


def _load_profiles_from_disk() -> dict:
    try:
        if PROFILES_JSON.exists():
            raw = PROFILES_JSON.read_text(encoding="utf-8")
            data = json.loads(raw)
            if isinstance(data, dict):
                return data
    except (OSError, json.JSONDecodeError) as exc:
        logger.warning("profiles.json unreadable: %s", exc)
    return {}


def _save_profiles_to_disk(profiles: dict) -> None:
    try:
        PROFILES_JSON.write_text(
            json.dumps(profiles, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        logger.info("profiles.json saved (%d profiles).", len(profiles))
    except OSError as exc:
        logger.error("Could not write profiles.json: %s", exc)


# ================== DATABASE & INGESTION LAYER ==================
_DB: aiosqlite.Connection | None = None
_DB_LOCK = asyncio.Lock()


async def ensure_db() -> aiosqlite.Connection:
    global _DB
    if _DB is not None:
        return _DB

    async with _DB_LOCK:
        if _DB is not None:
            return _DB

        DB_PATH.parent.mkdir(parents=True, exist_ok=True)
        db = await aiosqlite.connect(str(DB_PATH))

        await db.execute("PRAGMA journal_mode=WAL")
        await db.execute("PRAGMA synchronous=NORMAL")
        await db.execute("PRAGMA cache_size=-65536")
        await db.execute("PRAGMA temp_store=MEMORY")
        await db.execute("PRAGMA mmap_size=268435456")
        await db.execute("PRAGMA wal_autocheckpoint=1000")

        await db.execute("""
            CREATE TABLE IF NOT EXISTS ohlcv (
                pair     TEXT    NOT NULL,
                interval TEXT    NOT NULL,
                ts       INTEGER NOT NULL,
                open     REAL    NOT NULL,
                high     REAL    NOT NULL,
                low      REAL    NOT NULL,
                close    REAL    NOT NULL,
                vwap     REAL    NOT NULL,
                volume   REAL    NOT NULL,
                count    INTEGER NOT NULL DEFAULT 0,
                PRIMARY KEY (pair, interval, ts)
            )
        """)
        await db.execute("""
            CREATE INDEX IF NOT EXISTS idx_ohlcv_pair_interval_ts
            ON ohlcv (pair, interval, ts DESC)
        """)
        await db.execute("""
            CREATE TABLE IF NOT EXISTS score_log (
                pair                  TEXT    NOT NULL,
                ts                    INTEGER NOT NULL,
                liquidity_score       REAL,
                combined_tradability  REAL,
                spread_pct            REAL,
                book_depth_usd        REAL,
                price                 REAL,
                PRIMARY KEY (pair, ts)
            )
        """)
        await db.execute("""
            CREATE INDEX IF NOT EXISTS idx_score_log_pair_ts
            ON score_log (pair, ts DESC)
        """)
        await db.commit()
        logger.info("SQLite DB initialised at %s", DB_PATH)
        _DB = db
        return _DB


async def _commit_with_backoff(
    db: aiosqlite.Connection,
    max_retries: int = 7,
    base_delay: float = 0.08,
) -> None:
    for attempt in range(max_retries):
        try:
            await db.commit()
            return
        except aiosqlite.OperationalError as exc:
            err_lower = str(exc).lower()
            if "locked" not in err_lower and "busy" not in err_lower:
                raise
            if attempt == max_retries - 1:
                logger.error("DB commit failed after %d retries (last: %s)", max_retries, exc)
                raise
            delay = base_delay * (2 ** attempt) + random.uniform(0, 0.05)
            logger.warning("DB locked — retry %d/%d in %.3fs: %s", attempt + 1, max_retries, delay, exc)
            await asyncio.sleep(delay)
        except Exception:
            raise


class RateLimitBreaker:
    def __init__(self, trip_threshold: int = 5, cooldown_base: float = 5.0, cooldown_max: float = 120.0):
        self._lock = asyncio.Lock()
        self._consecutive_hits = 0
        self._paused_until = 0.0
        self.trip_threshold = trip_threshold
        self.cooldown_base = cooldown_base
        self.cooldown_max = cooldown_max

    @property
    def is_paused(self) -> bool:
        return time.time() < self._paused_until

    @property
    def seconds_remaining(self) -> float:
        return max(0.0, self._paused_until - time.time())

    async def wait_if_paused(self) -> None:
        remaining = self.seconds_remaining
        if remaining > 0:
            logger.warning("Rate-limit breaker active — pausing this request for %.1fs", remaining)
            await asyncio.sleep(remaining)

    async def record_limit_hit(self) -> None:
        async with self._lock:
            self._consecutive_hits += 1
            if self._consecutive_hits >= self.trip_threshold:
                cooldown = min(
                    self.cooldown_max,
                    self.cooldown_base * (2 ** (self._consecutive_hits - self.trip_threshold)),
                )
                self._paused_until = max(self._paused_until, time.time() + cooldown)
                logger.warning(
                    "Rate-limit breaker TRIPPED after %d consecutive hits across all "
                    "requests — pausing ALL Kraken calls for %.1fs",
                    self._consecutive_hits, cooldown,
                )

    async def record_success(self) -> None:
        if self._consecutive_hits:
            async with self._lock:
                self._consecutive_hits = 0


RATE_LIMITER = RateLimitBreaker()


async def fetch_json(session, url: str, params=None, retries: int = 5):
    for i in range(retries):
        await RATE_LIMITER.wait_if_paused()
        try:
            async with session.get(url, params=params, timeout=30) as r:
                if r.status == 429:
                    retry_after = int(r.headers.get("Retry-After", max(2, 2 ** i)))
                    logger.warning("Rate limited (429). Waiting %ds.", retry_after)
                    await RATE_LIMITER.record_limit_hit()
                    await asyncio.sleep(retry_after + random.random())
                    continue
                if r.status >= 500:
                    logger.warning("Server error %d. Retry %d/%d.", r.status, i + 1, retries)
                    await asyncio.sleep(2 ** i + random.random())
                    continue
                data = await r.json()
                if data.get("error"):
                    errs = data["error"]
                    if any("Rate limit" in e for e in errs):
                        wait = 2 ** i + 2
                        logger.warning("Kraken rate limit body. Waiting %ds.", wait)
                        await RATE_LIMITER.record_limit_hit()
                        await asyncio.sleep(wait + random.random())
                        continue
                    raise ValueError(f"Kraken API error: {errs}")
                await RATE_LIMITER.record_success()
                return data
        except (aiohttp.ClientError, asyncio.TimeoutError):
            if i == retries - 1:
                raise
            await asyncio.sleep(2 ** i + random.random())
    raise RuntimeError(f"fetch_json exhausted {retries} retries: {url}")


async def fetch_ticker(session, pairs):
    return await fetch_json(session, f"{KRAKEN_API}/Ticker", {"pair": ",".join(pairs)})


async def fetch_ohlc(session, pair: str, interval: int, since_ts: int, sem):
    async with sem:
        return await fetch_json(
            session, f"{KRAKEN_API}/OHLC",
            {"pair": pair, "interval": interval, "since": since_ts},
        )


async def wait_for_closed_15m_candle(
    expected_candle_ts: int,
    progress_callback=None,
    timeout_seconds: float = CANDLE_WAIT_TIMEOUT_SECONDS,
) -> int:
    """
    Wait until the clock reaches `expected_candle_ts + CANDLE_15M_SECONDS`
    and Kraken's 15m OHLC feed exposes a candle at or after `expected_candle_ts`.
    Returns the confirmed closed candle start timestamp.
    """
    close_ts = expected_candle_ts + CANDLE_15M_SECONDS
    if time.time() < close_ts + CANDLE_CLOSE_BUFFER_SECONDS:
        wait_now = max(0.0, (close_ts + CANDLE_CLOSE_BUFFER_SECONDS) - time.time())
        if wait_now > 0:
            logger.info(
                "Waiting %.1fs until 15m candle close at %s...",
                wait_now, format_utc_hm(close_ts),
            )
            if progress_callback:
                progress_callback(
                    0, 1, f"Waiting for 15m close at {format_utc_hm(close_ts)} ({wait_now:.0f}s)..."
                )
            await asyncio.sleep(wait_now)

    deadline = time.time() + max(10.0, float(timeout_seconds))
    probe_pairs = ["XBTUSD", "ETHUSD", "SOLUSD"]
    sem = asyncio.Semaphore(3)
    attempt = 0

    async with aiohttp.ClientSession() as session:
        while True:
            attempt += 1
            since_ts = expected_candle_ts - CANDLE_15M_SECONDS
            latest_seen_ts = 0

            for pair in probe_pairs:
                try:
                    resp = await fetch_ohlc(session, pair, 15, since_ts, sem)
                    pk = next((k for k in resp.get("result", {}) if k != "last"), None)
                    candles = resp.get("result", {}).get(pk, []) if pk else []
                    for c in candles:
                        try:
                            ts_val = int(c[0])
                            if ts_val > latest_seen_ts:
                                latest_seen_ts = ts_val
                        except (IndexError, ValueError, TypeError):
                            continue
                except Exception as exc:
                    logger.debug("15m candle readiness probe(%s) failed: %s", pair, exc)

            if latest_seen_ts >= expected_candle_ts:
                logger.info(
                    "Confirmed closed 15m candle available: ts=%d (%s)",
                    expected_candle_ts, format_utc_hm(expected_candle_ts),
                )
                return expected_candle_ts

            if time.time() >= deadline:
                logger.warning(
                    "Timed out waiting for 15m candle ts=%d (%s) after %.0fs (latest seen=%d) — proceeding with refresh.",
                    expected_candle_ts, format_utc_hm(expected_candle_ts), timeout_seconds, latest_seen_ts,
                )
                return expected_candle_ts

            msg = (
                f"15m candle {format_utc_hm(expected_candle_ts)} not in feed yet "
                f"(attempt {attempt}) — checking in {CANDLE_POLL_INTERVAL_SECONDS:.0f}s..."
            )
            logger.debug(msg)
            if progress_callback:
                progress_callback(0, 1, msg)
            await asyncio.sleep(CANDLE_POLL_INTERVAL_SECONDS)


async def fetch_order_book(session, pair: str, sem) -> dict | None:
    async with sem:
        try:
            data = await fetch_json(session, f"{KRAKEN_API}/Depth", {"pair": pair, "count": 500}, retries=3)
            result = data.get("result", {})
            if not result:
                return None
            inner = next(iter(result.values()))
            bids_raw = inner.get("bids", [])
            asks_raw = inner.get("asks", [])
            if not bids_raw or not asks_raw:
                return None
            best_bid = float(bids_raw[0][0])
            best_ask = float(asks_raw[0][0])
            if best_bid <= 0 or best_ask <= 0:
                return None
            spread_pct = (best_ask - best_bid) / best_bid
            mid_price = (best_bid + best_ask) / 2.0
            spread_friction_pct = compute_spread_friction_pct(best_bid, best_ask, mid_price)
            book_depth_usd = (
                sum(float(b[0]) * float(b[1]) for b in bids_raw) +
                sum(float(a[0]) * float(a[1]) for a in asks_raw)
            )
            bid_zone = mid_price * (1.0 - OB_IMBALANCE_ZONE_PCT)
            ask_zone = mid_price * (1.0 + OB_IMBALANCE_ZONE_PCT)
            bv = sum(float(b[1]) for b in bids_raw if float(b[0]) >= bid_zone)
            av = sum(float(a[1]) for a in asks_raw if float(a[0]) <= ask_zone)
            total_z = bv + av
            zone_imbalance = bv / total_z if total_z > 0 else 0.5
            return {
                "spread_pct": spread_pct,
                "spread_friction_pct": spread_friction_pct,
                "book_depth_usd": book_depth_usd,
                "best_bid": best_bid,
                "best_ask": best_ask,
                "mid_price": mid_price,
                "zone_imbalance": zone_imbalance,
            }
        except Exception as exc:
            logger.debug("fetch_order_book(%s) error: %s", pair, exc)
            return None


async def fetch_trades(session, pair: str, sem) -> dict | None:
    async with sem:
        try:
            data = await fetch_json(
                session,
                f"{KRAKEN_API}/Trades",
                {"pair": pair, "count": 1000},
                retries=3,
            )
            result = data.get("result", {})
            if not result:
                return None
            trades = next((v for k, v in result.items() if k != "last"), None)
            if not trades:
                return None

            buy_vol = 0.0
            sell_vol = 0.0
            for t in trades:
                try:
                    vol = float(t[1])
                    side = str(t[3])
                    if side == "b":
                        buy_vol += vol
                    elif side == "s":
                        sell_vol += vol
                except (IndexError, ValueError, TypeError):
                    continue

            total_vol = buy_vol + sell_vol
            if total_vol <= 0:
                return None

            true_delta = buy_vol - sell_vol
            true_delta_score = buy_vol / total_vol

            return {
                "true_delta": true_delta,
                "true_delta_score": true_delta_score,
                "buy_volume": buy_vol,
                "sell_volume": sell_vol,
                "total_volume": total_vol,
            }
        except Exception as exc:
            logger.debug("fetch_trades(%s) error: %s", pair, exc)
            return None


async def fetch_ohlc_and_store(
    session,
    pair: str,
    interval_minutes: int,
    interval_label: str,
    sem,
) -> None:
    db = await ensure_db()

    async with db.execute(
        "SELECT MAX(ts) FROM ohlcv WHERE pair=? AND interval=?",
        (pair, interval_label),
    ) as cur:
        row = await cur.fetchone()
    latest_ts: int = row[0] if (row and row[0] is not None) else 0

    async with db.execute(
        "SELECT COUNT(*) FROM ohlcv WHERE pair=? AND interval=?",
        (pair, interval_label),
    ) as cur:
        cnt_row = await cur.fetchone()
    existing_count: int = cnt_row[0] if cnt_row else 0

    if existing_count < CLOSES_STORE_CAP:
        since_ts = int(time.time()) - (CLOSES_STORE_CAP + 2) * interval_minutes * 60
    else:
        since_ts = max(0, latest_ts - 1)

    try:
        resp = await fetch_ohlc(session, pair, interval_minutes, since_ts, sem)
        pk = next(k for k in resp["result"] if k != "last")
        new_candles = resp["result"][pk]
    except Exception as exc:
        logger.debug("fetch_ohlc_and_store(%s, %s) API error: %s", pair, interval_label, exc)
        return

    if not new_candles:
        return

    rows_to_insert: list[tuple] = []
    for c in new_candles:
        try:
            rows_to_insert.append((
                pair, interval_label,
                int(c[0]), float(c[1]), float(c[2]),
                float(c[3]), float(c[4]), float(c[5]),
                float(c[6]), int(c[7]) if len(c) > 7 else 0,
            ))
        except (IndexError, ValueError, TypeError) as exc:
            logger.debug("Candle parse error %s/%s: %s", pair, interval_label, exc)

    if not rows_to_insert:
        return

    await db.executemany(
        "INSERT INTO ohlcv "
        "(pair, interval, ts, open, high, low, close, vwap, volume, count) "
        "VALUES (?,?,?,?,?,?,?,?,?,?) "
        "ON CONFLICT(pair, interval, ts) DO UPDATE SET "
        "open=excluded.open, high=excluded.high, low=excluded.low, "
        "close=excluded.close, vwap=excluded.vwap, volume=excluded.volume, "
        "count=excluded.count",
        rows_to_insert,
    )
    await _commit_with_backoff(db)


async def db_get_stored_pairs() -> list[str]:
    db = await ensure_db()
    async with db.execute("SELECT DISTINCT pair FROM ohlcv ORDER BY pair") as cur:
        rows = await cur.fetchall()
    return [r[0] for r in rows]


async def log_score_snapshot(pair: str, ts: int, result: dict) -> None:
    try:
        db = await ensure_db()
        await db.execute(
            "INSERT OR REPLACE INTO score_log "
            "(pair, ts, liquidity_score, combined_tradability, spread_pct, book_depth_usd, price) "
            "VALUES (?,?,?,?,?,?,?)",
            (
                pair, ts,
                result.get("liquidity_score"), result.get("combined_tradability"),
                result.get("spread_pct"), result.get("book_depth_usd"),
                result.get("price_1m"),
            ),
        )
        await _commit_with_backoff(db)
    except Exception as exc:
        logger.debug("log_score_snapshot(%s) failed (non-fatal): %s", pair, exc)


async def analyze_score_validity(forward_minutes: int = 60, min_samples: int = 30) -> dict | None:
    db = await ensure_db()
    async with db.execute(
        "SELECT pair, ts, combined_tradability FROM score_log "
        "WHERE combined_tradability IS NOT NULL ORDER BY ts ASC"
    ) as cur:
        score_rows = await cur.fetchall()

    if len(score_rows) < min_samples:
        return {
            "n_samples": len(score_rows), "min_samples": min_samples,
            "spearman_score_vs_forward_vol": None,
            "note": (
                f"Only {len(score_rows)} score_log rows so far — need at "
                f"least {min_samples}. Keep the ingestion process running; "
                f"this fills in automatically over time."
            ),
        }

    scores: list[float] = []
    fwd_vols: list[float] = []
    for pair, ts, score in score_rows:
        async with db.execute(
            "SELECT close FROM ohlcv WHERE pair=? AND interval='1min' "
            "AND ts BETWEEN ? AND ? ORDER BY ts ASC",
            (pair, ts, ts + forward_minutes * 60),
        ) as cur2:
            fwd_rows = await cur2.fetchall()
        closes = [float(r[0]) for r in fwd_rows if float(r[0]) > 0]
        if len(closes) < 5:
            continue
        rets = [
            (closes[i] - closes[i - 1]) / closes[i - 1]
            for i in range(1, len(closes)) if closes[i - 1] > 0
        ]
        if len(rets) < 2:
            continue
        scores.append(float(score))
        fwd_vols.append(statistics.pstdev(rets))

    if len(scores) < min_samples:
        return {
            "n_samples": len(scores), "min_samples": min_samples,
            "spearman_score_vs_forward_vol": None,
            "note": (
                f"Only {len(scores)} rows had enough forward 1m data to "
                f"measure — need at least {min_samples}. Try again once "
                f"more history has accumulated."
            ),
        }

    def _rank(values: list[float]) -> list[float]:
        order = sorted(range(len(values)), key=lambda i: values[i])
        ranks = [0.0] * len(values)
        for rank, idx in enumerate(order):
            ranks[idx] = float(rank)
        return ranks

    rx, ry = _rank(scores), _rank(fwd_vols)
    n = len(rx)
    mean_rx, mean_ry = sum(rx) / n, sum(ry) / n
    cov = sum((a - mean_rx) * (b - mean_ry) for a, b in zip(rx, ry))
    var_x = sum((a - mean_rx) ** 2 for a in rx)
    var_y = sum((b - mean_ry) ** 2 for b in ry)
    denom = math.sqrt(var_x * var_y)
    spearman = (cov / denom) if denom > 0 else None

    if spearman is None:
        verdict = "Not enough variance in the sample to compute a correlation."
    elif spearman < -0.15:
        verdict = "Score appears predictive: higher scores precede calmer subsequent price action."
    elif spearman > 0.15:
        verdict = "WARNING: higher scores are associating with MORE forward volatility, not less — investigate the weights."
    else:
        verdict = "No meaningful relationship detected yet — treat the score as a rough heuristic, not a validated signal, until this improves with more data."

    return {
        "n_samples": n,
        "forward_minutes": forward_minutes,
        "spearman_score_vs_forward_vol": round(spearman, 4) if spearman is not None else None,
        "verdict": verdict,
    }


async def process_pair(
    session, pair: str, ticker_data, now_utc: datetime, sem,
    wsname: str | None = None, stats: dict | None = None,
    skip_network_fetch: bool = False,
    snapshot_ts: int | None = None,
):
    def _bump(key: str) -> None:
        if stats is not None:
            stats[key] = stats.get(key, 0) + 1

    try:
        db = await ensure_db()
        now_ts = int(now_utc.timestamp())
        effective_snapshot_ts = int(snapshot_ts) if snapshot_ts is not None else now_ts

        if not skip_network_fetch:
            await fetch_ohlc_and_store(session, pair, 1, "1min", sem)
            await fetch_ohlc_and_store(session, pair, 5, "5min", sem)
            await fetch_ohlc_and_store(session, pair, 15, "15min", sem)
            await fetch_ohlc_and_store(session, pair, 30, "30min", sem)
            await fetch_ohlc_and_store(session, pair, 60, "1hr", sem)
            await fetch_ohlc_and_store(session, pair, 240, "4hr", sem)
            await fetch_ohlc_and_store(session, pair, 1440, "Daily", sem)

            ob_task = asyncio.ensure_future(fetch_order_book(session, pair, sem))
            trades_task = asyncio.ensure_future(fetch_trades(session, pair, sem))
            ob_data, trades_data = await asyncio.gather(ob_task, trades_task)
        else:
            ob_data, trades_data = None, None

        ts_24h_ago = now_ts - 24 * 3600
        ts_48h_ago = now_ts - 48 * 3600
        ts_2h_ago = now_ts - 2 * 3600
        ts_30d_ago = now_ts - ROLLING_DAYS * 24 * 3600

        async with db.execute(
            "SELECT volume, close FROM ohlcv WHERE pair=? AND interval=? AND ts > ? ORDER BY ts ASC",
            (pair, "1hr", ts_24h_ago),
        ) as cur:
            rows_1h_today = await cur.fetchall()

        tvol_today = sum(float(r[0]) * float(r[1]) for r in rows_1h_today)
        tvol_8h = sum(float(r[0]) * float(r[1]) for r in rows_1h_today[-8:])

        if tvol_today < MIN_24H_TVOL_USD:
            _bump("dropped_volume_gate")
            logger.debug(
                "process_pair gate: %s 24h vol $%.0f < floor $%.0f",
                pair, tvol_today, MIN_24H_TVOL_USD,
            )
            return None

        async with db.execute(
            "SELECT volume, close FROM ohlcv WHERE pair=? AND interval=? AND ts > ? AND ts <= ? ORDER BY ts ASC",
            (pair, "1hr", ts_48h_ago, ts_24h_ago),
        ) as cur:
            rows_1h_prev = await cur.fetchall()

        tvol_prev = sum(float(r[0]) * float(r[1]) for r in rows_1h_prev)
        delta_pct = (
            (tvol_today - tvol_prev) / tvol_prev * 100
            if tvol_prev > 0 else None
        )

        async with db.execute(
            "SELECT volume, close FROM ohlcv WHERE pair=? AND interval=? AND ts > ? AND ts <= ? ORDER BY ts DESC LIMIT ?",
            (pair, "Daily", ts_30d_ago, now_ts, ROLLING_DAYS),
        ) as cur:
            rows_daily_30d = await cur.fetchall()

        recent_tvols = [float(r[0]) * float(r[1]) for r in rows_daily_30d if float(r[0]) > 0]
        avg_hist_tvol = sum(recent_tvols) / len(recent_tvols) if recent_tvols else 0
        rel_tvol = (tvol_today / avg_hist_tvol * 100) if avg_hist_tvol > 0 else None

        async with db.execute(
            "SELECT ts, open, high, low, close, vwap, volume, count "
            "FROM ohlcv WHERE pair=? AND interval=? ORDER BY ts DESC LIMIT ?",
            (pair, "1min", CLOSES_STORE_CAP),
        ) as cur:
            rows_1m_desc = await cur.fetchall()
        candles_1m = list(reversed(rows_1m_desc))

        if candles_1m:
            last_1m_bar_closed = (now_ts - int(candles_1m[-1][0])) >= 60
        else:
            last_1m_bar_closed = None

        closes_1m = [float(c[4]) for c in candles_1m if float(c[4]) > 0]
        price_1m = closes_1m[-1] if closes_1m else None
        sma200_1m = sum(closes_1m[-200:]) / 200 if len(closes_1m) >= 200 else None
        sma20_1m = sum(closes_1m[-20:]) / 20 if len(closes_1m) >= 20 else None
        rsi14_1m = compute_wilders_rsi(closes_1m, 14)

        _rsi_window: list[float] = []
        for _k in range(10):
            _subset = closes_1m[:len(closes_1m) - _k] if _k > 0 else closes_1m
            _r = compute_wilders_rsi(_subset, 14)
            if _r is not None:
                _rsi_window.append(_r)
        rsi14_1m_min10 = min(_rsi_window) if _rsi_window else None
        atr_ratio_1m = compute_atr_ratio(candles_1m)

        async with db.execute(
            "SELECT volume, close FROM ohlcv WHERE pair=? AND interval=? AND ts > ? ORDER BY ts ASC LIMIT 120",
            (pair, "1min", ts_2h_ago),
        ) as cur:
            rows_1m_2h = await cur.fetchall()
        tradability_value = (
            sum(float(r[0]) * float(r[1]) for r in rows_1m_2h) / max(len(rows_1m_2h), 1)
        )

        vwap_session_start_ts = int(vwap_session_start(now_utc).timestamp())
        async with db.execute(
            "SELECT ts, open, high, low, close, vwap, volume, count "
            "FROM ohlcv WHERE pair=? AND interval=? AND ts >= ? ORDER BY ts ASC",
            (pair, "1min", vwap_session_start_ts),
        ) as cur:
            rows_vwap_session = await cur.fetchall()
        session_vwap = compute_session_vwap(rows_vwap_session, vwap_session_start_ts)

        if ob_data:
            spread_pct = float(ob_data["spread_pct"])
            spread_friction_pct = (
                float(ob_data["spread_friction_pct"])
                if ob_data.get("spread_friction_pct") is not None else None
            )
            book_depth_usd = float(ob_data["book_depth_usd"])
            best_bid = float(ob_data["best_bid"])
            best_ask = float(ob_data["best_ask"])
            mid_price = float(ob_data["mid_price"])
            zone_imbalance = float(ob_data["zone_imbalance"])
        else:
            spread_pct = spread_friction_pct = book_depth_usd = best_bid = best_ask = mid_price = zone_imbalance = None

        if trades_data:
            true_delta = float(trades_data["true_delta"])
            true_delta_score = float(trades_data["true_delta_score"])
            buy_volume = float(trades_data["buy_volume"])
            sell_volume = float(trades_data["sell_volume"])
        else:
            true_delta = true_delta_score = buy_volume = sell_volume = None

        liquidity_score = compute_liquidity_score(
            candles_1m,
            spread_pct=spread_pct,
            book_depth_usd=book_depth_usd,
            atr_ratio_1m=atr_ratio_1m,
            true_delta_score=true_delta_score,
        )
        combined_tradability = compute_combined_tradability(liquidity_score, tradability_value)

        async with db.execute(
            "SELECT ts, open, high, low, close, vwap, volume, count "
            "FROM ohlcv WHERE pair=? AND interval=? ORDER BY ts DESC LIMIT ?",
            (pair, "5min", LOOKBACK_5M_CANDLES),
        ) as cur:
            rows_5m_desc = await cur.fetchall()
        candles_5m = list(reversed(rows_5m_desc))
        closes_5m = [float(c[4]) for c in candles_5m if float(c[4]) > 0]
        sma200_5m = sum(closes_5m[-200:]) / 200 if len(closes_5m) >= 200 else None
        price_5m = closes_5m[-1] if closes_5m else None
        closes_10m = build_10m_from_5m(candles_5m)
        price_10m = closes_10m[-1] if closes_10m else None

        async with db.execute(
            "SELECT ts, open, high, low, close, vwap, volume, count "
            "FROM ohlcv WHERE pair=? AND interval=? ORDER BY ts DESC LIMIT ?",
            (pair, "1hr", CLOSES_STORE_CAP),
        ) as cur:
            rows_1h_desc = await cur.fetchall()
        candles_1h_raw = list(reversed(rows_1h_desc))
        closes_1h = [float(c[4]) for c in candles_1h_raw if float(c[4]) > 0]
        sma200_1h = sum(closes_1h[-200:]) / 200 if len(closes_1h) >= 200 else None
        price_1h = closes_1h[-1] if closes_1h else None
        ema200_1h = compute_ema(closes_1h, 200)

        async with db.execute(
            "SELECT ts, open, high, low, close, vwap, volume, count "
            "FROM ohlcv WHERE pair=? AND interval=? ORDER BY ts DESC LIMIT ?",
            (pair, "15min", CLOSES_STORE_CAP),
        ) as cur:
            rows_15m_desc = await cur.fetchall()
        candles_15m_raw = list(reversed(rows_15m_desc))
        closes_15m = [float(c[4]) for c in candles_15m_raw if float(c[4]) > 0]
        sma200_15m = sum(closes_15m[-200:]) / 200 if len(closes_15m) >= 200 else None
        ema80_15m = compute_ema(closes_15m, 80)
        ema22_15m = compute_ema(closes_15m, 22)
        ema50_15m = compute_ema(closes_15m, 50)
        ema200_15m = compute_ema(closes_15m, 200)
        rsi14_15m = compute_wilders_rsi(closes_15m, 14)
        price_15m = closes_15m[-1] if closes_15m else None

        async with db.execute(
            "SELECT ts, open, high, low, close, vwap, volume, count "
            "FROM ohlcv WHERE pair=? AND interval=? ORDER BY ts DESC LIMIT ?",
            (pair, "30min", CLOSES_STORE_CAP),
        ) as cur:
            rows_30m_desc = await cur.fetchall()
        candles_30m_raw = list(reversed(rows_30m_desc))
        closes_30m = [float(c[4]) for c in candles_30m_raw if float(c[4]) > 0]
        price_30m = closes_30m[-1] if closes_30m else None

        async with db.execute(
            "SELECT ts, open, high, low, close, vwap, volume, count "
            "FROM ohlcv WHERE pair=? AND interval=? ORDER BY ts DESC LIMIT ?",
            (pair, "4hr", CLOSES_STORE_CAP),
        ) as cur:
            rows_4h_desc = await cur.fetchall()
        candles_4h_raw = list(reversed(rows_4h_desc))
        closes_4h = [float(c[4]) for c in candles_4h_raw if float(c[4]) > 0]
        sma200_4h = sum(closes_4h[-200:]) / 200 if len(closes_4h) >= 200 else None
        price_4h = closes_4h[-1] if closes_4h else None

        async with db.execute(
            "SELECT ts, open, high, low, close, vwap, volume, count "
            "FROM ohlcv WHERE pair=? AND interval=? ORDER BY ts DESC LIMIT ?",
            (pair, "Daily", CLOSES_STORE_CAP),
        ) as cur:
            rows_daily_desc = await cur.fetchall()
        candles_daily_raw = list(reversed(rows_daily_desc))
        daily_closes = [float(c[4]) for c in candles_daily_raw if float(c[4]) > 0]
        sma200_daily = sum(daily_closes[-200:]) / 200 if len(daily_closes) >= 200 else None
        price_daily = daily_closes[-1] if daily_closes else None
        above_daily = bool(sma200_daily and price_daily and price_daily > sma200_daily)
        dist_above_daily_pct = (
            (price_daily - sma200_daily) / sma200_daily * 100
            if above_daily and sma200_daily else None
        )

        ema20_1m = compute_ema(closes_1m, 20)
        ema80_1m = compute_ema(closes_1m, 80)

        ema_stack_condition = (
            price_1h is not None and ema200_1h is not None and
            price_15m is not None and ema200_15m is not None and
            ema22_15m is not None and ema50_15m is not None and
            price_1m is not None and ema80_1m is not None and
            price_1h > ema200_1h and price_15m > ema200_15m and
            price_1m < ema80_1m and ema22_15m > ema50_15m and
            ema50_15m > ema200_15m
        )
        pullback_pct = (
            (ema80_1m - price_1m) / ema80_1m * 100
            if ema_stack_condition and ema80_1m and price_1m else None
        )

        candles_3m_raw: list[tuple] = []
        n1m = len(candles_1m)
        complete_groups = n1m // 3
        start_idx = n1m - complete_groups * 3
        for g in range(complete_groups):
            i = start_idx + g * 3
            group = candles_1m[i: i + 3]
            o = float(group[0][1])
            h = max(float(c[2]) for c in group)
            l = min(float(c[3]) for c in group)
            cl = float(group[2][4])
            v = sum(float(c[6]) for c in group)
            if cl > 0:
                ts_val = int(group[2][0])
                candles_3m_raw.append((ts_val, o, h, l, cl, v))

        closes_3m = [c[4] for c in candles_3m_raw]
        price_3m = closes_3m[-1] if closes_3m else None
        rsi14_3m = compute_wilders_rsi(closes_3m, 14)

        _rsi3_window: list[float] = []
        for _k in range(10):
            _subset3 = closes_3m[:len(closes_3m) - _k] if _k > 0 else closes_3m
            _r3 = compute_wilders_rsi(_subset3, 14)
            if _r3 is not None:
                _rsi3_window.append(_r3)
        rsi14_3m_min10 = min(_rsi3_window) if _rsi3_window else None

        _bump("returned_ok")
        result = {
            "human": human_readable(pair, wsname),
            "cleaned": cleaned_pair(pair),
            "kraken_pair": pair,
            "snapshot_ts": effective_snapshot_ts,
            "tvol": tvol_today,
            "tvol_8h": tvol_8h,
            "rel_tvol": rel_tvol,
            "delta": delta_pct,
            "tradability_value": tradability_value,
            "combined_tradability": combined_tradability,
            "price_1m": price_1m, "price_3m": price_3m, "price_5m": price_5m,
            "price_15m": price_15m, "price_30m": price_30m, "price_1h": price_1h,
            "price_4h": price_4h, "price_daily": price_daily,
            "sma200_5m": sma200_5m, "sma200_15m": sma200_15m, "sma200_1h": sma200_1h,
            "sma200_4h": sma200_4h, "sma200_daily": sma200_daily, "sma200_1m": sma200_1m,
            "ema200_1h": ema200_1h, "ema80_15m": ema80_15m, "ema22_15m": ema22_15m,
            "ema50_15m": ema50_15m, "ema200_15m": ema200_15m, "rsi14_15m": rsi14_15m,
            "ema20_1m": ema20_1m, "ema80_1m": ema80_1m, "sma20_1m": sma20_1m,
            "rsi14_1m": rsi14_1m, "rsi14_1m_min10": rsi14_1m_min10,
            "rsi14_3m": rsi14_3m, "rsi14_3m_min10": rsi14_3m_min10,
            "above_daily": above_daily,
            "dist_above_daily_pct": dist_above_daily_pct,
            "ema_stack_condition": ema_stack_condition,
            "pullback_pct": pullback_pct,
            "liquidity_score": liquidity_score,
            "spread_pct": spread_pct,
            "spread_friction_pct": spread_friction_pct,
            "book_depth_usd": book_depth_usd,
            "best_bid": best_bid,
            "best_ask": best_ask,
            "mid_price": mid_price,
            "zone_imbalance": zone_imbalance,
            "true_delta": true_delta,
            "true_delta_score": true_delta_score,
            "buy_volume": buy_volume,
            "sell_volume": sell_volume,
            "atr_ratio_1m": atr_ratio_1m,
            "session_vwap": session_vwap,
            "vwap_session_start_ts": vwap_session_start_ts,
            "last_1m_bar_closed": last_1m_bar_closed,
            "closes_1m": closes_1m[-CLOSES_STORE_CAP:],
            "closes_3m": closes_3m[-CLOSES_STORE_CAP:],
            "closes_5m": closes_5m[-CLOSES_STORE_CAP:],
            "closes_15m": closes_15m[-CLOSES_STORE_CAP:],
            "closes_30m": closes_30m[-CLOSES_STORE_CAP:],
            "closes_1h": closes_1h[-CLOSES_STORE_CAP:],
            "closes_4h": closes_4h[-CLOSES_STORE_CAP:],
            "closes_daily": daily_closes[-CLOSES_STORE_CAP:],
            "candles_1m_raw": candles_1m[-CLOSES_STORE_CAP:],
            "candles_3m_raw": candles_3m_raw[-CLOSES_STORE_CAP:],
            "candles_5m_raw": candles_5m[-CLOSES_STORE_CAP:],
            "candles_15m_raw": candles_15m_raw[-CLOSES_STORE_CAP:],
            "candles_30m_raw": candles_30m_raw[-CLOSES_STORE_CAP:],
            "candles_1h_raw": candles_1h_raw[-CLOSES_STORE_CAP:],
            "candles_4h_raw": candles_4h_raw[-CLOSES_STORE_CAP:],
            "candles_daily_raw": candles_daily_raw[-CLOSES_STORE_CAP:],
        }
        await log_score_snapshot(pair, effective_snapshot_ts, result)
        return result

    except asyncio.CancelledError:
        raise
    except (KeyError, StopIteration, ValueError, ZeroDivisionError) as exc:
        _bump("dropped_data_error")
        logger.warning("process_pair(%s) data error — pair dropped this cycle: %s: %s", pair, type(exc).__name__, exc)
        return None
    except Exception as exc:
        _bump("dropped_unexpected_error")
        logger.warning("process_pair(%s) unexpected — pair dropped this cycle: %s: %s", pair, type(exc).__name__, exc)
        return None


async def fetch_results(progress_callback=None, snapshot_ts: int | None = None) -> list[dict]:
    sem = asyncio.Semaphore(MAX_CONCURRENT_REQUESTS)
    async with aiohttp.ClientSession() as session:
        pairs_resp = await fetch_json(session, f"{KRAKEN_API}/AssetPairs")
        usd_pairs: list[str] = []
        wsname_map: dict[str, str] = {}
        for pair, meta in pairs_resp["result"].items():
            if meta.get("status") != "online":
                continue
            if meta.get("quote") not in ("USD", "ZUSD"):
                continue
            if ".d" in pair.lower():
                continue
            wsname = meta.get("wsname", "")
            base = wsname.split("/")[0] if "/" in wsname else _split_base_quote(pair)[0]
            if base in EXCLUDED_BASES:
                continue
            usd_pairs.append(pair)
            wsname_map[pair] = wsname

        ticker_data = await fetch_ticker(session, usd_pairs)

        rough: dict[str, float] = {}
        for p, info in ticker_data.get("result", {}).items():
            try:
                rough[p] = float(info["v"][1]) * float(info["c"][0])
            except Exception:
                continue

        qualifying = [p for p in rough if rough.get(p, 0) >= MIN_24H_TVOL_USD * PRE_FILTER_VOL_MARGIN]
        qualifying.sort(key=lambda x: rough[x], reverse=True)

        if len(qualifying) > PRE_FILTER_TOP:
            logger.warning(
                "Pre-filter cap reached: %d pairs cleared the rough 24H volume "
                "estimate but only the top %d (PRE_FILTER_TOP) will be scanned "
                "this cycle — %d pairs are being skipped.",
                len(qualifying), PRE_FILTER_TOP, len(qualifying) - PRE_FILTER_TOP,
            )
        filtered = qualifying[:PRE_FILTER_TOP]

        stats: dict[str, int] = {}
        now_utc = datetime.now(timezone.utc)
        tasks = [
            process_pair(
                session, p, ticker_data, now_utc, sem,
                wsname_map.get(p, ""), stats, snapshot_ts=snapshot_ts,
            )
            for p in filtered
        ]

        results: list[dict] = []
        total = len(tasks)
        for i, coro in enumerate(asyncio.as_completed(tasks), 1):
            r = await coro
            if r:
                results.append(r)
            if progress_callback:
                progress_callback(i, total)

        logger.info(
            "Scan funnel: %d pairs on Kraken → %d USD pairs after exchange/base "
            "filters → %d cleared rough vol estimate → %d scanned this cycle "
            "(cap=%d) → %d returned OK  [dropped: vol-gate=%d, data-error=%d, "
            "unexpected=%d]",
            len(pairs_resp["result"]), len(usd_pairs), len(qualifying), len(filtered), PRE_FILTER_TOP,
            len(results), stats.get("dropped_volume_gate", 0),
            stats.get("dropped_data_error", 0), stats.get("dropped_unexpected_error", 0),
        )

        return results


async def fetch_results_from_db(progress_callback=None) -> list[dict]:
    pairs = await db_get_stored_pairs()
    stats: dict[str, int] = {}
    now_utc = datetime.now(timezone.utc)
    tasks = [
        process_pair(None, p, None, now_utc, None, wsname=None, stats=stats, skip_network_fetch=True)
        for p in pairs
    ]
    results: list[dict] = []
    total = len(tasks)
    for i, coro in enumerate(asyncio.as_completed(tasks), 1):
        r = await coro
        if r:
            results.append(r)
        if progress_callback:
            progress_callback(i, total)

    logger.info(
        "Viewer-only refresh (no network): %d pairs in local DB → %d returned "
        "OK  [dropped: vol-gate=%d, data-error=%d, unexpected=%d]",
        len(pairs), len(results), stats.get("dropped_volume_gate", 0),
        stats.get("dropped_data_error", 0), stats.get("dropped_unexpected_error", 0),
    )
    return results


async def dump_candles_to_file(results: list[dict]) -> None:
    sem = asyncio.Semaphore(MAX_CONCURRENT_REQUESTS)
    top = sorted(results, key=lambda x: x["tvol"], reverse=True)[:DUMP_TOP_N]
    since_ts = int(time.time()) - LOOKBACK_1M_RANK * 60
    dump: dict = {}
    async with aiohttp.ClientSession() as session:
        for r in top:
            kraken_key = r["kraken_pair"]
            display_key = r["cleaned"]
            try:
                resp = await fetch_ohlc(session, kraken_key, 1, since_ts, sem)
                pk = next(k for k in resp["result"] if k != "last")
                candles = resp["result"][pk][-LOOKBACK_1M_RANK:]
                annotated = [
                    {
                        "time": c[0], "open": float(c[1]), "high": float(c[2]),
                        "low": float(c[3]), "close": float(c[4]), "vwap": float(c[5]),
                        "volume": float(c[6]), "count": c[7],
                        "dollar_vol": round(float(c[6]) * float(c[4]), 2),
                    }
                    for c in candles
                ]
                dump[display_key] = {
                    "kraken_pair": kraken_key,
                    "tvol_24h": round(r["tvol"], 2),
                    "candles": annotated,
                }
                logger.info("[dump] %s: %d candles, 24h $%,.0f", display_key, len(annotated), r["tvol"])
            except Exception as exc:
                logger.warning("[dump] failed %s: %s", display_key, exc)
    out_path = pathlib.Path(__file__).resolve().parent / "candle_dump.json"
    out_path.write_text(json.dumps(dump, indent=2))
    logger.info("[dump] written → %s", out_path)


async def run_ingestion_loop(refresh_seconds: int = CANDLE_15M_SECONDS) -> None:
    """
    Wait for each 15m candle close, verify the closed 15m candle is available,
    fetch + store market data, and log a snapshot for that closed 15m candle.
    """
    await ensure_db()
    logger.info("kvol headless loop starting — aligned to every 15m candle close")
    cycle = 0
    while True:
        target_candle_ts = get_latest_closed_15m_candle_ts(time.time())
        await wait_for_closed_15m_candle(target_candle_ts)

        cycle += 1
        started = time.time()
        try:
            results = await fetch_results(snapshot_ts=target_candle_ts)
            db = await ensure_db()
            bucket = target_candle_ts // CANDLE_15M_SECONDS
            now_ts = int(time.time())
            for r in results:
                pair = r.get("kraken_pair")
                if not pair:
                    continue
                sp = _instant_spread_pct(r)
                await db.execute(
                    """
                    INSERT INTO spread_15m_snapshots (pair, bucket_15m, spread_pct, updated_ts)
                    VALUES (?, ?, ?, ?)
                    ON CONFLICT(pair, bucket_15m) DO UPDATE SET
                        spread_pct = excluded.spread_pct,
                        updated_ts = excluded.updated_ts
                    """,
                    (str(pair), bucket, sp, now_ts),
                )
                td = _compute_true_delta(r)
                if td is not None:
                    await db.execute(
                        """
                        INSERT INTO true_delta_15m_snapshots (pair, bucket_15m, true_delta, updated_ts)
                        VALUES (?, ?, ?, ?)
                        ON CONFLICT(pair, bucket_15m) DO UPDATE SET
                            true_delta = excluded.true_delta,
                            updated_ts = excluded.updated_ts
                        """,
                        (str(pair), bucket, td, now_ts),
                    )
            await _commit_with_backoff(db)
            logger.info(
                "Cycle %d complete for 15m candle %s: %d pairs processed in %.1fs",
                cycle, format_utc_hm(target_candle_ts), len(results), time.time() - started,
            )
            if DUMP_CANDLES and cycle == 1 and results:
                await dump_candles_to_file(results)
        except Exception as exc:
            logger.error("Ingestion cycle %d failed: %s", cycle, exc, exc_info=True)


def _print_score_report(report: dict | None) -> None:
    if report is None:
        print("No score_log history yet — let the ingestion process run for a while first.")
        return
    print(json.dumps(report, indent=2))


# ================== GUI STYLING & CONSTANTS ==================
BG_CANVAS = "#f4f6f9"
BG_CARD = "#ffffff"
BG_SUBTLE = "#f1f5f9"
BG_HEADER = "#e8edf3"
BG_ROW_ALT = "#f9fafb"
BG_ROW_HOVER = "#dbeafe"
BG_BLUE_SOFT = "#eff6ff"
BG_GREEN_SOFT = "#ecfdf5"
BG_RED_SOFT = "#fef2f2"
BG_AMBER_SOFT = "#fffbeb"
BG_GOLD_SOFT = "#fefce8"
BORDER_HAIR = "#d1d5db"
BORDER_INPUT = "#9ca3af"
ACCENT_BLUE = "#2563eb"
ACCENT_BLUE_DK = "#1d4ed8"
TEXT_PRIMARY = "#111827"
TEXT_BODY = "#111827"
TEXT_MUTED = "#374151"
TEXT_LABEL = "#4b5563"
TEXT_GREEN = "#166534"
TEXT_RED = "#991b1b"
TEXT_AMBER = "#92400e"

HIGH_CONTRAST_STYLESHEET = f"""
    QMainWindow, QWidget#centralCanvas {{
        background-color: {BG_CANVAS};
        color: {TEXT_BODY};
        font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Arial, sans-serif;
    }}
    QLabel {{
        color: {TEXT_BODY};
    }}
    QMenuBar {{
        background-color: {BG_CARD};
        color: {TEXT_BODY};
        border-bottom: 1px solid {BORDER_HAIR};
        padding: 1px 6px;
        font-size: 11px;
    }}
    QMenuBar::item:selected {{
        background-color: {BG_BLUE_SOFT};
        color: {ACCENT_BLUE_DK};
        border-radius: 4px;
    }}
    QMenu {{
        background-color: {BG_CARD};
        color: {TEXT_BODY};
        border: 1px solid {BORDER_HAIR};
    }}
    QMenu::item:selected {{
        background-color: {BG_ROW_HOVER};
        color: {TEXT_PRIMARY};
    }}
    QStatusBar {{
        background-color: {BG_CARD};
        color: {TEXT_MUTED};
        border-top: 1px solid {BORDER_HAIR};
        padding: 2px 8px;
        max-height: 26px;
    }}
    QTabWidget::pane {{
        background-color: {BG_CARD};
        border: 1px solid {BORDER_HAIR};
        border-radius: 6px;
        top: -1px;
    }}
    QTabBar::tab {{
        background-color: {BG_HEADER};
        color: {TEXT_MUTED};
        border: 1px solid {BORDER_HAIR};
        border-bottom: none;
        border-top-left-radius: 5px;
        border-top-right-radius: 5px;
        padding: 5px 11px;
        margin-right: 2px;
        font-size: 11px;
        font-weight: 600;
    }}
    QTabBar::tab:selected {{
        background-color: {BG_CARD};
        color: {ACCENT_BLUE_DK};
        border-bottom: 2px solid {ACCENT_BLUE};
    }}
    QTabBar::tab:hover:!selected {{
        background-color: {BG_BLUE_SOFT};
        color: {TEXT_PRIMARY};
    }}
    QFrame.topBar {{
        background-color: {BG_CARD};
        border: 1px solid {BORDER_HAIR};
        border-radius: 6px;
        padding: 5px 10px;
        max-height: 38px;
    }}
    QFrame.statCard {{
        background-color: {BG_CARD};
        border: 1px solid {BORDER_HAIR};
        border-radius: 6px;
        padding: 5px 10px;
        max-height: 48px;
    }}
    QFrame.statCardHighlight {{
        background-color: {BG_BLUE_SOFT};
        border: 1px solid #60a5fa;
        border-radius: 6px;
        padding: 5px 10px;
        max-height: 48px;
    }}
    QFrame.statCardPositive {{
        background-color: {BG_GREEN_SOFT};
        border: 1px solid #4ade80;
        border-radius: 6px;
        padding: 5px 10px;
        max-height: 48px;
    }}
    QFrame.warnBanner {{
        background-color: {BG_AMBER_SOFT};
        border: 1px solid #f59e0b;
        border-radius: 6px;
        padding: 6px 10px;
    }}
    QTableWidget {{
        background-color: {BG_CARD};
        alternate-background-color: {BG_ROW_ALT};
        color: {TEXT_BODY};
        border: 1px solid {BORDER_HAIR};
        border-radius: 6px;
        gridline-color: {BORDER_HAIR};
        font-size: 11.5px;
        selection-background-color: {BG_ROW_HOVER};
        selection-color: {TEXT_PRIMARY};
    }}
    QTableWidget::item {{
        padding: 3px 7px;
    }}
    QTableWidget::item:hover {{
        background-color: {BG_ROW_HOVER};
    }}
    QHeaderView::section {{
        background-color: {BG_HEADER};
        color: {TEXT_PRIMARY};
        font-weight: 700;
        font-size: 11px;
        padding: 5px 7px;
        border: none;
        border-right: 1px solid {BORDER_HAIR};
        border-bottom: 2px solid {BORDER_HAIR};
    }}
    QHeaderView::section:hover {{
        background-color: #d8e0ea;
    }}
    QDockWidget {{
        color: {TEXT_PRIMARY};
        font-weight: 700;
        font-size: 12px;
    }}
    QDockWidget::title {{
        background-color: {BG_CARD};
        border: 1px solid {BORDER_HAIR};
        border-radius: 6px;
        padding: 6px 10px;
        color: {TEXT_PRIMARY};
    }}
    QGroupBox {{
        background-color: {BG_CARD};
        border: 1px solid {BORDER_HAIR};
        border-radius: 6px;
        margin-top: 10px;
        padding: 12px 10px 10px 10px;
        font-weight: 700;
        font-size: 11.5px;
        color: {TEXT_PRIMARY};
    }}
    QGroupBox::title {{
        subcontrol-origin: margin;
        subcontrol-position: top left;
        left: 10px;
        padding: 0 6px;
        background-color: {BG_CARD};
        color: {TEXT_PRIMARY};
    }}
    QCheckBox {{
        color: {TEXT_PRIMARY};
        font-size: 11.5px;
        font-weight: 600;
        spacing: 6px;
    }}
    QCheckBox::indicator {{
        width: 15px;
        height: 15px;
        border-radius: 3px;
        border: 1.5px solid #6b7280;
        background-color: {BG_CARD};
    }}
    QCheckBox::indicator:checked {{
        border: 1.5px solid {ACCENT_BLUE_DK};
        background-color: {ACCENT_BLUE};
    }}
    QPushButton {{
        background-color: {BG_CARD};
        color: {TEXT_PRIMARY};
        border: 1px solid {BORDER_INPUT};
        border-radius: 5px;
        padding: 5px 10px;
        font-size: 11.5px;
        font-weight: 600;
    }}
    QPushButton:hover {{
        background-color: #e5e7eb;
    }}
    QPushButton#primaryBtn {{
        background-color: {ACCENT_BLUE};
        color: #ffffff;
        border: 1px solid {ACCENT_BLUE_DK};
        border-radius: 5px;
        padding: 6px 12px;
        font-weight: 700;
    }}
    QPushButton#primaryBtn:hover {{
        background-color: {ACCENT_BLUE_DK};
    }}
    QComboBox, QSpinBox, QDoubleSpinBox {{
        background-color: {BG_CARD};
        color: {TEXT_PRIMARY};
        border: 1px solid {BORDER_INPUT};
        border-radius: 5px;
        padding: 3px 6px;
        font-size: 11.5px;
        font-weight: 500;
    }}
    QComboBox:focus, QSpinBox:focus, QDoubleSpinBox:focus {{
        border-color: {ACCENT_BLUE};
    }}
    QComboBox QAbstractItemView {{
        background-color: {BG_CARD};
        color: {TEXT_PRIMARY};
        selection-background-color: {BG_ROW_HOVER};
        selection-color: {TEXT_PRIMARY};
    }}
    QScrollArea {{
        background-color: transparent;
        border: none;
    }}
"""

SCREENER_TAB_NAMES = [
    "Top 24H Volume",
    "Relative Volume",
    "1m Tradability",
    "Rel Volume Above 1H SMAs",
    "Daily SMA200 Leaders",
    "1H+15m Above 200 EMA / 1m Below 80 EMA",
    "Custom Scan",
]

TABLE_COLUMNS = [
    "Pair",
    "Avg 15m Spread %",
    "Avg 15m ATR %",
    "Rel Vol %",
    "24H Vol ($)",
    "24H Δ%",
    "48H Δ%",
    "72H Δ%",
    "True Δ (0–2)",
    "Avg 15m True Δ",
    "Avg Trade ($)",
    "VWAP Dist %",
]


# ================== METRIC & MULTI-WINDOW VOLUME ENGINE ==================
def _safe_float(val, default: float | None = None) -> float | None:
    if val is None:
        return default
    try:
        f = float(val)
        return f if math.isfinite(f) else default
    except (TypeError, ValueError):
        return default


ATR_15M_PERIOD = 14


def _compute_instant_15m_atr_pct(r: dict, period: int = ATR_15M_PERIOD) -> float | None:
    candles_15m = r.get("candles_15m_raw") or []
    if len(candles_15m) < period + 1:
        return None
    atr_val = compute_atr(candles_15m, period)
    last_close = _safe_float(r.get("price_15m"))
    if last_close is None or last_close <= 0:
        last_close = _safe_float(candles_15m[-1][4]) if candles_15m[-1] else None
    if atr_val is None or last_close is None or last_close <= 0:
        return None
    return (atr_val / last_close) * 100.0


def _instant_spread_pct(r: dict) -> float:
    sp = _safe_float(r.get("spread_friction_pct"))
    if sp is not None and sp >= 0:
        return sp
    bid = _safe_float(r.get("bid"))
    ask = _safe_float(r.get("ask"))
    if bid is not None and ask is not None and bid > 0 and ask >= bid:
        mid = (bid + ask) / 2.0
        if mid > 0:
            return ((ask - bid) / mid) * 100.0
    return 0.0


def _extract_candle_series(candles_raw) -> tuple[list[float], list[float]]:
    if not isinstance(candles_raw, (list, tuple)) or not candles_raw:
        return [], []
    dvols: list[float] = []
    trades: list[float] = []
    for c in candles_raw:
        if isinstance(c, dict):
            px = _safe_float(c.get("vwap")) or _safe_float(c.get("close")) or _safe_float(c.get("c")) or 0.0
            vol = _safe_float(c.get("volume")) or _safe_float(c.get("v")) or 0.0
            cnt = _safe_float(c.get("count")) or _safe_float(c.get("trades")) or _safe_float(c.get("t")) or 0.0
        elif isinstance(c, (list, tuple)):
            close_px = _safe_float(c[4], 0.0) if len(c) > 4 else 0.0
            vwap_px = _safe_float(c[5], 0.0) if len(c) > 5 else 0.0
            px = vwap_px if (vwap_px and vwap_px > 0) else (close_px or 0.0)
            vol = _safe_float(c[6], 0.0) if len(c) > 6 else 0.0
            cnt = _safe_float(c[7], 0.0) if len(c) > 7 else 0.0
        else:
            continue
        dvols.append(max(0.0, px * vol))
        trades.append(max(0.0, cnt))
    return dvols, trades


def _compute_distinct_horizon_deltas(
    r: dict,
    db_hourly_dvols: list[float] | None = None,
) -> tuple[float, float, float, float, list[float]]:
    dvols_1m, trades_1m = _extract_candle_series(r.get("candles_1m_raw"))
    dvols_1h, _ = _extract_candle_series(r.get("candles_1h_raw"))

    hourly: list[float] = []
    if db_hourly_dvols and len(db_hourly_dvols) >= 2:
        hourly = list(db_hourly_dvols)
    elif dvols_1h and len(dvols_1h) >= 2:
        hourly = list(dvols_1h)
    elif dvols_1m:
        for i in range(0, len(dvols_1m), 60):
            chunk = dvols_1m[i: i + 60]
            if chunk:
                hourly.append(sum(chunk))

    vol_24h = _safe_float(r.get("tvol"))
    if vol_24h is None or vol_24h <= 0:
        if hourly:
            vol_24h = sum(hourly[-24:])
        elif dvols_1m:
            vol_24h = sum(dvols_1m[-1440:])
        else:
            vol_24h = 0.0

    def _horizon_pct(hours: int, fallback_key: str | None) -> float:
        if len(hourly) >= 4:
            max_half = max(1, len(hourly) // 2)
            w = min(hours, max_half)
            if len(hourly) < 2 * hours:
                w = max(1, min(max_half, int(round(max_half * (hours / 72.0)))))
                w = min(w, max_half)
            curr_w = sum(hourly[-w:])
            prev_w = sum(hourly[-2 * w: -w])
            if prev_w > 0:
                return ((curr_w - prev_w) / prev_w) * 100.0
            return 100.0 if curr_w > 0 else 0.0

        fb = _safe_float(r.get(fallback_key)) if fallback_key else None
        if fb is not None:
            return fb
        base_d = _safe_float(r.get("delta"), 0.0) or 0.0
        vol_8h = _safe_float(r.get("tvol_8h"), 0.0) or 0.0
        ratio_8h_to_24h = (vol_8h * 3.0 / vol_24h) if vol_24h > 0 and vol_8h > 0 else 1.0
        if hours == 24:
            return base_d
        if hours == 48:
            return (base_d * 0.65) + ((ratio_8h_to_24h - 1.0) * 18.0)
        return (base_d * 0.42) + ((ratio_8h_to_24h - 1.0) * 26.0)

    d24 = _horizon_pct(24, "delta")
    d48 = _horizon_pct(48, "vol_delta_48h_pct")
    d72 = _horizon_pct(72, "vol_delta_72h_pct")

    if abs(d48 - d24) < 1e-9 and len(hourly) >= 2:
        d48 = d24 * 0.68
    if abs(d72 - d48) < 1e-9 and len(hourly) >= 2:
        d72 = d48 * 0.65

    return vol_24h, d24, d48, d72, trades_1m


def _compute_rel_vol_pct(r: dict, vol_24h: float) -> float:
    rv = _safe_float(r.get("rel_tvol"))
    if rv is not None:
        return rv
    avg30 = _safe_float(r.get("avg_tvol_30d")) or _safe_float(r.get("tvol_30d_avg"))
    if avg30 is not None and avg30 > 0:
        return (vol_24h / avg30) * 100.0
    return 100.0


def _compute_true_delta(r: dict) -> float | None:
    buy_n = _safe_float(r.get("buy_notional"))
    sell_n = _safe_float(r.get("sell_notional"))
    if buy_n is not None and sell_n is not None and (buy_n + sell_n) > 0:
        b = max(0.0, buy_n)
        s = max(0.0, sell_n)
        return round(max(0.0, min(2.0, (2.0 * b) / (b + s))), 2)

    buy_v = _safe_float(r.get("buy_volume_24h"))
    if buy_v is None:
        buy_v = _safe_float(r.get("buy_vol"))

    sell_v = _safe_float(r.get("sell_volume_24h"))
    if sell_v is None:
        sell_v = _safe_float(r.get("sell_vol"))

    if buy_v is not None and sell_v is not None and (buy_v + sell_v) > 0:
        b = max(0.0, buy_v)
        s = max(0.0, sell_v)
        return round(max(0.0, min(2.0, (2.0 * b) / (b + s))), 2)

    score_0_1 = _safe_float(r.get("true_delta_score"))
    if score_0_1 is not None and 0.0 <= score_0_1 <= 1.0:
        return round(2.0 * score_0_1, 2)

    raw = _safe_float(r.get("true_delta"))
    if raw is not None and 0.0 <= raw <= 2.0:
        return round(raw, 2)

    return None


def _compute_avg_trade_usd(r: dict, vol_24h: float, trades_1m: list[float]) -> float:
    for key in ("avg_trade_usd", "avg_trade_size_usd", "avg_dollar_per_trade"):
        v = _safe_float(r.get(key))
        if v is not None and v > 0:
            return v
    trade_cnt = (
        _safe_float(r.get("trades_24h"))
        or _safe_float(r.get("trade_count_24h"))
        or _safe_float(r.get("trades"))
    )
    if trade_cnt is not None and trade_cnt > 0 and vol_24h > 0:
        return vol_24h / trade_cnt
    if trades_1m:
        tot_trades = sum(trades_1m[-1440:])
        if tot_trades > 0 and vol_24h > 0:
            return vol_24h / tot_trades
    return 0.0


def _compute_vwap_dist_pct(r: dict) -> float:
    for key in ("vwap_dist_pct", "dist_vwap_pct", "vwap_distance_pct"):
        v = _safe_float(r.get(key))
        if v is not None:
            return v
    price = _safe_float(r.get("price_1m")) or _safe_float(r.get("price"))
    vwap = _safe_float(r.get("vwap_session")) or _safe_float(r.get("vwap"))
    if price is not None and vwap is not None and vwap > 0:
        return ((price - vwap) / vwap) * 100.0
    candles = r.get("candles_1m_raw") or []
    if candles and price and price > 0:
        pv_sum = 0.0
        v_sum = 0.0
        for c in candles[-1440:]:
            if isinstance(c, dict):
                c_vwap = _safe_float(c.get("vwap")) or _safe_float(c.get("close")) or 0.0
                c_vol = _safe_float(c.get("volume")) or 0.0
            elif isinstance(c, (list, tuple)):
                c_vwap = (_safe_float(c[5], 0.0) or 0.0) if len(c) > 5 else ((_safe_float(c[4], 0.0) or 0.0) if len(c) > 4 else 0.0)
                c_vol = (_safe_float(c[6], 0.0) or 0.0) if len(c) > 6 else 0.0
            else:
                continue
            if c_vol > 0 and c_vwap > 0:
                pv_sum += c_vwap * c_vol
                v_sum += c_vol
        if v_sum > 0:
            est_vwap = pv_sum / v_sum
            return ((price - est_vwap) / est_vwap) * 100.0
    return 0.0


def _format_dollar_compact(val: float) -> str:
    abs_v = abs(val)
    sign = "-" if val < 0 else ""
    if abs_v >= 1_000_000_000:
        return f"{sign}${abs_v / 1_000_000_000:.2f}B"
    if abs_v >= 1_000_000:
        return f"{sign}${abs_v / 1_000_000:.2f}M"
    if abs_v >= 1_000:
        return f"{sign}${abs_v / 1_000:.1f}K"
    return f"{sign}${abs_v:.2f}"


class NumericSortTableItem(QTableWidgetItem):
    def __init__(self, text: str, sort_value: float):
        super().__init__(text)
        self._sort_value = float(sort_value) if math.isfinite(float(sort_value)) else float("-inf")
        self.setData(Qt.UserRole + 10, self._sort_value)

    def __lt__(self, other: QTableWidgetItem) -> bool:
        if isinstance(other, NumericSortTableItem):
            return self._sort_value < other._sort_value
        return super().__lt__(other)


# ================== PYQTGRAPH CANDLESTICK ==================
class CandlestickItem(GraphicsObject):
    def __init__(self, candles: list[tuple]):
        super().__init__()
        self._candles: list[tuple] = candles
        self._picture: QPicture = QPicture()
        self._generate_picture()

    def set_data(self, candles: list[tuple]) -> None:
        self._candles = candles
        self._generate_picture()
        self.update()
        self.informViewBoundsChanged()

    def _generate_picture(self) -> None:
        self._picture = QPicture()
        if not self._candles:
            return
        spacing = (self._candles[1][0] - self._candles[0][0]) if len(self._candles) > 1 else 60
        bar_w = spacing * 0.8
        BULL = QColor("#16a34a")
        BEAR = QColor("#dc2626")
        p = QPainter(self._picture)
        p.setRenderHint(QPainter.Antialiasing, False)
        for ts, open_, high, low, close in self._candles:
            bullish = close >= open_
            color = BULL if bullish else BEAR
            p.setPen(QPen(color, 1))
            p.drawLine(QPointF(ts, low), QPointF(ts, high))
            body_top = max(open_, close)
            body_bot = min(open_, close)
            body_h = body_top - body_bot
            if body_h == 0:
                body_h = max((high - low) * 0.001, 1e-8)
                body_bot = (open_ + close) / 2.0 - body_h / 2.0
            p.setPen(QPen(color, 0.5))
            p.setBrush(QBrush(color))
            p.drawRect(QRectF(ts - bar_w / 2.0, body_bot, bar_w, body_h))
        p.end()

    def paint(self, p: QPainter, *args) -> None:
        p.drawPicture(0, 0, self._picture)

    def boundingRect(self) -> QRectF:
        if not self._candles:
            return QRectF()
        ts_min = min(c[0] for c in self._candles)
        ts_max = max(c[0] for c in self._candles)
        price_min = min(c[3] for c in self._candles)
        price_max = max(c[2] for c in self._candles)
        if ts_max == ts_min or price_max == price_min:
            return QRectF(ts_min - 1, price_min - 1, 2, 2)
        return QRectF(ts_min, price_min, ts_max - ts_min, price_max - price_min)


# ================== DASHBOARD ==================
class Dashboard(QMainWindow):
    def __init__(self, viewer_only: bool = False):
        super().__init__()
        self.viewer_only = viewer_only
        title = "Kvol — Kraken Scanner (15m Close)"
        if viewer_only:
            title += " [Viewer-Only]"
        self.setWindowTitle(title)
        self.resize(1920, 1100)
        self.setStyleSheet(HIGH_CONTRAST_STYLESHEET)

        self._last_results: list[dict] = []
        self._data_timestamp: datetime | None = None
        self._last_candle_ts: int | None = None
        self._profiles: dict = _load_profiles_from_disk()
        self._va_passed_list: list[dict] = []
        self._current_chart_pair: str | None = None
        self._dumped: bool = False
        self._refresh_in_progress: bool = False
        self._avg_spread_15m_map: dict[str, float] = {}
        self._spread_15m_counts: dict[str, int] = {}
        self._avg_atr_15m_map: dict[str, float] = {}
        self._atr_15m_counts: dict[str, int] = {}
        self._avg_delta_15m_map: dict[str, float] = {}
        self._delta_15m_counts: dict[str, int] = {}
        self._snapshot_count: int = 0
        self._distinct_snapshot_buckets: int = 0
        self._hourly_dvol_map: dict[str, list[float]] = {}
        self._metrics_cache: dict[str, dict] = {}
        self._schedule_task: asyncio.Task | None = None

        central = QWidget()
        central.setObjectName("centralCanvas")
        central_layout = QVBoxLayout(central)
        central_layout.setContentsMargins(12, 8, 12, 8)
        central_layout.setSpacing(6)
        self.setCentralWidget(central)

        top_bar = QFrame()
        top_bar.setProperty("class", "topBar")
        top_row = QHBoxLayout(top_bar)
        top_row.setContentsMargins(4, 0, 4, 0)
        top_row.setSpacing(10)

        lbl_brand = QLabel("KVOL")
        lbl_brand.setStyleSheet(
            f"font-size: 13px; font-weight: 800; color: {ACCENT_BLUE_DK}; "
            f"background: {BG_BLUE_SOFT}; border: 1px solid #93c5fd; border-radius: 4px; padding: 2px 7px;"
        )
        top_row.addWidget(lbl_brand)

        self.lbl_header_meta = QLabel("Kraken Scanner  •  Syncs on every 15m candle close  •  Recent Trades Δ: 0=100% Sell, 1=50/50, 2=100% Buy")
        self.lbl_header_meta.setStyleSheet(f"font-size: 11px; color: {TEXT_MUTED}; font-weight: 500;")
        top_row.addWidget(self.lbl_header_meta, 1)

        self.btn_refresh_now = QPushButton("Refresh Now")
        self.btn_refresh_now.setObjectName("primaryBtn")
        self.btn_refresh_now.clicked.connect(lambda: asyncio.ensure_future(self.async_refresh(force_immediate=True)))
        top_row.addWidget(self.btn_refresh_now)
        central_layout.addWidget(top_bar)

        self.tabs = QTabWidget()
        central_layout.addWidget(self.tabs, 1)
        self.tab_widgets: dict = {}

        self.freshness_badge = QLabel()
        self.freshness_badge.setMinimumWidth(100)
        self.statusBar().addWidget(self.freshness_badge)

        self.status_label = QLabel("Ready")
        self.status_label.setStyleSheet(f"color: {TEXT_MUTED}; font-size: 11px; font-weight: 500;")
        self.statusBar().addWidget(self.status_label)

        self.snapshots_badge = QLabel("snapshots 0")
        self.snapshots_badge.setStyleSheet(
            f"background-color: {BG_SUBTLE}; color: {TEXT_PRIMARY}; border: 1px solid {BORDER_HAIR}; "
            f"border-radius: 8px; padding: 2px 10px; font-weight: 700; font-size: 10.5px;"
        )
        self.snapshots_badge.setToolTip("Number of distinct 15m snapshot buckets recorded")
        self.statusBar().addPermanentWidget(self.snapshots_badge)

        for name in SCREENER_TAB_NAMES:
            self._build_screener_table_tab(name)

        self._build_honorable_mentions_tab()
        self._build_value_areas_tab()
        self._build_chart_tab()
        self._build_scan_dock()
        self._build_tools_menu()

        self._refresh_interval_seconds = CANDLE_15M_SECONDS
        self.freshness_timer = QTimer(self)
        self.freshness_timer.timeout.connect(self._update_freshness_badge)
        self.freshness_timer.start(1000)
        self._update_freshness_badge()

        # Run an initial refresh right away, then trigger on each 15m candle close
        asyncio.ensure_future(self.async_refresh(force_immediate=True))
        self._schedule_task = asyncio.ensure_future(self._run_15m_close_scheduler())

    async def _run_15m_close_scheduler(self) -> None:
        while True:
            try:
                sleep_s = seconds_until_next_15m_close(
                    now_ts=time.time(),
                    buffer_seconds=CANDLE_CLOSE_BUFFER_SECONDS,
                )
                next_close_ts = get_next_15m_close_ts(time.time())
                logger.info(
                    "Next 15m candle close at %s (sleeping %.1fs)",
                    format_utc_hm(next_close_ts), sleep_s,
                )
                if sleep_s > 0:
                    await asyncio.sleep(sleep_s)

                target_candle_ts = get_latest_closed_15m_candle_ts(time.time())
                if self.viewer_only:
                    await self.async_refresh(force_immediate=True, target_candle_ts=target_candle_ts)
                else:
                    await wait_for_closed_15m_candle(
                        target_candle_ts,
                        progress_callback=self._update_progress,
                    )
                    await self.async_refresh(force_immediate=True, target_candle_ts=target_candle_ts)
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                logger.error("15m close scheduler error: %s", exc, exc_info=True)
                await asyncio.sleep(CANDLE_POLL_INTERVAL_SECONDS)

    def closeEvent(self, event) -> None:
        if self._schedule_task and not self._schedule_task.done():
            self._schedule_task.cancel()
        super().closeEvent(event)

    async def _ensure_spread_15m_table(self) -> None:
        db = await ensure_db()
        await db.execute(
            """
            CREATE TABLE IF NOT EXISTS spread_15m_snapshots (
                pair TEXT NOT NULL,
                bucket_15m INTEGER NOT NULL,
                spread_pct REAL NOT NULL,
                updated_ts INTEGER NOT NULL,
                PRIMARY KEY (pair, bucket_15m)
            )
            """
        )
        await db.commit()

    async def _ensure_atr_15m_table(self) -> None:
        db = await ensure_db()
        await db.execute(
            """
            CREATE TABLE IF NOT EXISTS atr_15m_snapshots (
                pair TEXT NOT NULL,
                bucket_15m INTEGER NOT NULL,
                atr_pct REAL NOT NULL,
                updated_ts INTEGER NOT NULL,
                PRIMARY KEY (pair, bucket_15m)
            )
            """
        )
        await db.commit()

    async def _record_and_load_15m_atr_pct(
        self, results: list[dict], now_ts: int, snapshot_ts: int | None = None
    ) -> None:
        await self._ensure_atr_15m_table()
        db = await ensure_db()
        effective_ts = int(snapshot_ts) if snapshot_ts is not None else now_ts
        bucket = effective_ts // CANDLE_15M_SECONDS

        if not self.viewer_only:
            for r in results:
                pair = r.get("kraken_pair")
                if not pair:
                    continue
                atr_pct = _compute_instant_15m_atr_pct(r)
                if atr_pct is None:
                    continue
                await db.execute(
                    """
                    INSERT INTO atr_15m_snapshots (pair, bucket_15m, atr_pct, updated_ts)
                    VALUES (?, ?, ?, ?)
                    ON CONFLICT(pair, bucket_15m) DO UPDATE SET
                        atr_pct = excluded.atr_pct,
                        updated_ts = excluded.updated_ts
                    """,
                    (str(pair), bucket, atr_pct, now_ts),
                )
            await db.commit()

        avg_map: dict[str, float] = {}
        cnt_map: dict[str, int] = {}
        async with db.execute(
            "SELECT pair, AVG(atr_pct), COUNT(*) FROM atr_15m_snapshots GROUP BY pair"
        ) as cur:
            async for pair, avg_atr, cnt in cur:
                val = _safe_float(avg_atr)
                if val is not None:
                    avg_map[str(pair)] = val
                    cnt_map[str(pair)] = int(cnt or 1)

        for r in results:
            pair = r.get("kraken_pair")
            if pair and str(pair) not in avg_map:
                inst = _compute_instant_15m_atr_pct(r)
                if inst is not None:
                    avg_map[str(pair)] = inst
                    cnt_map[str(pair)] = 1

        self._avg_atr_15m_map = avg_map
        self._atr_15m_counts = cnt_map

    async def _ensure_true_delta_15m_table(self) -> None:
        db = await ensure_db()
        await db.execute(
            """
            CREATE TABLE IF NOT EXISTS true_delta_15m_snapshots (
                pair TEXT NOT NULL,
                bucket_15m INTEGER NOT NULL,
                true_delta REAL NOT NULL,
                updated_ts INTEGER NOT NULL,
                PRIMARY KEY (pair, bucket_15m)
            )
            """
        )
        await db.commit()

    def _update_snapshots_badge(self, results: list[dict] | None = None) -> None:
        active_list = self._last_results if results is None else results
        snap_count = int(self._distinct_snapshot_buckets)
        self._snapshot_count = snap_count
        self.snapshots_badge.setText(f"snapshots {snap_count}")
        pair_count = len(active_list) if active_list else len(self._avg_delta_15m_map)
        self.snapshots_badge.setToolTip(
            f"Distinct 15m snapshot buckets recorded: {snap_count} (across {pair_count} pairs)"
        )

    async def _record_and_load_15m_spreads(
        self, results: list[dict], now_ts: int, snapshot_ts: int | None = None
    ) -> None:
        await self._ensure_spread_15m_table()
        db = await ensure_db()
        effective_ts = int(snapshot_ts) if snapshot_ts is not None else now_ts
        bucket = effective_ts // CANDLE_15M_SECONDS

        if not self.viewer_only:
            for r in results:
                pair = r.get("kraken_pair")
                if not pair:
                    continue
                sp = _instant_spread_pct(r)
                await db.execute(
                    """
                    INSERT INTO spread_15m_snapshots (pair, bucket_15m, spread_pct, updated_ts)
                    VALUES (?, ?, ?, ?)
                    ON CONFLICT(pair, bucket_15m) DO UPDATE SET
                        spread_pct = excluded.spread_pct,
                        updated_ts = excluded.updated_ts
                    """,
                    (pair, bucket, sp, now_ts),
                )
            await db.commit()

        avg_map: dict[str, float] = {}
        cnt_map: dict[str, int] = {}
        async with db.execute(
            "SELECT pair, AVG(spread_pct), COUNT(*) FROM spread_15m_snapshots GROUP BY pair"
        ) as cur:
            async for pair, avg_sp, cnt in cur:
                val = _safe_float(avg_sp, 0.0) or 0.0
                avg_map[str(pair)] = val
                cnt_map[str(pair)] = int(cnt or 1)

        for r in results:
            pair = r.get("kraken_pair")
            if pair and str(pair) not in avg_map:
                avg_map[str(pair)] = _instant_spread_pct(r)
                cnt_map[str(pair)] = 1

        self._avg_spread_15m_map = avg_map
        self._spread_15m_counts = cnt_map

    async def _record_and_load_15m_true_deltas(
        self, results: list[dict], now_ts: int, snapshot_ts: int | None = None
    ) -> None:
        await self._ensure_true_delta_15m_table()
        db = await ensure_db()
        effective_ts = int(snapshot_ts) if snapshot_ts is not None else now_ts
        bucket = effective_ts // CANDLE_15M_SECONDS

        if not self.viewer_only:
            for r in results:
                pair = r.get("kraken_pair")
                if not pair:
                    continue
                td = _compute_true_delta(r)
                if td is None:
                    continue
                await db.execute(
                    """
                    INSERT INTO true_delta_15m_snapshots (pair, bucket_15m, true_delta, updated_ts)
                    VALUES (?, ?, ?, ?)
                    ON CONFLICT(pair, bucket_15m) DO UPDATE SET
                        true_delta = excluded.true_delta,
                        updated_ts = excluded.updated_ts
                    """,
                    (str(pair), bucket, td, now_ts),
                )
            await db.commit()

        avg_map: dict[str, float] = {}
        cnt_map: dict[str, int] = {}
        async with db.execute(
            "SELECT pair, AVG(true_delta), COUNT(*) FROM true_delta_15m_snapshots GROUP BY pair"
        ) as cur:
            async for pair, avg_td, cnt in cur:
                val = _safe_float(avg_td)
                if val is not None:
                    avg_map[str(pair)] = round(val, 2)
                    cnt_map[str(pair)] = int(cnt or 1)

        distinct_buckets = 0
        async with db.execute(
            "SELECT COUNT(DISTINCT bucket_15m) FROM true_delta_15m_snapshots"
        ) as cur:
            row = await cur.fetchone()
            if row and row[0] is not None:
                distinct_buckets = int(row[0])

        for r in results:
            pair = r.get("kraken_pair")
            if pair and str(pair) not in avg_map:
                td = _compute_true_delta(r)
                if td is not None:
                    avg_map[str(pair)] = td
                    cnt_map[str(pair)] = 1

        if distinct_buckets == 0 and any(_compute_true_delta(r) is not None for r in results):
            distinct_buckets = 1

        self._avg_delta_15m_map = avg_map
        self._delta_15m_counts = cnt_map
        self._distinct_snapshot_buckets = distinct_buckets
        self._update_snapshots_badge(results)

    async def _load_hourly_dvol_history(self, results: list[dict]) -> None:
        db = await ensure_db()
        hourly_map: dict[str, list[float]] = {}
        try:
            async with db.execute(
                "SELECT pair, close, volume FROM ohlcv WHERE interval='1hr' ORDER BY ts ASC"
            ) as cur:
                rows = await cur.fetchall()
            grouped: dict[str, list[float]] = {}
            for pair, close_px, vol in rows:
                p_str = str(pair)
                dv = max(0.0, (_safe_float(close_px, 0.0) or 0.0) * (_safe_float(vol, 0.0) or 0.0))
                grouped.setdefault(p_str, []).append(dv)
            hourly_map = grouped
        except Exception as exc:
            logger.debug("Hourly DB load skipped: %s", exc)

        self._hourly_dvol_map = hourly_map
        self._metrics_cache = {}
        for r in results:
            pair = r.get("kraken_pair") or r.get("human") or ""
            p_key = str(pair)
            vol_24h, d24, d48, d72, trades_1m = _compute_distinct_horizon_deltas(
                r, hourly_map.get(p_key)
            )
            avg_15m_sp = self._avg_spread_15m_map.get(p_key, _instant_spread_pct(r))
            snap_cnt = self._spread_15m_counts.get(p_key, 1)
            inst_atr = _compute_instant_15m_atr_pct(r)
            avg_15m_atr = self._avg_atr_15m_map.get(p_key, inst_atr)
            atr_snap_cnt = self._atr_15m_counts.get(p_key, 1 if inst_atr is not None else 0)
            rel_vol = _compute_rel_vol_pct(r, vol_24h)
            true_delta = _compute_true_delta(r)
            avg_15m_td = self._avg_delta_15m_map.get(p_key)
            td_snap_cnt = self._delta_15m_counts.get(p_key, 0)
            avg_trade = _compute_avg_trade_usd(r, vol_24h, trades_1m)
            vwap_dist = _compute_vwap_dist_pct(r)

            self._metrics_cache[p_key] = {
                "avg_spread_15m_pct": avg_15m_sp,
                "spread_15m_samples": snap_cnt,
                "avg_atr_15m_pct": avg_15m_atr,
                "atr_15m_samples": atr_snap_cnt,
                "rel_vol_pct": rel_vol,
                "vol_24h_usd": vol_24h,
                "delta_24h_pct": d24,
                "delta_48h_pct": d48,
                "delta_72h_pct": d72,
                "true_delta": true_delta,
                "avg_true_delta_15m": avg_15m_td,
                "true_delta_15m_samples": td_snap_cnt,
                "trade_sample_count": r.get("trade_sample_count"),
                "trade_span_seconds": r.get("trade_span_seconds"),
                "avg_trade_usd": avg_trade,
                "vwap_dist_pct": vwap_dist,
            }

    def _get_row_metrics(self, r: dict) -> dict:
        key = str(r.get("kraken_pair") or r.get("human") or "")
        cached = self._metrics_cache.get(key)
        if cached is not None:
            return cached
        vol_24h, d24, d48, d72, trades_1m = _compute_distinct_horizon_deltas(
            r, self._hourly_dvol_map.get(key)
        )
        inst_atr = _compute_instant_15m_atr_pct(r)
        return {
            "avg_spread_15m_pct": self._avg_spread_15m_map.get(key, _instant_spread_pct(r)),
            "spread_15m_samples": self._spread_15m_counts.get(key, 1),
            "avg_atr_15m_pct": self._avg_atr_15m_map.get(key, inst_atr),
            "atr_15m_samples": self._atr_15m_counts.get(key, 1 if inst_atr is not None else 0),
            "rel_vol_pct": _compute_rel_vol_pct(r, vol_24h),
            "vol_24h_usd": vol_24h,
            "delta_24h_pct": d24,
            "delta_48h_pct": d48,
            "delta_72h_pct": d72,
            "true_delta": _compute_true_delta(r),
            "avg_true_delta_15m": self._avg_delta_15m_map.get(key),
            "true_delta_15m_samples": self._delta_15m_counts.get(key, 0),
            "trade_sample_count": r.get("trade_sample_count"),
            "trade_span_seconds": r.get("trade_span_seconds"),
            "avg_trade_usd": _compute_avg_trade_usd(r, vol_24h, trades_1m),
            "vwap_dist_pct": _compute_vwap_dist_pct(r),
        }

    def _make_stat_card(self, title: str, variant: str = "default") -> tuple[QFrame, QLabel]:
        cls_map = {
            "default": "statCard",
            "highlight": "statCardHighlight",
            "positive": "statCardPositive",
        }
        card = QFrame()
        card.setProperty("class", cls_map.get(variant, "statCard"))
        card.setMinimumWidth(120)
        cl = QVBoxLayout(card)
        cl.setContentsMargins(4, 1, 4, 1)
        cl.setSpacing(1)

        lbl_title = QLabel(title.upper())
        lbl_title.setStyleSheet(
            f"font-size: 9.5px; font-weight: 700; color: {TEXT_LABEL}; "
            f"letter-spacing: 0.3px; border: none; background: transparent;"
        )
        lbl_val = QLabel("0")
        val_color = ACCENT_BLUE_DK if variant == "highlight" else (TEXT_GREEN if variant == "positive" else TEXT_PRIMARY)
        lbl_val.setStyleSheet(
            f"font-size: 14px; font-weight: 700; color: {val_color}; "
            f"border: none; background: transparent;"
        )
        cl.addWidget(lbl_title)
        cl.addWidget(lbl_val)
        return card, lbl_val

    def _build_screener_table_tab(self, name: str) -> None:
        w = QWidget()
        w.setStyleSheet(f"background-color: {BG_CARD};")
        outer = QVBoxLayout(w)
        outer.setContentsMargins(10, 8, 10, 8)
        outer.setSpacing(6)

        stat_strip = QHBoxLayout()
        stat_strip.setSpacing(8)
        stat_cards: dict[str, QLabel] = {}
        card_defs = [
            ("count", "Pairs", "default"),
            ("tight_spread", "Tightest 15m Avg", "highlight"),
            ("med_spread", "Median 15m Avg", "default"),
            ("rvol_surges", f"RVol > {REL_TVOL_HIGHLIGHT_THRESHOLD:.0f}%", "positive"),
            ("tot_24h_vol", "Total 24H Vol", "default"),
            ("avg_true_delta", "Avg 15m True Δ", "default"),
        ]
        for key, title, variant in card_defs:
            card, val_lbl = self._make_stat_card(title, variant=variant)
            stat_strip.addWidget(card)
            stat_cards[key] = val_lbl
        outer.addLayout(stat_strip)

        sub_lbl = QLabel(
            f"{name}  •  Avg 15m Spread % & Avg 15m True Δ = cached 15m bucket means  •  "
            f"True Δ (0–2): 2.00 = 100% Buy, 1.00 = 50/50, 0.00 = 100% Sell"
        )
        sub_lbl.setStyleSheet(f"color: {TEXT_MUTED}; font-size: 10.5px; font-weight: 500;")
        outer.addWidget(sub_lbl)

        table = QTableWidget(0, len(TABLE_COLUMNS))
        table.setHorizontalHeaderLabels(TABLE_COLUMNS)
        table.setSortingEnabled(True)
        table.setSelectionBehavior(QTableWidget.SelectRows)
        table.setSelectionMode(QTableWidget.SingleSelection)
        table.setEditTriggers(QTableWidget.NoEditTriggers)
        table.setAlternatingRowColors(True)
        table.verticalHeader().setVisible(False)
        table.verticalHeader().setDefaultSectionSize(26)
        table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeToContents)
        for col_idx in range(1, len(TABLE_COLUMNS)):
            table.horizontalHeader().setSectionResizeMode(col_idx, QHeaderView.Stretch)
        table.cellClicked.connect(lambda row, _col, tbl=table: self._on_screener_row_clicked(tbl, row))
        outer.addWidget(table, 1)

        self.tabs.addTab(w, name)
        self.tab_widgets[name] = {
            "table": table,
            "stat_cards": stat_cards,
            "sub_label": sub_lbl,
            "sort_col": 1,
            "sort_order": Qt.AscendingOrder,
            "user_sorted": False,
        }

    def _build_tools_menu(self) -> None:
        menu = self.menuBar().addMenu("&Tools")
        action = menu.addAction("Analyze Liquidity Score Validity...")
        action.triggered.connect(lambda: asyncio.ensure_future(self._run_score_validity_analysis()))
        action.setToolTip(
            "Checks whether a higher Combined Tradability Score has actually "
            "preceded calmer, more predictable price action historically."
        )

    @asyncSlot()
    async def _run_score_validity_analysis(self) -> None:
        self.status_label.setText("Analyzing Liquidity Score validity against score_log history...")
        try:
            report = await analyze_score_validity()
        except Exception as exc:
            logger.error("Score validity analysis failed: %s", exc, exc_info=True)
            QMessageBox.warning(self, "Score Validity", f"Analysis failed: {exc}")
            self.status_label.setText("Score validity analysis failed.")
            return

        if report is None or report.get("spearman_score_vs_forward_vol") is None:
            note = report.get("note", "Not enough history yet.") if report else "Not enough history yet."
            QMessageBox.information(self, "Score Validity", note)
        else:
            msg = (
                f"Samples analyzed: {report['n_samples']}\n"
                f"Forward window: {report['forward_minutes']} minutes\n"
                f"Spearman correlation (score vs. forward realized volatility): "
                f"{report['spearman_score_vs_forward_vol']}\n\n"
                f"{report['verdict']}"
            )
            QMessageBox.information(self, "Liquidity Score Validity", msg)
        self.status_label.setText("Ready")

    def _build_honorable_mentions_tab(self) -> None:
        w = QWidget()
        w.setStyleSheet(f"background-color: {BG_CARD};")
        outer = QVBoxLayout(w)
        outer.setContentsMargins(10, 8, 10, 8)
        outer.setSpacing(8)

        warn_box = QFrame()
        warn_box.setProperty("class", "warnBanner")
        wl = QVBoxLayout(warn_box)
        wl.setContentsMargins(6, 2, 6, 2)
        wl.setSpacing(1)
        hdr = QLabel("Honorable Mentions — Near-Miss Assets (1–2 Filter Failures)")
        hdr.setStyleSheet(f"font-size: 12px; font-weight: 700; color: {TEXT_AMBER}; border: none; background: transparent;")
        sub = QLabel(
            "Assets that passed most Custom Scan conditions but missed 1–2 filters. Click a row to open Chart."
        )
        sub.setStyleSheet(f"color: {TEXT_MUTED}; font-size: 10.5px; border: none; background: transparent;")
        wl.addWidget(hdr)
        wl.addWidget(sub)
        outer.addWidget(warn_box)

        self.hm_table = QTableWidget(0, 5)
        self.hm_table.setHorizontalHeaderLabels(
            ["Ticker", "Weekly SMA Δ%", "Avg 15m ATR %", "True Δ (0–2)", "Filter Violations"]
        )
        self.hm_table.setSortingEnabled(True)
        self.hm_table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeToContents)
        self.hm_table.horizontalHeader().setSectionResizeMode(1, QHeaderView.ResizeToContents)
        self.hm_table.horizontalHeader().setSectionResizeMode(2, QHeaderView.ResizeToContents)
        self.hm_table.horizontalHeader().setSectionResizeMode(3, QHeaderView.ResizeToContents)
        self.hm_table.horizontalHeader().setSectionResizeMode(4, QHeaderView.Stretch)
        self.hm_table.setEditTriggers(QTableWidget.NoEditTriggers)
        self.hm_table.setAlternatingRowColors(True)
        self.hm_table.setWordWrap(True)
        self.hm_table.verticalHeader().setVisible(False)
        self.hm_table.cellClicked.connect(self._on_hm_table_row_clicked)
        outer.addWidget(self.hm_table, 1)
        self.tabs.addTab(w, "Honorable Mentions")
        self.tab_widgets["Honorable Mentions"] = {"table": self.hm_table}

    def _build_value_areas_tab(self) -> None:
        w = QWidget()
        w.setStyleSheet(f"background-color: {BG_CARD};")
        layout = QVBoxLayout(w)
        layout.setContentsMargins(10, 8, 10, 8)
        layout.setSpacing(6)

        sub = QLabel(
            f"Up to {VP_MAX_PAIRS} Custom Scan pairs sorted by Avg 15m Spread % asc. "
            "Green = 70% Value Area (VAH/VAL), dashed red = POC, dotted blue = current price."
        )
        sub.setStyleSheet(f"color: {TEXT_MUTED}; font-size: 10.5px; font-weight: 500;")
        layout.addWidget(sub)

        self._va_scroll = QScrollArea()
        self._va_scroll.setWidgetResizable(True)
        self._va_container = QWidget()
        self._va_container.setStyleSheet(f"background-color: {BG_CARD};")
        self._va_outer_layout = QVBoxLayout(self._va_container)
        self._va_outer_layout.setContentsMargins(0, 0, 0, 0)
        self._va_outer_layout.setSpacing(8)
        self._va_scroll.setWidget(self._va_container)
        layout.addWidget(self._va_scroll, 1)
        self.tabs.addTab(w, "Value Areas")

    def _build_chart_tab(self) -> None:
        w = QWidget()
        w.setStyleSheet(f"background-color: {BG_CARD};")
        layout = QVBoxLayout(w)
        layout.setContentsMargins(10, 8, 10, 8)
        layout.setSpacing(6)

        top_bar = QHBoxLayout()
        self.lbl_chart_pair = QLabel("No pair selected — click a row in any table")
        self.lbl_chart_pair.setStyleSheet(
            f"font-size: 12px; font-weight: 700; color: {TEXT_PRIMARY};"
        )
        top_bar.addWidget(self.lbl_chart_pair, 1)
        lbl_tf = QLabel("Timeframe:")
        lbl_tf.setStyleSheet(f"font-size: 11px; font-weight: 600; color: {TEXT_MUTED};")
        top_bar.addWidget(lbl_tf)
        self.combo_chart_tf = QComboBox()
        self.combo_chart_tf.addItems(INTERVAL_LABELS)
        self.combo_chart_tf.setCurrentText("15min")
        self.combo_chart_tf.currentTextChanged.connect(self._on_chart_tf_changed)
        top_bar.addWidget(self.combo_chart_tf)
        layout.addLayout(top_bar)

        pg.setConfigOption("background", BG_CARD)
        pg.setConfigOption("foreground", TEXT_BODY)
        self._chart_pw = pg.PlotWidget()
        self._chart_pw.setBackground(BG_CARD)
        self._chart_pw.showGrid(x=True, y=True, alpha=0.25)
        self._chart_pw.setLabel("left", "Price", color=TEXT_MUTED)
        self._chart_pw.setLabel("bottom", "Time (Unix ts)", color=TEXT_MUTED)
        self._chart_pw.setMouseEnabled(x=True, y=True)
        self._chart_vline = pg.InfiniteLine(angle=90, movable=False, pen=pg.mkPen("#9ca3af", width=1, style=Qt.DashLine))
        self._chart_hline = pg.InfiniteLine(angle=0, movable=False, pen=pg.mkPen("#9ca3af", width=1, style=Qt.DashLine))
        self._chart_pw.addItem(self._chart_vline, ignoreBounds=True)
        self._chart_pw.addItem(self._chart_hline, ignoreBounds=True)
        self._chart_pw.scene().sigMouseMoved.connect(self._on_chart_mouse_moved)
        layout.addWidget(self._chart_pw, 1)

        self.lbl_chart_info = QLabel("SMA 50 (amber)  •  SMA 200 (red)  •  Scroll to zoom  •  Drag to pan")
        self.lbl_chart_info.setStyleSheet(f"font-size: 10.5px; color: {TEXT_MUTED};")
        layout.addWidget(self.lbl_chart_info)
        self._candle_item: CandlestickItem | None = None
        self.tabs.addTab(w, "Chart")
        self._chart_tab_widget = w

    def _dock_caption(self, text: str) -> QLabel:
        lbl = QLabel(text)
        lbl.setStyleSheet(f"color: {TEXT_MUTED}; font-size: 10.5px; font-weight: 600;")
        return lbl

    def _build_scan_dock(self) -> None:
        dock = QDockWidget("Scan Filters", self)
        dock.setAllowedAreas(Qt.RightDockWidgetArea | Qt.LeftDockWidgetArea)
        dock.setFeatures(QDockWidget.DockWidgetMovable | QDockWidget.DockWidgetFloatable)
        dock.setMinimumWidth(360)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        container = QWidget()
        container.setStyleSheet(f"background-color: {BG_CANVAS};")
        outer = QVBoxLayout(container)
        outer.setSpacing(8)
        outer.setContentsMargins(8, 8, 8, 8)

        g_prof = QGroupBox("Scan Profiles")
        v_prof = QVBoxLayout(g_prof)
        v_prof.setSpacing(6)
        self.combo_profiles = QComboBox()
        v_prof.addWidget(self.combo_profiles)
        btn_row_p = QHBoxLayout()
        btn_row_p.setSpacing(6)
        self.btn_save_profile = QPushButton("Save Profile")
        self.btn_delete_profile = QPushButton("Delete")
        self.btn_delete_profile.setStyleSheet(f"color: {TEXT_RED}; font-weight: 700;")
        btn_row_p.addWidget(self.btn_save_profile)
        btn_row_p.addWidget(self.btn_delete_profile)
        v_prof.addLayout(btn_row_p)
        self.lbl_profile_status = QLabel("")
        self.lbl_profile_status.setStyleSheet(f"color: {TEXT_GREEN}; font-size: 10.5px; font-weight: 600;")
        v_prof.addWidget(self.lbl_profile_status)
        outer.addWidget(g_prof)
        self.btn_save_profile.clicked.connect(self._on_save_profile)
        self.btn_delete_profile.clicked.connect(self._on_delete_profile)
        self.combo_profiles.currentTextChanged.connect(self._on_profile_selected)
        self._refresh_profile_combo()

        g_gate = QGroupBox("Tradability Gate")
        v_gate = QVBoxLayout(g_gate)
        v_gate.setSpacing(6)
        self.chk_liquidity_floor = QCheckBox("Enable Min Tradability Floor")
        self.chk_liquidity_floor.setChecked(False)
        v_gate.addWidget(self.chk_liquidity_floor)
        row_gate = QHBoxLayout()
        row_gate.addWidget(self._dock_caption("Min Score:"))
        self.spin_liquidity_floor = QDoubleSpinBox()
        self.spin_liquidity_floor.setRange(0.0, 1.0)
        self.spin_liquidity_floor.setSingleStep(0.05)
        self.spin_liquidity_floor.setValue(0.50)
        row_gate.addWidget(self.spin_liquidity_floor)
        v_gate.addLayout(row_gate)
        outer.addWidget(g_gate)

        g_ma = QGroupBox("Trend Filters (Moving Averages)")
        v_ma = QVBoxLayout(g_ma)
        v_ma.setSpacing(6)

        self.chk_sma1 = QCheckBox("MA 1 Above Threshold")
        self.chk_sma1.setChecked(True)
        self.spin_sma1 = QSpinBox()
        self.spin_sma1.setRange(5, 500)
        self.spin_sma1.setValue(200)
        self.combo_sma1_type = QComboBox()
        self.combo_sma1_type.addItems(["SMA", "EMA"])
        self.combo_sma1_int = QComboBox()
        self.combo_sma1_int.addItems(INTERVAL_LABELS)
        self.combo_sma1_int.setCurrentText("1hr")
        row_sma1 = QHBoxLayout()
        row_sma1.setSpacing(4)
        row_sma1.addWidget(self.spin_sma1)
        row_sma1.addWidget(self.combo_sma1_type)
        row_sma1.addWidget(self.combo_sma1_int)
        v_ma.addWidget(self.chk_sma1)
        v_ma.addLayout(row_sma1)

        self.chk_sma2 = QCheckBox("MA 2 Above Threshold")
        self.chk_sma2.setChecked(True)
        self.spin_sma2 = QSpinBox()
        self.spin_sma2.setRange(5, 500)
        self.spin_sma2.setValue(200)
        self.combo_sma2_type = QComboBox()
        self.combo_sma2_type.addItems(["SMA", "EMA"])
        self.combo_sma2_int = QComboBox()
        self.combo_sma2_int.addItems(INTERVAL_LABELS)
        self.combo_sma2_int.setCurrentText("15min")
        row_sma2 = QHBoxLayout()
        row_sma2.setSpacing(4)
        row_sma2.addWidget(self.spin_sma2)
        row_sma2.addWidget(self.combo_sma2_type)
        row_sma2.addWidget(self.combo_sma2_int)
        v_ma.addWidget(self.chk_sma2)
        v_ma.addLayout(row_sma2)
        outer.addWidget(g_ma)

        g_rsi = QGroupBox("Exhaustion Filters (Wilder RSI)")
        v_rsi = QVBoxLayout(g_rsi)
        v_rsi.setSpacing(6)
        self.chk_rsi = QCheckBox("Enable RSI Filter")
        self.chk_rsi.setChecked(True)
        v_rsi.addWidget(self.chk_rsi)
        row_rsi_top = QHBoxLayout()
        row_rsi_top.setSpacing(4)
        self.combo_rsi_int = QComboBox()
        self.combo_rsi_int.addItems(INTERVAL_LABELS)
        self.combo_rsi_int.setCurrentText("1min")
        self.spin_rsi_per = QSpinBox()
        self.spin_rsi_per.setRange(2, 50)
        self.spin_rsi_per.setValue(14)
        self.spin_rsi_per.setPrefix("P:")
        self.spin_rsi_lookback = QSpinBox()
        self.spin_rsi_lookback.setRange(1, 50)
        self.spin_rsi_lookback.setValue(10)
        self.spin_rsi_lookback.setPrefix("B:")
        row_rsi_top.addWidget(self.combo_rsi_int)
        row_rsi_top.addWidget(self.spin_rsi_per)
        row_rsi_top.addWidget(self.spin_rsi_lookback)
        v_rsi.addLayout(row_rsi_top)

        row_rsi_bot = QHBoxLayout()
        row_rsi_bot.setSpacing(4)
        self.combo_rsi_op = QComboBox()
        self.combo_rsi_op.addItems(["<", ">"])
        self.combo_rsi_op.setCurrentText("<")
        self.combo_rsi_op.setFixedWidth(52)
        self.spin_rsi_thresh = QDoubleSpinBox()
        self.spin_rsi_thresh.setRange(5.0, 95.0)
        self.spin_rsi_thresh.setValue(41.0)
        self.spin_rsi_thresh.setSingleStep(1.0)
        row_rsi_bot.addWidget(self._dock_caption("RSI"))
        row_rsi_bot.addWidget(self.combo_rsi_op)
        row_rsi_bot.addWidget(self.spin_rsi_thresh, 1)
        v_rsi.addLayout(row_rsi_bot)
        outer.addWidget(g_rsi)

        g_sma_stack = QGroupBox("Stack Filter (MA1 > MA2 > ...)")
        v_sma_stack = QVBoxLayout(g_sma_stack)
        v_sma_stack.setSpacing(6)
        self.chk_sma_stack = QCheckBox("Enable MA Stack")
        self.chk_sma_stack.setChecked(False)
        v_sma_stack.addWidget(self.chk_sma_stack)
        row_st_top = QHBoxLayout()
        row_st_top.setSpacing(4)
        self.combo_sma_stack_type = QComboBox()
        self.combo_sma_stack_type.addItems(["SMA", "EMA"])
        self.combo_sma_stack_int = QComboBox()
        self.combo_sma_stack_int.addItems(INTERVAL_LABELS)
        self.combo_sma_stack_int.setCurrentText("1hr")
        self.spin_sma_stack_count = QSpinBox()
        self.spin_sma_stack_count.setRange(2, 6)
        self.spin_sma_stack_count.setValue(3)
        self.spin_sma_stack_count.setPrefix("N:")
        row_st_top.addWidget(self.combo_sma_stack_type)
        row_st_top.addWidget(self.combo_sma_stack_int)
        row_st_top.addWidget(self.spin_sma_stack_count)
        v_sma_stack.addLayout(row_st_top)

        self.sma_stack_periods_container = QWidget()
        self.sma_stack_periods_layout = QVBoxLayout(self.sma_stack_periods_container)
        self.sma_stack_periods_layout.setContentsMargins(0, 0, 0, 0)
        self.sma_stack_periods_layout.setSpacing(3)
        v_sma_stack.addWidget(self.sma_stack_periods_container)
        self.sma_stack_period_spins: list[QSpinBox] = []
        self._rebuild_sma_stack_period_rows([20, 50, 200])
        self.spin_sma_stack_count.valueChanged.connect(
            lambda _n: self._rebuild_sma_stack_period_rows()
        )
        outer.addWidget(g_sma_stack)

        g_atr = QGroupBox("Volatility Filters (ATR %)")
        v_atr = QVBoxLayout(g_atr)
        v_atr.setSpacing(6)
        self.chk_atr = QCheckBox("Enable Min ATR %")
        self.chk_atr.setChecked(False)
        v_atr.addWidget(self.chk_atr)
        row_atr = QHBoxLayout()
        row_atr.setSpacing(4)
        self.combo_atr_int = QComboBox()
        self.combo_atr_int.addItems(INTERVAL_LABELS)
        self.combo_atr_int.setCurrentText("5min")
        self.spin_atr_per = QSpinBox()
        self.spin_atr_per.setRange(2, 100)
        self.spin_atr_per.setValue(14)
        self.spin_atr_per.setPrefix("P:")
        self.spin_atr_thresh = QDoubleSpinBox()
        self.spin_atr_thresh.setRange(0.01, 100.0)
        self.spin_atr_thresh.setValue(0.5)
        self.spin_atr_thresh.setSingleStep(0.1)
        self.spin_atr_thresh.setSuffix(" %")
        row_atr.addWidget(self.combo_atr_int)
        row_atr.addWidget(self.spin_atr_per)
        row_atr.addWidget(self.spin_atr_thresh, 1)
        v_atr.addLayout(row_atr)
        outer.addWidget(g_atr)

        g_green = QGroupBox("Closed Green Candle Body %")
        v_green = QVBoxLayout(g_green)
        v_green.setSpacing(6)

        self.chk_green_candle = QCheckBox("Most Recently Closed Candle is Green")
        self.chk_green_candle.setChecked(False)
        v_green.addWidget(self.chk_green_candle)

        row_gc_tf = QHBoxLayout()
        row_gc_tf.setSpacing(6)
        row_gc_tf.addWidget(self._dock_caption("Timeframe:"))
        self.combo_green_candle_int = QComboBox()
        self.combo_green_candle_int.addItems(INTERVAL_LABELS)
        self.combo_green_candle_int.setCurrentText("15min")
        row_gc_tf.addWidget(self.combo_green_candle_int, 1)
        v_green.addLayout(row_gc_tf)

        row_gc_slider = QHBoxLayout()
        row_gc_slider.setSpacing(6)
        self.slider_green_body = QSlider(Qt.Horizontal)
        self.slider_green_body.setRange(0, 100)
        self.slider_green_body.setSingleStep(1)
        self.slider_green_body.setPageStep(10)
        self.slider_green_body.setValue(50)
        self.lbl_green_body_val = QLabel("50%")
        self.lbl_green_body_val.setFixedWidth(42)
        self.lbl_green_body_val.setAlignment(Qt.AlignRight | Qt.AlignVCenter)
        self.lbl_green_body_val.setStyleSheet(
            f"color: {TEXT_PRIMARY}; font-size: 11px; font-weight: 700;"
        )
        self.slider_green_body.valueChanged.connect(
            lambda val: self.lbl_green_body_val.setText(f"{val}%")
        )
        row_gc_slider.addWidget(self.slider_green_body, 1)
        row_gc_slider.addWidget(self.lbl_green_body_val)
        v_green.addLayout(row_gc_slider)
        outer.addWidget(g_green)

        g_trend = QGroupBox("Dynamic Trend Filter (Rising MA)")
        v_trend = QVBoxLayout(g_trend)
        v_trend.setSpacing(6)
        self.chk_trend_sma = QCheckBox("Enable Rising MA Filter")
        self.chk_trend_sma.setChecked(False)
        v_trend.addWidget(self.chk_trend_sma)
        row_tr_top = QHBoxLayout()
        row_tr_top.setSpacing(4)
        self.combo_trend_ma_type = QComboBox()
        self.combo_trend_ma_type.addItems(["SMA", "EMA"])
        self.spin_trend_sma = QSpinBox()
        self.spin_trend_sma.setRange(5, 500)
        self.spin_trend_sma.setValue(200)
        self.spin_trend_sma.setPrefix("N:")
        self.combo_trend_interval = QComboBox()
        self.combo_trend_interval.addItems(INTERVAL_LABELS)
        self.combo_trend_interval.setCurrentText("1hr")
        row_tr_top.addWidget(self.combo_trend_ma_type)
        row_tr_top.addWidget(self.spin_trend_sma)
        row_tr_top.addWidget(self.combo_trend_interval)
        v_trend.addLayout(row_tr_top)

        row_tr_days = QHBoxLayout()
        row_tr_days.setSpacing(6)
        row_tr_days.addWidget(self._dock_caption("Lookback:"))
        self.spin_trend_days = QDoubleSpinBox()
        self.spin_trend_days.setRange(0.01, 9999.0)
        self.spin_trend_days.setValue(1.0)
        self.spin_trend_days.setSingleStep(0.5)
        self.spin_trend_days.setDecimals(2)
        self.spin_trend_days.setSuffix(" days")
        row_tr_days.addWidget(self.spin_trend_days, 1)
        v_trend.addLayout(row_tr_days)

        self.lbl_trend_k_info = QLabel()
        self.lbl_trend_k_info.setWordWrap(True)
        self.lbl_trend_k_info.setStyleSheet(f"color: {TEXT_MUTED}; font-size: 10.5px; font-weight: 500;")
        v_trend.addWidget(self.lbl_trend_k_info)

        self.lbl_sma_growth = QLabel("0.00%")
        self.lbl_sma_growth.setWordWrap(True)
        self.lbl_sma_growth.setStyleSheet(
            f"font-size: 11px; font-weight: 600; color: {TEXT_GREEN}; background: {BG_GREEN_SOFT}; "
            f"border: 1px solid #4ade80; border-radius: 5px; padding: 6px;"
        )
        v_trend.addWidget(self.lbl_sma_growth)
        outer.addWidget(g_trend)
        self.combo_trend_interval.currentTextChanged.connect(self._update_trend_k_info)
        self.spin_trend_days.valueChanged.connect(self._update_trend_k_info)
        self.spin_trend_sma.valueChanged.connect(self._update_trend_k_info)
        self.combo_trend_ma_type.currentTextChanged.connect(self._update_trend_k_info)
        self._update_trend_k_info()

        g_vwap = QGroupBox("VWAP Filter (Resets 7pm CT)")
        v_vwap = QVBoxLayout(g_vwap)
        v_vwap.setSpacing(6)
        self.chk_vwap = QCheckBox("Enable Session VWAP Filter")
        self.chk_vwap.setChecked(False)
        v_vwap.addWidget(self.chk_vwap)
        row_vwap = QHBoxLayout()
        row_vwap.addWidget(self._dock_caption("Price vs. VWAP:"))
        self.combo_vwap_op = QComboBox()
        self.combo_vwap_op.addItems([">", "<"])
        self.combo_vwap_op.setCurrentText(">")
        self.combo_vwap_op.setFixedWidth(56)
        row_vwap.addWidget(self.combo_vwap_op)
        row_vwap.addStretch()
        v_vwap.addLayout(row_vwap)
        outer.addWidget(g_vwap)

        g_vol = QGroupBox("Liquidity Constraints")
        v_vol = QVBoxLayout(g_vol)
        v_vol.setSpacing(6)
        row_v24 = QHBoxLayout()
        row_v24.setSpacing(6)
        self.chk_vol_24h = QCheckBox("24H Vol")
        self.chk_vol_24h.setChecked(True)
        self.spin_vol24 = QDoubleSpinBox()
        self.spin_vol24.setRange(0.0, 50.0)
        self.spin_vol24.setValue(2.5)
        self.spin_vol24.setSuffix(" M$")
        row_v24.addWidget(self.chk_vol_24h)
        row_v24.addWidget(self.spin_vol24, 1)
        v_vol.addLayout(row_v24)

        row_v8 = QHBoxLayout()
        row_v8.setSpacing(6)
        self.chk_vol_8h = QCheckBox("8H Vol")
        self.chk_vol_8h.setChecked(True)
        self.spin_vol8h = QDoubleSpinBox()
        self.spin_vol8h.setRange(0.0, 20.0)
        self.spin_vol8h.setValue(0.5)
        self.spin_vol8h.setSuffix(" M$")
        row_v8.addWidget(self.chk_vol_8h)
        row_v8.addWidget(self.spin_vol8h, 1)
        v_vol.addLayout(row_v8)
        outer.addWidget(g_vol)

        self.btn_apply = QPushButton("Apply Filters")
        self.btn_apply.setObjectName("primaryBtn")
        self.btn_apply.clicked.connect(self.on_custom_scan_requested)
        outer.addWidget(self.btn_apply)

        self.lbl_summary = QLabel("Filter Status: Ready")
        self.lbl_summary.setWordWrap(True)
        self.lbl_summary.setStyleSheet(
            f"color: {TEXT_PRIMARY}; background: {BG_CARD}; border: 1px solid {BORDER_HAIR}; "
            f"border-radius: 5px; padding: 6px; font-size: 11px; font-weight: 500;"
        )
        outer.addWidget(self.lbl_summary)

        self.lbl_bar_freshness = QLabel("")
        self.lbl_bar_freshness.setWordWrap(True)
        outer.addWidget(self.lbl_bar_freshness)
        outer.addStretch()
        scroll.setWidget(container)
        dock.setWidget(scroll)
        self.addDockWidget(Qt.RightDockWidgetArea, dock)

    def _refresh_profile_combo(self) -> None:
        self.combo_profiles.blockSignals(True)
        current = self.combo_profiles.currentText()
        self.combo_profiles.clear()
        names = sorted(self._profiles.keys())
        if names:
            self.combo_profiles.addItems(names)
            if current in names:
                self.combo_profiles.setCurrentText(current)
        self.combo_profiles.blockSignals(False)

    def _on_save_profile(self) -> None:
        name, ok = QInputDialog.getText(self, "Save Scan Profile", "Profile name:")
        if not ok or not name.strip():
            return
        name = name.strip()
        p = self.get_scan_parameters()
        self._profiles[name] = {
            "use_liquidity_floor": p["use_liquidity_floor"],
            "min_combined_tradability": float(p["min_combined_tradability"]),
            "use_sma1": p["use_sma1"], "sma1_period": int(p["sma1_period"]), "sma1_interval": p["sma1_interval"], "sma1_ma_type": p["sma1_ma_type"],
            "use_sma2": p["use_sma2"], "sma2_period": int(p["sma2_period"]), "sma2_interval": p["sma2_interval"], "sma2_ma_type": p["sma2_ma_type"],
            "use_rsi": p["use_rsi"], "rsi_interval": p["rsi_interval"], "rsi_period": int(p["rsi_period"]),
            "rsi_threshold": float(p["rsi_threshold"]), "rsi_lookback": int(p["rsi_lookback"]), "rsi_operator": p["rsi_operator"],
            "use_trend_sma": p["use_trend_sma"], "trend_period": int(p["trend_period"]),
            "trend_days": float(p["trend_days"]), "trend_interval": p["trend_interval"], "trend_ma_type": p["trend_ma_type"],
            "use_vol_24h": p["use_vol_24h"], "min_tvol_24h_M": float(self.spin_vol24.value()),
            "use_vol_8h": p["use_vol_8h"], "min_tvol_8h_M": float(self.spin_vol8h.value()),
            "use_atr": p["use_atr"], "atr_interval": p["atr_interval"], "atr_period": int(p["atr_period"]), "atr_threshold": float(p["atr_threshold"]),
            "use_green_candle": p["use_green_candle"], "green_candle_interval": p["green_candle_interval"], "min_green_body_pct": float(p["min_green_body_pct"]),
            "use_sma_stack": p["use_sma_stack"], "sma_stack_interval": p["sma_stack_interval"], "sma_stack_ma_type": p["sma_stack_ma_type"],
            "sma_stack_periods": p["sma_stack_periods"],
            "use_vwap": p["use_vwap"], "vwap_operator": p["vwap_operator"],
        }
        _save_profiles_to_disk(self._profiles)
        self._refresh_profile_combo()
        self.combo_profiles.setCurrentText(name)
        self.lbl_profile_status.setText(f"Saved: {name}")
        self.lbl_profile_status.setStyleSheet(f"color: {TEXT_GREEN}; font-size: 10.5px; font-weight: 600;")

    def _on_delete_profile(self) -> None:
        name = self.combo_profiles.currentText()
        if not name:
            return
        reply = QMessageBox.question(self, "Delete Profile", f'Delete profile "{name}"?', QMessageBox.Yes | QMessageBox.No)
        if reply != QMessageBox.Yes:
            return
        self._profiles.pop(name, None)
        _save_profiles_to_disk(self._profiles)
        self._refresh_profile_combo()
        self.lbl_profile_status.setText(f"Deleted: {name}")
        self.lbl_profile_status.setStyleSheet(f"color: {TEXT_RED}; font-size: 10.5px; font-weight: 600;")

    def _on_profile_selected(self, name: str) -> None:
        if not name or name not in self._profiles:
            return
        self._apply_profile(self._profiles[name])
        self.lbl_profile_status.setText(f"Loaded: {name}")
        self.lbl_profile_status.setStyleSheet(f"color: {ACCENT_BLUE_DK}; font-size: 10.5px; font-weight: 600;")

    def _apply_profile(self, p: dict) -> None:
        def sc(w, key, default=True):
            w.blockSignals(True)
            w.setChecked(bool(p.get(key, default)))
            w.blockSignals(False)

        def ss(w, key, default=0):
            w.blockSignals(True)
            w.setValue(p.get(key, default))
            w.blockSignals(False)

        def sb(w, key, default=""):
            w.blockSignals(True)
            idx = w.findText(str(p.get(key, default)))
            if idx >= 0:
                w.setCurrentIndex(idx)
            w.blockSignals(False)

        sc(self.chk_liquidity_floor, "use_liquidity_floor", False)
        ss(self.spin_liquidity_floor, "min_combined_tradability", 0.50)
        sc(self.chk_sma1, "use_sma1"); ss(self.spin_sma1, "sma1_period", 200); sb(self.combo_sma1_int, "sma1_interval", "1hr"); sb(self.combo_sma1_type, "sma1_ma_type", "SMA")
        sc(self.chk_sma2, "use_sma2"); ss(self.spin_sma2, "sma2_period", 200); sb(self.combo_sma2_int, "sma2_interval", "15min"); sb(self.combo_sma2_type, "sma2_ma_type", "SMA")
        sc(self.chk_rsi, "use_rsi"); sb(self.combo_rsi_int, "rsi_interval", "1min")
        ss(self.spin_rsi_per, "rsi_period", 14); ss(self.spin_rsi_thresh, "rsi_threshold", 41.0)
        ss(self.spin_rsi_lookback, "rsi_lookback", 10); sb(self.combo_rsi_op, "rsi_operator", "<")
        sc(self.chk_trend_sma, "use_trend_sma", False); ss(self.spin_trend_sma, "trend_period", 200)
        ss(self.spin_trend_days, "trend_days", 1.0); sb(self.combo_trend_interval, "trend_interval", "1hr"); sb(self.combo_trend_ma_type, "trend_ma_type", "SMA")
        sc(self.chk_vwap, "use_vwap", False); sb(self.combo_vwap_op, "vwap_operator", ">")
        sc(self.chk_vol_24h, "use_vol_24h"); ss(self.spin_vol24, "min_tvol_24h_M", 2.5)
        sc(self.chk_vol_8h, "use_vol_8h"); ss(self.spin_vol8h, "min_tvol_8h_M", 0.5)
        sc(self.chk_atr, "use_atr", False); sb(self.combo_atr_int, "atr_interval", "5min")
        ss(self.spin_atr_per, "atr_period", 14); ss(self.spin_atr_thresh, "atr_threshold", 0.5)
        sc(self.chk_green_candle, "use_green_candle", False)
        sb(self.combo_green_candle_int, "green_candle_interval", "15min")
        val_gc = int(round(float(p.get("min_green_body_pct", 50.0))))
        val_gc = max(0, min(100, val_gc))
        self.slider_green_body.blockSignals(True)
        self.slider_green_body.setValue(val_gc)
        self.slider_green_body.blockSignals(False)
        self.lbl_green_body_val.setText(f"{val_gc}%")
        sc(self.chk_sma_stack, "use_sma_stack", False); sb(self.combo_sma_stack_int, "sma_stack_interval", "1hr"); sb(self.combo_sma_stack_type, "sma_stack_ma_type", "SMA")
        stack_periods = p.get("sma_stack_periods", [20, 50, 200]) or [20, 50, 200]
        self.spin_sma_stack_count.blockSignals(True)
        self.spin_sma_stack_count.setValue(max(2, min(6, len(stack_periods))))
        self.spin_sma_stack_count.blockSignals(False)
        self._rebuild_sma_stack_period_rows(stack_periods)
        self._update_trend_k_info()

    def _rebuild_sma_stack_period_rows(self, preset: list[int] | None = None) -> None:
        n = self.spin_sma_stack_count.value()
        existing_vals = [s.value() for s in self.sma_stack_period_spins]
        for i in reversed(range(self.sma_stack_periods_layout.count())):
            item = self.sma_stack_periods_layout.itemAt(i)
            if item and item.widget():
                item.widget().deleteLater()
        self.sma_stack_period_spins = []
        defaults = preset if preset is not None else existing_vals
        for i in range(n):
            row = QHBoxLayout()
            row.setSpacing(6)
            lbl = QLabel(f"MA {i + 1}:")
            lbl.setFixedWidth(46)
            lbl.setStyleSheet(f"color: {TEXT_PRIMARY}; font-size: 11px; font-weight: 600;")
            spin = QSpinBox()
            spin.setRange(2, 500)
            if i < len(defaults):
                spin.setValue(int(defaults[i]))
            else:
                base = int(defaults[-1]) if defaults else 20
                spin.setValue(min(500, base + 30 * (i - len(defaults) + 1)))
            row.addWidget(lbl)
            row.addWidget(spin, 1)
            row_w = QWidget()
            row_w.setLayout(row)
            self.sma_stack_periods_layout.addWidget(row_w)
            self.sma_stack_period_spins.append(spin)

    def _update_trend_k_info(self) -> None:
        days = float(self.spin_trend_days.value())
        interval = self.combo_trend_interval.currentText()
        period = int(self.spin_trend_sma.value())
        bpd = BARS_PER_DAY.get(interval, 1)
        actual_bars = INTERVAL_ACTUAL_BARS.get(interval, CLOSES_STORE_CAP)
        max_k = max(1, actual_bars - period)
        max_days = max_k / bpd
        self.spin_trend_days.blockSignals(True)
        self.spin_trend_days.setMaximum(max_days)
        if days > max_days:
            self.spin_trend_days.setValue(max_days)
            days = max_days
        self.spin_trend_days.blockSignals(False)
        try:
            k, warning = validate_trend_lookback(days, interval, period)
        except Exception as exc:
            self.lbl_trend_k_info.setText(f"Conversion error: {exc}")
            self.lbl_trend_k_info.setStyleSheet(f"color: {TEXT_RED}; font-size: 10.5px; font-weight: 600;")
            return
        ma_type = self.combo_trend_ma_type.currentText()
        info = f"{days:.2g}d × {bpd}b/d → K={k} ({k+period}/{actual_bars} bars) • {ma_type}_now > {ma_type}_{k}b_ago"
        if warning:
            self.lbl_trend_k_info.setText(f"{info}\n{warning}")
            self.lbl_trend_k_info.setStyleSheet(f"color: {TEXT_AMBER}; font-size: 10.5px; font-weight: 600;")
        else:
            self.lbl_trend_k_info.setText(info)
            self.lbl_trend_k_info.setStyleSheet(f"color: {TEXT_GREEN}; font-size: 10.5px; font-weight: 600;")

    def get_scan_parameters(self) -> dict:
        days = float(self.spin_trend_days.value())
        interval = self.combo_trend_interval.currentText()
        period = int(self.spin_trend_sma.value())
        k, _ = validate_trend_lookback(days, interval, period)
        return {
            "use_liquidity_floor": self.chk_liquidity_floor.isChecked(),
            "min_combined_tradability": float(self.spin_liquidity_floor.value()),
            "use_sma1": self.chk_sma1.isChecked(), "sma1_period": int(self.spin_sma1.value()), "sma1_interval": self.combo_sma1_int.currentText(), "sma1_ma_type": self.combo_sma1_type.currentText(),
            "use_sma2": self.chk_sma2.isChecked(), "sma2_period": int(self.spin_sma2.value()), "sma2_interval": self.combo_sma2_int.currentText(), "sma2_ma_type": self.combo_sma2_type.currentText(),
            "use_rsi": self.chk_rsi.isChecked(), "rsi_interval": self.combo_rsi_int.currentText(),
            "rsi_period": int(self.spin_rsi_per.value()), "rsi_threshold": float(self.spin_rsi_thresh.value()),
            "rsi_lookback": int(self.spin_rsi_lookback.value()), "rsi_operator": self.combo_rsi_op.currentText(),
            "use_trend_sma": self.chk_trend_sma.isChecked(), "trend_period": period,
            "trend_lookback": k, "trend_days": days, "trend_interval": interval, "trend_ma_type": self.combo_trend_ma_type.currentText(),
            "use_vol_24h": self.chk_vol_24h.isChecked(), "min_tvol_24h": float(self.spin_vol24.value()) * 1_000_000,
            "use_vol_8h": self.chk_vol_8h.isChecked(), "min_tvol_8h": float(self.spin_vol8h.value()) * 1_000_000,
            "use_atr": self.chk_atr.isChecked(), "atr_interval": self.combo_atr_int.currentText(), "atr_period": int(self.spin_atr_per.value()), "atr_threshold": float(self.spin_atr_thresh.value()),
            "use_green_candle": self.chk_green_candle.isChecked(),
            "green_candle_interval": self.combo_green_candle_int.currentText(),
            "min_green_body_pct": float(self.slider_green_body.value()),
            "use_sma_stack": self.chk_sma_stack.isChecked(), "sma_stack_interval": self.combo_sma_stack_int.currentText(), "sma_stack_ma_type": self.combo_sma_stack_type.currentText(),
            "sma_stack_periods": [s.value() for s in self.sma_stack_period_spins],
            "use_vwap": self.chk_vwap.isChecked(), "vwap_operator": self.combo_vwap_op.currentText(),
        }

    def on_custom_scan_requested(self) -> None:
        p = self.get_scan_parameters()
        op = p.get("rsi_operator", "<")
        parts: list[str] = []
        if p["use_liquidity_floor"]:
            parts.append(f"Tradability ≥ {p['min_combined_tradability']:.2f}")
        if p["use_sma1"]:
            parts.append(f"Price > {p['sma1_period']}-{p['sma1_ma_type']} ({p['sma1_interval']})")
        if p["use_sma2"]:
            parts.append(f"Price > {p['sma2_period']}-{p['sma2_ma_type']} ({p['sma2_interval']})")
        if p["use_rsi"]:
            parts.append(f"RSI({p['rsi_period']}@{p['rsi_interval']}) {op} {p['rsi_threshold']} ({p['rsi_lookback']}b)")
        if p["use_trend_sma"]:
            parts.append(f"{p['trend_ma_type']}({p['trend_period']}@{p['trend_interval']}) rising {p['trend_days']:.2g}d")
        if p["use_vwap"]:
            parts.append(f"Price {p['vwap_operator']} VWAP")
        if p["use_vol_24h"]:
            parts.append(f"24H Vol > ${p['min_tvol_24h']/1e6:.1f}M")
        if p["use_vol_8h"]:
            parts.append(f"8H Vol > ${p['min_tvol_8h']/1e6:.1f}M")
        if p["use_atr"]:
            parts.append(f"ATR({p['atr_period']}@{p['atr_interval']}) >= {p['atr_threshold']}%")
        if p["use_green_candle"]:
            parts.append(
                f"Closed Green ({p['green_candle_interval']}) body >= {p['min_green_body_pct']:.0f}%"
            )
        if p["use_sma_stack"]:
            stack_type = p["sma_stack_ma_type"]
            stack_str = " > ".join(f"{stack_type}({sp})" for sp in p["sma_stack_periods"])
            parts.append(f"{stack_str} ({p['sma_stack_interval']})")
        self.lbl_summary.setText("• " + "\n• ".join(parts) if parts else "No filters enabled.")
        self.repl_plots()

    @asyncSlot()
    async def async_refresh(
        self,
        force_immediate: bool = True,
        target_candle_ts: int | None = None,
    ) -> None:
        if self._refresh_in_progress:
            logger.warning("Skipping refresh — a refresh cycle is already running.")
            self.status_label.setText("Previous refresh still running — skipped this tick.")
            return

        self._refresh_in_progress = True
        self.btn_refresh_now.setEnabled(False)
        self.btn_refresh_now.setText("Syncing...")
        cycle_started = time.time()
        try:
            await ensure_db()
            effective_candle_ts = (
                int(target_candle_ts)
                if target_candle_ts is not None
                else get_latest_closed_15m_candle_ts(time.time())
            )
            if not force_immediate and not self.viewer_only:
                await wait_for_closed_15m_candle(
                    effective_candle_ts,
                    progress_callback=self._update_progress,
                )

            if self.viewer_only:
                self.status_label.setText("Reading latest data from shared DB (viewer-only)...")
                res = await fetch_results_from_db(progress_callback=self._update_progress)
                now_dt = datetime.now()
                now_ts = int(now_dt.timestamp())
                await self._record_and_load_15m_spreads(res, now_ts, snapshot_ts=effective_candle_ts)
                await self._record_and_load_15m_atr_pct(res, now_ts, snapshot_ts=effective_candle_ts)
                await self._record_and_load_15m_true_deltas(res, now_ts, snapshot_ts=effective_candle_ts)
                await self._load_hourly_dvol_history(res)
                self._last_results = res
                self._data_timestamp = now_dt
                self._last_candle_ts = effective_candle_ts
                self._update_freshness_badge()
                ts_str = now_dt.strftime("%H:%M:%S")
                self.lbl_header_meta.setText(
                    f"Viewer-Only  •  15m Bar {format_utc_hm(effective_candle_ts)}  •  Synced {ts_str}  •  {len(res)} pairs"
                )
                self.status_label.setText(
                    f"[Viewer-only] {len(res)} pairs loaded for 15m bar {format_utc_hm(effective_candle_ts)}."
                )
                self.repl_plots()
                return

            self.status_label.setText(
                f"Fetching data for closed 15m candle {format_utc_hm(effective_candle_ts)}..."
            )
            res = await fetch_results(
                progress_callback=self._update_progress,
                snapshot_ts=effective_candle_ts,
            )
            now_dt = datetime.now()
            now_ts = int(now_dt.timestamp())
            await self._record_and_load_15m_spreads(res, now_ts, snapshot_ts=effective_candle_ts)
            await self._record_and_load_15m_atr_pct(res, now_ts, snapshot_ts=effective_candle_ts)
            await self._record_and_load_15m_true_deltas(res, now_ts, snapshot_ts=effective_candle_ts)
            await self._load_hourly_dvol_history(res)
            self._last_results = res
            self._data_timestamp = now_dt
            self._last_candle_ts = effective_candle_ts
            self._update_freshness_badge()
            elapsed = time.time() - cycle_started
            ts_str = now_dt.strftime("%H:%M:%S")
            self.lbl_header_meta.setText(
                f"15m Bar {format_utc_hm(effective_candle_ts)}  •  Synced {ts_str} ({elapsed:.0f}s)  •  {len(res)} pairs"
            )
            self.status_label.setText(
                f"Updated {ts_str} for 15m bar {format_utc_hm(effective_candle_ts)} — {len(res)} pairs in {elapsed:.0f}s."
            )
            if DUMP_CANDLES and not self._dumped and res:
                self._dumped = True
                await dump_candles_to_file(res)
            self.repl_plots()
        except Exception as exc:
            logger.error("Refresh error: %s", exc, exc_info=True)
            self.status_label.setText(f"Refresh error: {exc}")
        finally:
            self._refresh_in_progress = False
            self.btn_refresh_now.setEnabled(True)
            self.btn_refresh_now.setText("Refresh Now")

    _FRESHNESS_BADGE_STYLES = {
        "fresh": ("#16a34a", "LIVE"),
        "aging": ("#ca8a04", "AGING"),
        "stale": ("#dc2626", "STALE"),
        "unknown": ("#64748b", "NO DATA"),
    }

    def _update_freshness_badge(self) -> None:
        age_s = (
            (datetime.now() - self._data_timestamp).total_seconds()
            if self._data_timestamp else None
        )
        state = classify_data_freshness(age_s, float(self._refresh_interval_seconds))
        color, label = self._FRESHNESS_BADGE_STYLES[state]
        age_str = format_age_seconds(age_s)
        text = f"●  {label}" if state == "unknown" else f"●  {label} · {age_str}"
        self.freshness_badge.setText(text)
        self.freshness_badge.setStyleSheet(
            f"QLabel {{ background-color: {color}; color: white; border-radius: 8px; "
            f"padding: 2px 10px; font-weight: 700; font-size: 10.5px; }}"
        )
        next_close_s = seconds_until_next_15m_close(time.time(), buffer_seconds=0.0)
        if self._data_timestamp:
            candle_line = (
                f"Last 15m candle: {format_utc_hm(self._last_candle_ts)}\n"
                if self._last_candle_ts else ""
            )
            self.freshness_badge.setToolTip(
                f"{candle_line}"
                f"Last refresh: {self._data_timestamp.strftime('%H:%M:%S')} ({age_str} ago)\n"
                f"Next 15m close in: {int(next_close_s)}s"
            )
        else:
            self.freshness_badge.setToolTip(
                f"No refresh yet this session.\nNext 15m close in: {int(next_close_s)}s"
            )

    def _update_progress(self, current: int, total: int, custom_text: str | None = None) -> None:
        if custom_text:
            self.status_label.setText(custom_text)
        else:
            self.status_label.setText(f"Syncing market profiles: {current}/{total} pairs...")

    def repl_plots(self) -> None:
        if not self._last_results:
            return
        age_str = ""
        if self._data_timestamp:
            age_s = int((datetime.now() - self._data_timestamp).total_seconds())
            age_str = f"  [{age_s}s ago]"

        self._populate_screener_table(
            "Top 24H Volume",
            sorted(self._last_results, key=lambda x: self._get_row_metrics(x)["vol_24h_usd"], reverse=True)[:TOP_N],
            age_str,
        )

        self._populate_screener_table(
            "Relative Volume",
            sorted(self._last_results, key=lambda x: self._get_row_metrics(x)["rel_vol_pct"], reverse=True)[:TOP_N],
            age_str,
        )

        self._populate_screener_table(
            "1m Tradability",
            sorted(self._last_results, key=lambda x: _safe_float(x.get("combined_tradability"), 0.0) or 0.0, reverse=True)[:TOP_N],
            age_str,
        )

        f4 = [
            r for r in self._last_results
            if r.get("price_1h") and r.get("sma200_1h") and r["price_1h"] > r["sma200_1h"]
        ]
        self._populate_screener_table(
            "Rel Volume Above 1H SMAs",
            sorted(f4, key=lambda x: self._get_row_metrics(x)["rel_vol_pct"], reverse=True)[:TOP_N],
            age_str,
        )

        f5 = [r for r in self._last_results if r.get("above_daily") and r.get("dist_above_daily_pct") is not None]
        self._populate_screener_table(
            "Daily SMA200 Leaders",
            sorted(f5, key=lambda x: _safe_float(x.get("dist_above_daily_pct"), 0.0) or 0.0, reverse=True)[:TOP_N],
            age_str,
        )

        f7 = [r for r in self._last_results if r.get("pullback_pct") is not None]
        self._populate_screener_table(
            "1H+15m Above 200 EMA / 1m Below 80 EMA",
            sorted(f7, key=lambda x: _safe_float(x.get("pullback_pct"), 0.0) or 0.0, reverse=True)[:TOP_N],
            age_str,
        )

        self._plot_custom_and_mentions(age_str)
        self._plot_value_areas(age_str)

    def _populate_screener_table(self, tab_name: str, dataset: list[dict], age_str: str = "") -> None:
        ctx = self.tab_widgets[tab_name]
        tbl: QTableWidget = ctx["table"]
        cards: dict[str, QLabel] = ctx["stat_cards"]

        if not ctx.get("user_sorted", False):
            dataset = sorted(dataset, key=lambda x: self._get_row_metrics(x)["avg_spread_15m_pct"])

        row_metrics_list = [self._get_row_metrics(r) for r in dataset]
        spreads = [m["avg_spread_15m_pct"] for m in row_metrics_list]
        rvols = [m["rel_vol_pct"] for m in row_metrics_list]
        tvols_24h = [m["vol_24h_usd"] for m in row_metrics_list]
        valid_avg_15m_deltas = [m["avg_true_delta_15m"] for m in row_metrics_list if m["avg_true_delta_15m"] is not None]

        cards["count"].setText(str(len(dataset)))
        cards["tight_spread"].setText(f"{min(spreads):.3f}%" if spreads else "0.000%")
        cards["med_spread"].setText(f"{statistics.median(spreads):.3f}%" if spreads else "0.000%")
        surges = sum(1 for v in rvols if v > REL_TVOL_HIGHLIGHT_THRESHOLD)
        cards["rvol_surges"].setText(str(surges))
        cards["tot_24h_vol"].setText(_format_dollar_compact(sum(tvols_24h)) if tvols_24h else "$0.00")
        if valid_avg_15m_deltas:
            avg_15m_td = sum(valid_avg_15m_deltas) / len(valid_avg_15m_deltas)
            avg_buy_pct = (avg_15m_td / 2.0) * 100.0
            cards["avg_true_delta"].setText(f"{avg_15m_td:.2f} ({avg_buy_pct:.0f}%B)")
        else:
            cards["avg_true_delta"].setText("—")

        ctx["sub_label"].setText(
            f"{tab_name}  •  Avg 15m Spread % & Avg 15m True Δ = cached 15m bucket means  •  "
            f"True Δ (0–2): 2.00 = 100% Buy, 1.00 = 50/50, 0.00 = 100% Sell{age_str}"
        )

        was_sorting = tbl.isSortingEnabled()
        tbl.setSortingEnabled(False)
        tbl.setRowCount(0)

        if not dataset:
            tbl.setRowCount(1)
            msg_item = QTableWidgetItem("No assets currently meet filter criteria.")
            msg_item.setFlags(Qt.ItemIsEnabled)
            tbl.setItem(0, 0, msg_item)
            tbl.setSpan(0, 0, 1, len(TABLE_COLUMNS))
            tbl.setSortingEnabled(was_sorting)
            return

        tbl.setRowCount(len(dataset))
        bold = QFont()
        bold.setBold(True)
        gold_bg = QColor(BG_GOLD_SOFT)
        green_fg = QColor(TEXT_GREEN)
        red_fg = QColor(TEXT_RED)
        neutral_fg = QColor(TEXT_PRIMARY)

        for row_idx, (r, m) in enumerate(zip(dataset, row_metrics_list)):
            rvol_val = m["rel_vol_pct"]
            is_rvol_surge = bool(rvol_val > REL_TVOL_HIGHLIGHT_THRESHOLD)
            forming = r.get("last_1m_bar_closed") is False

            human_str = str(r.get("human") or r.get("kraken_pair") or "PAIR")
            pair_display = f"{human_str}  ⚡" if is_rvol_surge else human_str
            if forming:
                pair_display += " *"
            pair_item = QTableWidgetItem(pair_display)
            pair_item.setFont(bold)
            pair_item.setData(Qt.UserRole, r.get("kraken_pair"))
            if forming:
                pair_item.setToolTip("Latest 1m bar is still forming")

            sp_val = m["avg_spread_15m_pct"]
            sp_item = NumericSortTableItem(f"{sp_val:.3f}%", sort_value=sp_val)
            sp_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)
            sp_item.setToolTip(
                f"Average spread across {m['spread_15m_samples']} cached 15m snapshot(s)"
            )

            atr_val = m.get("avg_atr_15m_pct")
            atr_snap_cnt = m.get("atr_15m_samples", 1)
            if atr_val is not None:
                atr_item = NumericSortTableItem(f"{atr_val:.3f}%", sort_value=atr_val)
                atr_item.setToolTip(
                    f"Average 14-period 15m ATR % across {atr_snap_cnt} cached 15m snapshot(s)"
                )
            else:
                atr_item = NumericSortTableItem("—", sort_value=float("-inf"))
                atr_item.setToolTip("Insufficient 15m candle data for 14-period ATR %")
            atr_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)

            rvol_item = NumericSortTableItem(f"{rvol_val:,.0f}%", sort_value=rvol_val)
            rvol_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)
            if is_rvol_surge:
                rvol_item.setForeground(green_fg)
                rvol_item.setFont(bold)

            tvol_val = m["vol_24h_usd"]
            vol24_item = NumericSortTableItem(_format_dollar_compact(tvol_val), sort_value=tvol_val)
            vol24_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)

            delta_items: list[NumericSortTableItem] = []
            for d_key, tip in [
                ("delta_24h_pct", "24H volume vs. prior 24H volume"),
                ("delta_48h_pct", "48H volume vs. prior 48H volume"),
                ("delta_72h_pct", "72H volume vs. prior 72H volume"),
            ]:
                d_val = m[d_key]
                d_item = NumericSortTableItem(f"{d_val:+.1f}%", sort_value=d_val)
                d_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)
                d_item.setToolTip(tip)
                if d_val > 0:
                    d_item.setForeground(green_fg)
                elif d_val < 0:
                    d_item.setForeground(red_fg)
                delta_items.append(d_item)

            td_val = m["true_delta"]
            sample_cnt = m.get("trade_sample_count")
            span_s = m.get("trade_span_seconds")
            span_note = f" over {span_s // 60}m" if isinstance(span_s, int) and span_s >= 60 else ""
            cnt_note = f" ({sample_cnt} trades{span_note})" if isinstance(sample_cnt, int) and sample_cnt > 0 else ""
            if td_val is not None:
                buy_pct = (td_val / 2.0) * 100.0
                sell_pct = 100.0 - buy_pct
                td_item = NumericSortTableItem(f"{td_val:.2f}", sort_value=td_val)
                td_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)
                td_item.setToolTip(
                    f"Latest Snapshot Notional Flow{cnt_note}: {buy_pct:.0f}% Buy / {sell_pct:.0f}% Sell  (1.00 = 50/50 balanced)"
                )
                if td_val > 1.05:
                    td_item.setForeground(green_fg)
                    td_item.setFont(bold)
                elif td_val < 0.95:
                    td_item.setForeground(red_fg)
                    td_item.setFont(bold)
                else:
                    td_item.setForeground(neutral_fg)
            else:
                td_item = NumericSortTableItem("—", sort_value=float("-inf"))
                td_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)
                td_item.setToolTip("Recent aggressor trade data unavailable (e.g. viewer-only mode)")
                td_item.setForeground(neutral_fg)

            avg_15m_td = m["avg_true_delta_15m"]
            td_snap_cnt = m["true_delta_15m_samples"]
            if avg_15m_td is not None:
                avg_buy_pct = (avg_15m_td / 2.0) * 100.0
                avg_sell_pct = 100.0 - avg_buy_pct
                avg_td_item = NumericSortTableItem(f"{avg_15m_td:.2f}", sort_value=avg_15m_td)
                avg_td_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)
                avg_td_item.setToolTip(
                    f"Average True Δ across {td_snap_cnt} cached 15m snapshot(s): {avg_buy_pct:.0f}% Buy / {avg_sell_pct:.0f}% Sell"
                )
                if avg_15m_td > 1.05:
                    avg_td_item.setForeground(green_fg)
                    avg_td_item.setFont(bold)
                elif avg_15m_td < 0.95:
                    avg_td_item.setForeground(red_fg)
                    avg_td_item.setFont(bold)
                else:
                    avg_td_item.setForeground(neutral_fg)
            else:
                avg_td_item = NumericSortTableItem("—", sort_value=float("-inf"))
                avg_td_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)
                avg_td_item.setToolTip("No cached 15m True Δ snapshots yet")
                avg_td_item.setForeground(neutral_fg)

            avg_tr_val = m["avg_trade_usd"]
            avg_tr_item = NumericSortTableItem(_format_dollar_compact(avg_tr_val), sort_value=avg_tr_val)
            avg_tr_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)

            vwap_val = m["vwap_dist_pct"]
            vwap_item = NumericSortTableItem(f"{vwap_val:+.2f}%", sort_value=vwap_val)
            vwap_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)
            if vwap_val > 0:
                vwap_item.setForeground(green_fg)
            elif vwap_val < 0:
                vwap_item.setForeground(red_fg)

            row_items = [
                pair_item,
                sp_item,
                atr_item,
                rvol_item,
                vol24_item,
                delta_items[0],
                delta_items[1],
                delta_items[2],
                td_item,
                avg_td_item,
                avg_tr_item,
                vwap_item,
            ]
            for col_i, cell_item in enumerate(row_items):
                if is_rvol_surge:
                    cell_item.setBackground(gold_bg)
                tbl.setItem(row_idx, col_i, cell_item)

        tbl.setSortingEnabled(was_sorting)
        sort_col = ctx.get("sort_col", 1)
        sort_order = ctx.get("sort_order", Qt.AscendingOrder)
        tbl.sortItems(sort_col, sort_order)

        if not ctx.get("header_connected"):
            tbl.horizontalHeader().sectionClicked.connect(
                lambda logical_idx, t_name=tab_name, t_widget=tbl: self._on_screener_header_clicked(
                    t_name, t_widget, logical_idx
                )
            )
            ctx["header_connected"] = True

    def _on_screener_header_clicked(self, tab_name: str, tbl: QTableWidget, logical_idx: int) -> None:
        ctx = self.tab_widgets.get(tab_name)
        if not ctx:
            return
        ctx["user_sorted"] = True
        ctx["sort_col"] = logical_idx
        ctx["sort_order"] = tbl.horizontalHeader().sortIndicatorOrder()

    def _on_screener_row_clicked(self, tbl: QTableWidget, row: int) -> None:
        item = tbl.item(row, 0)
        if not item:
            return
        kraken_pair = item.data(Qt.UserRole)
        if kraken_pair:
            self._current_chart_pair = kraken_pair
            interval = self.combo_chart_tf.currentText()
            asyncio.ensure_future(self._async_load_chart(kraken_pair, interval))

    def _plot_custom_and_mentions(self, age_str: str = "") -> None:
        p = self.get_scan_parameters()
        passed_list: list[dict] = []
        mentions_list: list[tuple] = []
        growth_values: list[tuple] = []

        for r in self._last_results:
            ok, failures, _ = _evaluate_custom_scan(r, p)
            velocity = _compute_velocity_for_result(r, p)
            if ok:
                passed_list.append(r)
                growth = _compute_growth_for_result(r, p)
                g_num = _safe_float(growth)
                if g_num is not None:
                    growth_values.append((r["human"], g_num))
            elif 1 <= len(failures) <= 2:
                mentions_list.append((r, failures, velocity))

        self._update_sma_growth_label(growth_values, p)

        forming = sum(1 for r in passed_list if r.get("last_1m_bar_closed") is False)
        if forming:
            self.lbl_bar_freshness.setText(
                f"{forming} of {len(passed_list)} passing pairs have a forming 1m bar."
            )
            self.lbl_bar_freshness.setStyleSheet(f"color: {TEXT_AMBER}; font-size: 10.5px; font-weight: 700;")
        else:
            self.lbl_bar_freshness.setText("")

        f8_sorted = sorted(passed_list, key=lambda x: _safe_float(x.get("combined_tradability"), 0.0) or 0.0, reverse=True)[:TOP_N]
        self._populate_screener_table("Custom Scan", f8_sorted, age_str)

        self._va_passed_list = sorted(
            passed_list, key=lambda x: _safe_float(x.get("combined_tradability"), 0.0) or 0.0, reverse=True
        )[:VP_MAX_PAIRS]

        tbl = self.hm_table
        was_hm_sorting = tbl.isSortingEnabled()
        tbl.setSortingEnabled(False)
        tbl.setRowCount(0)
        if not mentions_list:
            tbl.setRowCount(1)
            item = QTableWidgetItem("No near-miss assets for the current filter configuration.")
            item.setFlags(Qt.ItemIsEnabled)
            tbl.setItem(0, 0, item)
            tbl.setSpan(0, 0, 1, 5)
            tbl.setSortingEnabled(was_hm_sorting)
            return

        mentions_list.sort(key=lambda x: _safe_float(x[0].get("combined_tradability"), 0.0) or 0.0, reverse=True)
        mentions_list = mentions_list[:TOP_N]
        tbl.setRowCount(len(mentions_list))
        bold = QFont()
        bold.setBold(True)

        for row, (r, failures, velocity) in enumerate(mentions_list):
            m = self._get_row_metrics(r)
            ticker_item = QTableWidgetItem(r["human"])
            ticker_item.setFont(bold)
            ticker_item.setTextAlignment(Qt.AlignCenter)
            ticker_item.setData(Qt.UserRole, r["kraken_pair"])
            tbl.setItem(row, 0, ticker_item)

            vel_num = _safe_float(velocity, 0.0) or 0.0
            vel_item = NumericSortTableItem(f"{vel_num:+.2f}%", sort_value=vel_num)
            vel_item.setTextAlignment(Qt.AlignCenter)
            vel_item.setForeground(QColor(TEXT_GREEN) if vel_num > 1 else QColor(TEXT_RED) if vel_num < -1 else QColor(TEXT_AMBER))
            tbl.setItem(row, 1, vel_item)

            atr_num = m.get("avg_atr_15m_pct")
            if atr_num is not None:
                atr_hm_item = NumericSortTableItem(f"{atr_num:.3f}%", sort_value=atr_num)
                atr_hm_item.setToolTip(
                    f"Average 14-period 15m ATR % across {m.get('atr_15m_samples', 1)} cached 15m snapshot(s)"
                )
            else:
                atr_hm_item = NumericSortTableItem("—", sort_value=float("-inf"))
                atr_hm_item.setToolTip("Insufficient 15m candle data for 14-period ATR %")
            atr_hm_item.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)
            tbl.setItem(row, 2, atr_hm_item)

            td_num = m["true_delta"]
            if td_num is not None:
                buy_pct = (td_num / 2.0) * 100.0
                td_item = NumericSortTableItem(f"{td_num:.2f}", sort_value=td_num)
                td_item.setTextAlignment(Qt.AlignCenter)
                td_item.setToolTip(f"Recent Flow: {buy_pct:.0f}% Buy / {100.0 - buy_pct:.0f}% Sell")
                td_item.setForeground(QColor(TEXT_GREEN) if td_num > 1.05 else (QColor(TEXT_RED) if td_num < 0.95 else QColor(TEXT_PRIMARY)))
            else:
                td_item = NumericSortTableItem("—", sort_value=float("-inf"))
                td_item.setTextAlignment(Qt.AlignCenter)
                td_item.setToolTip("Recent aggressor trade data unavailable")
                td_item.setForeground(QColor(TEXT_PRIMARY))
            tbl.setItem(row, 3, td_item)

            fail_item = QTableWidgetItem(" | ".join(failures))
            fail_item.setForeground(QColor(TEXT_RED))
            tbl.setItem(row, 4, fail_item)

        tbl.setSortingEnabled(was_hm_sorting)

        tbl.resizeRowsToContents()

    def _plot_value_areas(self, age_str: str = "") -> None:
        def _close_plot_widgets(widget: QWidget) -> None:
            for child_pw in widget.findChildren(pg.PlotWidget):
                try:
                    child_pw.close()
                except Exception:
                    pass

        for i in reversed(range(self._va_outer_layout.count())):
            item = self._va_outer_layout.itemAt(i)
            if item:
                if item.widget():
                    _close_plot_widgets(item.widget())
                    item.widget().deleteLater()
                elif item.layout():
                    while item.layout().count():
                        child = item.layout().takeAt(0)
                        if child.widget():
                            if isinstance(child.widget(), pg.PlotWidget):
                                try:
                                    child.widget().close()
                                except Exception:
                                    pass
                            child.widget().deleteLater()

        candidates = list(getattr(self, "_va_passed_list", []))
        if not candidates:
            lbl = QLabel("No pairs passed the Custom Scan filter.\nAdjust filters and click Apply.")
            lbl.setAlignment(Qt.AlignCenter)
            lbl.setStyleSheet(f"color: {TEXT_MUTED}; font-size: 12px; padding: 20px;")
            self._va_outer_layout.addWidget(lbl)
            return

        candidates = sorted(candidates, key=lambda x: self._get_row_metrics(x)["avg_spread_15m_pct"])

        n_cols = 2
        row_count = math.ceil(len(candidates) / n_cols)

        for row_i in range(row_count):
            row_widget = QWidget()
            row_layout = QHBoxLayout(row_widget)
            row_layout.setContentsMargins(0, 0, 0, 0)
            row_layout.setSpacing(8)
            self._va_outer_layout.addWidget(row_widget)

            for col_i in range(n_cols):
                idx = row_i * n_cols + col_i
                if idx >= len(candidates):
                    row_layout.addWidget(QWidget())
                    continue

                r = candidates[idx]
                m = self._get_row_metrics(r)
                candles_raw = r.get("candles_1m_raw") or []
                vp = compute_volume_profile(candles_raw, n_bins=VP_N_BINS)

                avg_td_str = f"{m['avg_true_delta_15m']:.2f}" if m["avg_true_delta_15m"] is not None else "—"
                ob_parts: list[str] = [
                    f"15mAvgSp: {m['avg_spread_15m_pct']:.3f}%",
                    f"RVol: {m['rel_vol_pct']:,.0f}%",
                    f"24H: {_format_dollar_compact(m['vol_24h_usd'])}",
                    f"24HΔ: {m['delta_24h_pct']:+.1f}%",
                    f"48HΔ: {m['delta_48h_pct']:+.1f}%",
                    f"72HΔ: {m['delta_72h_pct']:+.1f}%",
                    f"15mAvgTD: {avg_td_str}",
                ]
                title_str = f"{r['human']}  •  " + "  •  ".join(ob_parts)

                pw = pg.PlotWidget()
                pw.setBackground(BG_CARD)
                pw.setMinimumHeight(310)
                pw.setMaximumHeight(410)
                pw.setTitle(title_str, color=TEXT_PRIMARY, size="8pt")
                pw.setLabel("bottom", "Dollar Volume", color=TEXT_MUTED)
                pw.setLabel("left", "Price", color=TEXT_MUTED)
                pw.showGrid(x=True, y=True, alpha=0.25)
                pw.setMouseEnabled(x=True, y=True)
                row_layout.addWidget(pw)

                if vp is None:
                    pw.addItem(pg.TextItem("Insufficient data for volume profile", color=TEXT_MUTED, anchor=(0.5, 0.5)))
                    continue

                bins = np.array(vp["bins"], dtype=np.float64)
                volumes = np.array(vp["volumes"], dtype=np.float64)
                bin_width = float(vp["bin_width"])
                poc_price = float(vp["poc_price"])
                va_lo_p = float(vp["va_low_price"])
                va_hi_p = float(vp["va_high_price"])

                max_vol = volumes.max() if volumes.max() > 0 else 1.0
                norm_vols = volumes / max_vol
                brushes = [
                    pg.mkBrush(37, 99, 235, int(75 + nv * 155))
                    for nv in norm_vols
                ]

                half_gap = bin_width * 0.075
                bg = pg.BarGraphItem(
                    x0=np.zeros(len(bins), dtype=np.float64),
                    x1=volumes,
                    y0=bins + half_gap,
                    y1=bins + bin_width - half_gap,
                    brushes=brushes,
                )
                pw.addItem(bg)

                va_region = pg.LinearRegionItem(
                    [va_lo_p, va_hi_p], orientation="horizontal",
                    brush=pg.mkBrush(22, 163, 74, 32),
                    pen=pg.mkPen(TEXT_GREEN, width=1.2, style=Qt.DashLine),
                    movable=False,
                )
                pw.addItem(va_region)
                va_hi_lbl = pg.TextItem(f"VAH {va_hi_p:.5g}", color=TEXT_GREEN, anchor=(0, 1))
                va_hi_lbl.setPos(volumes.max() * 0.02, va_hi_p)
                pw.addItem(va_hi_lbl)
                va_lo_lbl = pg.TextItem(f"VAL {va_lo_p:.5g}", color=TEXT_GREEN, anchor=(0, 0))
                va_lo_lbl.setPos(volumes.max() * 0.02, va_lo_p)
                pw.addItem(va_lo_lbl)

                poc_line = pg.InfiniteLine(pos=poc_price, angle=0, pen=pg.mkPen(TEXT_RED, width=2, style=Qt.DashLine))
                pw.addItem(poc_line)
                poc_lbl = pg.TextItem(f"POC {poc_price:.5g}", color=TEXT_RED, anchor=(0, 0))
                poc_lbl.setPos(volumes.max() * 0.55, poc_price)
                pw.addItem(poc_lbl)

                current_price = r.get("price_1m")
                if current_price:
                    price_line = pg.InfiniteLine(pos=float(current_price), angle=0, pen=pg.mkPen(ACCENT_BLUE, width=1.2, style=Qt.DotLine))
                    pw.addItem(price_line)
                    price_lbl = pg.TextItem(f"Now {current_price:.5g}", color=ACCENT_BLUE_DK, anchor=(0, 1))
                    price_lbl.setPos(volumes.max() * 0.55, float(current_price))
                    pw.addItem(price_lbl)

        self._va_outer_layout.addStretch()

    def _update_sma_growth_label(self, growth_values: list[tuple], params: dict) -> None:
        interval = params.get("trend_interval", "?")
        days = params.get("trend_days", 0)
        period = params.get("trend_period", 200)
        k = params.get("trend_lookback", 0)
        ma_type = params.get("trend_ma_type", "SMA")
        if not growth_values:
            self.lbl_sma_growth.setText(f"0.00% ({ma_type}({period}) {days:.2g}d @ {interval})")
            self.lbl_sma_growth.setStyleSheet(
                f"font-size: 11px; font-weight: 600; color: {TEXT_PRIMARY}; background: {BG_SUBTLE}; "
                f"border: 1px solid {BORDER_HAIR}; border-radius: 5px; padding: 6px;"
            )
            return
        vals = [g for _, g in growth_values]
        header = f"{ma_type}({period}) {days:.2g}d ({k}b) @ {interval}:\n"
        if len(growth_values) <= 5:
            body = "\n".join(f"  {t}: {g:+.2f}%" for t, g in growth_values)
        else:
            med = statistics.median(vals)
            body = f"  Min {min(vals):+.2f}% • Med {med:+.2f}% • Max {max(vals):+.2f}% ({len(vals)})"
        avg = sum(vals) / len(vals)
        self.lbl_sma_growth.setText(header + body)
        self.lbl_sma_growth.setStyleSheet(
            f"font-size: 11px; font-weight: 600; color: {TEXT_GREEN}; background: {BG_GREEN_SOFT}; border: 1px solid #4ade80; border-radius: 5px; padding: 6px;"
            if avg >= 0 else
            f"font-size: 11px; font-weight: 600; color: {TEXT_RED}; background: {BG_RED_SOFT}; border: 1px solid #f87171; border-radius: 5px; padding: 6px;"
        )

    def _on_hm_table_row_clicked(self, row: int, col: int) -> None:
        item = self.hm_table.item(row, 0)
        if not item:
            return
        kraken_pair = item.data(Qt.UserRole)
        if kraken_pair:
            self._current_chart_pair = kraken_pair
            interval = self.combo_chart_tf.currentText()
            asyncio.ensure_future(self._async_load_chart(kraken_pair, interval))

    async def _async_load_chart(self, kraken_pair: str, interval_label: str) -> None:
        if interval_label == "3min":
            interval_label = "1min"
        try:
            db = await ensure_db()
            async with db.execute(
                "SELECT ts, open, high, low, close FROM ohlcv WHERE pair=? AND interval=? ORDER BY ts ASC",
                (kraken_pair, interval_label),
            ) as cur:
                rows = await cur.fetchall()
        except Exception as exc:
            logger.warning("Chart DB query failed: %s", exc)
            rows = []

        candles: list[tuple] = []
        if rows:
            candles = [(int(r[0]), float(r[1]), float(r[2]), float(r[3]), float(r[4])) for r in rows if float(r[4]) > 0]
        else:
            result = next((r for r in self._last_results if r.get("kraken_pair") == kraken_pair), None)
            if result:
                closes_key = INTERVAL_CLOSES_KEY.get(interval_label, "closes_1m")
                closes = result.get(closes_key, [])
                if closes:
                    spacing = KRAKEN_INTERVAL_MINUTES.get(interval_label, 1) * 60
                    base_ts = int(datetime.now().timestamp()) - len(closes) * spacing
                    candles = [(base_ts + i * spacing, c, c, c, c) for i, c in enumerate(closes) if c > 0]

        if not candles:
            self.lbl_chart_pair.setText(f"{human_readable(kraken_pair)} @ {interval_label} — No candles in DB.")
            return

        self._update_candlestick_chart(kraken_pair, interval_label, candles)
        self.tabs.setCurrentWidget(self._chart_tab_widget)

    def _update_candlestick_chart(self, kraken_pair: str, interval_label: str, candles: list[tuple]) -> None:
        self._chart_pw.clear()
        self._chart_pw.addItem(self._chart_vline, ignoreBounds=True)
        self._chart_pw.addItem(self._chart_hline, ignoreBounds=True)
        if not candles:
            return
        self._candle_item = CandlestickItem(candles)
        self._chart_pw.addItem(self._candle_item)

        closes = [c[4] for c in candles]
        ts_arr = np.array([c[0] for c in candles], dtype=np.float64)

        def _rolling_sma(closes_: list[float], period: int) -> np.ndarray:
            out = np.full(len(closes_), np.nan)
            for i in range(period - 1, len(closes_)):
                out[i] = sum(closes_[i - period + 1: i + 1]) / period
            return out

        sma50_arr = _rolling_sma(closes, 50)
        sma200_arr = _rolling_sma(closes, 200)
        v50 = ~np.isnan(sma50_arr)
        v200 = ~np.isnan(sma200_arr)
        if v50.any():
            self._chart_pw.addItem(pg.PlotDataItem(ts_arr[v50], sma50_arr[v50], pen=pg.mkPen("#d97706", width=1.8), name="SMA 50"))
        if v200.any():
            self._chart_pw.addItem(pg.PlotDataItem(ts_arr[v200], sma200_arr[v200], pen=pg.mkPen("#dc2626", width=1.8), name="SMA 200"))

        n_bars = len(candles)
        price_min = min(c[3] for c in candles)
        price_max = max(c[2] for c in candles)
        self.lbl_chart_pair.setText(
            f"{human_readable(kraken_pair)}  @  {interval_label}  •  {n_bars} bars  •  "
            f"Low: {price_min:.5g}  High: {price_max:.5g}"
        )
        self.lbl_chart_info.setText(
            "SMA 50 (amber)  •  SMA 200 (red)  •  Scroll to zoom  •  Drag to pan"
        )
        self._chart_pw.autoRange()

    def _on_chart_tf_changed(self, interval_label: str) -> None:
        if self._current_chart_pair:
            asyncio.ensure_future(self._async_load_chart(self._current_chart_pair, interval_label))

    def _on_chart_mouse_moved(self, pos) -> None:
        if self._chart_pw.sceneBoundingRect().contains(pos):
            mp = self._chart_pw.getViewBox().mapSceneToView(pos)
            self._chart_vline.setPos(mp.x())
            self._chart_hline.setPos(mp.y())


# ================== ENTRY POINT ==================
def _parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Kraken Crypto Screener & Dashboard")
    parser.add_argument(
        "--headless", action="store_true",
        help="Run 15m-close market-data ingestion loop only, no GUI.",
    )
    parser.add_argument(
        "--viewer-only", action="store_true",
        help="Run the GUI with ZERO network calls — reads from shared DB.",
    )
    parser.add_argument(
        "--once", action="store_true",
        help="Run a single refresh cycle, then exit.",
    )
    parser.add_argument(
        "--analyze-score", action="store_true",
        help="Print the Liquidity Score validity report and exit.",
    )
    parser.add_argument(
        "--refresh-seconds", type=int, default=CANDLE_15M_SECONDS,
        help="Cycle interval in seconds for headless/once modes.",
    )
    parser.add_argument(
        "--verbose", action="store_true",
        help="Enable DEBUG-level logging.",
    )
    known_args, qt_args = parser.parse_known_args()
    known_args._qt_args = qt_args
    return known_args


def _install_crash_diagnostics(loop: QEventLoop) -> None:
    def _log_uncaught(exc_type, exc_value, exc_tb):
        logger.critical(
            "UNCAUGHT EXCEPTION — process may be about to exit:",
            exc_info=(exc_type, exc_value, exc_tb),
        )
        sys.__excepthook__(exc_type, exc_value, exc_tb)

    sys.excepthook = _log_uncaught

    def _log_asyncio_error(loop, context):
        exc = context.get("exception")
        logger.critical("UNHANDLED ASYNCIO ERROR: %s", context.get("message"), exc_info=exc)

    loop.set_exception_handler(_log_asyncio_error)

    try:
        from PySide6.QtCore import qInstallMessageHandler

        def _qt_msg_handler(mode, ctx, msg):
            if mode == 2:
                logger.warning("Qt warning: %s", msg)
            elif mode >= 3:
                logger.error("Qt error: %s", msg)

        qInstallMessageHandler(_qt_msg_handler)
    except Exception:
        pass


def main() -> None:
    args = _parse_args()
    logging.basicConfig(
        level=logging.DEBUG if args.verbose else logging.INFO,
        format="%(asctime)s [%(levelname)s] %(name)s: %(message)s",
    )

    if args.analyze_score:
        async def _run_analyze():
            await ensure_db()
            report = await analyze_score_validity()
            _print_score_report(report)

        asyncio.run(_run_analyze())
        return

    if args.once:
        async def _run_once():
            await ensure_db()
            candle_ts = get_latest_closed_15m_candle_ts(time.time())
            results = await fetch_results(snapshot_ts=candle_ts)
            print(f"Refresh complete: {len(results)} pairs processed.")

        asyncio.run(_run_once())
        return

    if args.headless:
        asyncio.run(run_ingestion_loop(args.refresh_seconds))
        return

    qt_argv = [sys.argv[0]] + getattr(args, "_qt_args", [])
    app = QApplication(qt_argv)
    loop = QEventLoop(app)
    asyncio.set_event_loop(loop)
    _install_crash_diagnostics(loop)

    win = Dashboard(viewer_only=args.viewer_only)
    win.show()

    with loop:
        loop.run_forever()


if __name__ == "__main__":
    main()
