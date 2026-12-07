import asyncio
import json
import math
import os
import pathlib
import sys
import time
import types
from datetime import datetime, timezone

BASE_DIR = pathlib.Path(__file__).resolve().parent
if str(BASE_DIR) not in sys.path:
    sys.path.insert(0, str(BASE_DIR))

DATA_DIR = pathlib.Path(os.environ.get("KVOL_DATA_DIR", str(BASE_DIR / ".kvol_data")))
DATA_DIR.mkdir(parents=True, exist_ok=True)
os.environ.setdefault("HOME", str(DATA_DIR))

for mod_name in (
    "PySide6",
    "PySide6.QtWidgets",
    "PySide6.QtCore",
    "PySide6.QtGui",
    "pyqtgraph",
    "qasync",
):
    if mod_name not in sys.modules:
        pkg = types.ModuleType(mod_name)
        if mod_name == "pyqtgraph":
            pkg.GraphicsObject = object
        elif mod_name == "qasync":
            pkg.QEventLoop = object
            pkg.asyncSlot = lambda fn=None, **kw: fn if fn else (lambda f: f)
        elif mod_name == "PySide6.QtWidgets":
            for attr in (
                "QApplication", "QMainWindow", "QVBoxLayout", "QWidget", "QTabWidget",
                "QPushButton", "QLabel", "QHBoxLayout", "QCheckBox", "QSpinBox",
                "QDoubleSpinBox", "QSlider", "QGroupBox", "QDockWidget", "QComboBox",
                "QTableWidget", "QTableWidgetItem", "QHeaderView", "QScrollArea",
                "QInputDialog", "QMessageBox", "QFrame",
            ):
                setattr(pkg, attr, type(attr, (), {}))
        elif mod_name == "PySide6.QtCore":
            for attr in ("QTimer", "Qt", "QRectF", "QPointF"):
                setattr(pkg, attr, type(attr, (), {}))
        elif mod_name == "PySide6.QtGui":
            for attr in ("QColor", "QFont", "QPicture", "QPainter", "QPen", "QBrush"):
                setattr(pkg, attr, type(attr, (), {}))
        sys.modules[mod_name] = pkg

import kvol  # noqa: E402

kvol.DB_PATH = DATA_DIR / "kvol.db"


async def _ensure_snapshot_tables(db) -> None:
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
    await kvol._commit_with_backoff(db)


def _load_default_scan_params() -> dict:
    raw_profiles = kvol._load_profiles_from_disk()
    p = dict(kvol._DEFAULT_PROFILE)
    if isinstance(raw_profiles, dict) and raw_profiles:
        chosen = raw_profiles.get("Default") or next(iter(raw_profiles.values()))
        if isinstance(chosen, dict):
            p.update(chosen)
    days = float(p.get("trend_days", 1.0))
    interval = str(p.get("trend_interval", "1hr"))
    period = int(p.get("trend_period", 200))
    k, _ = kvol.validate_trend_lookback(days, interval, period)
    return {
        "use_liquidity_floor": bool(p.get("use_liquidity_floor", False)),
        "min_combined_tradability": float(p.get("min_combined_tradability", 0.50)),
        "use_sma1": bool(p.get("use_sma1", True)),
        "sma1_period": int(p.get("sma1_period", 200)),
        "sma1_interval": str(p.get("sma1_interval", "1hr")),
        "sma1_ma_type": str(p.get("sma1_ma_type", "SMA")),
        "use_sma2": bool(p.get("use_sma2", True)),
        "sma2_period": int(p.get("sma2_period", 200)),
        "sma2_interval": str(p.get("sma2_interval", "15min")),
        "sma2_ma_type": str(p.get("sma2_ma_type", "SMA")),
        "use_rsi": bool(p.get("use_rsi", True)),
        "rsi_interval": str(p.get("rsi_interval", "1min")),
        "rsi_period": int(p.get("rsi_period", 14)),
        "rsi_threshold": float(p.get("rsi_threshold", 41.0)),
        "rsi_lookback": int(p.get("rsi_lookback", 10)),
        "rsi_operator": str(p.get("rsi_operator", "<")),
        "use_trend_sma": bool(p.get("use_trend_sma", False)),
        "trend_period": period,
        "trend_lookback": k,
        "trend_days": days,
        "trend_interval": interval,
        "trend_ma_type": str(p.get("trend_ma_type", "SMA")),
        "use_vol_24h": bool(p.get("use_vol_24h", True)),
        "min_tvol_24h": float(p.get("min_tvol_24h_M", 2.5)) * 1_000_000,
        "use_vol_8h": bool(p.get("use_vol_8h", True)),
        "min_tvol_8h": float(p.get("min_tvol_8h_M", 0.5)) * 1_000_000,
        "use_atr": bool(p.get("use_atr", False)),
        "atr_interval": str(p.get("atr_interval", "5min")),
        "atr_period": int(p.get("atr_period", 14)),
        "atr_threshold": float(p.get("atr_threshold", 0.5)),
        "use_green_candle": bool(p.get("use_green_candle", False)),
        "green_candle_interval": str(p.get("green_candle_interval", "15min")),
        "min_green_body_pct": float(p.get("min_green_body_pct", 50.0)),
        "use_sma_stack": bool(p.get("use_sma_stack", False)),
        "sma_stack_interval": str(p.get("sma_stack_interval", "1hr")),
        "sma_stack_ma_type": str(p.get("sma_stack_ma_type", "SMA")),
        "sma_stack_periods": [int(x) for x in (p.get("sma_stack_periods") or [20, 50, 200])],
        "use_vwap": bool(p.get("use_vwap", False)),
        "vwap_operator": str(p.get("vwap_operator", ">")),
    }


def _extract_candle_volume(c) -> float | None:
    if not isinstance(c, (list, tuple)):
        return None
    # Kraken OHLC rows are typically [ts, open, high, low, close, vwap, volume, count]
    # or compact [ts, open, high, low, close, volume]
    raw_v = c[6] if len(c) >= 7 else (c[5] if len(c) >= 6 else None)
    val = kvol._safe_float(raw_v)
    if val is None or not math.isfinite(val) or val < 0:
        return None
    return float(val)


def _compute_vol_delta_1h_pct(r: dict, hourly_dvols: list[float]) -> float | None:
    raw_1h = r.get("candles_1h_raw") or []
    if isinstance(raw_1h, list) and len(raw_1h) >= 2:
        prev_v = _extract_candle_volume(raw_1h[-2])
        curr_v = _extract_candle_volume(raw_1h[-1])
        if prev_v is not None and curr_v is not None and prev_v > 0:
            return ((curr_v - prev_v) / prev_v) * 100.0
    if len(hourly_dvols) >= 2:
        prev_dv = hourly_dvols[-2]
        curr_dv = hourly_dvols[-1]
        if prev_dv > 0 and curr_dv >= 0:
            return ((curr_dv - prev_dv) / prev_dv) * 100.0
    return None


def _compact_row_for_json(
    r: dict,
    hourly_dvols: list[float],
    avg_sp: float,
    avg_atr: float | None,
    avg_td: float | None,
    scan_params: dict,
) -> dict:
    pair_key = str(r.get("kraken_pair") or r.get("human") or "")
    vol_24h, d24, d48, d72, trades_1m = kvol._compute_distinct_horizon_deltas(r, hourly_dvols)
    rel_vol = kvol._compute_rel_vol_pct(r, vol_24h)
    inst_atr = kvol._compute_instant_15m_atr_pct(r)
    atr_val = avg_atr if avg_atr is not None else inst_atr
    true_delta = kvol._compute_true_delta(r)
    avg_trade = kvol._compute_avg_trade_usd(r, vol_24h, trades_1m)
    vwap_dist = kvol._compute_vwap_dist_pct(r)
    vol_delta_1h_pct = _compute_vol_delta_1h_pct(r, hourly_dvols)

    passed_custom, failures, _ = kvol._evaluate_custom_scan(r, scan_params)
    weekly_vel = kvol._compute_velocity_for_result(r, scan_params)
    growth = kvol._compute_growth_for_result(r, scan_params)
    growth_num = kvol._safe_float(growth)

    series_map = {}
    for label, c_key in kvol.INTERVAL_CLOSES_KEY.items():
        vals = r.get(c_key) or []
        series_map[label] = [round(float(x), 8) for x in vals[-260:] if kvol._safe_float(x) is not None]

    candle_key_map = {
        "1min": "candles_1m_raw",
        "3min": "candles_3m_raw",
        "5min": "candles_5m_raw",
        "15min": "candles_15m_raw",
        "30min": "candles_30m_raw",
        "1hr": "candles_1h_raw",
        "4hr": "candles_4h_raw",
        "Daily": "candles_daily_raw",
    }
    ohlc_map = {}
    atr_series_map = {}
    for label, raw_key in candle_key_map.items():
        raw_list = r.get(raw_key) or []
        compact_ohlc = []
        for c in raw_list[-240:]:
            if isinstance(c, (list, tuple)) and len(c) >= 5:
                ts_v = int(c[0])
                o_v = float(c[1])
                h_v = float(c[2])
                l_v = float(c[3])
                cl_v = float(c[4])
                vol_v = _extract_candle_volume(c)
                if math.isfinite(o_v) and math.isfinite(h_v) and math.isfinite(l_v) and math.isfinite(cl_v) and cl_v > 0:
                    if vol_v is not None:
                        compact_ohlc.append([ts_v, round(o_v, 8), round(h_v, 8), round(l_v, 8), round(cl_v, 8), round(vol_v, 6)])
                    else:
                        compact_ohlc.append([ts_v, round(o_v, 8), round(h_v, 8), round(l_v, 8), round(cl_v, 8)])
        ohlc_map[label] = compact_ohlc
        atr_14 = kvol.compute_atr(raw_list, 14)
        last_cl = series_map[label][-1] if series_map[label] else None
        if atr_14 is not None and last_cl and last_cl > 0:
            atr_series_map[label] = round((atr_14 / last_cl) * 100.0, 4)

    return {
        "pair": str(r.get("human") or pair_key),
        "kraken_pair": pair_key,
        "avg_15m_spread_pct": round(avg_sp, 4),
        "avg_15m_atr_pct": round(atr_val, 4) if atr_val is not None else None,
        "rel_vol_pct": round(rel_vol, 2),
        "vol_24h_usd": round(vol_24h, 2),
        "vol_8h_usd": round(kvol._safe_float(r.get("tvol_8h"), 0.0) or 0.0, 2),
        "vol_delta_1h_pct": round(vol_delta_1h_pct, 2) if vol_delta_1h_pct is not None else None,
        "delta_24h_pct": round(d24, 2),
        "delta_48h_pct": round(d48, 2),
        "delta_72h_pct": round(d72, 2),
        "true_delta": true_delta,
        "avg_15m_true_delta": avg_td if avg_td is not None else true_delta,
        "avg_trade_usd": round(avg_trade, 2),
        "vwap_dist_pct": round(vwap_dist, 3),
        "combined_tradability": round(kvol._safe_float(r.get("combined_tradability"), 0.0) or 0.0, 4),
        "price_1m": kvol._safe_float(r.get("price_1m")),
        "session_vwap": kvol._safe_float(r.get("session_vwap")),
        "weekly_sma_delta_pct": round(weekly_vel, 2) if weekly_vel is not None else None,
        "trend_growth_pct": round(growth_num, 2) if growth_num is not None else None,
        "custom_scan_passed": bool(passed_custom),
        "custom_scan_failures": failures,
        "closes": series_map,
        "ohlc": ohlc_map,
        "atr_pct_by_tf": atr_series_map,
    }


async def export_screener_json(out_path: pathlib.Path) -> None:
    print("Starting Kraken fetch...", flush=True)
    db = await kvol.ensure_db()
    await _ensure_snapshot_tables(db)

    candle_ts = kvol.get_latest_closed_15m_candle_ts(time.time())
    now_ts = int(time.time())
    bucket = candle_ts // kvol.CANDLE_15M_SECONDS

    results = await kvol.fetch_results(snapshot_ts=candle_ts)
    print(f"Fetched {len(results)} pairs; updating snapshot tables...", flush=True)

    for r in results:
        pair = r.get("kraken_pair")
        if not pair:
            continue
        p_str = str(pair)

        sp = kvol._instant_spread_pct(r)
        await db.execute(
            """
            INSERT INTO spread_15m_snapshots (pair, bucket_15m, spread_pct, updated_ts)
            VALUES (?, ?, ?, ?)
            ON CONFLICT(pair, bucket_15m) DO UPDATE SET
                spread_pct = excluded.spread_pct,
                updated_ts = excluded.updated_ts
            """,
            (p_str, bucket, sp, now_ts),
        )

        inst_atr = kvol._compute_instant_15m_atr_pct(r)
        if inst_atr is not None:
            await db.execute(
                """
                INSERT INTO atr_15m_snapshots (pair, bucket_15m, atr_pct, updated_ts)
                VALUES (?, ?, ?, ?)
                ON CONFLICT(pair, bucket_15m) DO UPDATE SET
                    atr_pct = excluded.atr_pct,
                    updated_ts = excluded.updated_ts
                """,
                (p_str, bucket, inst_atr, now_ts),
            )

        td = kvol._compute_true_delta(r)
        if td is not None:
            await db.execute(
                """
                INSERT INTO true_delta_15m_snapshots (pair, bucket_15m, true_delta, updated_ts)
                VALUES (?, ?, ?, ?)
                ON CONFLICT(pair, bucket_15m) DO UPDATE SET
                    true_delta = excluded.true_delta,
                    updated_ts = excluded.updated_ts
                """,
                (p_str, bucket, td, now_ts),
            )

    await kvol._commit_with_backoff(db)

    avg_spread_map: dict[str, float] = {}
    async with db.execute("SELECT pair, AVG(spread_pct) FROM spread_15m_snapshots GROUP BY pair") as cur:
        async for pair, avg_sp in cur:
            val = kvol._safe_float(avg_sp, 0.0)
            if val is not None:
                avg_spread_map[str(pair)] = val

    avg_atr_map: dict[str, float] = {}
    async with db.execute("SELECT pair, AVG(atr_pct) FROM atr_15m_snapshots GROUP BY pair") as cur:
        async for pair, avg_a in cur:
            val = kvol._safe_float(avg_a)
            if val is not None:
                avg_atr_map[str(pair)] = val

    avg_delta_map: dict[str, float] = {}
    async with db.execute("SELECT pair, AVG(true_delta) FROM true_delta_15m_snapshots GROUP BY pair") as cur:
        async for pair, avg_td in cur:
            val = kvol._safe_float(avg_td)
            if val is not None:
                avg_delta_map[str(pair)] = round(val, 2)

    distinct_buckets = 0
    async with db.execute("SELECT COUNT(DISTINCT bucket_15m) FROM spread_15m_snapshots") as cur:
        row = await cur.fetchone()
        if row and row[0] is not None:
            distinct_buckets = int(row[0])

    hourly_map: dict[str, list[float]] = {}
    async with db.execute("SELECT pair, close, volume FROM ohlcv WHERE interval='1hr' ORDER BY ts ASC") as cur:
        async for pair, close_px, vol in cur:
            dv = max(0.0, (kvol._safe_float(close_px, 0.0) or 0.0) * (kvol._safe_float(vol, 0.0) or 0.0))
            hourly_map.setdefault(str(pair), []).append(dv)

    scan_params = _load_default_scan_params()
    rows = []
    for r in results:
        pair_key = str(r.get("kraken_pair") or r.get("human") or "")
        rows.append(
            _compact_row_for_json(
                r=r,
                hourly_dvols=hourly_map.get(pair_key, []),
                avg_sp=avg_spread_map.get(pair_key, kvol._instant_spread_pct(r)),
                avg_atr=avg_atr_map.get(pair_key),
                avg_td=avg_delta_map.get(pair_key),
                scan_params=scan_params,
            )
        )

    rows.sort(key=lambda x: x["vol_24h_usd"], reverse=True)

    payload = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC"),
        "candle_15m_utc": kvol.format_utc_hm(candle_ts),
        "snapshot_ts": int(candle_ts),
        "snapshot_buckets": distinct_buckets,
        "pair_count": len(rows),
        "rows": rows,
    }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
    print(f"Exported {len(rows)} pairs to {out_path} ({distinct_buckets} snapshot buckets)", flush=True)


def main() -> None:
    out_file = BASE_DIR / "docs" / "data.json"
    asyncio.run(export_screener_json(out_file))
    os._exit(0)


if __name__ == "__main__":
    main()
