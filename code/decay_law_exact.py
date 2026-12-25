"""Exhaustive deficit measurement: all k-bit n (2^{k-1} <= n < 2^k), coefficient stopping time tau.
rho_k(d) = #{tau > k+d} / (2^{k-1} * C(k+d)/2^{k+d}).  Chunked numpy; large values finished in Python ints.
"""
import math, sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from transient_chaos_tools import exact_counts
from decay_law import tau_coef

L3 = math.log2(3)
BIG = np.uint64(1 << 60)


def taus_chunk(lo, hi, cap):
    n = np.arange(lo, hi, dtype=np.uint64)
    tau = np.full(n.shape, cap + 1, dtype=np.int32)
    idx = np.arange(n.size)
    o = np.zeros(n.size, dtype=np.int32)
    x = n.copy()
    for s in range(1, cap + 1):
        odd = (x & np.uint64(1)).astype(bool)
        o += odd
        x = np.where(odd, (np.uint64(3) * x + np.uint64(1)) >> np.uint64(1), x >> np.uint64(1))
        dead = o * L3 < s
        tau[idx[dead]] = s
        keep = ~dead
        idx, x, o = idx[keep], x[keep], o[keep]
        if idx.size == 0:
            break
        big = x >= BIG
        if big.any():
            for j, xv, ov in zip(idx[big], x[big], o[big]):
                # finish in Python: continue from step s with state (xv, ov)
                xi, oi, t = int(xv), int(ov), cap + 1
                for s2 in range(s + 1, cap + 1):
                    if xi & 1:
                        oi += 1; xi = (3 * xi + 1) >> 1
                    else:
                        xi >>= 1
                    if oi * L3 < s2:
                        t = s2; break
                tau[j] = t
            sm = ~big
            idx, x, o = idx[sm], x[sm], o[sm]
    return tau


def main():
    C = {s: c for s, c, _ in exact_counts(800)}
    ks = [int(a) for a in sys.argv[1:]] or list(range(16, 27, 2))
    for k in ks:
        cap = 12 * k
        hist = np.zeros(cap + 2, dtype=np.int64)
        lo, hi = 1 << (k - 1), 1 << k
        step = 1 << 22
        for a in range(lo, hi, step):
            t = taus_chunk(a, min(hi, a + step), cap)
            hist += np.bincount(t, minlength=cap + 2)
        surv = hist[::-1].cumsum()[::-1]  # surv[t] = #{tau >= t}
        tmax = int(np.flatnonzero(hist)[-1])
        out = []
        for x in (0.5, 1, 1.5, 2, 2.5, 3, 4, 5):
            d = int(round(x * k)); t = k + d
            if t + 1 > cap:
                break
            pred = 2 ** (k - 1) * C[t] / 2 ** t
            act = int(surv[t + 1])
            out.append(f"d/k={x}: {act/pred:.3f} [{act} vs {pred:.1f}]")
        tstar = next(s for s in range(k, 800) if 2 ** (k - 1) * C[s] / 2 ** s < 1)
        print(f"k={k}: max tau {tmax} (pred t*={tstar}); " + "; ".join(out), flush=True)


if __name__ == "__main__":
    main()
