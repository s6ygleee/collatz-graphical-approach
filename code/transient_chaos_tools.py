"""Transient-chaos analysis of Collatz (shortcut map T).  Exact counts + numerics.

E1 exact escape rate: C(t) = #{parity words of length t with 3^{o_s} > 2^s for all 1<=s<=t} (coefficient
   stopping time > t). By Terras, C(t)/2^t = density of n with coefficient stopping time > t (exact, all t).
   Saddle entropy h = lim log2 C(t)/t, escape rate kappa = 1 - h (bits/step).
E2 conditionally invariant measure: odd fraction among surviving words.
E3 integers vs saddle: for n < 2^k, count N_k(t) = #{n : descent time > t} for t > k and compare with the
   random-continuation prediction 2^k * C(t)/2^t (each integer continues on the saddle like a random point).
E4 maximal descent time over n < 2^k against the prediction t* solving 2^k * C(t)/2^t = 1.
"""
import math
import numpy as np

LOG23 = math.log2(3)


def exact_counts(tmax):
    # dp[o] = number of surviving words of current length s with o odd steps
    dp = {0: 1}
    out = []
    for s in range(1, tmax + 1):
        nd = {}
        for o, c in dp.items():
            for e in (0, 1):
                o2 = o + e
                if 3 ** o2 > 2 ** s:  # still above (coefficient)
                    nd[o2] = nd.get(o2, 0) + c
        dp = nd
        tot = sum(dp.values())
        odd = sum(o * c for o, c in dp.items()) / (tot * s) if tot else 0
        out.append((s, tot, odd))
    return out


def e1_e2():
    H = lambda p: -(p * math.log2(p) + (1 - p) * math.log2(1 - p))
    h_pred = H(1 / LOG23)
    rows = exact_counts(1200)
    print(f"E1 predicted saddle entropy H(1/log2 3) = {h_pred:.6f}, escape rate kappa = {1-h_pred:.6f} bits/step")
    for s, c, odd in rows:
        if s in (25, 50, 100, 200, 400, 800, 1200):
            # local slope over the last 100 steps removes the polynomial prefactor
            c0 = rows[s - 101][1] if s > 101 else None
            slope = (math.log2(c) - math.log2(c0)) / 100 if c0 else float("nan")
            print(f"   t={s:5d}  log2 C(t)/t={math.log2(c)/s:.5f}  local slope={slope:.5f}  "
                  f"E2 odd fraction on survivors={odd:.4f}")
    return {s: c for s, c, _ in rows}


def descent_times(k):
    n0 = np.arange(2, 1 << k, dtype=np.uint64)
    x = n0.copy()
    t = np.zeros_like(n0, dtype=np.int32)
    alive = np.ones(n0.shape, dtype=bool)
    step = 0
    while alive.any():
        step += 1
        xa = x[alive]
        odd = (xa & 1).astype(bool)
        xa = np.where(odd, (3 * xa + 1) >> 1, xa >> 1)
        x[alive] = xa
        idx = np.flatnonzero(alive)
        done = xa < n0[idx]
        t[idx[done]] = step
        alive[idx[done]] = False
        assert x.max() < (1 << 62)
    return t


def e3_e4(C):
    print("E3/E4 integers n < 2^k versus the random-continuation prediction")
    for k in (14, 18, 22):
        t = descent_times(k)
        tmax = int(t.max())
        pred_star = next(s for s in range(k, 2000) if (1 << k) * C[s] < 2 ** s)
        line = [f"k={k}: max descent time {tmax} (prediction t*={pred_star})"]
        for tt in (k + 5, k + 20, k + 50, k + 100):
            if tt > tmax + 20:
                break
            actual = int((t > tt).sum())
            pred = (1 << k) * C[tt] / 2 ** tt
            line.append(f"t={tt}: actual {actual} vs predicted {pred:.1f}")
        print("   " + "; ".join(line))


if __name__ == "__main__":
    C = e1_e2()
    e3_e4(C)
