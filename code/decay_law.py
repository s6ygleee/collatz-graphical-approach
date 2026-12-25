"""Decay law of the integer deficit beyond the Terras horizon.

For exact k-bit integers n (2^{k-1} <= n < 2^k, uniform sample) let tau(n) be the coefficient stopping time
(first s with 3^{o_s} < 2^s along the parity word of n). Random-continuation prediction:
P(tau > t) = C(t)/2^t (exact for n uniform mod 2^t). Measure rho_k(d) = P_k(tau > k+d) / (C(k+d)/2^{k+d}).
"""
import math, random, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from transient_chaos_tools import exact_counts

random.seed(7)
L3 = math.log2(3)


def tau_coef(n, cap):
    o = 0
    for s in range(1, cap + 1):
        if n & 1:
            o += 1
            n = (3 * n + 1) >> 1
        else:
            n >>= 1
        if o * L3 < s:  # 3^o < 2^s (o*log2 3 is never an integer s>0)
            return s
    return cap + 1


def main():
    C = {s: c for s, c, _ in exact_counts(700)}
    S = {s: C[s] / 2 ** s for s in C}
    ks = [int(a) for a in sys.argv[1:]] or [16, 24, 32, 48, 64, 96]
    M = 2_000_000
    ds = [0, 10, 20, 40, 60, 80, 120, 160, 240]
    print("rho_k(d) = actual/predicted survival beyond horizon; [count of survivors]")
    for k in ks:
        cap = k + max(ds) + 1
        cnt = {d: 0 for d in ds}
        lo = 1 << (k - 1)
        for _ in range(M):
            t = tau_coef(lo + random.getrandbits(k - 1), cap)
            for d in ds:
                if t > k + d:
                    cnt[d] += 1
        row = []
        for d in ds:
            pred = S[k + d] * M
            if pred < 5:
                break
            row.append(f"d={d}: {cnt[d]/pred:.3f} [{cnt[d]}]")
        print(f"k={k}: " + "; ".join(row), flush=True)


if __name__ == "__main__":
    main()
