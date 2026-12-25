"""Complete certificate for Lemma 5 / Theorem 2 (one-block cycles), Class C: ||L log2 3|| < 4 * 2^-L, L >= 6.

(1) 6 <= L <= 40: exact check (lemma5_exact.py covers 2 <= L <= 2500).
(2) 40 < L < q_{K+1}: Lagrange best approximation, ||L lam|| >= ||q_K lam|| for 0 < L < q_{K+1}; certify
    ||q_K lam|| > 4 * 2^-40.
(3) L >= q_{K+1}: Gouillon 2006, Corollary 2.3 (alpha1 = 2, alpha2 = 3 real > 0, multiplicatively independent,
    D = 1): log|Lambda| >= -7200 (3.409 + 1.705) h log A1 log A2, h = max{log b + 3.1, 1000, 768},
    log A1 = max{log 2, log 2, 1} = 1, log A2 = max{log 3, log 3, 1} = log 3,
    Lambda = p log 2 - L log 3, b = p/log A2 + L/log A1.
    Need: |Lambda| < 4 log2 * 2^-L is impossible, i.e. L log 2 - log(4 log 2) > 7200*5.114*h*log 3.
"""
from decimal import Decimal, getcontext
import math
getcontext().prec = 200
lam = Decimal(3).ln() / Decimal(2).ln()

# continued fraction of lam
x = lam; qs = [0, 1]; a_list = []
for _ in range(30):
    a = int(x); a_list.append(a); x = 1 / (x - a)
    if len(a_list) >= 2:
        qs.append(a * qs[-1] + qs[-2])
q = qs[2:]  # q_0 = 1 (a_0 = 1 is the integer part; denominators from a_1 on)
# recompute denominators cleanly: q_{-1}=0, q_0=1, q_k = a_k q_{k-1} + q_{k-2}
den = [1]; prev = 0
for a in a_list[1:]:
    den.append(a * den[-1] + prev); prev = den[-2]
print("partial quotients:", a_list[:22])
print("denominators     :", den[:20])

def dist(L):
    y = lam * L
    f = y - int(y)
    return min(f, 1 - f)

C_LOG = 7200 * (3.409 + 1.705) * math.log(3)      # multiply by h
L_thr = None
for L in [10 ** 7, 5 * 10 ** 7, 6 * 10 ** 7, 10 ** 8, 2 * 10 ** 8]:
    b = (L * float(lam)) / math.log(3) + L
    h = max(math.log(b) + 3.1, 1000.0, 768.0)
    ok = L * math.log(2) - math.log(4 * math.log(2)) > C_LOG * h
    print(f"L={L:>11d}: Gouillon bound excludes Class C: {ok}  (need L ln2 > {C_LOG*h:.4e})")
L1 = math.ceil((C_LOG * 1000 + math.log(4 * math.log(2))) / math.log(2))
print("L_1 (Gouillon, h = 1000 regime) =", L1)

K = next(i for i in range(len(den) - 1) if den[i + 1] > L1)
qK, qK1 = den[K], den[K + 1]
d = dist(qK)
print(f"q_K = {qK}, q_(K+1) = {qK1} > L_1; ||q_K lam|| = {float(d):.6e}; 4*2^-40 = {4 * 2 ** -40:.6e}")
assert qK1 > L1 and d > Decimal(4) * Decimal(2) ** -40
# exact check of best-approximation premise on a sample: ||L lam|| >= ||q_K lam|| for L < q_(K+1)
assert all(dist(L) >= d for L in range(1, 200000))
print("PASS: Class C contains no L >= 6 (cases 6..40 exact, 41..q_(K+1)-1 by best approximation, rest by Gouillon)")
