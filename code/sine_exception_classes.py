"""Classify every L for Lemma 5 ({L c} < 1 - delta_L, c = log2(3/2), delta_L <= 2.886 * 2^-L):
 A   : {L c} <= 1/2                       -> Lee's sine route works (and Lemma 5 is immediate)
 B_j : 1 - {L c} in [2^-(j+1), 2^-j), j>=1 -> one inequality: safe as soon as 2^-(j+1) > 2.886 * 2^-L (L >= j+3)
 C   : 1 - {L c} <= 2.886 * 2^-L          -> the only real candidates; finite by Legendre + irrationality measure
"""
from decimal import Decimal, getcontext
from collections import Counter
import math
getcontext().prec = 50
LN2 = Decimal(2).ln(); c = (Decimal(3).ln() - LN2) / LN2
N = 1_000_000
A = 0; B = Counter(); B_unsafe = []; C = []
for L in range(1, N + 1):
    g = 1 - (c * L) % 1                    # distance to the next integer from below
    if g >= Decimal("0.5"):
        A += 1; continue
    j = int(math.floor(-math.log2(float(g))))  # g in [2^-(j+1), 2^-j)
    B[j] += 1
    thr = Decimal("2.886") * Decimal(2) ** (-L)
    if g <= thr:
        C.append(L)
    elif not (L >= j + 3):
        B_unsafe.append(L)
print(f"L <= {N}: class A = {A} ({A/N:.4f}); class B total = {sum(B.values())}; class C = {C}")
print("class B layers j: counts", dict(sorted(B.items())))
print("B members not covered by the layer rule (need direct margin):", B_unsafe[:20], len(B_unsafe))
print("max layer j seen:", max(B), "-> all such L satisfy L >= j+3 except the listed ones")
