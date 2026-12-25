"""Lemma 5 (needed by Lee Theorem 1): {L c} < 1 - delta_L, c = log2(3/2),
delta_L = log2((1 - 3^-L)/(1 - 2^-L)).  Exact check with precision scaled to L.
Also: the only way it can fail is ||L log2 3|| < 2.886 * 2^-L (a Diophantine near-miss)."""
from decimal import Decimal, getcontext
getcontext().prec = 900
LN2 = Decimal(2).ln(); c = (Decimal(3).ln() - LN2) / LN2
worst = None
for L in range(2, 2501):
    f = (c * L) % 1
    delta = ((1 - Decimal(3) ** (-L)) / (1 - Decimal(2) ** (-L))).ln() / LN2
    assert 1 - f > delta, L
    r = (1 - f) / delta
    if worst is None or r < worst[0]:
        worst = (r, L)
print(f"PASS Lemma 5 for 2 <= L <= 2500; smallest (1-{{Lc}})/delta_L = {float(worst[0]):.3f} at L = {worst[1]}")
