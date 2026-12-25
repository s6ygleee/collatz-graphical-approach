"""Original sine route (Lee, Lemma III.2 / Numerical-approach Lemma 4): needs Si(A) >= pi*{L c},
c = log2(3/2), A = 2 pi c L.  The TRUE requirement (Lemma 5) is only {L c} < 1 - delta_L, delta_L <= 2.886*2^{-L}.
Count failures of the sine inequality and compare with the true requirement."""
import math
from scipy.special import sici
c = math.log2(1.5)
fails, first = 0, []
N = 200000
for L in range(1, N + 1):
    f = (L * c) % 1.0
    A = 2 * math.pi * c * L
    if sici(A)[0] < math.pi * f:
        fails += 1
        if len(first) < 12: first.append(L)
print(f"sine inequality fails for {fails} of L <= {N} ({fails/N:.4f}); first: {first}")
worst = min((1 - (L * c) % 1.0) * 2 ** min(L, 60) for L in range(2, 2000))
print(f"true requirement margin: min over 2<=L<2000 of (1-{{Lc}})*2^L = {worst:.3e} (needs > 2.886)")
