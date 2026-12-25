"""Recomputed Figures 4-7: s(N,L) = sum_{k<=N} (sin(kA)/k - Si(A(k+1)) + Si(Ak)), A = 2 pi c L, c = log2(3/2).
Limit: Si(A) - pi {cL}. Figures 4-6 use L = 2, 4, 7 ({cL} <= 1/2); Figure 7 scans L = 1..1000 (limit values),
marking {cL} <= 1/2 versus {cL} > 1/2."""
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import sici
c = math.log(1.5) / math.log(2)
out = "figures/"
def partial(L, Nmax):
    A = 2 * math.pi * c * L
    k = np.arange(1, Nmax + 1)
    terms = np.sin(k * A) / k - (sici(A * (k + 1))[0] - sici(A * k)[0])
    return np.cumsum(terms), sici(A)[0] - math.pi * ((c * L) % 1)
for L, name in ((2, "fig16c.png"), (4, "fig15c.png"), (7, "fig17c.png")):
    s, lim = partial(L, 300)
    plt.figure(figsize=(6, 3.6)); plt.plot(range(1, 301), s, color="black", lw=0.8)
    plt.axhline(lim, color="#1f4e8c", ls="--", lw=0.8, label=f"limit Si(A) - pi{{cL}} = {lim:.4f}")
    plt.xlabel("N"); plt.ylabel("s(N,L)"); plt.title(f"L = {L}, {{cL}} = {(c*L)%1:.3f}"); plt.legend(); plt.grid(alpha=0.3)
    plt.tight_layout(); plt.savefig(out + name, dpi=200); plt.close()
Ls = np.arange(1, 1001)
lims = np.array([sici(2 * math.pi * c * L)[0] - math.pi * ((c * L) % 1) for L in Ls])
fr = (c * Ls) % 1
chk = [partial(L, 2000)[0][-1] for L in (1, 2, 3, 10, 500)]
plt.figure(figsize=(6, 3.6))
plt.scatter(Ls[fr <= 0.5], lims[fr <= 0.5], s=3, color="#1f4e8c", label="{cL} <= 1/2")
plt.scatter(Ls[fr > 0.5], lims[fr > 0.5], s=3, color="#bbbbbb", label="{cL} > 1/2")
plt.axhline(0, color="black", lw=0.6); plt.xlabel("L"); plt.ylabel("lim s(N,L)"); plt.legend(markerscale=4); plt.grid(alpha=0.3)
plt.tight_layout(); plt.savefig(out + "fig14c.png", dpi=200); plt.close()
print("class A: min limit", lims[fr <= 0.5].min(), " class not A: max limit", lims[fr > 0.5].max())
print("N=2000 partial sums vs limits:", [round(x, 4) for x in chk], [round(lims[L-1], 4) for L in (1, 2, 3, 10, 500)])
