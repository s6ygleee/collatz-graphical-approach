"""Figure: lattice points (k, m) with Col_2(X) < X, where Col_2(X) = (2^k-1)/2^{k+1} + 3^{m+1} X / 2^{m+k+1}
(Eq. 15), for X = 1, 5, 9."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from fractions import Fraction
fig, axs = plt.subplots(1, 3, figsize=(10, 3.4), sharey=True)
for ax, X in zip(axs, (1, 5, 9)):
    pts = [(k, m) for k in range(1, 11) for m in range(0, 11)
           if Fraction(2**k - 1, 2**(k+1)) + Fraction(3**(m+1) * X, 2**(m+k+1)) < X]
    ax.scatter([p[0] for p in pts], [p[1] for p in pts], s=14, color="#1f4e8c")
    ax.set_title(f"X = {X}"); ax.set_xlabel("k"); ax.set_xticks(range(1, 11)); ax.grid(alpha=0.3)
axs[0].set_ylabel("m"); axs[0].set_yticks(range(0, 11))
fig.tight_layout(); fig.savefig("figures/fig_region.png", dpi=200)
print("saved")
