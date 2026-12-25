"""Integrality coordinate: r_min(m) = least positive integer whose parity word stays above the line for m steps
(coefficient stopping time tau > m) = least residue over all saddle words of length m (Terras bijection).
Gate A <=> r_min(m) -> infinity.  Measure log2 r_min(m) / m against kappa = 1 - H(1/log2 3) = 0.050044.
Exhaustive over n < 2^K using the chunked numpy coefficient stopping time.
"""
import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from decay_law_exact import taus_chunk

K = int(sys.argv[1]) if len(sys.argv) > 1 else 27
cap = 2000
best = {}  # m -> least n with tau > m
rec_tau = 0
step = 1 << 22
for a in range(2, 1 << K, step):
    t = taus_chunk(a, min(1 << K, a + step), cap)
    # record-breaking stopping times in increasing n
    n = np.arange(a, min(1 << K, a + step))
    runmax = np.maximum.accumulate(t)
    newrec = np.flatnonzero((t > rec_tau) & (t == runmax))
    for i in newrec:
        if t[i] > rec_tau:
            for m in range(rec_tau, int(t[i])):
                best[m] = int(n[i])
            rec_tau = int(t[i])
print(f"n < 2^{K}: largest coefficient stopping time {rec_tau}")
for m in (10, 20, 40, 60, 80, 100, 150, 200, 250, 300, 350, 400, 450, 500):
    if m in best:
        r = best[m]
        print(f"m={m:4d}  r_min={r:>10d}  log2 r_min={math.log2(r):6.2f}  log2 r_min / m={math.log2(r)/m:.4f}")
