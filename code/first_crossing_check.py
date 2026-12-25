"""Proposition 7 (first crossing): for odd n with finite coefficient stopping time tau,
C_tau / 2^tau < m (m = number of maximal odd runs before tau) and T^tau(n) - n < m.
Checked for all odd n < 2^20."""
from fractions import Fraction


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


worst = Fraction(0)
for n in range(3, 1 << 20, 2):
    x, o, t, runs, prev, C = n, 0, 0, 0, False, 0
    while True:
        if x & 1:
            if not prev:
                runs += 1
            prev = True
            C = 3 * C + (1 << t)
            o += 1
            x = (3 * x + 1) // 2
        else:
            prev = False
            x //= 2
        t += 1
        if 3 ** o < 2 ** t:
            break
    assert (3 ** o * n + C) == x << t
    ratio = Fraction(C, 2 ** t) / runs
    worst = max(worst, ratio)
    assert ratio < 1 and x - n < runs
print(f"PASS first crossing for odd n < 2^20: max (C_tau/2^tau)/m = {float(worst):.4f}")
