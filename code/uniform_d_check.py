"""Uniform statements for T_d(n) = n/2 (n even), (3n+d)/2 (n odd), d odd.

U0 growth: |T_d(y)| + |d| <= (3/2)(|y| + |d|) for every real y.
U1 height agreement: in an integer orbit before it repeats, if the parity windows at i < j agree for L symbols,
   then x_i = x_j mod 2^L, hence 2^L <= |x_i - x_j|.
U2 repetition: if the parity vector of an integer x agrees with V^infinity for L symbols and x != x_per(V), then
   L <= |V| + max(0, S_V - m_V) + log2(|x| + |d| |V|) + 1, where x_per(V) = d C_V / (2^|V| - 3^o(V)).
Orbits that enter a cycle are cut before the first repeated value.
"""
import math, random

LAM = math.log2(3)


def T(n, d):
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def orbit(n, d, cap=400):
    seen, out = set(), []
    while n not in seen and len(out) < cap:
        seen.add(n); out.append(n); n = T(n, d)
    return out


def u0():
    random.seed(4)
    for _ in range(100000):
        d = random.choice([-7, -5, -3, -1, 1, 3, 5, 7, 11])
        y = random.uniform(-1e6, 1e6)
        for z in (y / 2, (3 * y + d) / 2):
            assert abs(z) + abs(d) <= 1.5 * (abs(y) + abs(d)) + 1e-9
    print("PASS U0 growth bound for d in {-7,...,11}")


def u1_u2():
    cnt1 = cnt2 = 0
    for d in (-5, -3, -1, 1, 5, 7):
        for n in range(1, 3000):
            orb = orbit(n, d)
            s = [v & 1 for v in orb]
            m = len(orb)
            for i in range(m):
                for j in range(i + 1, min(m, i + 40)):
                    L = 0
                    while j + L < m and s[i + L] == s[j + L]:
                        L += 1
                    if j + L >= m:
                        continue
                    assert (orb[i] - orb[j]) % (1 << L) == 0 and (1 << L) <= abs(orb[i] - orb[j])
                    cnt1 += 1
            for v in range(1, min(30, m)):
                V = s[:v]
                L = v
                while L < m and s[L] == V[L % v]:
                    L += 1
                if L >= m:
                    continue
                o, C, Smin = 0, 0, 0.0
                for i, p in enumerate(V):
                    if p:
                        Smin = min(Smin, LAM * o - i); C = 3 * C + (1 << i); o += 1
                D = (1 << v) - 3 ** o
                if D * n == d * C:
                    continue
                SV = LAM * o - v
                bound = v + max(0.0, SV - Smin) + math.log2(abs(n) + abs(d) * v) + 1
                assert L <= bound, (d, n, v, L, bound)
                cnt2 += 1
    print(f"PASS U1 on {cnt1} pairs and U2 on {cnt2} (n, V) cases for d in {{-5,-3,-1,1,5,7}}")


if __name__ == "__main__":
    u0(); u1_u2()
