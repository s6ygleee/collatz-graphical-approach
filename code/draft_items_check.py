"""Checks for the items added from the graphical draft.
D1 digit structure: mu(k,m) = (3^{-(m+1)} mod 2^k) XOR 2^{k-1}  (graphical index k; v2/v3 index k' = k-1).
   Hence a_q(m) = bit (q-2) of the 2-adic integer 3^{-(m+1)} (independent of k) and b_k(m) = 1 - bit (k-1).
   Compared with the printed Table IV.
D2 predecessors of an odd number through one odd run: m = (3/2)^j (n+1) - 1 is an integer iff 2^j | n+1, and
   m is even iff j = v_2(n+1).
D3 trigonometric formula for v_2 at integers (as a limit): sum_{n=1}^{floor(log2 x)} sin(pi y)cos(pi y)cot(pi y/2^n)/2^n
   -> v_2(x) as y -> x; and the infinite series (Eq. 23 of the draft) does not converge at non-integers.
D4 record total stopping times (OEIS A006877) and their step counts (A006878) reproduce the two printed lists.
"""
import math
def mu(k, m):
    M = 1 << k
    return (1 - (1 << (k - 1))) * pow(3, -(m + 1), M) % M
def inv3(m, k):
    return pow(3, -(m + 1), 1 << k)
for k in range(2, 14):
    for m in range(64):
        assert mu(k, m) == inv3(m, k) ^ (1 << (k - 1))
table_a = {2: "1111", 3: "1010", 4: "0000", 5: "11001100", 6: "01111000", 7: "1101111100100000"}
table_b = {2: "0101", 3: "1111", 4: "0011", 5: "10000111", 6: "0010000011011111"}
for q, s in table_a.items():
    got = "".join(str((inv3(m, 20) >> (q - 2)) & 1) for m in range(len(s)))
    assert got == s, (q, got, s)
for k, s in table_b.items():
    got = "".join(str((mu(k, m) >> (k - 1)) & 1) for m in range(len(s)))
    assert got == s, (k, got, s)
print("PASS D1 digit structure of mu and Table IV (a_2..a_7, b_2..b_6)")
for n in range(1, 4000, 2):
    r = ((n + 1) & -(n + 1)).bit_length() - 1
    for j in range(0, 14):
        num = 3 ** j * (n + 1)
        integral = num % (1 << j) == 0
        assert integral == (j <= r)
        if integral:
            m = num // (1 << j) - 1
            assert (m % 2 == 0) == (j == r)
print("PASS D2 predecessor lemma for odd n < 4000")
def v2(x): return ((x) & -(x)).bit_length() - 1
for x in range(1, 300):
    y = x + 1e-9
    s = sum(math.sin(math.pi*y)*math.cos(math.pi*y)/math.tan(math.pi*y/2**n)/2**n for n in range(1, int(math.log2(x)) + 1)) if x > 1 else 0.0
    assert abs(s - v2(x)) < 1e-4, (x, s)
y = 2.3
partial = [sum(math.sin(math.pi*y)*math.cos(math.pi*y)*(math.tan(math.pi*y)+1/math.tan(math.pi*y/2**n))/2**n for n in range(1, N)) for N in (10, 20, 40)]
print("PASS D3 limit formula for v_2 at integers 1..299; non-integer partial sums at y=2.3:", [round(p, 3) for p in partial])
def steps(n):
    c = 0
    while n != 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1; c += 1
    return c
recs, best = [], -1
for n in range(1, 840000):
    s = steps(n)
    if s > best:
        best = s; recs.append((n, s))
printed1 = [1,2,3,6,7,9,18,25,27,54,73,97,129,171,231,313,327,649,703,871,1161,2223,2463,2919,3711,6171,10971,13255,17647,23529,26623,34239,35655,52527,77031,106239,142587,156159,216367,230631,410011,511935,626331,837799]
printed2 = [1,2,8,9,17,20,21,24,112,113,116,119,122,125,128,131,144,145,171,179,182,183,209,217,238,262,268,276,279,282,308,311,324,340,351,354,375,383,386,443,449,470,509,525,528,531,557,560,563,584,597,613,665,686]
assert [n for n, _ in recs] == printed1
assert [s + 1 for _, s in recs] == printed2[:len(recs)]
print(f"PASS D4 records n<840000 = printed list 1 ({len(recs)} values); printed list 2 = step counts + 1 (first {len(recs)} of {len(printed2)})")
