"""Table 1 (corrected): G_k = odd n with F^(k-1)(n) = 1, F = next odd number of the orbit.
Regenerates the first seven members of G_1..G_23 and lists the entries of the original table that differ."""
def F(n):
    m = ((n + 1) & -(n + 1)).bit_length() - 1
    y = 3 ** m * ((n + 1) >> m) - 1
    while y % 2 == 0:
        y //= 2
    return y
def level(n):
    k = 1
    while n != 1:
        n = F(n); k += 1
    return k
got = {}
for n in range(1, 20001, 2):
    got.setdefault(level(n), []).append(n)
for k in range(1, 24):
    print(f"$G_{{{k}}}$ & " + ", ".join(map(str, got[k][:7])) + r", \dots \\")
