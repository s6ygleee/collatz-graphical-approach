"""Lee, 'Graphical approach on Collatz Conjecture', Eq. (15)-(16), Table III:
X = 2^m (mu + 2^k l), Y = (2^{k-1}-1)/2^k + (3/2^k)(3/2)^m X must be a positive integer.
Claim: mu(k,m) = least residue of (1 - 2^{k-1}) * 3^{-(m+1)} mod 2^k, hence periodic in m with period
ord(3 mod 2^k) = 2^{k-2} (k >= 3)."""
table = {2: [1,3,1,3,1,3,1,3,1,3,1], 3: [7,5,7,5,7,5,7,5,7,5,7], 4: [3,1,11,9,3,1,11,9,3,1,11],
         5: [27,9,3,1,11,25,19,17,29,9,3], 6: [11,25,51,17,27,9,3,1,43,57,19],
         7: [107,121,83,113,123,41,99,33,11,89,115], 8: [43,185,147,99,187,233,163,225,75,25,179],
         9: [427,313,275,433,315,105,35,353,459,153,51], 10: [171,57,19,689,571,873,291,97,715,921,307]}
bad = []
for k, row in table.items():
    M = 1 << k
    for m, v in enumerate(row):
        mu = (1 - (1 << (k - 1))) * pow(3, -(m + 1), M) % M
        if mu != v:
            bad.append((k, m, v, mu))
        Y = ((1 << (k - 1)) - 1 + 3 ** (m + 1) * mu) // M
        assert ((1 << (k - 1)) - 1 + 3 ** (m + 1) * mu) % M == 0 and Y > 0
print("mismatches (k, m, table, formula):", bad if bad else "none")
for k in range(3, 11):
    M = 1 << k
    seq = [(1 - (1 << (k - 1))) * pow(3, -(m + 1), M) % M for m in range(3 * M)]
    per = next(p for p in range(1, M + 1) if all(seq[i] == seq[i + p] for i in range(2 * M)))
    print(f"k={k}: period of mu(k, .) = {per} (2^(k-2) = {1 << (k-2)})")
