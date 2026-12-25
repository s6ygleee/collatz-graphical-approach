import Mathlib

/-!
# Collatz map: formal results of "Numerical approach on Collatz conjecture"

* `T` is the map `n / 2` for even `n`, `(3n+1)/2` for odd `n`.
* Reduction lemmas: `descent_implies_collatz`, `iterate_run`, `iterate_partial_run`, `no_uniform_descent_horizon`.
* One-block cycles (Lemma 5, Theorems 1 and 2): `one_block_cycle_trivial_of_le` (unconditional for block lengths
  `L ≤ 2500`) and `one_block_cycle_trivial` (all `L`, assuming `LinearFormBound`, the lower bound for
  `|p log 2 - L log 3|` with `L > 2500` that the paper derives from the continued fraction of `log₂ 3` and an explicit
  bound for linear forms in two logarithms).
* Residues (Propositions 2 and 3): `col2_integral_iff`, `top_digit_flip`, `three_pow_two_pow`, `orderOf_three`.
* Predecessors (Lemma 7): `pred_integral_iff`, `pred_odd_iff`.
* Minimal counterexamples (Section 3.2): `parity_agreement`, `inherit_descent`.
-/

namespace CollatzLee

/-- The map `n / 2` (even `n`), `(3n+1)/2` (odd `n`). -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

lemma T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by
  unfold T
  split_ifs with h <;> omega

lemma iterate_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ T^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

/-- Descent criterion: if every `n > 1` has an iterate below `n`, every `n ≥ 1` reaches `1`. -/
theorem descent_implies_collatz
    (hD : ∀ n, 1 < n → ∃ k, T^[k] n < n) :
    ∀ n, 1 ≤ n → ∃ k, T^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · obtain ⟨k, hk⟩ := hD n h1
      have hpos : 1 ≤ T^[k] n := iterate_pos hn k
      obtain ⟨j, hj⟩ := ih (T^[k] n) hk hpos
      refine ⟨j + k, ?_⟩
      rw [Function.iterate_add_apply]
      exact hj
    · exact ⟨0, by simp; omega⟩

/-- One odd step on `2^(r+1) * w - 1`. -/
lemma T_odd_step (r w : ℕ) (hw : 1 ≤ w) :
    T (2 ^ (r + 1) * w - 1) = 2 ^ r * (3 * w) - 1 := by
  have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2 : 2 ^ (r + 1) * w = 2 * (2 ^ r * w) := by ring
  have hx : 1 ≤ 2 ^ r * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold T
  rw [h2]
  have hodd : (2 * (2 ^ r * w) - 1) % 2 ≠ 0 := by omega
  rw [if_neg hodd]
  have : 2 ^ r * (3 * w) = 3 * (2 ^ r * w) := by ring
  rw [this]
  omega

/-- An odd run of length `r` starting at `2^r * w - 1` ends at `3^r * w - 1`. -/
theorem iterate_run (r : ℕ) : ∀ w : ℕ, 1 ≤ w → T^[r] (2 ^ r * w - 1) = 3 ^ r * w - 1 := by
  induction r with
  | zero => intro w _; simp
  | succ r ih =>
    intro w hw
    rw [Function.iterate_succ_apply, T_odd_step r w hw, ih (3 * w) (by omega)]
    congr 1
    ring

/-- Partial runs: after `j ≤ K` steps, `2^K * t - 1` is at `3^j * 2^(K-j) * t - 1`. -/
theorem iterate_partial_run (K t j : ℕ) (ht : 1 ≤ t) (hj : j ≤ K) :
    T^[j] (2 ^ K * t - 1) = 3 ^ j * (2 ^ (K - j) * t) - 1 := by
  have hK : K = j + (K - j) := by omega
  have h1 : 2 ^ K * t = 2 ^ j * (2 ^ (K - j) * t) := by
    rw [hK, pow_add]; simp only [Nat.add_sub_cancel_left]; ring
  rw [h1]
  exact iterate_run j (2 ^ (K - j) * t) (Nat.one_le_iff_ne_zero.mpr (by positivity))

/-- No fixed horizon: `2^K - 1` stays strictly above itself for `1 ≤ j ≤ K` steps. -/
theorem no_uniform_descent_horizon (K j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    2 ^ K - 1 < T^[j] (2 ^ K - 1) := by
  have h := iterate_partial_run K 1 j le_rfl hjK
  simp only [mul_one] at h
  rw [h]
  have hsplit : 2 ^ K = 2 ^ j * 2 ^ (K - j) := by
    rw [← pow_add]; congr 1; omega
  have hlt : 2 ^ j < 3 ^ j := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hq : 1 ≤ 2 ^ (K - j) := Nat.one_le_two_pow
  have : 2 ^ j * 2 ^ (K - j) < 3 ^ j * 2 ^ (K - j) := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hpos : 1 ≤ 2 ^ j * 2 ^ (K - j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

/-! ## One-block cycles -/

/-- The one-block cycle equation (Eq. (19)): `x + 1 = 2^L w` and `3^L w - 1 = 2^K x`
imply `x (2^(K+L) - 3^L) = 3^L - 2^L`. -/
theorem one_block_cycle_equation (x w : ℤ) (L K : ℕ)
    (h1 : x + 1 = 2 ^ L * w) (h2 : 3 ^ L * w - 1 = 2 ^ K * x) :
    x * (2 ^ (K + L) - 3 ^ L) = 3 ^ L - 2 ^ L := by
  rw [pow_add]
  linear_combination (-(2 : ℤ) ^ L) * h2 - (3 : ℤ) ^ L * h1

/-- Exact consequences of a one-block cycle through `x`. -/
theorem one_block_core {x w L K : ℕ} (hx : 1 ≤ x) (hK : 1 ≤ K)
    (h1 : x + 1 = 2 ^ L * w) (h2 : 3 ^ L * w = 2 ^ K * x + 1) :
    (3 : ℤ) ^ L < 2 ^ (K + L) ∧ (2 : ℤ) ^ K * 2 ^ L + 1 ≤ 3 ^ L + 2 ^ K ∧
      ((2 : ℤ) ^ (K + L) - 3 ^ L) * w = 2 ^ K - 1 := by
  have h1z : (x : ℤ) + 1 = 2 ^ L * w := by exact_mod_cast h1
  have h2z : (3 : ℤ) ^ L * w = 2 ^ K * x + 1 := by exact_mod_cast h2
  have hD : ((2 : ℤ) ^ (K + L) - 3 ^ L) * w = 2 ^ K - 1 := by
    rw [pow_add]; linear_combination (-(2 : ℤ) ^ K) * h1z - h2z
  have hw : (1 : ℤ) ≤ w := by
    have : w ≠ 0 := by rintro rfl; simp at h1
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hK2 : (2 : ℤ) ≤ 2 ^ K := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK
  have hDpos : (0 : ℤ) < 2 ^ (K + L) - 3 ^ L := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hDle : (2 : ℤ) ^ (K + L) - 3 ^ L ≤ 2 ^ K - 1 := by nlinarith
  refine ⟨by linarith, ?_, hD⟩
  rw [pow_add] at hDle
  linarith

/-- Integer form of the key inequality (Lemma 5) for one block length, with the least admissible `K`. -/
def keyCheck (L : ℕ) : Bool :=
  decide (3 ^ L + 2 ^ (Nat.log 2 (3 ^ L) + 1 - L) < 2 ^ (Nat.log 2 (3 ^ L) + 1 - L) * 2 ^ L + 1)

/-- Finite computation: the key inequality for `2 ≤ L ≤ 2500` (evaluated by `native_decide`). -/
theorem keyCheck_range : ∀ L ∈ Finset.Icc 2 2500, keyCheck L = true := by
  native_decide

theorem key_mono {L K0 K : ℕ} (hL : 1 ≤ L) (h0 : (3 : ℤ) ^ L + 2 ^ K0 < 2 ^ K0 * 2 ^ L + 1)
    (hle : K0 ≤ K) : (3 : ℤ) ^ L + 2 ^ K < 2 ^ K * 2 ^ L + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add]
  have ha : (1 : ℤ) ≤ 2 ^ K0 := one_le_pow₀ (by norm_num)
  have ht : (1 : ℤ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hB : (2 : ℤ) ≤ 2 ^ L := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
  nlinarith [mul_nonneg (sub_nonneg.2 ht)
    (mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ K0) (by linarith : (0 : ℤ) ≤ 2 ^ L - 1))]

/-- The key inequality for `2 ≤ L ≤ 2500` and every admissible `K`. -/
theorem key_small {L K : ℕ} (h2 : 2 ≤ L) (h2500 : L ≤ 2500) (hK : (3 : ℤ) ^ L < 2 ^ (K + L)) :
    (3 : ℤ) ^ L + 2 ^ K < 2 ^ K * 2 ^ L + 1 := by
  have hc := keyCheck_range L (Finset.mem_Icc.2 ⟨h2, h2500⟩)
  simp only [keyCheck, decide_eq_true_eq] at hc
  have hKn : 3 ^ L < 2 ^ (K + L) := by exact_mod_cast hK
  have hlog : Nat.log 2 (3 ^ L) < K + L := Nat.log_lt_of_lt_pow (by positivity) hKn
  have hle : Nat.log 2 (3 ^ L) + 1 - L ≤ K := by omega
  have hcz : (3 : ℤ) ^ L + 2 ^ (Nat.log 2 (3 ^ L) + 1 - L) <
      2 ^ (Nat.log 2 (3 ^ L) + 1 - L) * 2 ^ L + 1 := by exact_mod_cast hc
  exact key_mono (by omega) hcz hle

/-- Lower bound for the linear form `p log 2 - L log 3` for block lengths `L > 2500`. The paper derives it from
the continued fraction of `log₂ 3` (best approximation, `L < 171928773`) and Gouillon's explicit bound for linear
forms in two logarithms (`L ≥ 58359589`). It is not formalized here and is used as an explicit hypothesis. -/
def LinearFormBound : Prop :=
  ∀ L p : ℕ, 2500 < L → 4 * Real.log 2 / 2 ^ L ≤ |(p : ℝ) * Real.log 2 - L * Real.log 3|

/-- The key inequality for `L > 2500`, from `LinearFormBound`. -/
theorem key_large (hLF : LinearFormBound) {L K : ℕ} (hL : 2500 < L)
    (hK : (3 : ℤ) ^ L < 2 ^ (K + L)) : (3 : ℤ) ^ L + 2 ^ K < 2 ^ K * 2 ^ L + 1 := by
  by_contra hcon
  push Not at hcon
  have hKr : (3 : ℝ) ^ L < 2 ^ K * 2 ^ L := by
    have : ((3 : ℤ) ^ L : ℝ) < ((2 : ℤ) ^ (K + L) : ℝ) := by exact_mod_cast hK
    simpa [pow_add] using this
  have hconr : (2 : ℝ) ^ K * 2 ^ L + 1 ≤ 3 ^ L + 2 ^ K := by exact_mod_cast hcon
  have hC : (0 : ℝ) < 3 ^ L := by positivity
  have hA : (0 : ℝ) < 2 ^ K := by positivity
  have hBpos : (0 : ℝ) < 2 ^ L := by positivity
  have hB2 : (2 : ℝ) ≤ 2 ^ L := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
  have hratio : 1 < 2 ^ K * 2 ^ L / (3 : ℝ) ^ L := by
    rw [lt_div_iff₀ hC]; linarith
  have hlog_le : Real.log (2 ^ K * 2 ^ L / (3 : ℝ) ^ L) ≤ 2 ^ K * 2 ^ L / (3 : ℝ) ^ L - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have h1 : 2 ^ K * 2 ^ L / (3 : ℝ) ^ L - 1 < 2 ^ K / (3 : ℝ) ^ L := by
    rw [div_sub_one hC.ne', div_lt_div_iff_of_pos_right hC]; linarith
  have h2 : (2 : ℝ) ^ K / 3 ^ L < 2 / 2 ^ L := by
    rw [div_lt_div_iff₀ hC hBpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hB2) hA.le]
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h3 : (2 : ℝ) / 2 ^ L < 4 * Real.log 2 / 2 ^ L := by
    apply div_lt_div_of_pos_right _ hBpos; linarith
  have hlogeq : Real.log (2 ^ K * 2 ^ L / (3 : ℝ) ^ L) =
      ((K + L : ℕ) : ℝ) * Real.log 2 - (L : ℝ) * Real.log 3 := by
    rw [Real.log_div (by positivity) hC.ne', Real.log_mul hA.ne' hBpos.ne', Real.log_pow,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hpos : 0 < Real.log (2 ^ K * 2 ^ L / (3 : ℝ) ^ L) := Real.log_pos hratio
  have hbound := hLF L (K + L) hL
  rw [← hlogeq, abs_of_pos hpos] at hbound
  linarith

/-- Theorems 1 and 2, unconditional part: a positive cycle made of one block of `L ≤ 2500` odd steps followed by
`K ≥ 1` even steps through the odd number `x` (so `x + 1 = 2^L w` and `3^L w = 2^K x + 1`) is the cycle `1 → 2 → 1`. -/
theorem one_block_cycle_trivial_of_le {x w L K : ℕ} (hx : 1 ≤ x) (hL : 1 ≤ L) (hL2500 : L ≤ 2500)
    (hK : 1 ≤ K) (h1 : x + 1 = 2 ^ L * w) (h2 : 3 ^ L * w = 2 ^ K * x + 1) :
    x = 1 ∧ L = 1 ∧ K = 1 := by
  obtain ⟨hlt, hle, hD⟩ := one_block_core hx hK h1 h2
  rcases Nat.lt_or_ge L 2 with hL1 | hL2
  · have hL1' : L = 1 := by omega
    subst hL1'
    have hK2 : (2 : ℤ) ^ K ≤ 2 := by norm_num at hle; linarith
    have hK1 : K = 1 := by
      by_contra hne
      have h4 : (4 : ℤ) ≤ 2 ^ K := by
        calc (4 : ℤ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    subst hK1
    have hw : (w : ℤ) = 1 := by norm_num at hD; linarith
    have hw' : w = 1 := by exact_mod_cast hw
    subst hw'
    refine ⟨by omega, rfl, rfl⟩
  · exfalso
    have := key_small hL2 hL2500 hlt
    linarith

/-- Theorems 1 and 2: under `LinearFormBound`, the only positive one-block cycle is `1 → 2 → 1`. -/
theorem one_block_cycle_trivial (hLF : LinearFormBound) {x w L K : ℕ} (hx : 1 ≤ x) (hL : 1 ≤ L)
    (hK : 1 ≤ K) (h1 : x + 1 = 2 ^ L * w) (h2 : 3 ^ L * w = 2 ^ K * x + 1) :
    x = 1 ∧ L = 1 ∧ K = 1 := by
  rcases Nat.lt_or_ge 2500 L with hbig | hsmall
  · exfalso
    obtain ⟨hlt, hle, -⟩ := one_block_core hx hK h1 h2
    have := key_large hLF hbig hlt
    linarith
  · exact one_block_cycle_trivial_of_le hx hL hsmall hK h1 h2

/-! ## Residues of one step of `Col₂` -/

/-- Proposition 2 (integrality): `Col₂(X)` with `X = 2^m y` is an integer iff `3^(m+1) y ≡ 1 - 2^k (mod 2^(k+1))`. -/
theorem col2_integral_iff (k m : ℕ) (y : ℤ) :
    (2 : ℤ) ^ (k + 1) ∣ 2 ^ k - 1 + 3 ^ (m + 1) * y ↔ 3 ^ (m + 1) * y ≡ 1 - 2 ^ k [ZMOD 2 ^ (k + 1)] := by
  rw [Int.modEq_iff_dvd]
  have e : (1 - 2 ^ k : ℤ) - 3 ^ (m + 1) * y = -(2 ^ k - 1 + 3 ^ (m + 1) * y) := by ring
  rw [e, dvd_neg]

/-- Proposition 3 (top digit): for odd `u`, `(1 - 2^k) u ≡ u + 2^k (mod 2^(k+1))`. -/
theorem top_digit_flip (k : ℕ) (u : ℤ) (hu : Odd u) : (1 - 2 ^ k) * u ≡ u + 2 ^ k [ZMOD 2 ^ (k + 1)] := by
  obtain ⟨t, rfl⟩ := hu
  rw [Int.modEq_iff_dvd]
  exact ⟨t + 1, by ring⟩

/-- `3^(2^(j+1)) = 1 + 2^(j+3) t` with `t` odd. -/
theorem three_pow_two_pow (j : ℕ) : ∃ t : ℤ, Odd t ∧ (3 : ℤ) ^ (2 ^ (j + 1)) = 1 + 2 ^ (j + 3) * t := by
  induction j with
  | zero => exact ⟨1, odd_one, by norm_num⟩
  | succ j ih =>
    obtain ⟨t, ht, h⟩ := ih
    refine ⟨t + 2 ^ (j + 2) * t ^ 2, ht.add_even ((Int.even_pow.2 ⟨even_two, by omega⟩).mul_right _), ?_⟩
    rw [pow_succ 2 (j + 1), pow_mul, h]
    ring

theorem three_pow_mod (k : ℕ) (hk : 2 ≤ k) : (2 : ℤ) ^ (k + 1) ∣ 3 ^ (2 ^ (k - 1)) - 1 := by
  obtain ⟨t, -, h⟩ := three_pow_two_pow (k - 2)
  have e1 : k - 2 + 1 = k - 1 := by omega
  have e2 : k - 2 + 3 = k + 1 := by omega
  rw [e1, e2] at h
  exact ⟨t, by rw [h]; ring⟩

theorem three_pow_not_mod (k : ℕ) (hk : 3 ≤ k) : ¬ (2 : ℤ) ^ (k + 1) ∣ 3 ^ (2 ^ (k - 2)) - 1 := by
  obtain ⟨t, ht, h⟩ := three_pow_two_pow (k - 3)
  have e1 : k - 3 + 1 = k - 2 := by omega
  have e2 : k - 3 + 3 = k := by omega
  rw [e1, e2] at h
  rw [h]
  intro hd
  have h2 : (2 : ℤ) ^ k * 2 ∣ 2 ^ k * t := by
    have e3 : (1 + 2 ^ k * t - 1 : ℤ) = 2 ^ k * t := by ring
    rw [e3, pow_succ] at hd; exact hd
  have h3 : (2 : ℤ) ∣ t := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ k ≠ 0)).1 h2
  exact (Int.not_even_iff_odd.2 ht) (even_iff_two_dvd.2 h3)

/-- Proposition 2 (period): the multiplicative order of `3` modulo `2^(k+1)` is `2^(k-1)` for `k ≥ 3`. -/
theorem orderOf_three (k : ℕ) (hk : 3 ≤ k) : orderOf (3 : ZMod (2 ^ (k + 1))) = 2 ^ (k - 1) := by
  haveI : NeZero (2 ^ (k + 1)) := ⟨by positivity⟩
  have hcast : ∀ e : ℕ, ((3 : ZMod (2 ^ (k + 1))) ^ e = 1 ↔ (2 : ℤ) ^ (k + 1) ∣ 3 ^ e - 1) := by
    intro e
    rw [← sub_eq_zero]
    have h : ((3 : ZMod (2 ^ (k + 1))) ^ e - 1) = (((3 : ℤ) ^ e - 1 : ℤ) : ZMod (2 ^ (k + 1))) := by
      norm_num
    rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]
  have e : k - 1 = (k - 2) + 1 := by omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [e]
  apply orderOf_eq_prime_pow
  · rw [hcast]; exact three_pow_not_mod k hk
  · rw [hcast, ← e]; exact three_pow_mod k (by omega)

/-! ## Predecessors (Lemma 7) -/

/-- `3^j (n+1) / 2^j` is an integer iff `2^j ∣ n + 1`. -/
theorem pred_integral_iff (n j : ℕ) : 2 ^ j ∣ 3 ^ j * (n + 1) ↔ 2 ^ j ∣ n + 1 :=
  (Nat.Coprime.pow j j (by norm_num : Nat.Coprime 2 3)).dvd_mul_left

/-- If `2^j ∣ n + 1`, then `m + 1 = 3^j (n+1) / 2^j` is odd (`m` even) iff `2^(j+1) ∤ n + 1`, i.e. iff `j = ν₂(n+1)`. -/
theorem pred_odd_iff (n j : ℕ) (h : 2 ^ j ∣ n + 1) :
    Odd (3 ^ j * (n + 1) / 2 ^ j) ↔ ¬ 2 ^ (j + 1) ∣ n + 1 := by
  obtain ⟨q, hq⟩ := h
  rw [hq, show 3 ^ j * (2 ^ j * q) = 2 ^ j * (3 ^ j * q) by ring,
    Nat.mul_div_cancel_left _ (by positivity), pow_succ, Nat.mul_dvd_mul_iff_left (by positivity),
    Nat.odd_mul]
  have h3 : Odd (3 ^ j) := Odd.pow (by decide)
  simp [h3, Nat.odd_iff, Nat.two_dvd_ne_zero]

/-! ## Minimal counterexamples (Section 3.2) -/

lemma two_mul_T (n : ℕ) : 2 * T n = if n % 2 = 0 then n else 3 * n + 1 := by
  unfold T; split_ifs with h <;> omega

/-- Terras-type agreement: if `a ≡ b (mod 2^k)`, then for `j ≤ k` the iterates stay congruent modulo `2^(k-j)`,
`2^j (T^j a - T^j b) = 3^o (a - b)` for the number `o` of odd steps, and `3^o a ≤ 2^j T^j a`, `3^o b ≤ 2^j T^j b`. -/
theorem parity_agreement (a b k : ℕ) (hab : (2 : ℤ) ^ k ∣ (a : ℤ) - b) :
    ∀ j ≤ k, ∃ o : ℕ, (2 : ℤ) ^ (k - j) ∣ ((T^[j] a : ℕ) : ℤ) - (T^[j] b : ℕ) ∧
      (2 : ℤ) ^ j * (((T^[j] a : ℕ) : ℤ) - (T^[j] b : ℕ)) = 3 ^ o * ((a : ℤ) - b) ∧
      3 ^ o * a ≤ 2 ^ j * T^[j] a ∧ 3 ^ o * b ≤ 2 ^ j * T^[j] b := by
  intro j
  induction j with
  | zero => intro _; exact ⟨0, by simpa using hab, by simp, by simp, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨o, hdvd, heq, hA, hB⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize hx : T^[j] a = x at hdvd heq hA hB
    generalize hy : T^[j] b = y at hdvd heq hA hB
    have hk : k - j = (k - (j + 1)) + 1 := by omega
    rw [hk, pow_succ] at hdvd
    have h2 : (2 : ℤ) ∣ (x : ℤ) - y := dvd_trans (dvd_mul_left 2 _) hdvd
    have hpar : x % 2 = y % 2 := by omega
    have hTx := two_mul_T x
    have hTy := two_mul_T y
    by_cases hev : x % 2 = 0
    · have hev' : y % 2 = 0 := by omega
      rw [if_pos hev] at hTx
      rw [if_pos hev'] at hTy
      have hxz : (x : ℤ) = 2 * (T x : ℤ) := by exact_mod_cast hTx.symm
      have hyz : (y : ℤ) = 2 * (T y : ℤ) := by exact_mod_cast hTy.symm
      have e : (x : ℤ) - y = ((T x : ℤ) - T y) * 2 := by rw [hxz, hyz]; ring
      refine ⟨o, ?_, ?_, ?_, ?_⟩
      · rw [e] at hdvd
        exact (mul_dvd_mul_iff_right (two_ne_zero : (2 : ℤ) ≠ 0)).1 hdvd
      · rw [pow_succ, ← heq, e]; ring
      · have h' : 2 ^ (j + 1) * T x = 2 ^ j * x := by rw [pow_succ, mul_assoc, hTx]
        calc 3 ^ o * a ≤ 2 ^ j * x := hA
          _ = 2 ^ (j + 1) * T x := h'.symm
      · have h' : 2 ^ (j + 1) * T y = 2 ^ j * y := by rw [pow_succ, mul_assoc, hTy]
        calc 3 ^ o * b ≤ 2 ^ j * y := hB
          _ = 2 ^ (j + 1) * T y := h'.symm
    · have hodd' : ¬ y % 2 = 0 := by omega
      rw [if_neg hev] at hTx
      rw [if_neg hodd'] at hTy
      have hxz : (2 : ℤ) * (T x : ℤ) = 3 * x + 1 := by exact_mod_cast hTx
      have hyz : (2 : ℤ) * (T y : ℤ) = 3 * y + 1 := by exact_mod_cast hTy
      have e : ((T x : ℤ) - T y) * 2 = 3 * ((x : ℤ) - y) := by linear_combination hxz - hyz
      refine ⟨o + 1, ?_, ?_, ?_, ?_⟩
      · have h3 : (2 : ℤ) ^ (k - (j + 1)) * 2 ∣ ((T x : ℤ) - T y) * 2 := by
          rw [e]; exact dvd_mul_of_dvd_right hdvd 3
        exact (mul_dvd_mul_iff_right (two_ne_zero : (2 : ℤ) ≠ 0)).1 h3
      · rw [pow_succ, pow_succ (3 : ℤ)]
        linear_combination (2 : ℤ) ^ j * e + 3 * heq
      · have h' : 2 ^ (j + 1) * T x = 2 ^ j * (3 * x + 1) := by rw [pow_succ, mul_assoc, hTx]
        have hp : 0 ≤ 2 ^ j := Nat.zero_le _
        calc 3 ^ (o + 1) * a = 3 * (3 ^ o * a) := by ring
          _ ≤ 3 * (2 ^ j * x) := Nat.mul_le_mul_left 3 hA
          _ ≤ 2 ^ j * (3 * x + 1) := by nlinarith
          _ = 2 ^ (j + 1) * T x := h'.symm
      · have h' : 2 ^ (j + 1) * T y = 2 ^ j * (3 * y + 1) := by rw [pow_succ, mul_assoc, hTy]
        have hp : 0 ≤ 2 ^ j := Nat.zero_le _
        calc 3 ^ (o + 1) * b = 3 * (3 ^ o * b) := by ring
          _ ≤ 3 * (2 ^ j * y) := Nat.mul_le_mul_left 3 hB
          _ ≤ 2 ^ j * (3 * y + 1) := by nlinarith
          _ = 2 ^ (j + 1) * T y := h'.symm

/-- Lemma 5 of Section 3.2: if `N ≡ b (mod 2^k)`, `0 < b < N` and `T^s b < b` for some `s ≤ k`,
then `T^s N < N`. -/
theorem inherit_descent (N b k s : ℕ) (hb : 0 < b) (hbN : b < N) (hcong : (2 : ℤ) ^ k ∣ (N : ℤ) - b)
    (hs : s ≤ k) (hdesc : T^[s] b < b) : T^[s] N < N := by
  obtain ⟨o, -, heq, -, hB⟩ := parity_agreement N b k hcong s hs
  have h1 : 3 ^ o < 2 ^ s := by
    have : 3 ^ o * b < 2 ^ s * b :=
      lt_of_le_of_lt hB (Nat.mul_lt_mul_of_pos_left hdesc (by positivity))
    exact lt_of_mul_lt_mul_right this (Nat.zero_le b)
  have h1z : (3 : ℤ) ^ o < 2 ^ s := by exact_mod_cast h1
  have hNb : (0 : ℤ) < (N : ℤ) - b := by omega
  have hdz : ((T^[s] b : ℕ) : ℤ) < b := by exact_mod_cast hdesc
  have hpos : (0 : ℤ) < 2 ^ s := by positivity
  have key : (2 : ℤ) ^ s * (T^[s] N : ℕ) < 2 ^ s * N := by
    nlinarith [mul_lt_mul_of_pos_right h1z hNb, mul_lt_mul_of_pos_left hdz hpos]
  have := lt_of_mul_lt_mul_left key hpos.le
  exact_mod_cast this

end CollatzLee

#print axioms CollatzLee.one_block_cycle_trivial
#print axioms CollatzLee.one_block_cycle_trivial_of_le
#print axioms CollatzLee.orderOf_three
#print axioms CollatzLee.inherit_descent
#print axioms CollatzLee.pred_odd_iff
