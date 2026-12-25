import Mathlib

/-!
# Collatz map: reduction lemmas and the one-block cycle equation

Companion formalization for the paper "Graphical Approach on the Collatz Conjecture".

* `T` is the map `n / 2` for even `n`, `(3n+1)/2` for odd `n`.
* `descent_implies_collatz`: if every `n > 1` has an iterate below `n`, every `n ≥ 1` reaches `1`.
* `iterate_run`: `T^[r] (2^r * w - 1) = 3^r * w - 1` for `w ≥ 1`.
* `iterate_partial_run`: partial odd runs.
* `no_uniform_descent_horizon`: `2^K - 1` stays above itself for `1 ≤ j ≤ K` steps.
* `one_block_cycle_equation`: the equation of a cycle with one block of odd steps.
-/

namespace CollatzLee

/-- Shortcut Collatz map. -/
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

/-- One-block cycle equation: if `x + 1 = 2^L * w` (so `L` odd steps lead to `3^L * w - 1`) and
`K` halvings return to `x`, then `x * (2^(K+L) - 3^L) = 3^L - 2^L`. -/
theorem one_block_cycle_equation (x w : ℤ) (L K : ℕ)
    (h1 : x + 1 = 2 ^ L * w) (h2 : 3 ^ L * w - 1 = 2 ^ K * x) :
    x * (2 ^ (K + L) - 3 ^ L) = 3 ^ L - 2 ^ L := by
  rw [pow_add]
  linear_combination (-(2 : ℤ) ^ L) * h2 - (3 : ℤ) ^ L * h1

end CollatzLee
