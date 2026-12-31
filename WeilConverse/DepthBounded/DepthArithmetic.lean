module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the depth bounds (paper, Corollary B, Theorem C(ii), Corollaries 4.4 and 5.1)

The inequalities between depths used in the proofs of these results. The depths are real numbers
given by formulas: `M - 1/n` for the pairs of Theorem A, `2/n` for the pairs `R_b, R_{-b}`, and
`1/k` for the lower bound of Lemma 2.5(iii). Representations do not occur.

For odd `n`, `(n - 1) / 2` in `ℕ` is the `(n-1)/2` of the paper.
-/

@[expose] public section

namespace WeilConverse.DepthBounded

private theorem three_le_cast {n : ℕ} (hn : 3 ≤ n) : (3 : ℝ) ≤ n := by exact_mod_cast hn

private theorem three_le_cast_mul {n M : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ M) : (3 : ℝ) ≤ n * M := by
  exact_mod_cast (by nlinarith : 3 ≤ n * M)

/-! ### Corollary B -/

/-- Proof of Corollary B: `⌊n/2⌋ ≤ n - 2` for `n ≥ 3`. -/
theorem half_le_sub_two {n : ℕ} (hn : 3 ≤ n) : n / 2 ≤ n - 2 := by
  omega

/-- Proof of **Corollary B**, every `n ≥ 3`: if `C < n/(n-1)` then `C(1 - 1/n) < 1`. -/
theorem mul_one_sub_inv_lt_one {n : ℕ} (hn : 3 ≤ n) {C : ℝ} (hC : C < n / (n - 1)) :
    C * (1 - 1 / n) < 1 := by
  have h3 := three_le_cast hn
  rw [lt_div_iff₀ (by linarith)] at hC
  have e : C * (1 - 1 / n) = C * (n - 1) / n := by field_simp
  rwa [e, div_lt_one (by linarith)]

/-- Proof of **Corollary B**, odd `n`: if `C < n/(n-1)` and `1 ≤ k ≤ (n-1)/2`, then
`C · 2/n < 1/k`, so a twist of dimension `k` and depth at most `C · 2/n` has depth zero. -/
theorem mul_two_div_lt_one_div {n k : ℕ} (hn : 3 ≤ n) {C : ℝ} (hC : C < n / (n - 1))
    (hk : 1 ≤ k) (hkn : k ≤ (n - 1) / 2) : C * (2 / n) < 1 / k := by
  have h3 := three_le_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : (2 : ℝ) * k + 1 ≤ n := by exact_mod_cast (by omega : 2 * k + 1 ≤ n)
  rw [lt_div_iff₀ (by linarith)] at hC
  rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) hk']
  nlinarith

/-! ### Theorem C(ii) -/

/-- Proof of **Theorem C(ii)**: if `C < 1` there is an integer `M ≥ 2` with
`C(M - 1/2) < M - 1`; every integer `d ≤ C(M - 1/2)` is then at most `M - 2`. -/
theorem exists_mul_sub_half_lt {C : ℝ} (hC : C < 1) :
    ∃ M : ℕ, 2 ≤ M ∧ C * (M - 1 / 2) < M - 1 ∧
      ∀ d : ℤ, (d : ℝ) ≤ C * (M - 1 / 2) → d ≤ M - 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - C))
  rw [div_lt_iff₀ (by linarith)] at hN
  have key : C * (((N + 2 : ℕ) : ℝ) - 1 / 2) < ((N + 2 : ℕ) : ℝ) - 1 := by
    push_cast
    nlinarith
  refine ⟨N + 2, by omega, key, fun d hd => ?_⟩
  have h : (d : ℝ) < (((N + 2 : ℕ) : ℤ) - 1 : ℤ) := by
    push_cast at key hd ⊢
    linarith
  have := Int.cast_lt.1 h
  omega

/-! ### Corollary 4.4 -/

/-- Proof of **Corollary 4.4**: `2/(n-1) ≤ 1/k` for `1 ≤ k ≤ (n-1)/2`. -/
theorem two_div_sub_one_le_one_div {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ (n - 1) / 2) : (2 : ℝ) / (n - 1) ≤ 1 / k := by
  have h3 := three_le_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : (2 : ℝ) * k + 1 ≤ n := by exact_mod_cast (by omega : 2 * k + 1 ≤ n)
  rw [div_le_div_iff₀ (by linarith) hk']
  linarith

/-- Proof of **Corollary 4.4**: `2/(n-1) < 1/k` for `1 ≤ k < (n-1)/2`. -/
theorem two_div_sub_one_lt_one_div {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hkn : k < (n - 1) / 2) : (2 : ℝ) / (n - 1) < 1 / k := by
  have h3 := three_le_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : (2 : ℝ) * k + 1 < n := by exact_mod_cast (by omega : 2 * k + 1 < n)
  rw [div_lt_div_iff₀ (by linarith) hk']
  linarith

/-- Proposition 4.3(i) and Corollary 4.4: for odd `n` and `k = (n-1)/2`,
`1/k = 2/(n-1) = n/(n-1) · 2/n`. -/
theorem one_div_half_eq {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (1 : ℝ) / ((n - 1) / 2 : ℕ) = 2 / (n - 1) ∧
      (2 : ℝ) / (n - 1) = n / (n - 1) * (2 / n) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [show (2 * m + 1 - 1) / 2 = m by omega]
  push_cast
  constructor <;> field_simp
  ring

/-! ### Corollary 5.1 -/

/-- Proof of **Corollary 5.1(i)**: `C(M - 1/n) < M` if and only if `C < nM/(nM-1)`. -/
theorem mul_sub_inv_lt_iff {n M : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ M) (C : ℝ) :
    C * (M - 1 / n) < M ↔ C < n * M / (n * M - 1) := by
  have h3 := three_le_cast hn
  have h4 := three_le_cast_mul hn hM
  have e : C * ((M : ℝ) - 1 / n) = C * (n * M - 1) / n := by field_simp
  rw [lt_div_iff₀ (by linarith), e, div_lt_iff₀ (by linarith), mul_comm (M : ℝ)]

/-- Proof of **Corollary 5.1(ii)**: `C · 2/n < 2/(n-1)` if and only if `C < n/(n-1)`. -/
theorem mul_two_div_lt_iff {n : ℕ} (hn : 3 ≤ n) (C : ℝ) :
    C * (2 / n) < 2 / (n - 1) ↔ C < n / (n - 1) := by
  have h3 := three_le_cast hn
  rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by linarith), lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Proof of Corollary 5.1, last assertion: `nM/(nM-1) ≤ n/(n-1)`. -/
theorem mul_div_mul_sub_one_le {n M : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ M) :
    (n * M : ℝ) / (n * M - 1) ≤ n / (n - 1) := by
  have h3 := three_le_cast hn
  have h4 := three_le_cast_mul hn hM
  have h5 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Corollary 5.1, last assertion, for the pairs of Theorem A: the depth `M` of the separating
character is at most `n/(n-1) · (M - 1/n)`, and `M = ⌈M - 1/n⌉`. -/
theorem le_mul_sub_inv_and_ceil_eq {n M : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ M) :
    (M : ℝ) ≤ n / (n - 1) * (M - 1 / n) ∧ ⌈(M : ℝ) - 1 / n⌉ = M := by
  have h3 := three_le_cast hn
  have h4 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have e : (n : ℝ) / (n - 1) * (M - 1 / n) = (n * M - 1) / (n - 1) := by field_simp
  have h5 : (1 : ℝ) / n < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h6 : (0 : ℝ) < 1 / n := by positivity
  refine ⟨?_, ?_⟩
  · rw [e, le_div_iff₀ (by linarith)]
    linarith
  · rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith

/-- Corollary 5.1, last assertion, for the pairs `R_b, R_{-b}`: the depth `2/(n-1)` of the
separating twists is at most `1 = ⌈2/n⌉`. -/
theorem two_div_sub_one_le_one_and_ceil_eq {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) / (n - 1) ≤ 1 ∧ ⌈(2 : ℝ) / n⌉ = 1 := by
  have h3 := three_le_cast hn
  have h0 : (0 : ℝ) < 2 / n := by positivity
  have h1 : (2 : ℝ) / n ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  refine ⟨by rw [div_le_one (by linarith)]; linarith, ?_⟩
  rw [Int.ceil_eq_iff]
  push_cast
  exact ⟨by linarith, h1⟩

end WeilConverse.DepthBounded
