module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Tactic.NormNum
public import WeilConverse.DepthBounded.DepthArithmetic
public import WeilConverse.DepthBounded.NormPolynomial
public import WeilConverse.DepthBounded.QuadraticCharacter
public import WeilConverse.DepthBounded.SeparatingTwist

/-!
# Sanity tests

Small cases and evaluations that check the definitions of this library. No test uses a theorem
whose proof is still open.
-/

public section

namespace WeilConverse.Tests

open DepthBounded Polynomial

/-! ## Depth-bounded paper -/

section UnitFiltration

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem addValuation_three : Padic.addValuation (3 : ℚ_[3]) = ((1 : ℤ) : WithTop ℤ) := by
  rw [Padic.addValuation.apply (by norm_num)]
  exact congrArg _ (Padic.valuation_p (p := 3))

/-- In `ℚ_3`, `4 = 1 + 3` lies in `U^1`. -/
example : Units.mk0 (4 : ℚ_[3]) (by norm_num) ∈ unitFiltration Padic.addValuation 1 := by
  rw [mem_unitFiltration_of_pos one_pos, Units.val_mk0, show (4 : ℚ_[3]) - 1 = 3 by norm_num,
    addValuation_three]
  rfl

/-- In `ℚ_3`, `4 = 1 + 3` does not lie in `U^2`. -/
example : Units.mk0 (4 : ℚ_[3]) (by norm_num) ∉ unitFiltration Padic.addValuation 2 := by
  rw [mem_unitFiltration_of_pos two_pos, Units.val_mk0, show (4 : ℚ_[3]) - 1 = 3 by norm_num,
    addValuation_three, WithTop.coe_le_coe]
  norm_num

/-- In `ℚ_3`, `3` is not in `U^0 = 𝒪^×`. -/
example : Units.mk0 (3 : ℚ_[3]) (by norm_num) ∉ unitFiltration Padic.addValuation 0 := by
  rw [mem_unitFiltration_zero, Units.val_mk0, addValuation_three, ← WithTop.coe_zero,
    WithTop.coe_inj]
  norm_num

end UnitFiltration

section NormPolynomial

/-- For `K = F` the norm polynomial is `X + b`, as in the proof of Theorem C. -/
example {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (b : F) :
    normPoly F Ω b = X + C (algebraMap F Ω b) := by
  have h (ι : F →ₐ[F] Ω) : ι = Algebra.ofId F Ω := Subsingleton.elim _ _
  rw [normPoly, Fintype.prod_eq_single (Algebra.ofId F Ω) fun ι hι => absurd (h ι) hι]
  rfl

/-- For `b = 0` and `K = F` the norm polynomial is `X`. -/
example : normPoly ℚ ℂ (0 : ℚ) = X := by
  have h (ι : ℚ →ₐ[ℚ] ℂ) : ι = Algebra.ofId ℚ ℂ := Subsingleton.elim _ _
  rw [normPoly, Fintype.prod_eq_single (Algebra.ofId ℚ ℂ) fun ι hι => absurd (h ι) hι]
  simp

/-- The estimate `n(1 - jM) + j(nM - 1) = n - j` in the proof of Lemma 3.3. -/
example (n j M : ℤ) : n * (1 - j * M) + j * (n * M - 1) = n - j := by ring

end NormPolynomial

section Characters

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `φ(1, 1) = 2 + 3(1 - 1/2) = 0` in `𝔽_7`, for `n = 3` and `b = 2`. -/
example : phi 3 (2 : ZMod 7) 1 1 = 0 := by
  have h : (1 : ZMod 7) / 2 = 4 := by rw [div_eq_iff (by decide)]; decide
  rw [phi, one_pow, h]
  decide

/-- For `K = F`, `ξ_b(1 + xt + yt²) = λ(bx + n(y - x²/2))`. -/
example {k : Type*} [Field k] (lam : AddChar k ℂ) (n : ℕ) (b x y : k) :
    xi lam n b x y = lam (b * x + n * (y - x ^ 2 / 2)) := by
  simp [xi, traceChar, phi]

/-- For the trivial character the quadratic sum counts the residue field. -/
example (b : ZMod 7) : quadSum (ZMod 7) (1 : AddChar (ZMod 7) ℂ) 3 b = 7 := by
  simp [quadSum, traceChar]

/-- The congruence modulo `t³` for integers: `t = 2`, `(x, y) = (1, 3)`, `(x', y') = (5, 7)`. -/
example : (2 : ℤ) ^ 3 ∣ (1 + 1 * 2 + 3 * 2 ^ 2) * (1 + 5 * 2 + 7 * 2 ^ 2)
    - (1 + (1 + 5) * 2 + (3 + 7 + 1 * 5) * 2 ^ 2) := by
  decide

end Characters

section SeparatingTwist

/-- The Vieta identity for `X² - 4 = (X - 2)(X + 2)` and `c = 3`. -/
example : ((1 : ℚ) + 3 * 2) * (1 + 3 * (-2)) = 1 - (-3) ^ 2 * 4 := by norm_num

/-- For `n = 3`, `k = 1`, the quotient of Proposition 4.3(ii) is `λ(-2b v̄/w̄)`. -/
example {κ : Type*} [Field κ] (lam : AddChar κ ℂ) (b v w : κ) :
    sepQuotient lam 1 b v w = lam (-(2 * b * v / w)) := by
  simp [sepQuotient, div_eq_mul_inv]

end SeparatingTwist

section Arithmetic

/-- For `(n, M) = (3, 1)` the constant `nM/(nM-1)` of Corollary 5.1 is `3/2`. -/
example : ((3 : ℕ) * (1 : ℕ) : ℝ) / ((3 : ℕ) * (1 : ℕ) - 1) = 3 / 2 := by norm_num

/-- For `n = 5`, `k = 2`: `1/k = 2/(n-1) = n/(n-1) · 2/n = 1/2`. -/
example : (2 : ℝ) / ((5 : ℕ) - 1) = 1 / (2 : ℕ) ∧
    ((5 : ℕ) : ℝ) / ((5 : ℕ) - 1) * (2 / (5 : ℕ)) = 1 / 2 := by norm_num

/-- In Theorem C(ii) with `C = 9/10`, `M = 6` works and `M = 5` does not. -/
example : (9 / 10 : ℝ) * ((6 : ℕ) - 1 / 2) < (6 : ℕ) - 1 ∧
    ¬ (9 / 10 : ℝ) * ((5 : ℕ) - 1 / 2) < (5 : ℕ) - 1 := by norm_num

end Arithmetic

end WeilConverse.Tests
