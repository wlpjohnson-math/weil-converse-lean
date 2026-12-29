module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Norm.Basic

/-!
# The explicit separating twists (paper, Proposition 4.3)

Two finite ingredients of Proposition 4.3.

* The norm computation in the proof of (ii). There `L = E(ϖ_K)`, the minimal polynomial of
  `ϖ_K` over `E` is `X^k - vϖ`, and `ϖ = t^{2k+1}`. Here `L/E` is any field extension generated
  by an element with minimal polynomial `X^k - a`.
* Part (iii): the value `λ((-1)^k 2b v̄ w̄^{-k})` is not `1` for some `v̄`, and for all `v̄, w̄`
  when the residue field has prime order.
-/

@[expose] public section

open Polynomial IntermediateField

namespace WeilConverse.DepthBounded

section Norm

variable {E L : Type*} [Field E] [Field L] [Algebra E L]

/-- The Vieta identity in the proof of Proposition 4.3(ii): if `ϖ_1, …, ϖ_k` are the roots of
`X^k - a`, then `∏_i (1 + c ϖ_i) = 1 - (-c)^k a`. In the paper `a = vϖ`. -/
theorem prod_one_add_mul_aroots (Ω : Type*) [Field Ω] [Algebra E Ω] [IsAlgClosed Ω] {k : ℕ}
    (hk : 0 < k) (a c : E) :
    (((X ^ k - C a : E[X]).aroots Ω).map fun x => 1 + algebraMap E Ω c * x).prod =
      algebraMap E Ω (1 - (-c) ^ k * a) := by
  sorry

/-- Proof of Proposition 4.3(ii): `Nm_{L/E}(ϖ_K) = (-1)^{k+1} a`. In the paper `a = vϖ`. -/
theorem norm_eq_neg_one_pow_mul {k : ℕ} (hk : 0 < k) {a : E} {ϖK : L}
    (hmin : minpoly E ϖK = X ^ k - C a) (hgen : E⟮ϖK⟯ = ⊤) :
    Algebra.norm E ϖK = (-1) ^ (k + 1) * a := by
  sorry

/-- Proof of Proposition 4.3(ii): `Nm_{L/E}(1 + c ϖ_K) = 1 - (-c)^k a`. In the paper
`a = vϖ`. -/
theorem norm_one_add_mul {k : ℕ} (hk : 0 < k) {a : E} {ϖK : L}
    (hmin : minpoly E ϖK = X ^ k - C a) (hgen : E⟮ϖK⟯ = ⊤) (c : E) :
    Algebra.norm E (1 + algebraMap E L c * ϖK) = 1 - (-c) ^ k * a := by
  sorry

/-- Proof of Proposition 4.3(ii): the norm of the leading element `C = w ϖ_K^{-1} + t^{-2}`, where
`ϖ_K^k = vϖ` and `ϖ = t^{2k+1}`, is
`w^k ((-1)^{k+1} vϖ)^{-1} (1 - (-1)^k v w^{-k} t)`. -/
theorem norm_leadingElement {k : ℕ} (hk : 0 < k) {v w t : E} (hv : v ≠ 0) (hw : w ≠ 0)
    (ht : t ≠ 0) {ϖK : L} (hmin : minpoly E ϖK = X ^ k - C (v * t ^ (2 * k + 1)))
    (hgen : E⟮ϖK⟯ = ⊤) :
    Algebra.norm E (algebraMap E L w * ϖK⁻¹ + algebraMap E L (t ^ 2)⁻¹) =
      w ^ k * ((-1) ^ (k + 1) * (v * t ^ (2 * k + 1)))⁻¹ *
        (1 - (-1) ^ k * v * (w ^ k)⁻¹ * t) := by
  sorry

end Norm

section Nontriviality

variable {κ : Type*} [Field κ]

/-- The value `λ((-1)^k 2b v̄ w̄^{-k})` of the quotient of local constants in
Proposition 4.3(ii), for `b, v̄, w̄` in the residue field `κ`. -/
noncomputable def sepQuotient (lam : AddChar κ ℂ) (k : ℕ) (b v w : κ) : ℂ :=
  lam ((-1) ^ k * (2 * b) * v * (w ^ k)⁻¹)

/-- **Proposition 4.3(iii)**, first assertion: for every `w̄ ≠ 0` there is `v̄ ≠ 0` for which the
value is not `1`. -/
theorem exists_sepQuotient_ne_one (h2 : (2 : κ) ≠ 0) {lam : AddChar κ ℂ} (hlam : lam ≠ 1) (k : ℕ)
    {b : κ} (hb : b ≠ 0) {w : κ} (hw : w ≠ 0) :
    ∃ v : κ, v ≠ 0 ∧ sepQuotient lam k b v w ≠ 1 := by
  sorry

/-- **Proposition 4.3(iii)**, second assertion: if the residue field has prime order, the value is
not `1` for any `v̄, w̄ ≠ 0`. -/
theorem sepQuotient_ne_one_of_prime_card (hκ : (Nat.card κ).Prime) (h2 : (2 : κ) ≠ 0)
    {lam : AddChar κ ℂ} (hlam : lam ≠ 1) (k : ℕ) {b : κ} (hb : b ≠ 0) {v w : κ} (hv : v ≠ 0)
    (hw : w ≠ 0) : sepQuotient lam k b v w ≠ 1 := by
  sorry

end Nontriviality

end WeilConverse.DepthBounded
