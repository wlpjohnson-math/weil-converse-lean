module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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
  by_cases hc : c = 0
  · simp [hc, hk.ne']
  have hc' : algebraMap E Ω c ≠ 0 := by simpa using hc
  have hs := IsAlgClosed.splits ((X ^ k - C a : E[X]).map (algebraMap E Ω))
  have hcard : Multiset.card ((X ^ k - C a : E[X]).aroots Ω) = k := by
    rw [aroots, ← hs.natDegree_eq_card_roots, natDegree_map, natDegree_X_pow_sub_C]
  -- evaluate the factorization of `X ^ k - a` at `-c⁻¹`
  have heval : (((X ^ k - C a : E[X]).aroots Ω).map fun x => -(algebraMap E Ω c)⁻¹ - x).prod =
      (-(algebraMap E Ω c)⁻¹) ^ k - algebraMap E Ω a := by
    have h := congrArg (eval (-(algebraMap E Ω c)⁻¹))
      (hs.eq_prod_roots_of_monic ((monic_X_pow_sub_C a hk.ne').map _))
    rw [eval_multiset_prod, Multiset.map_map] at h
    simpa [Function.comp_def, aroots] using h.symm
  have hfac : (fun x => 1 + algebraMap E Ω c * x) =
      fun x : Ω => -algebraMap E Ω c * (-(algebraMap E Ω c)⁻¹ - x) := by
    funext x
    field_simp
    ring
  rw [hfac, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, heval,
    mul_sub, ← mul_pow]
  simp [hc']

/-- A generator of `L/E` with minimal polynomial `X ^ k - a` gives a power basis of `L` of
dimension `k`. -/
private theorem exists_powerBasis_gen_eq {k : ℕ} (hk : 0 < k) {a : E} {ϖK : L}
    (hmin : minpoly E ϖK = X ^ k - C a) (hgen : E⟮ϖK⟯ = ⊤) :
    ∃ pb : PowerBasis E L, pb.gen = ϖK ∧ pb.dim = k := by
  have hi : IsIntegral E ϖK := by
    by_contra h
    rw [minpoly.eq_zero h] at hmin
    exact (monic_X_pow_sub_C a hk.ne').ne_zero hmin.symm
  let pb := (adjoin.powerBasis hi).map ((IntermediateField.equivOfEq hgen).trans topEquiv)
  have hg : pb.gen = ϖK := by simp [pb]
  exact ⟨pb, hg, by rw [← pb.natDegree_minpoly, hg, hmin, natDegree_X_pow_sub_C]⟩

/-- Proof of Proposition 4.3(ii): `Nm_{L/E}(ϖ_K) = (-1)^{k+1} a`. In the paper `a = vϖ`. -/
theorem norm_eq_neg_one_pow_mul {k : ℕ} (hk : 0 < k) {a : E} {ϖK : L}
    (hmin : minpoly E ϖK = X ^ k - C a) (hgen : E⟮ϖK⟯ = ⊤) :
    Algebra.norm E ϖK = (-1) ^ (k + 1) * a := by
  obtain ⟨pb, hg, hd⟩ := exists_powerBasis_gen_eq hk hmin hgen
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [hg, hmin] at h
  rw [h, hd]
  simp [hk.ne, pow_succ]

/-- Proof of Proposition 4.3(ii): `Nm_{L/E}(1 + c ϖ_K) = 1 - (-c)^k a`. In the paper
`a = vϖ`. -/
theorem norm_one_add_mul {k : ℕ} (hk : 0 < k) {a : E} {ϖK : L}
    (hmin : minpoly E ϖK = X ^ k - C a) (hgen : E⟮ϖK⟯ = ⊤) (c : E) :
    Algebra.norm E (1 + algebraMap E L c * ϖK) = 1 - (-c) ^ k * a := by
  obtain ⟨pb, hg, hd⟩ := exists_powerBasis_gen_eq hk hmin hgen
  have hrank : Module.finrank E L = k := by rw [pb.finrank, hd]
  by_cases hc : c = 0
  · simp [hc, hk.ne']
  -- the characteristic polynomial of multiplication by `ϖK`, evaluated at `-c⁻¹`
  have key : Algebra.norm E (algebraMap E L (-c⁻¹) - ϖK) = (-c⁻¹) ^ k - a := by
    have hch : (Algebra.leftMulMatrix pb.basis ϖK).charpoly = X ^ k - C a := by
      rw [← hg, charpoly_leftMulMatrix, hg, hmin]
    have h := congrArg (eval (-c⁻¹)) hch
    rw [Matrix.eval_charpoly] at h
    rw [Algebra.norm_eq_matrix_det pb.basis, map_sub, AlgHom.commutes]
    simp only [eval_sub, eval_pow, eval_X, eval_C] at h
    exact h
  have e : 1 + algebraMap E L c * ϖK =
      algebraMap E L (-c) * (algebraMap E L (-c⁻¹) - ϖK) := by
    have hc' : algebraMap E L c ≠ 0 := by simpa using hc
    simp only [map_neg, map_inv₀]
    field_simp
    ring
  have h1 : -c * -c⁻¹ = 1 := by field_simp
  rw [e, map_mul, Algebra.norm_algebraMap, hrank, key, mul_sub, ← mul_pow, h1, one_pow]

/-- Proof of Proposition 4.3(ii): the norm of the leading element `C = w ϖ_K^{-1} + t^{-2}`, where
`ϖ_K^k = vϖ` and `ϖ = t^{2k+1}`, is
`w^k ((-1)^{k+1} vϖ)^{-1} (1 - (-1)^k v w^{-k} t)`. -/
theorem norm_leadingElement {k : ℕ} (hk : 0 < k) {v w t : E} (hv : v ≠ 0) (hw : w ≠ 0)
    (ht : t ≠ 0) {ϖK : L} (hmin : minpoly E ϖK = X ^ k - C (v * t ^ (2 * k + 1)))
    (hgen : E⟮ϖK⟯ = ⊤) :
    Algebra.norm E (algebraMap E L w * ϖK⁻¹ + algebraMap E L (t ^ 2)⁻¹) =
      w ^ k * ((-1) ^ (k + 1) * (v * t ^ (2 * k + 1)))⁻¹ *
        (1 - (-1) ^ k * v * (w ^ k)⁻¹ * t) := by
  obtain ⟨pb, -, hd⟩ := exists_powerBasis_gen_eq hk hmin hgen
  have hrank : Module.finrank E L = k := by rw [pb.finrank, hd]
  have hN := norm_eq_neg_one_pow_mul hk hmin hgen
  have hN0 : (-1 : E) ^ (k + 1) * (v * t ^ (2 * k + 1)) ≠ 0 := by simp [hv, ht]
  have h0 : ϖK ≠ 0 := by
    rintro rfl
    have := pb.finite
    rw [Algebra.norm_zero] at hN
    exact hN0 hN.symm
  have hinv : Algebra.norm E ϖK⁻¹ = ((-1) ^ (k + 1) * (v * t ^ (2 * k + 1)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hN, ← map_mul, inv_mul_cancel₀ h0, map_one]
  have e : algebraMap E L w * ϖK⁻¹ + algebraMap E L (t ^ 2)⁻¹ =
      algebraMap E L w * ϖK⁻¹ * (1 + algebraMap E L (w⁻¹ * (t ^ 2)⁻¹) * ϖK) := by
    have hw' : algebraMap E L w ≠ 0 := by simpa using hw
    have ht' : algebraMap E L t ≠ 0 := by simpa using ht
    simp only [map_mul, map_inv₀, map_pow]
    field_simp
  rw [e, map_mul, map_mul, Algebra.norm_algebraMap, hrank, hinv,
    norm_one_add_mul hk hmin hgen]
  congr 1
  have h : (-(w⁻¹ * (t ^ 2)⁻¹)) ^ k = (-1) ^ k * (w ^ k)⁻¹ * (t ^ (2 * k))⁻¹ := by
    rw [neg_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, mul_assoc]
  rw [h, pow_succ t]
  field_simp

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
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 hlam
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h1 : (-1 : κ) ^ k ≠ 0 := by simp
  refine ⟨x * w ^ k * ((-1) ^ k * (2 * b))⁻¹, by simp [hx0, hw, h2, hb], ?_⟩
  unfold sepQuotient
  convert hx using 2
  field_simp

/-- **Proposition 4.3(iii)**, second assertion: if the residue field has prime order, the value is
not `1` for any `v̄, w̄ ≠ 0`. -/
theorem sepQuotient_ne_one_of_prime_card (hκ : (Nat.card κ).Prime) (h2 : (2 : κ) ≠ 0)
    {lam : AddChar κ ℂ} (hlam : lam ≠ 1) (k : ℕ) {b : κ} (hb : b ≠ 0) {v w : κ} (hv : v ≠ 0)
    (hw : w ≠ 0) : sepQuotient lam k b v w ≠ 1 := by
  unfold sepQuotient
  set y := (-1) ^ k * (2 * b) * v * (w ^ k)⁻¹ with hy
  have hy0 : y ≠ 0 := by simp [hy, h2, hb, hv, hw]
  intro h
  apply hlam
  have := Fact.mk hκ
  ext z
  -- `y ≠ 0` generates the additive group, which has prime order
  have hz : z ∈ AddSubgroup.zmultiples y := mem_zmultiples_of_prime_card rfl hy0
  obtain ⟨m, rfl⟩ := hz
  change lam (m • y) = 1
  rw [AddChar.map_zsmul_eq_zpow, h, one_zpow]

end Nontriviality

end WeilConverse.DepthBounded
