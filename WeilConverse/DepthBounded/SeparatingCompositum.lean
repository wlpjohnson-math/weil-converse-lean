module

public import WeilConverse.DepthBounded.Construction
public import WeilConverse.Shared.Compositum

/-! # The compositum `L = E(ϖ_K)` of Proposition 4.3

For `E = F(t)`, `t ^ (2k+1) = ϖ`, and `K = F(ϖ_K)`, `ϖ_K ^ k = vϖ`, the compositum `L = EK` is
`E(y)` with `y ^ k = v t` (an Eisenstein polynomial over `E`), and `ϖ_K ↦ y t²`.

* `compositum`: the local field `E(y)`, with its algebra, tower and valuative-extension instances
  over `F`, `E` and `K`;
* `compositum_sup_eq_top` (`L = EK`), `compositum.finrank_E` (`[L:E] = k`),
  `compositum.finrank_K` (`[L:K] = [E:F]`), `compositum.isTame`.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Polynomial ValuativeRel LocalConstants
open scoped WeilConverse.Shared

namespace WeilConverse.DepthBounded

open Shared

universe u

/-! ### The compositum `L = E(ϖ_K)` -/

section Compositum

variable {F E K : LocalField.{u}} [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
  [Algebra F K] {k : ℕ} {ϖ : F} {t : Eˣ} {v : 𝒪[F]ˣ} {ϖK : K}

/-- The polynomial `X ^ k - v t` over `E`, Eisenstein since `v_E(v t) = 1`. -/
noncomputable def compositumPoly (t : Eˣ) (v : 𝒪[F]ˣ) (k : ℕ) : E[X] :=
  X ^ k - C (algebraMap F E ((v : 𝒪[F]) : F) * (t : E))

theorem normalizedValuation_unit_mul_t (h : IsKummerSetup (2 * k + 1) ϖ t) :
    𝓋[E] (algebraMap F E ((v : 𝒪[F]) : F) * (t : E)) = 1 := by
  rw [AddValuation.map_mul, normalizedValuation_algebraMap, integer_isUnit_iff.1 v.isUnit,
    smul_zero, zero_add, h.normalizedValuation_t]

theorem compositumPoly_irreducible (h : IsKummerSetup (2 * k + 1) ϖ t) (hk : 1 ≤ k) :
    Irreducible (compositumPoly t v k) :=
  irreducible_X_pow_sub_C_of_normalizedValuation_eq_one (by omega)
    (normalizedValuation_unit_mul_t h)

omit [ValuativeExtension F E] [FiniteDimensional F E] in
theorem compositumPoly_natDegree : (compositumPoly t v k).natDegree = k :=
  natDegree_X_pow_sub_C _

/-- The compositum `L = E(ϖ_K)` of Proposition 4.3(ii), as the local field `E(y)`,
`y ^ k = v t`. The embedding of `K = F(ϖ_K)` sends `ϖ_K` to `y t²` (`compositum.embK`). The
hypotheses on `ϖ_K` only index the field, so that its `K`-algebra structure is an instance. -/
noncomputable def compositum (h : IsKummerSetup (2 * k + 1) ϖ t) (hk : 1 ≤ k)
    (_hpow : ϖK ^ k = algebraMap F K (((v : 𝒪[F]) : F) * ϖ))
    (_hadj : IntermediateField.adjoin F {ϖK} = ⊤) : LocalField.{u} :=
  haveI : Fact (Irreducible (compositumPoly t v k)) := ⟨compositumPoly_irreducible h hk⟩
  haveI : FiniteDimensional E (AdjoinRoot (compositumPoly t v k)) :=
    (AdjoinRoot.powerBasis (compositumPoly_irreducible h hk).ne_zero).finite
  have hex := exists_isNonarchimedeanLocalField E (AdjoinRoot (compositumPoly t v k))
  @LocalField.mk (AdjoinRoot (compositumPoly t v k)) _ hex.choose hex.choose_spec.choose
    hex.choose_spec.choose_spec.1

variable (h : IsKummerSetup (2 * k + 1) ϖ t) (hk : 1 ≤ k)
  (hpow : ϖK ^ k = algebraMap F K (((v : 𝒪[F]) : F) * ϖ))
  (hadj : IntermediateField.adjoin F {ϖK} = ⊤)

noncomputable instance compositum.algebraE : Algebra E (compositum h hk hpow hadj) :=
  haveI : Fact (Irreducible (compositumPoly t v k)) := ⟨compositumPoly_irreducible h hk⟩
  inferInstanceAs (Algebra E (AdjoinRoot (compositumPoly t v k)))

/-- The generator `y`, `y ^ k = v t`. -/
noncomputable def compositum.root : compositum h hk hpow hadj :=
  AdjoinRoot.root (compositumPoly t v k)

/-- The power basis `1, y, …, y^{k-1}` of `L/E`. -/
noncomputable def compositum.powerBasis : PowerBasis E (compositum h hk hpow hadj) :=
  haveI : Fact (Irreducible (compositumPoly t v k)) := ⟨compositumPoly_irreducible h hk⟩
  AdjoinRoot.powerBasis (compositumPoly_irreducible h hk).ne_zero

theorem compositum.powerBasis_gen :
    (compositum.powerBasis h hk hpow hadj).gen = compositum.root h hk hpow hadj := by
  have : Fact (Irreducible (compositumPoly t v k)) := ⟨compositumPoly_irreducible h hk⟩
  exact AdjoinRoot.powerBasis_gen _

theorem compositum.powerBasis_dim : (compositum.powerBasis h hk hpow hadj).dim = k := by
  have : Fact (Irreducible (compositumPoly t v k)) := ⟨compositumPoly_irreducible h hk⟩
  rw [compositum.powerBasis, AdjoinRoot.powerBasis_dim, compositumPoly_natDegree]

instance compositum.finiteDimensionalE : FiniteDimensional E (compositum h hk hpow hadj) :=
  (compositum.powerBasis h hk hpow hadj).finite

instance compositum.valuativeExtensionE : ValuativeExtension E (compositum h hk hpow hadj) :=
  haveI : Fact (Irreducible (compositumPoly t v k)) := ⟨compositumPoly_irreducible h hk⟩
  haveI : FiniteDimensional E (AdjoinRoot (compositumPoly t v k)) :=
    (AdjoinRoot.powerBasis (compositumPoly_irreducible h hk).ne_zero).finite
  (exists_isNonarchimedeanLocalField E
    (AdjoinRoot (compositumPoly t v k))).choose_spec.choose_spec.2

theorem compositum.root_pow :
    compositum.root h hk hpow hadj ^ k =
      algebraMap E (compositum h hk hpow hadj) (algebraMap F E ((v : 𝒪[F]) : F) * (t : E)) := by
  have h0 : AdjoinRoot.mk (compositumPoly t v k) (compositumPoly t v k) = 0 := AdjoinRoot.mk_self
  rw [compositumPoly, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  exact h0

theorem compositum.adjoin_root_eq_top :
    IntermediateField.adjoin E {compositum.root h hk hpow hadj} = ⊤ := by
  have : Fact (Irreducible (compositumPoly t v k)) := ⟨compositumPoly_irreducible h hk⟩
  rw [← IntermediateField.toSubalgebra_eq_top,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)]
  exact AdjoinRoot.adjoinRoot_eq_top

noncomputable instance compositum.algebraF : Algebra F (compositum h hk hpow hadj) :=
  ((algebraMap E (compositum h hk hpow hadj)).comp (algebraMap F E)).toAlgebra

instance compositum.isScalarTowerE : IsScalarTower F E (compositum h hk hpow hadj) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance compositum.finiteDimensionalF : FiniteDimensional F (compositum h hk hpow hadj) :=
  FiniteDimensional.trans F E _

instance compositum.valuativeExtensionF : ValuativeExtension F (compositum h hk hpow hadj) :=
  valuativeExtension_trans F E _

end Compositum

section CompositumK

variable {F E K : LocalField.{u}} [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
  [Algebra F K] {k : ℕ} {ϖ : F} {t : Eˣ} {v : 𝒪[F]ˣ} {ϖK : K}
  (h : IsKummerSetup (2 * k + 1) ϖ t) (hk : 1 ≤ k)
  (hpow : ϖK ^ k = algebraMap F K (((v : 𝒪[F]) : F) * ϖ))
  (hadj : IntermediateField.adjoin F {ϖK} = ⊤)

omit [ValuativeExtension F E] [FiniteDimensional F E] in
theorem normalizedValuation_unit_mul_uniformizer (h : IsKummerSetup (2 * k + 1) ϖ t) :
    𝓋[F] (((v : 𝒪[F]) : F) * ϖ) = 1 := by
  rw [AddValuation.map_mul, integer_isUnit_iff.1 v.isUnit, h.normalizedValuation_eq_one, zero_add]

omit [ValuativeExtension F E] [FiniteDimensional F E] in
include h hk hpow in
/-- The minimal polynomial of `ϖ_K` over `F` is `X ^ k - vϖ`. -/
theorem minpoly_eq_of_pow_eq : minpoly F ϖK = X ^ k - C (((v : 𝒪[F]) : F) * ϖ) :=
  (minpoly.eq_of_irreducible_of_monic
    (irreducible_X_pow_sub_C_of_normalizedValuation_eq_one (by omega)
      (normalizedValuation_unit_mul_uniformizer h))
    (by simp [hpow]) (monic_X_pow_sub_C _ (by omega))).symm

variable [FiniteDimensional F K]

omit [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] in
/-- The power basis of `K/F` generated by `ϖ_K`. -/
noncomputable def powerBasisOfAdjoin (hadj : IntermediateField.adjoin F {ϖK} = ⊤) :
    PowerBasis F K :=
  (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite F ϖK)).map
    ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)

omit [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] in
theorem powerBasisOfAdjoin_gen : (powerBasisOfAdjoin hadj).gen = ϖK := by
  simp [powerBasisOfAdjoin]

omit [ValuativeExtension F E] [FiniteDimensional F E] [FiniteDimensional F K] in
include h hk hpow hadj in
/-- `[K:F] = k`. -/
theorem finrank_of_pow_eq [FiniteDimensional F K] : Module.finrank F K = k := by
  rw [← IntermediateField.finrank_top', ← hadj,
    IntermediateField.adjoin.finrank (IsIntegral.of_finite F ϖK),
    minpoly_eq_of_pow_eq h hk hpow, natDegree_X_pow_sub_C]

/-- The image `y t²` of `ϖ_K` in the compositum. -/
noncomputable def compositum.imageGen : compositum h hk hpow hadj :=
  compositum.root h hk hpow hadj * algebraMap E _ ((t : E) ^ 2)

omit [FiniteDimensional F K] in
theorem compositum.imageGen_pow :
    compositum.imageGen h hk hpow hadj ^ k =
      algebraMap F (compositum h hk hpow hadj) (((v : 𝒪[F]) : F) * ϖ) := by
  rw [compositum.imageGen, mul_pow, compositum.root_pow, ← map_pow, ← map_mul,
    IsScalarTower.algebraMap_apply F E (compositum h hk hpow hadj)]
  congr 1
  rw [map_mul, ← h.pow_eq, ← pow_mul]
  ring

/-- The embedding `K → L`, `ϖ_K ↦ y t²`. -/
noncomputable def compositum.embK : K →ₐ[F] compositum h hk hpow hadj :=
  (powerBasisOfAdjoin hadj).lift (compositum.imageGen h hk hpow hadj) (by
    rw [powerBasisOfAdjoin_gen, minpoly_eq_of_pow_eq h hk hpow]
    simp [compositum.imageGen_pow])

noncomputable instance compositum.algebraK : Algebra K (compositum h hk hpow hadj) :=
  (compositum.embK h hk hpow hadj).toRingHom.toAlgebra

instance compositum.isScalarTowerK : IsScalarTower F K (compositum h hk hpow hadj) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ ((compositum.embK h hk hpow hadj).commutes x).symm

theorem compositum.algebraMap_ϖK :
    algebraMap K (compositum h hk hpow hadj) ϖK = compositum.imageGen h hk hpow hadj := by
  change compositum.embK h hk hpow hadj ϖK = _
  exact (congrArg (compositum.embK h hk hpow hadj) (powerBasisOfAdjoin_gen hadj).symm).trans
    (PowerBasis.lift_gen _ _ _)

instance compositum.finiteDimensionalK : FiniteDimensional K (compositum h hk hpow hadj) :=
  Module.Finite.of_restrictScalars_finite F K _

instance compositum.valuativeExtensionK [ValuativeExtension F K] :
    ValuativeExtension K (compositum h hk hpow hadj) :=
  valuativeExtension_of_tower (F := F) K _

/-- `L = E K`. -/
theorem compositum_sup_eq_top :
    (algebraMap E (compositum h hk hpow hadj)).fieldRange ⊔
      (algebraMap K (compositum h hk hpow hadj)).fieldRange = ⊤ := by
  set L := compositum h hk hpow hadj
  set S := (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange with hS
  have hE (x : E) : algebraMap E L x ∈ S := le_sup_left (b := (algebraMap K L).fieldRange) ⟨x, rfl⟩
  have hroot : compositum.root h hk hpow hadj ∈ S := by
    have ht0 : algebraMap E L ((t : E) ^ 2) ≠ 0 :=
      (_root_.map_ne_zero _).2 (pow_ne_zero _ t.ne_zero)
    have : compositum.root h hk hpow hadj =
        algebraMap K L ϖK * (algebraMap E L ((t : E) ^ 2))⁻¹ := by
      rw [compositum.algebraMap_ϖK, compositum.imageGen, mul_inv_cancel_right₀ ht0]
    rw [this]
    exact S.mul_mem (le_sup_right (a := (algebraMap E L).fieldRange) ⟨ϖK, rfl⟩)
      (S.inv_mem (hE _))
  have hle : IntermediateField.adjoin E {compositum.root h hk hpow hadj} ≤
      S.toIntermediateField hE := IntermediateField.adjoin_simple_le_iff.2 hroot
  rw [compositum.adjoin_root_eq_top] at hle
  exact eq_top_iff.2 fun x _ ↦ hle IntermediateField.mem_top

omit [FiniteDimensional F K] in
theorem compositum.finrank_E :
    Module.finrank E (compositum h hk hpow hadj) = k := by
  rw [(compositum.powerBasis h hk hpow hadj).finrank, compositum.powerBasis_dim]

/-- `[L:K] = [E:F]`, the hypothesis of `isMackeyTransversal_singleton_one`. -/
theorem compositum.finrank_K :
    Module.finrank K (compositum h hk hpow hadj) = Module.finrank F E := by
  have hE := finrank_eq_of_pow_eq_uniformizer h.normalizedValuation_eq_one h.pow_eq
    h.adjoin_eq_top
  have h1 := Module.finrank_mul_finrank F E (compositum h hk hpow hadj)
  have h2 := Module.finrank_mul_finrank F K (compositum h hk hpow hadj)
  rw [compositum.finrank_E, hE] at h1
  rw [finrank_of_pow_eq h hk hpow hadj, ← h1] at h2
  rw [hE]
  exact Nat.eq_of_mul_eq_mul_left hk (h2.trans (mul_comm _ _))

omit [ValuativeExtension F E] [FiniteDimensional F E] in
include h hk hpow hadj in
/-- `K/F` is tame. -/
theorem isTame_of_pow_eq [ValuativeExtension F K] : IsTame F K := by
  refine (isTame_iff_of_pow_eq_uniformizer (normalizedValuation_unit_mul_uniformizer h) hpow
    hadj).2 fun hd ↦ ?_
  have := Nat.le_of_dvd (by omega) hd
  have := h.lt_ringChar
  omega

/-- `L/F` is tame. -/
theorem compositum.isTame [ValuativeExtension F K] :
    IsTame F (compositum h hk hpow hadj) :=
  IsTame.of_sup_eq_top h.isTame (isTame_of_pow_eq h hk hpow hadj)
    (compositum_sup_eq_top h hk hpow hadj)

end CompositumK

end WeilConverse.DepthBounded
