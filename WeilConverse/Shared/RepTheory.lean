module

public import WeilConverse.Shared.Basic

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-! # Tensor products, characters and the choice of additive character

Facts about Weil representations used by the representation statements of the depth-bounded
paper:

* tensor products of Weil representations are Weil representations, with multiplicative dimension
  and the determinant formula `det (ρ ⊗ σ) = det ρ ^ dim σ * det σ ^ dim ρ`;
* the representation attached to a smooth character by reciprocity is irreducible, of dimension
  one, and its depth is the depth of the character;
* by Proposition 2.6(iv), twist equivalence of two representations of equal dimension and determinant does not
  depend on the nontrivial additive character.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory LocalConstants ValuativeRel
open scoped WeilConverse.Shared

namespace WeilConverse.Shared

universe u

variable {W : WeilGroupData.{u}} {F : LocalField.{u}} {geometric : Bool}

/-- The tensor product of two Weil representations is a Weil representation. -/
theorem IsWeilRep.tensor {ρ σ : WeilRep W F} (hρ : IsWeilRep ρ) (hσ : IsWeilRep σ) :
    IsWeilRep (ρ ⊗ σ) := by
  have := hρ.1
  have := hσ.1
  refine ⟨show FiniteDimensional ℂ (TensorProduct ℂ ρ.V σ.V) from inferInstance, ?_⟩
  refine Subgroup.isOpen_mono (H₁ := (ρ.ρ.comp (W.upper F 0).subtype).ker ⊓
    (σ.ρ.comp (W.upper F 0).subtype).ker) ?_ (hρ.2.inter hσ.2)
  intro g hg
  simp only [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.comp_apply,
    Subgroup.subtype_apply] at hg ⊢
  change TensorProduct.map (ρ.ρ g) (σ.ρ g) = 1
  rw [hg.1, hg.2]
  exact TensorProduct.map_id

/-- The dimension of a tensor product is the product of the dimensions. -/
theorem repDim_tensor (ρ σ : WeilRep W F) : repDim (ρ ⊗ σ) = repDim ρ * repDim σ :=
  Module.finrank_tensorProduct

/-- The determinant of a tensor product, `det (ρ ⊗ σ) = det ρ ^ dim σ * det σ ^ dim ρ`. -/
theorem repDet_tensor_apply {ρ σ : WeilRep W F} (hρ : IsWeilRep ρ) (hσ : IsWeilRep σ)
    (g : W.group F) :
    (repDet (ρ ⊗ σ) g : ℂ) = (repDet ρ g : ℂ) ^ repDim σ * (repDet σ g : ℂ) ^ repDim ρ := by
  have := hρ.1
  have := hσ.1
  let bρ := Module.finBasis ℂ ρ.V
  let bσ := Module.finBasis ℂ σ.V
  change LinearMap.det (TensorProduct.map (ρ.ρ g) (σ.ρ g)) =
    LinearMap.det (ρ.ρ g) ^ repDim σ * LinearMap.det (σ.ρ g) ^ repDim ρ
  rw [← LinearMap.det_toMatrix (bρ.tensorProduct bσ), TensorProduct.toMatrix_map,
    Matrix.det_kronecker, LinearMap.det_toMatrix, LinearMap.det_toMatrix, Fintype.card_fin,
    Fintype.card_fin]
  rfl

section CharacterRep

variable (C : Reciprocity W geometric) (χ : Fˣ →* ℂˣ)

/-- The action on the line attached to a character. -/
theorem characterRep_apply (g : W.group F) (x : (characterRep C χ).V) :
    ((characterRep C χ).ρ g x).down =
      (χ ((C.art F).symm (weilAbelianize W F g)) : ℂ) * x.down :=
  rfl

/-- An element acts trivially on the line attached to `χ` iff `χ` is trivial on its image. -/
theorem characterRep_eq_one_iff (g : W.group F) :
    (characterRep C χ).ρ g = 1 ↔ χ ((C.art F).symm (weilAbelianize W F g)) = 1 := by
  constructor
  · intro h
    have := congrArg ULift.down (LinearMap.congr_fun h (ULift.up (1 : ℂ)))
    have h1 : (χ ((C.art F).symm (weilAbelianize W F g)) : ℂ) * 1 = 1 := this
    exact Units.ext (by simpa using h1)
  · intro h
    refine LinearMap.ext fun x ↦ ULift.down_injective ?_
    rw [characterRep_apply, h, Units.val_one, one_mul]
    rfl

/-- The representation attached to a character is one-dimensional. -/
theorem repDim_characterRep : repDim (characterRep C χ) = 1 := by
  change Module.finrank ℂ (ULift.{u} ℂ) = 1
  rw [finrank_ulift, Module.finrank_self]

variable {C χ}

/-- The representation attached to a smooth character is a Weil representation. -/
theorem isWeilRep_characterRep (hχ : IsSmooth χ) : IsWeilRep (characterRep C χ) := by
  refine ⟨show FiniteDimensional ℂ (ULift.{u} ℂ) from inferInstance, ?_⟩
  obtain ⟨m, hm⟩ := hχ
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    ((C.unitPreimageOpen F m).mem_nhds ?_) fun g hg ↦ ?_)
  · change (C.art F).symm (weilAbelianize W F 1) ∈ 𝒰[F] m
    rw [map_one, map_one]
    exact one_mem _
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.subtype_apply,
      characterRep_eq_one_iff]
    exact hm _ hg

/-- The representation attached to a smooth character is irreducible. -/
theorem isIrreducible_characterRep (hχ : IsSmooth χ) : IsIrreducible (characterRep C χ) := by
  refine ⟨isWeilRep_characterRep hχ, show Nontrivial (ULift.{u} ℂ) from inferInstance,
    fun U ↦ ?_⟩
  by_cases hU : U = ⊥
  · exact Or.inl hU
  refine Or.inr (eq_top_iff.2 fun y _ ↦ ?_)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have hx0' : (x : ULift.{u} ℂ).down ≠ 0 := fun h ↦ hx0 (ULift.down_injective h)
  have : y = (((y : ULift.{u} ℂ).down / (x : ULift.{u} ℂ).down : ℂ) •
      x : (characterRep C χ).ρ.asModule) := by
    refine ULift.down_injective ?_
    change (y : ULift.{u} ℂ).down = (y : ULift.{u} ℂ).down / (x : ULift.{u} ℂ).down *
      (x : ULift.{u} ℂ).down
    rw [div_mul_cancel₀ _ hx0']
  rw [this]
  exact Submodule.smul_of_tower_mem U _ hx

/-- A smooth character is trivial on `G_F^v`, `v ≥ 0`, if and only if `a(χ) ≤ ⌈v⌉`. -/
theorem characterRep_upper_trivial_iff (hχ : IsSmooth χ) {v : ℝ} (hv : 0 ≤ v) :
    (∀ g ∈ W.upper F v, (characterRep C χ).ρ g = 1) ↔ conductorExponent χ ≤ ⌈v⌉₊ := by
  simp only [characterRep_eq_one_iff]
  calc
    _ ↔ ∀ y ∈ (W.upper F v).map (weilAbelianize W F), χ ((C.art F).symm y) = 1 := by
      constructor
      · intro h y hy
        obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hy
        exact h g hg
      · intro h g hg
        exact h _ (Subgroup.mem_map_of_mem _ hg)
    _ ↔ ∀ x ∈ 𝒰[F] ⌈v⌉₊, χ x = 1 := by
      rw [C.upperImage F v hv, ← C.unitImage F ⌈v⌉₊]
      constructor
      · intro h x hx
        simpa using h _ (Subgroup.mem_map_of_mem (C.art F).toMonoidHom hx)
      · intro h y hy
        obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
        simpa using h x hx
    _ ↔ _ := (conductorExponent_le_iff hχ).symm

/-- The depth of the representation attached to a smooth character is the depth of the
character. -/
theorem repDepth_characterRep (hχ : IsSmooth χ) :
    repDepth (characterRep C χ) = depth χ := by
  have hS : {r : ℝ | 0 ≤ r ∧ ∀ v > r, ∀ g ∈ W.upper F v, (characterRep C χ).ρ g = 1} =
      Set.Ici ((conductorExponent χ - 1 : ℕ) : ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨hr, h⟩
      by_contra hlt
      rw [not_le] at hlt
      have h1 := (characterRep_upper_trivial_iff hχ (Nat.cast_nonneg _)).1 (h _ hlt)
      rw [Nat.ceil_natCast] at h1
      have : 1 ≤ conductorExponent χ - 1 := by
        have : (0 : ℝ) < ((conductorExponent χ - 1 : ℕ) : ℝ) := lt_of_le_of_lt hr hlt
        exact_mod_cast this
      omega
    · intro hr
      refine ⟨le_trans (Nat.cast_nonneg _) hr, fun v hv ↦ ?_⟩
      have hv0 : 0 ≤ v := le_trans (Nat.cast_nonneg _) (le_trans hr hv.le)
      refine (characterRep_upper_trivial_iff hχ hv0).2 ?_
      have : conductorExponent χ - 1 < ⌈v⌉₊ := Nat.lt_ceil.2 (lt_of_le_of_lt hr hv)
      omega
  rw [repDepth, hS, csInf_Ici]
  rfl

end CharacterRep

section ChangeOfCharacter

variable {C : Reciprocity W geometric}

/-- The normalized absolute value of a nonzero element is positive. -/
theorem normAbs_pos (β : Fˣ) : 0 < normAbs β :=
  zpow_pos (Nat.cast_pos.2 Nat.card_pos) _

/-- Twisting two representations of equal dimension and determinant by the same `τ`, equality of
local constants does not depend on the additive character, by Proposition 2.6(iv). -/
theorem DeligneLanglands.epsilon_tensor_mulShift_eq_iff (D : DeligneLanglands W C)
    {ρ σ τ : WeilRep W F} (hρ : IsWeilRep ρ) (hσ : IsWeilRep σ) (hτ : IsWeilRep τ)
    (hdim : repDim ρ = repDim σ) (hdet : repDet ρ = repDet σ) (s : ℂ) {ψ : AddChar F ℂ}
    (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1) (β : Fˣ) :
    D.epsilon (ρ ⊗ τ) s (ψ.mulShift β) = D.epsilon (σ ⊗ τ) s (ψ.mulShift β) ↔
      D.epsilon (ρ ⊗ τ) s ψ = D.epsilon (σ ⊗ τ) s ψ := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (C.art F β)
  have hX := hρ.tensor hτ
  have hY := hσ.tensor hτ
  rw [← Units.val_inj, ← Units.val_inj, D.additiveShift _ hX s ψ hψc hψ₁ β g hg,
    D.additiveShift _ hY s ψ hψc hψ₁ β g hg, repDet_tensor_apply hρ hτ,
    repDet_tensor_apply hσ hτ, repDim_tensor, repDim_tensor, hdim, hdet]
  refine mul_right_inj' (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
  · exact pow_ne_zero _ (Units.ne_zero _)
  · exact pow_ne_zero _ (Units.ne_zero _)
  · rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (Complex.ofReal_ne_zero.2 (normAbs_pos β).ne')

/-- Twist equivalence for a set of Weil representations does not depend on the additive
character, for representations of equal dimension and determinant. -/
theorem twistEquivalent_mulShift_iff (D : DeligneLanglands W C) {ρ σ : WeilRep W F}
    (hρ : IsWeilRep ρ) (hσ : IsWeilRep σ) (hdim : repDim ρ = repDim σ)
    (hdet : repDet ρ = repDet σ) {ψ : AddChar F ℂ} (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1) (β : Fˣ)
    {S : Set (WeilRep W F)} (hS : ∀ τ ∈ S, IsWeilRep τ) :
    TwistEquivalent D (ψ.mulShift β) ρ σ S ↔ TwistEquivalent D ψ ρ σ S :=
  forall₂_congr fun τ hτ ↦ forall_congr' fun s ↦
    D.epsilon_tensor_mulShift_eq_iff hρ hσ (hS τ hτ) hdim hdet s hψc hψ₁ β

end ChangeOfCharacter

end WeilConverse.Shared
