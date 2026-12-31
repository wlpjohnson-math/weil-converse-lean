module

public import WeilConverse.DepthBounded.CharacterForms
public import WeilConverse.Shared.Mackey

/-! # Mackey's formula for a compositum (Lemma 2.10)

Let `E/F` be finite Galois with commutative Galois group, `K/F` finite separable and `L = EK`.
For characters `ξ` of `Eˣ` and `χ` of `Kˣ`,
`Ind_{E/F} ξ ⊗ Ind_{K/F} χ ≅ ⨁_{g ∈ Γ} Ind_{L/F} (ξ^g_L χ_L)` for a set `Γ` of representatives of
`Gal(E/F) / Gal(E/E ∩ K)`. The proof exhibits, for each `g ∈ Γ`, a vector of the left side on
which `W_L` acts through `ξ^g_L χ_L`; the conjugating elements come from `inclusionTower`. The
image of `W_K` in `Gal(E/F)` is `Gal(E/E ∩ K)` (`galRestrict_inclusion`): it is computed through
the Galois extension `L/K`, the two embeddings of `E` into `K̄` differing by an automorphism of `E`,
which commutes with the image.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory LocalConstants
open scoped WeilConverse.Shared

namespace WeilConverse.DepthBounded

open Shared Induction

universe u

variable {W : WeilGroupData.{u}} {F E K L : LocalField.{u}}


section Kummer

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
  {n : ℕ} {ϖ : F} {t : Eˣ}

/-- The Galois group of `E = F(t)`, `t ^ n = ϖ`, is cyclic, hence commutative. -/
theorem IsKummerSetup.mul_comm (h : IsKummerSetup n ϖ t) (a b : E ≃ₐ[F] E) : a * b = b * a := by
  obtain ⟨ζ, hζ⟩ := h.exists_isPrimitiveRoot
  obtain ⟨-, g, -, hgen⟩ := isGalois_and_exists_generator_of_pow_eq_uniformizer
    h.normalizedValuation_eq_one h.pow_eq h.adjoin_eq_top hζ
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen a)
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen b)
  exact (Commute.zpow_zpow_self g i j).eq

end Kummer

section Restriction

variable [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
  [Algebra F L] [Algebra E L] [IsScalarTower F E L] [Algebra K L] [IsScalarTower F K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- The action of `W_K ⊂ W_F` on `E` is the restriction of its action on `L ⊃ E`, when
`Gal(E/F)` is commutative. -/
theorem galRestrict_inclusion (hcomm : ∀ a b : E ≃ₐ[F] E, a * b = b * a) (β : W.group K) :
    galRestrict W F (E := E) (W.inclusion F K β) =
      IntermediateField.restrictRestrictAlgEquivMapHom F E K L (galRestrict W K (E := L) β) := by
  let e₁ : E →ₐ[F] AlgebraicClosure K := (W.closureEmbedding F K).comp (fieldEmb W F (E := E))
  let e₂ : E →ₐ[F] AlgebraicClosure K :=
    ((fieldEmb W K (E := L)).restrictScalars F).comp (IsScalarTower.toAlgHom F E L)
  obtain ⟨δ, hδ⟩ := exists_algEquiv_comp_eq e₁ e₂
  let βh : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := β.val
  let a := galRestrict W F (E := E) (W.inclusion F K β)
  let b := IntermediateField.restrictRestrictAlgEquivMapHom F E K L (galRestrict W K (E := L) β)
  have hA (x : E) : e₁ (a x) = βh (e₁ x) := by
    change W.closureEmbedding F K (fieldEmb W F (a x)) =
      βh (W.closureEmbedding F K (fieldEmb W F x))
    rw [fieldEmb_galRestrict]
    exact W.inclusionCommutes F K β _
  have hB (x : E) : e₂ (b x) = βh (e₂ x) := by
    have hcomm' := AlgEquiv.restrictNormal_commutes
      ((galRestrict W K (E := L) β).restrictScalars F) E x
    change algebraMap E L (b x) = (galRestrict W K (E := L) β) (algebraMap E L x) at hcomm'
    change fieldEmb W K (algebraMap E L (b x)) = βh (fieldEmb W K (algebraMap E L x))
    rw [hcomm', fieldEmb_galRestrict]
  have hab : a * δ = δ * b := by
    refine AlgEquiv.ext fun x ↦ e₁.injective ?_
    change e₁ (a (δ x)) = e₁ (δ (b x))
    have h1 : ∀ y, e₂ y = e₁ (δ y) := fun y ↦ DFunLike.congr_fun hδ y
    rw [hA, ← h1, ← h1, hB]
  rw [hcomm a δ] at hab
  exact mul_left_cancel hab

end Restriction


section Mackey

variable [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
  [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Algebra E L] [FiniteDimensional E L] [Algebra.IsSeparable E L] [IsScalarTower F E L]
  [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsScalarTower F K L]

omit [FiniteDimensional F L] [Algebra.IsSeparable F L] [FiniteDimensional E L]
  [Algebra.IsSeparable E L] [Algebra.IsSeparable K L] in
/-- The double cosets `W_E \ W_F / W_K` against the representatives `Γ`: every pair `(a, b)` is a
translate of a pair `(r_g s⁻¹, s'⁻¹)`, `g ∈ Γ`, up to `W_E × W_K`. -/
theorem exists_mackey_decomp (hcomm : ∀ a b : E ≃ₐ[F] E, a * b = b * a)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {Γ : Finset (E ≃ₐ[F] E)} (hΓ : IsMackeyTransversal F E K L Γ)
    {r : (E ≃ₐ[F] E) → W.group F} (hr : ∀ g, galRestrict W F (E := E) (r g) = g)
    (s s' a b : W.group F) :
    ∃ g ∈ Γ, ∃ (m : W.group F) (α : W.group E) (β : W.group K),
      a = W.inclusion F E α * (r g * s⁻¹) * m ∧ b = W.inclusion F K β * s'⁻¹ * m := by
  have : IsGalois K L := isGalois_of_sup (F := F) hL
  let π := galRestrict W F (E := E)
  obtain ⟨⟨⟨g, hg⟩, ⟨q, hq⟩⟩, hgq⟩ := hΓ.2 (π (a * b⁻¹) * π (s'⁻¹ * s))
  change g * q = _ at hgq
  have hq' : q⁻¹ ∈ (interField F E K L).fixingSubgroup := Subgroup.inv_mem _ hq
  rw [← range_restrict_eq_fixingSubgroup (F := F) (E := E) (K := K) (L := L)] at hq'
  obtain ⟨τ, hτ⟩ := hq'
  obtain ⟨β, hβ⟩ := galRestrict_surjective (W := W) (F := K) (E := L) τ
  have hπβ : π (W.inclusion F K β) = q⁻¹ := by
    rw [galRestrict_inclusion (L := L) hcomm, hβ, hτ]
  let m := s' * (W.inclusion F K β)⁻¹ * b
  have hmem : a * m⁻¹ * (r g * s⁻¹)⁻¹ ∈ (W.inclusion F E).range := by
    rw [inclusion_range_eq_ker, MonoidHom.mem_ker]
    change π (a * m⁻¹ * (r g * s⁻¹)⁻¹) = 1
    have hkey : (π s)⁻¹ * π s' * q = q * ((π s)⁻¹ * π s') := (hcomm _ _).symm
    have hP : π a = g * q * (π s)⁻¹ * π s' * π b := by
      rw [map_mul, map_mul, map_inv, map_inv] at hgq
      rw [hgq]
      group
    simp only [m, map_mul, map_inv, hπβ, hP]
    rw [show π (r g) = g from hr g]
    calc _ = g * (q * ((π s)⁻¹ * π s')) * ((π s)⁻¹ * π s' * q)⁻¹ * g⁻¹ := by group
      _ = 1 := by rw [hkey]; group
  obtain ⟨α, hα⟩ := hmem
  refine ⟨g, hg, m, α, β, ?_, ?_⟩
  · rw [hα]
    group
  · simp only [m]
    group

variable {geometric : Bool} (C : Reciprocity W geometric)

omit [IsScalarTower F E L] in
/-- With `s` from `inclusionTower F E L`, `W_L` acts on `⟦r s⁻¹ ⊗ a⟧ ∈ Ind_E^F ξ` through
`ξ^{g}_L`, `g = r|_E`. -/
theorem induce_inclusion_mk_left (ξ : Eˣ →* ℂˣ) {s : W.group F}
    (hs : ∀ σ : W.group L, W.inclusion F L σ = s * W.inclusion F E (W.inclusion E L σ) * s⁻¹)
    (r : W.group F) (l : W.group L) (a : (characterRep C ξ).V) :
    Representation.ind (W.inclusion F E) (characterRep C ξ).ρ (W.inclusion F L l)
        (Representation.IndV.mk (W.inclusion F E) (characterRep C ξ).ρ (r * s⁻¹) a) =
      ((normPullback L (galConj (galRestrict W F (E := E) r) ξ)
          ((C.art L).symm (weilAbelianize W L l)) : ℂˣ) : ℂ) •
        Representation.IndV.mk (W.inclusion F E) (characterRep C ξ).ρ (r * s⁻¹) a := by
  obtain ⟨e', he'⟩ := (inclusion_range_normal (W := W) (F := F) (E := E)).conj_mem _
    ⟨W.inclusion E L l, rfl⟩ r
  have hconj : W.inclusion F E e' = r * s⁻¹ * W.inclusion F L l * (r * s⁻¹)⁻¹ := by
    rw [he', hs]
    group
  rw [ind_mk_of_conj _ _ _ e' hconj, characterRep_smul, map_smul,
    art_conj C r (W.inclusion E L l) e' he', C.norm E L l, MulEquiv.symm_apply_apply]
  rfl

omit [IsScalarTower F K L] in
/-- With `s'` from `inclusionTower F K L`, `W_L` acts on `⟦s'⁻¹ ⊗ a⟧ ∈ Ind_K^F χ` through
`χ_L`. -/
theorem induce_inclusion_mk_right (χ : Kˣ →* ℂˣ) {s' : W.group F}
    (hs' : ∀ σ : W.group L, W.inclusion F L σ = s' * W.inclusion F K (W.inclusion K L σ) * s'⁻¹)
    (l : W.group L) (a : (characterRep C χ).V) :
    Representation.ind (W.inclusion F K) (characterRep C χ).ρ (W.inclusion F L l)
        (Representation.IndV.mk (W.inclusion F K) (characterRep C χ).ρ s'⁻¹ a) =
      ((normPullback L χ ((C.art L).symm (weilAbelianize W L l)) : ℂˣ) : ℂ) •
        Representation.IndV.mk (W.inclusion F K) (characterRep C χ).ρ s'⁻¹ a := by
  have hconj : W.inclusion F K (W.inclusion K L l) = s'⁻¹ * W.inclusion F L l * s'⁻¹⁻¹ := by
    rw [hs']
    group
  rw [ind_mk_of_conj _ _ _ _ hconj, characterRep_smul, map_smul, C.norm K L l,
    MulEquiv.symm_apply_apply]
  rfl


/-- **Lemma 2.10** (Mackey's formula for the compositum `L = EK`), for `E/F` Galois with
commutative Galois group: `Ind_E^F ξ ⊗ Ind_K^F χ ≅ ⨁_{g ∈ Γ} Ind_L^F (ξ^g_L χ_L)`. -/
theorem induce_tensor_induce_iso (hcomm : ∀ a b : E ≃ₐ[F] E, a * b = b * a)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {Γ : Finset (E ≃ₐ[F] E)} (hΓ : IsMackeyTransversal F E K L Γ)
    (ξ : Eˣ →* ℂˣ) (χ : Kˣ →* ℂˣ) :
    Nonempty (induce W F E (characterRep C ξ) ⊗ induce W F K (characterRep C χ) ≅
      repDirectSum (fun g : Γ ↦ induce W F L
        (characterRep C (twistChar L (g : E ≃ₐ[F] E) ξ χ)))) := by
  classical
  obtain ⟨s, hs⟩ := W.inclusionTower F E L
  obtain ⟨s', hs'⟩ := W.inclusionTower F K L
  choose r hr using galRestrict_surjective (W := W) (F := F) (E := E)
  have hφE := W.inclusionInjective F E
  have hφK := W.inclusionInjective F K
  let ρE := (characterRep C ξ).ρ
  let ρK := (characterRep C χ).ρ
  let σE := Representation.ind (W.inclusion F E) ρE
  let σK := Representation.ind (W.inclusion F K) ρK
  let VE := Representation.IndV (W.inclusion F E) ρE
  let VK := Representation.IndV (W.inclusion F K) ρK
  let mkE := Representation.IndV.mk (W.inclusion F E) ρE
  let mkK := Representation.IndV.mk (W.inclusion F K) ρK
  let one : ULift.{u} ℂ := ULift.up 1
  let v (g : E ≃ₐ[F] E) : TensorProduct ℂ VE VK := mkE (r g * s⁻¹) one ⊗ₜ mkK s'⁻¹ one
  let θ (g : Γ) := twistChar L g.1 ξ χ
  let f (g : Γ) : (characterRep C (θ g)).V →ₗ[ℂ] TensorProduct ℂ VE VK :=
    (LinearMap.toSpanSingleton ℂ _ (v g.1)) ∘ₗ ULift.moduleEquiv.toLinearMap
  have hf (g : Γ) (l : W.group L) (a : (characterRep C (θ g)).V) :
      f g ((characterRep C (θ g)).ρ l a) = (σE.tprod σK) (W.inclusion F L l) (f g a) := by
    have h1 := induce_inclusion_mk_left C ξ hs (r g.1) l one
    have h2 := induce_inclusion_mk_right C χ hs' l one
    rw [hr] at h1
    change ((characterRep C (θ g)).ρ l a).down • v g.1 =
      (σE.tprod σK) (W.inclusion F L l) (a.down • v g.1)
    rw [characterRep_apply, map_smul, Representation.tprod_apply, TensorProduct.map_tmul]
    change _ = a.down • (σE (W.inclusion F L l) (mkE (r g.1 * s⁻¹) one) ⊗ₜ
      σK (W.inclusion F L l) (mkK s'⁻¹ one))
    rw [h1, h2, TensorProduct.smul_tmul_smul, smul_smul]
    change _ = _ • v g.1
    congr 1
    simp only [θ, twistChar, MonoidHom.mul_apply, Units.val_mul]
    ring
  have hone : (one : (characterRep C ξ).V) ≠ 0 := fun h ↦ one_ne_zero (congrArg ULift.down h)
  have hone' : (one : (characterRep C χ).V) ≠ 0 := fun h ↦ one_ne_zero (congrArg ULift.down h)
  let S := Submodule.span ℂ {w | ∃ i h a, w = (σE.tprod σK) h (f i a)}
  have hpure (a b : W.group F) (u : (characterRep C ξ).V) (w : (characterRep C χ).V) :
      mkE a u ⊗ₜ mkK b w ∈ S := by
    obtain ⟨g, hg, m, α, β, ha, hb⟩ := exists_mackey_decomp hcomm hL hΓ hr s s' a b
    obtain ⟨c, hc⟩ := characterRep_exists_smul_eq C ξ (ρE α⁻¹ u) one hone
    obtain ⟨d, hd⟩ := characterRep_exists_smul_eq C χ (ρK β⁻¹ w) one hone'
    have hE : mkE a u = σE m⁻¹ (c • mkE (r g * s⁻¹) one) := by
      rw [ha, mul_assoc, mk_map_mul, hc]
      erw [map_smul]
      rw [map_smul]
      congr 1
      have := Representation.ind_mk (W.inclusion F E) ρE m⁻¹ (r g * s⁻¹) one
      rw [inv_inv] at this
      exact this.symm
    have hK : mkK b w = σK m⁻¹ (d • mkK s'⁻¹ one) := by
      rw [hb, mul_assoc, mk_map_mul, hd]
      erw [map_smul]
      rw [map_smul]
      congr 1
      have := Representation.ind_mk (W.inclusion F K) ρK m⁻¹ s'⁻¹ one
      rw [inv_inv] at this
      exact this.symm
    refine Submodule.subset_span ⟨⟨g, hg⟩, m⁻¹, ULift.up (c * d), ?_⟩
    rw [hE, hK, Representation.tprod_apply]
    change _ = TensorProduct.map (σE m⁻¹) (σK m⁻¹) ((c * d) • v g)
    rw [map_smul, map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.smul_tmul_smul]
  have hall (x : VE) (y : VK) : x ⊗ₜ y ∈ S := by
    rw [← ofFinsupp_toFinsupp hφE ρE x]
    induction toFinsupp hφE ρE x using Finsupp.induction_linear with
    | zero => rw [map_zero, TensorProduct.zero_tmul]; exact S.zero_mem
    | add f₁ f₂ h₁ h₂ => rw [map_add, TensorProduct.add_tmul]; exact S.add_mem h₁ h₂
    | single q u =>
      rw [ofFinsupp_single, ← ofFinsupp_toFinsupp hφK ρK y]
      induction toFinsupp hφK ρK y using Finsupp.induction_linear with
      | zero => rw [map_zero, TensorProduct.tmul_zero]; exact S.zero_mem
      | add f₁ f₂ h₁ h₂ => rw [map_add, TensorProduct.tmul_add]; exact S.add_mem h₁ h₂
      | single q' w =>
        rw [ofFinsupp_single]
        exact hpure _ _ u w
  have hspan (x : TensorProduct ℂ VE VK) : x ∈ S := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => exact hall x y
    | add x y hx hy => exact S.add_mem hx hy
  have : FiniteDimensional ℂ (characterRep C ξ).V :=
    show FiniteDimensional ℂ (ULift.{u} ℂ) from inferInstance
  have : FiniteDimensional ℂ (characterRep C χ).V :=
    show FiniteDimensional ℂ (ULift.{u} ℂ) from inferInstance
  have : ∀ i : Γ, FiniteDimensional ℂ (characterRep C (θ i)).V := fun _ ↦
    show FiniteDimensional ℂ (ULift.{u} ℂ) from inferInstance
  have : FiniteDimensional ℂ VE := finite_indV hφE ρE
  have : FiniteDimensional ℂ VK := finite_indV hφK ρK
  have hone_dim {M : LocalField.{u}} (θ' : Mˣ →* ℂˣ) :
      Module.finrank ℂ (characterRep C θ').V = 1 :=
    repDim_characterRep C θ'
  have hΓcard : Γ.card * Module.finrank K L = Module.finrank F E := by
    have hc := hΓ.card_mul_card
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, SetLike.coe_sort_coe,
      card_fixingSubgroup_interField hL, IsGalois.card_aut_eq_finrank] at hc
    exact hc
  have hdim : ∑ i : Γ, (W.inclusion F L).range.index *
      Module.finrank ℂ (characterRep C (θ i)).V = Module.finrank ℂ (TensorProduct ℂ VE VK) := by
    simp only [hone_dim, mul_one, W.inclusionIndex, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Fintype.card_coe]
    rw [Module.finrank_tensorProduct, finrank_indV hφE, finrank_indV hφK, W.inclusionIndex,
      W.inclusionIndex, hone_dim, hone_dim, ← Module.finrank_mul_finrank F K L, ← hΓcard]
    ring
  obtain ⟨e, he⟩ := exists_equiv_directSum (φ := W.inclusion F L) (W.inclusionInjective F L)
    (fun i : Γ ↦ (characterRep C (θ i)).ρ) (σE.tprod σK) f hf hspan hdim
  let e' : Representation.Equiv (σE.tprod σK)
      (Representation.directSum fun i : Γ ↦ Representation.ind (W.inclusion F L)
        (characterRep C (θ i)).ρ) :=
    Representation.Equiv.mk e.symm fun h ↦ LinearMap.ext fun x ↦ e.injective (by
      change e (e.symm ((σE.tprod σK) h x)) = e (Representation.directSum
        (fun i : Γ ↦ Representation.ind (W.inclusion F L) (characterRep C (θ i)).ρ) h (e.symm x))
      rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  exact ⟨Rep.mkIso e'⟩

end Mackey

end WeilConverse.DepthBounded
