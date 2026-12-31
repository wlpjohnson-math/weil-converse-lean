module

public import Mathlib.GroupTheory.Complement
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import WeilConverse.DepthBounded.NormPolynomial

/-! # Norms in a compositum with a Galois factor -/

@[expose] public section

open Polynomial

namespace WeilConverse.DepthBounded

section Defs

variable {F E K : Type*} (L : Type*) [Field F] [Field E] [Field K] [Field L] [Algebra F E]
  [Algebra F K] [Algebra F L] [Algebra E L] [IsScalarTower F E L] [Algebra K L]
  [IsScalarTower F K L]

variable (F E K) in
/-- The intersection `E ∩ K` in `L`, as a subfield of `E` containing `F`. -/
def interField : IntermediateField F E :=
  (IsScalarTower.toAlgHom F K L).fieldRange.comap (IsScalarTower.toAlgHom F E L)

variable (F E K) in
/-- `Γ` is a set of representatives of `Gal(E/F)/Gal(E/E ∩ K)` (paper, Lemma 2.10): every element of
`Gal(E/F)` is `g h` for unique `g ∈ Γ` and `h ∈ Gal(E/E ∩ K)`. -/
def IsMackeyTransversal (Γ : Finset (E ≃ₐ[F] E)) : Prop :=
  Subgroup.IsComplement (Γ : Set (E ≃ₐ[F] E))
    ((interField F E K L).fixingSubgroup : Set (E ≃ₐ[F] E))

end Defs

variable {F E K L : Type*} [Field F] [Field E] [Field K] [Field L] [Algebra F E] [Algebra F K]
  [Algebra F L] [Algebra E L] [IsScalarTower F E L] [Algebra K L] [IsScalarTower F K L]

omit [Algebra F E] [Algebra F K] [IsScalarTower F E L] [IsScalarTower F K L] in
/-- Embeddings of a compositum are determined by their restrictions to its two factors. -/
theorem algHom_ext_of_sup {Ω : Type*} [Field Ω] [Algebra F Ω]
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤) {τ τ' : L →ₐ[F] Ω}
    (hE : ∀ x : E, τ (algebraMap E L x) = τ' (algebraMap E L x))
    (hK : ∀ y : K, τ (algebraMap K L y) = τ' (algebraMap K L y)) : τ = τ' := by
  have htop : (⊤ : Subfield L) ≤ τ.toRingHom.eqLocusField τ'.toRingHom := by
    rw [← hL]
    exact sup_le (by rintro _ ⟨x, rfl⟩; exact hE x) (by rintro _ ⟨x, rfl⟩; exact hK x)
  exact AlgHom.ext fun _ ↦ htop (Subfield.mem_top _)

/-- Base change of a finite Galois extension to the other factor of a compositum. -/
theorem isGalois_of_sup [FiniteDimensional F E] [IsGalois F E]
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤) : IsGalois K L := by
  let E' := (IsScalarTower.toAlgHom F E L).fieldRange
  let K' := (IsScalarTower.toAlgHom F K L).fieldRange
  let e : E ≃ₐ[F] E' := AlgEquiv.ofInjectiveField _
  let k : K ≃ₐ[F] K' := AlgEquiv.ofInjectiveField _
  have : FiniteDimensional F E' := e.toLinearEquiv.finiteDimensional
  have : IsGalois F E' := IsGalois.of_algEquiv e
  have h : E' ⊔ K' = ⊤ := IntermediateField.toSubfield_injective (by simpa [E', K'] using hL)
  have := IsGalois.sup_right E' K' h
  exact IsGalois.of_equiv_equiv (f := k.symm.toRingEquiv) (g := RingEquiv.refl L)
    (RingHom.ext fun x ↦ congrArg Subtype.val (k.apply_symm_apply x))

/-- The restriction of automorphisms over `K` has image the automorphisms fixing `E ∩ K`. -/
theorem range_restrict_eq_fixingSubgroup [FiniteDimensional F E] [IsGalois F E]
    [FiniteDimensional K L] [IsGalois K L] :
    (IntermediateField.restrictRestrictAlgEquivMapHom F E K L).range =
      (interField F E K L).fixingSubgroup := by
  let ρ := IntermediateField.restrictRestrictAlgEquivMapHom F E K L
  have hρ (s : L ≃ₐ[K] L) (x : E) : algebraMap E L (ρ s x) = s (algebraMap E L x) :=
    AlgEquiv.restrictNormal_commutes (s.restrictScalars F) E x
  have hfix : IntermediateField.fixedField ρ.range = interField F E K L := by
    ext x
    rw [IntermediateField.mem_fixedField_iff]
    change (∀ h ∈ ρ.range, h x = x) ↔ algebraMap E L x ∈ Set.range (algebraMap K L)
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    constructor
    · intro hx s
      rw [← hρ, hx (ρ s) ⟨s, rfl⟩]
    · rintro hx _ ⟨s, rfl⟩
      exact (algebraMap E L).injective ((hρ s x).trans (hx s))
  rw [← hfix, IntermediateField.fixingSubgroup_fixedField]

open scoped Classical in
/-- A norm seen under an embedding is the product over its extensions. -/
private theorem algHom_norm_eq_prod {Ω : Type*} [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    [FiniteDimensional F L] [FiniteDimensional E L] [Algebra.IsSeparable E L]
    (σ : E →ₐ[F] Ω) (y : L) :
    σ (Algebra.norm E y) =
      ∏ τ : {τ : L →ₐ[F] Ω // τ.comp (IsScalarTower.toAlgHom F E L) = σ}, τ.val y := by
  classical
  let : Algebra E Ω := σ.toRingHom.toAlgebra
  let : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  change algebraMap E Ω (Algebra.norm E y) = _
  rw [Algebra.norm_eq_prod_embeddings E Ω]
  let e : (L →ₐ[E] Ω) ≃ {τ : L →ₐ[F] Ω // τ.comp (IsScalarTower.toAlgHom F E L) = σ} :=
    { toFun := fun τ ↦ ⟨τ.restrictScalars F, AlgHom.ext τ.commutes⟩
      invFun := fun τ ↦ { τ.val.toRingHom with
        commutes' := fun x ↦ DFunLike.congr_fun τ.property x }
      left_inv := fun τ ↦ AlgHom.ext fun _ ↦ rfl
      right_inv := fun τ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl) }
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- Every embedding of a normal extension is a fixed embedding composed with an automorphism. -/
theorem exists_algEquiv_comp_eq {Ω : Type*} [Field Ω] [Algebra F Ω] [Normal F E]
    (j σ : E →ₐ[F] Ω) : ∃ g : E ≃ₐ[F] E, σ = j.comp (g : E →ₐ[F] E) := by
  let : Algebra E Ω := j.toRingHom.toAlgebra
  let : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
  exact ⟨(Normal.algHomEquivAut F Ω E) σ, ((Normal.algHomEquivAut F Ω E).symm_apply_apply σ).symm⟩

/-- The product of the conjugated norms over a Mackey transversal evaluates the norm polynomial. -/
theorem prod_map_norm_eq_aeval_normPoly [FiniteDimensional F E] [IsGalois F E]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] [FiniteDimensional F L]
    [FiniteDimensional E L] [FiniteDimensional K L]
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {Γ : Finset (E ≃ₐ[F] E)} (hΓ : IsMackeyTransversal F E K L Γ)
    (Ω : Type*) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (b : K) (c : E) {P : F[X]}
    (hP : P.map (algebraMap F Ω) = normPoly F Ω b) :
    ∏ g ∈ Γ, g (Algebra.norm E (algebraMap E L (g.symm c) + algebraMap K L b)) = aeval c P := by
  classical
  have : IsGalois K L := isGalois_of_sup (F := F) hL
  have : Algebra.IsSeparable F L := .trans F K L
  have : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable F E L
  let j : E →ₐ[F] Ω := IsAlgClosed.lift
  let iE := IsScalarTower.toAlgHom F E L
  let iK := IsScalarTower.toAlgHom F K L
  let above (g : {g // g ∈ Γ}) := {τ : L →ₐ[F] Ω // τ.comp iE = j.comp (g.val : E →ₐ[F] E)}
  let restrict (a : Σ g, above g) : K →ₐ[F] Ω := a.2.val.comp iK
  have hcompl := Subgroup.isComplement_iff_existsUnique_inv_mul_mem.mp hΓ
  have hinj : Function.Injective restrict := by
    rintro ⟨g, τ⟩ ⟨g', τ'⟩ hτ
    have hrel : g.val⁻¹ * g'.val ∈ (interField F E K L).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      obtain ⟨y, hy⟩ : algebraMap E L x ∈ Set.range (algebraMap K L) := hx
      have hs : g.val x = g'.val x := j.injective <| calc
        j (g.val x) = τ.val (algebraMap E L x) := (DFunLike.congr_fun τ.property x).symm
        _ = τ'.val (algebraMap E L x) := by
          rw [← hy]
          exact DFunLike.congr_fun hτ y
        _ = j (g'.val x) := DFunLike.congr_fun τ'.property x
      change g.val.symm (g'.val x) = x
      rw [← hs, AlgEquiv.symm_apply_apply]
    have hgg' : g = g' := (hcompl g'.val).unique hrel
      (by simp)
    subst g'
    congr
    apply Subtype.ext
    refine algHom_ext_of_sup hL ?_ (DFunLike.congr_fun hτ)
    exact DFunLike.congr_fun (τ.property.trans τ'.property.symm)
  have hsurj : Function.Surjective restrict := by
    intro ι
    let : Algebra K Ω := ι.toRingHom.toAlgebra
    let : IsScalarTower F K Ω := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
    let τ₀ : L →ₐ[F] Ω := (IsAlgClosed.lift : L →ₐ[K] Ω).restrictScalars F
    obtain ⟨g₀, hg₀⟩ := exists_algEquiv_comp_eq j (τ₀.comp iE)
    obtain ⟨g, hg, -⟩ := hcompl g₀
    have hr : (g.val⁻¹ * g₀)⁻¹ ∈ (interField F E K L).fixingSubgroup :=
      (interField F E K L).fixingSubgroup.inv_mem hg
    rw [← range_restrict_eq_fixingSubgroup (F := F) (E := E) (K := K) (L := L)] at hr
    obtain ⟨s, hs⟩ := hr
    let τ := τ₀.comp (s.restrictScalars F : L →ₐ[F] L)
    have ht : τ.comp iE = j.comp (g.val : E →ₐ[F] E) := by
      ext x
      have hcomm := AlgEquiv.restrictNormal_commutes (s.restrictScalars F) E x
      change algebraMap E L ((IntermediateField.restrictRestrictAlgEquivMapHom F E K L s) x)
        = s (algebraMap E L x) at hcomm
      rw [hs] at hcomm
      change τ₀ (s (algebraMap E L x)) = j (g.val x)
      rw [← hcomm]
      have heq : g₀ * (g.val⁻¹ * g₀)⁻¹ = g.val := by group
      exact (DFunLike.congr_fun hg₀ _).trans (congrArg (fun u : E ≃ₐ[F] E ↦ j (u x)) heq)
    refine ⟨⟨⟨g.val, g.property⟩, τ, ht⟩, AlgHom.ext fun x ↦ ?_⟩
    change τ₀ (s (algebraMap K L x)) = ι x
    rw [s.commutes]
    exact (IsAlgClosed.lift : L →ₐ[K] Ω).commutes x
  apply j.injective
  change j (∏ g ∈ Γ, g (Algebra.norm E (algebraMap E L (g.symm c) + algebraMap K L b))) =
    j (aeval c P)
  rw [← aeval_algHom_apply, aeval_def, ← eval_map, hP, normPoly, eval_prod, map_prod,
    ← Finset.prod_attach Γ]
  calc
    _ = ∏ g : {g // g ∈ Γ}, ∏ τ : above g, (j c + τ.val (iK b)) := by
      apply Finset.prod_congr rfl
      intro g _
      rw [show j (g.val (Algebra.norm E _)) = (j.comp (g.val : E →ₐ[F] E)) (Algebra.norm E _) from
        rfl, algHom_norm_eq_prod]
      apply Finset.prod_congr rfl
      intro τ _
      rw [map_add]
      have ht := DFunLike.congr_fun τ.property (g.val.symm c)
      change τ.val (algebraMap E L (g.val.symm c)) = j (g.val (g.val.symm c)) at ht
      rw [ht, AlgEquiv.apply_symm_apply]
      rfl
    _ = ∏ a : Σ g, above g, (j c + restrict a b) := (Fintype.prod_sigma' _).symm
    _ = _ := by
      exact Fintype.prod_equiv (Equiv.ofBijective restrict ⟨hinj, hsurj⟩) _ _ fun _ ↦ by
        rw [eval_add, eval_X, eval_C]
        rfl

/-- In a compositum of maximal degree over `K`, the trivial automorphism represents the
single coset of the Mackey transversal. -/
theorem isMackeyTransversal_singleton_one [FiniteDimensional F E] [IsGalois F E]
    [FiniteDimensional K L]
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    (hdeg : Module.finrank K L = Module.finrank F E) :
    IsMackeyTransversal F E K L {1} := by
  have : IsGalois K L := isGalois_of_sup (F := F) hL
  let ρ := IntermediateField.restrictRestrictAlgEquivMapHom F E K L
  have hinj : Function.Injective ρ := by
    intro a b hab
    have hmaps : (a.restrictScalars F : L →ₐ[F] L) = (b.restrictScalars F : L →ₐ[F] L) := by
      refine algHom_ext_of_sup hL (fun x ↦ ?_) fun x ↦ (a.commutes x).trans (b.commutes x).symm
      change (a.restrictScalars F) (algebraMap E L x) =
        (b.restrictScalars F) (algebraMap E L x)
      rw [← AlgEquiv.restrictNormal_commutes (a.restrictScalars F) E,
        ← AlgEquiv.restrictNormal_commutes (b.restrictScalars F) E]
      exact congrArg (fun g : E ≃ₐ[F] E ↦ algebraMap E L (g x)) hab
    exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun hmaps x
  have hsurj := (hinj.bijective_of_nat_card_le (by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, hdeg])).2
  have hr : ρ.range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
  rw [range_restrict_eq_fixingSubgroup] at hr
  unfold IsMackeyTransversal
  rw [Finset.coe_singleton, Subgroup.isComplement_singleton_left, hr, Subgroup.coe_top]

/-- The norm of a sum from the two factors of a compositum of maximal degree is the evaluation
of the norm polynomial of the summand in `K`. -/
theorem norm_add_eq_aeval_normPoly [FiniteDimensional F E] [IsGalois F E]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] [FiniteDimensional F L]
    [FiniteDimensional E L] [FiniteDimensional K L]
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    (hdeg : Module.finrank K L = Module.finrank F E)
    (Ω : Type*) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (b : K) (c : E) {P : F[X]}
    (hP : P.map (algebraMap F Ω) = normPoly F Ω b) :
    Algebra.norm E (algebraMap E L c + algebraMap K L b) = aeval c P := by
  have h₁ : (1 : E ≃ₐ[F] E).symm c = c := rfl
  simpa [h₁] using prod_map_norm_eq_aeval_normPoly hL
    (isMackeyTransversal_singleton_one hL hdeg) Ω b c hP

/-- A generator of one factor of a compositum generates the compositum over the other factor. -/
theorem adjoin_singleton_eq_top_of_sup (x : E) (hx : IntermediateField.adjoin F {x} = ⊤)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤) :
    IntermediateField.adjoin K {algebraMap E L x} = ⊤ := by
  let A := IntermediateField.adjoin K {algebraMap E L x}
  let iE := IsScalarTower.toAlgHom F E L
  have hm : x ∈ (A.restrictScalars F).comap iE :=
    IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
  have hle := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hm)
  rw [hx] at hle
  have hE := IntermediateField.comap_eq_top_iff.mp (top_unique hle)
  apply IntermediateField.toSubfield_eq_top.mp
  apply top_unique
  rw [← hL]
  exact sup_le (fun _ hy ↦ hE hy) (by rintro _ ⟨y, rfl⟩; exact A.algebraMap_mem y)


/-- In a compositum, restriction from `Gal(L/K)` to `Gal(E/F)` is injective. -/
theorem restrictRestrict_injective [FiniteDimensional F E] [IsGalois F E]
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤) :
    haveI : IsGalois K L := isGalois_of_sup (F := F) hL
    Function.Injective (IntermediateField.restrictRestrictAlgEquivMapHom F E K L) := by
  have : IsGalois K L := isGalois_of_sup (F := F) hL
  intro a b hab
  have hmaps : (a.restrictScalars F : L →ₐ[F] L) = (b.restrictScalars F : L →ₐ[F] L) := by
    refine algHom_ext_of_sup hL (fun x ↦ ?_) fun x ↦ (a.commutes x).trans (b.commutes x).symm
    change (a.restrictScalars F) (algebraMap E L x) =
      (b.restrictScalars F) (algebraMap E L x)
    rw [← AlgEquiv.restrictNormal_commutes (a.restrictScalars F) E,
      ← AlgEquiv.restrictNormal_commutes (b.restrictScalars F) E]
    exact congrArg (fun g : E ≃ₐ[F] E ↦ algebraMap E L (g x)) hab
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun hmaps x

/-- In a compositum, `|Gal(E / E ∩ K)| = [L : K]`. -/
theorem card_fixingSubgroup_interField [FiniteDimensional F E] [IsGalois F E]
    [FiniteDimensional K L]
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤) :
    Nat.card (interField F E K L).fixingSubgroup = Module.finrank K L := by
  have : IsGalois K L := isGalois_of_sup (F := F) hL
  rw [← range_restrict_eq_fixingSubgroup, ← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr (MonoidHom.ofInjective (restrictRestrict_injective hL)).toEquiv.symm

end WeilConverse.DepthBounded
