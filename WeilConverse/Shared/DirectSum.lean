module

public import WeilConverse.Shared.Basic

/-! # Finite direct sums of Weil representations

For a finite family of Weil representations, `repDirectSum` is a Weil representation, its Artin
conductor is the sum of the conductors, and its local constant is the product of the local
constants (by Proposition 2.6(i), that is, multiplicativity in short exact sequences). The proof inducts on the
index type, splitting off one summand with `DirectSum.lequivProdDirectSum`.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace WeilConverse.Shared

universe u

variable {W : WeilGroupData.{u}} {F : LocalField.{u}}

/-- The Artin conductor is an isomorphism invariant. -/
theorem artinConductor_eq_of_iso {ρ σ : WeilRep W F} (e : ρ ≅ σ) :
    artinConductor ρ = artinConductor σ := by
  let f := (Representation.equivOfIso e).toLinearEquiv
  have hf (g : W.group F) (x : ρ.V) : f (ρ.ρ g x) = σ.ρ g (f x) := Rep.hom_comm_apply e.hom g x
  have hdim : repDim ρ = repDim σ := f.finrank_eq
  have key (v : ℝ) : Module.finrank ℂ (Representation.invariants (σ.ρ.comp (W.upper F v).subtype)) =
      Module.finrank ℂ (Representation.invariants (ρ.ρ.comp (W.upper F v).subtype)) := by
    have hmap : Representation.invariants (σ.ρ.comp (W.upper F v).subtype) =
        (Representation.invariants (ρ.ρ.comp (W.upper F v).subtype)).map (f : ρ.V →ₗ[ℂ] σ.V) := by
      ext y
      constructor
      · intro hy
        refine ⟨f.symm y, fun g ↦ f.injective ?_, f.apply_symm_apply y⟩
        change f (ρ.ρ g (f.symm y)) = f (f.symm y)
        rw [hf, f.apply_symm_apply]
        exact hy g
      · rintro ⟨x, hx, rfl⟩ g
        change σ.ρ g (f x) = f x
        rw [← hf]
        exact congrArg f (hx g)
    rw [hmap, LinearEquiv.finrank_map_eq]
  simp only [artinConductor, hdim, key]

/-- Reindexing a direct sum along an equivalence. -/
theorem nonempty_repDirectSum_equiv {α β : Type u} (e : α ≃ β) (ρ : β → WeilRep W F) :
    Nonempty (repDirectSum ρ ≅ repDirectSum fun a ↦ ρ (e a)) := by
  classical
  let L : (DirectSum β fun b ↦ (ρ b).V) ≃ₗ[ℂ] DirectSum α fun a ↦ (ρ (e a)).V :=
    DirectSum.lequivCongrLeft ℂ e.symm
  refine ⟨Rep.mkIso (Representation.Equiv.mk L fun g ↦ LinearMap.ext fun x ↦ ?_)⟩
  refine DFinsupp.ext fun a ↦ ?_
  change L (Representation.directSum (fun b ↦ (ρ b).ρ) g x) a =
    Representation.directSum (fun a ↦ (ρ (e a)).ρ) g (L x) a
  simp [L, Representation.directSum_apply, DirectSum.lmap_apply]

/-- Splitting off the summand of index `none`. -/
theorem nonempty_repDirectSum_option {α : Type u} (ρ : Option α → WeilRep W F) :
    Nonempty (repDirectSum ρ ≅ repSum (ρ none) (repDirectSum fun a ↦ ρ (some a))) := by
  classical
  let L : (DirectSum (Option α) fun i ↦ (ρ i).V) ≃ₗ[ℂ]
      (ρ none).V × DirectSum α fun a ↦ (ρ (some a)).V :=
    DirectSum.lequivProdDirectSum ℂ
  refine ⟨Rep.mkIso (Representation.Equiv.mk L fun g ↦ LinearMap.ext fun x ↦ ?_)⟩
  refine Prod.ext ?_ (DFinsupp.ext fun a ↦ ?_)
  · change (L (Representation.directSum (fun i ↦ (ρ i).ρ) g x)).1 = (ρ none).ρ g (L x).1
    simp [L, Representation.directSum_apply, DirectSum.lmap_apply]
  · change (L (Representation.directSum (fun i ↦ (ρ i).ρ) g x)).2 a =
      Representation.directSum (fun a ↦ (ρ (some a)).ρ) g (L x).2 a
    simp [L, Representation.directSum_apply, DirectSum.lmap_apply]


/-- A direct sum of two Weil representations is a Weil representation. -/
theorem IsWeilRep.repSum {ρ σ : WeilRep W F} (hρ : IsWeilRep ρ) (hσ : IsWeilRep σ) :
    IsWeilRep (repSum ρ σ) := by
  have := hρ.1
  have := hσ.1
  refine ⟨show FiniteDimensional ℂ (ρ.V × σ.V) from inferInstance, ?_⟩
  refine Subgroup.isOpen_mono (H₁ := (ρ.ρ.comp (W.upper F 0).subtype).ker ⊓
    (σ.ρ.comp (W.upper F 0).subtype).ker) ?_ (hρ.2.inter hσ.2)
  intro g hg
  simp only [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.comp_apply,
    Subgroup.subtype_apply] at hg ⊢
  change (ρ.ρ g.val).prodMap (σ.ρ g.val) = 1
  rw [hg.1, hg.2, LinearMap.prodMap_one]

/-- A zero representation is a Weil representation. -/
theorem isWeilRep_of_subsingleton {Z : WeilRep W F} (hZ : Subsingleton Z.V) : IsWeilRep Z := by
  refine ⟨inferInstance, ?_⟩
  have hker : (Z.ρ.comp (W.upper F 0).subtype).ker = ⊤ := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
    ext x
    exact Subsingleton.elim _ _
  rw [hker, Subgroup.coe_top]
  exact isOpen_univ

/-- A zero representation has Artin conductor `0`. -/
theorem artinConductor_of_subsingleton {Z : WeilRep W F} (hZ : Subsingleton Z.V) :
    artinConductor Z = 0 := by
  have h0 : repDim Z = 0 := Module.finrank_zero_of_subsingleton
  have h1 (v : ℝ) :
      Module.finrank ℂ (Representation.invariants (Z.ρ.comp (W.upper F v).subtype)) = 0 :=
    Module.finrank_zero_of_subsingleton
  simp [artinConductor, h0, h1]

variable {geometric : Bool} {C : Reciprocity W geometric}

open scoped ZeroObject in
/-- The local constant of a zero representation is `1`. -/
theorem DeligneLanglands.epsilon_of_subsingleton (D : DeligneLanglands W C) {Z : WeilRep W F}
    (hZ : Subsingleton Z.V) (s : ℂ) {ψ : AddChar F ℂ} (hψ : Continuous ψ) (hψ₁ : ψ ≠ 1) :
    D.epsilon Z s ψ = 1 := by
  have hz : Limits.IsZero Z := (Rep.isZero_iff Z).mpr hZ
  have hW := isWeilRep_of_subsingleton hZ
  let zc := ShortComplex.mk (0 : Z ⟶ Z) (0 : Z ⟶ Z) (by simp)
  have h := D.exactSequence zc (ShortComplex.Splitting.ofIsZero zc hz hz hz).shortExact
    hW hW hW s ψ hψ hψ₁
  change D.epsilon Z s ψ = D.epsilon Z s ψ * D.epsilon Z s ψ at h
  exact mul_eq_left.mp h.symm

/-- A finite direct sum of Weil representations is a Weil representation; its Artin conductor is
the sum of the conductors and its local constant the product of the local constants. -/
theorem repDirectSum_facts (D : DeligneLanglands W C) {ψ : AddChar F ℂ} (hψ : Continuous ψ)
    (hψ₁ : ψ ≠ 1) (ι : Type u) [Fintype ι] :
    ∀ ρ : ι → WeilRep W F, (∀ i, IsWeilRep (ρ i)) →
      IsWeilRep (repDirectSum ρ) ∧ artinConductor (repDirectSum ρ) = ∑ i, artinConductor (ρ i) ∧
        ∀ s, D.epsilon (repDirectSum ρ) s ψ = ∏ i, D.epsilon (ρ i) s ψ := by
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ ρ : ι → WeilRep W F,
    (∀ i, IsWeilRep (ρ i)) → IsWeilRep (repDirectSum ρ) ∧
      artinConductor (repDirectSum ρ) = ∑ i, artinConductor (ρ i) ∧
        ∀ s, D.epsilon (repDirectSum ρ) s ψ = ∏ i, D.epsilon (ρ i) s ψ) ?_ ?_ ?_ ι
  · intro α β _ e ih ρ hρ
    let : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨I⟩ := nonempty_repDirectSum_equiv e ρ
    obtain ⟨h1, h2, h3⟩ := ih (fun a ↦ ρ (e a)) fun a ↦ hρ (e a)
    have hW := isWeilRep_of_iso I.symm h1
    refine ⟨hW, ?_, fun s ↦ ?_⟩
    · rw [artinConductor_eq_of_iso I, h2]
      exact Equiv.sum_comp e (fun b ↦ artinConductor (ρ b))
    · rw [D.iso hW ⟨I⟩ s ψ hψ hψ₁, h3]
      exact Equiv.prod_comp e (fun b ↦ D.epsilon (ρ b) s ψ)
  · intro ρ _
    have hZ : Subsingleton (repDirectSum ρ).V :=
      show Subsingleton (DirectSum PEmpty fun i ↦ (ρ i).V) from inferInstance
    refine ⟨isWeilRep_of_subsingleton hZ, ?_, fun s ↦ ?_⟩
    · rw [artinConductor_of_subsingleton hZ]
      simp
    · rw [D.epsilon_of_subsingleton hZ s hψ hψ₁]
      simp
  · intro α _ ih ρ hρ
    obtain ⟨I⟩ := nonempty_repDirectSum_option ρ
    obtain ⟨h1, h2, h3⟩ := ih (fun a ↦ ρ (some a)) fun a ↦ hρ (some a)
    have hS := (hρ none).repSum h1
    have hW := isWeilRep_of_iso I.symm hS
    refine ⟨hW, ?_, fun s ↦ ?_⟩
    · rw [artinConductor_eq_of_iso I, ArtinConductor.additivity _ _ (hρ none) h1, h2,
        Fintype.sum_option]
    · rw [D.iso hW ⟨I⟩ s ψ hψ hψ₁, D.additivity _ _ (hρ none) h1 s ψ hψ hψ₁, h3,
        Fintype.prod_option]

end WeilConverse.Shared
