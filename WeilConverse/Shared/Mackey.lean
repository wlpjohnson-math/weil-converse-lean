module

public import WeilConverse.Shared.Induction

/-! # Frobenius reciprocity and a criterion for sums of induced representations

* `Induction.indLift`: the map `Ind_G^H ρ → V`, `⟦h ⊗ a⟧ ↦ σ(h⁻¹) f(a)`, attached to an
  intertwining map `f : ρ → Res V` (Frobenius reciprocity);
* `Induction.exists_equiv_directSum`: if a representation `V` is spanned by the translates of the
  images of intertwining maps `f_i : ρ_i → Res V`, and its dimension is the sum of the dimensions of
  the inductions, then `V ≅ ⨁_i Ind ρ_i`.
-/

@[expose] public section

set_option autoImplicit false

open scoped MonoidAlgebra

namespace WeilConverse.Shared.Induction

open Representation

section Frobenius

variable {k : Type*} [CommRing k] {G H : Type*} [Group G] [Group H] (φ : G →* H)
  {A : Type*} [AddCommGroup A] [Module k A] (ρ : Representation k G A)
  {V : Type*} [AddCommGroup V] [Module k V] (σ : Representation k H V)
  (f : A →ₗ[k] V) (hf : ∀ g a, f (ρ g a) = σ (φ g) (f a))

/-- Frobenius reciprocity: the map `Ind ρ → V`, `⟦h ⊗ a⟧ ↦ σ(h⁻¹) f(a)`. -/
noncomputable def indLift : IndV φ ρ →ₗ[k] V :=
  Coinvariants.lift _
    (TensorProduct.lift ((Finsupp.lift (A →ₗ[k] V) k H (fun h ↦ σ h⁻¹ ∘ₗ f)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap))
    (fun g ↦ by
      ext h a
      simp [hf, ← mul_apply_eq_comp, ← map_mul])

theorem indLift_mk (h : H) (a : A) :
    indLift φ ρ σ f hf (IndV.mk φ ρ h a) = σ h⁻¹ (f a) := by
  simp [indLift]

theorem indLift_ind (h : H) (x : IndV φ ρ) :
    indLift φ ρ σ f hf (ind φ ρ h x) = σ h (indLift φ ρ σ f hf x) := by
  have : indLift φ ρ σ f hf ∘ₗ ind φ ρ h = σ h ∘ₗ indLift φ ρ σ f hf := by
    refine IndV.hom_ext _ _ fun h₂ ↦ LinearMap.ext fun a ↦ ?_
    change indLift φ ρ σ f hf (ind φ ρ h (IndV.mk φ ρ h₂ a)) =
      σ h (indLift φ ρ σ f hf (IndV.mk φ ρ h₂ a))
    rw [ind_mk, indLift_mk, indLift_mk, mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
  exact LinearMap.congr_fun this x

end Frobenius

section DirectSum

variable {G H : Type*} [Group G] [Group H] {φ : G →* H} {K : Type*} [Field K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
  {V : Type*} [AddCommGroup V] [Module K V]

/-- A representation spanned by the translates of the images of intertwining maps
`f_i : ρ_i → Res V`, of dimension the sum of the dimensions of the `Ind ρ_i`, is isomorphic to
`⨁_i Ind ρ_i`. -/
theorem exists_equiv_directSum (hφ : Function.Injective φ) [φ.range.FiniteIndex]
    [∀ i, FiniteDimensional K (A i)] [FiniteDimensional K V]
    (ρ : ∀ i, Representation K G (A i)) (σ : Representation K H V) (f : ∀ i, A i →ₗ[K] V)
    (hf : ∀ i g a, f i (ρ i g a) = σ (φ g) (f i a))
    (hspan : ∀ v : V, v ∈ Submodule.span K {w | ∃ i h a, w = σ h (f i a)})
    (hdim : ∑ i, φ.range.index * Module.finrank K (A i) = Module.finrank K V) :
    ∃ e : (DirectSum ι fun i ↦ IndV φ (ρ i)) ≃ₗ[K] V,
      ∀ h x, e (Representation.directSum (fun i ↦ ind φ (ρ i)) h x) = σ h (e x) := by
  have : ∀ i, FiniteDimensional K (IndV φ (ρ i)) := fun i ↦ finite_indV hφ (ρ i)
  have : FiniteDimensional K (DirectSum ι fun i ↦ IndV φ (ρ i)) :=
    Module.Finite.equiv (DirectSum.linearEquivFunOnFintype K ι _).symm
  let T : (DirectSum ι fun i ↦ IndV φ (ρ i)) →ₗ[K] V :=
    DirectSum.toModule K ι V fun i ↦ indLift φ (ρ i) σ (f i) (hf i)
  have hT (h : H) (x : DirectSum ι fun i ↦ IndV φ (ρ i)) :
      T (Representation.directSum (fun i ↦ ind φ (ρ i)) h x) = σ h (T x) := by
    have : T ∘ₗ Representation.directSum (fun i ↦ ind φ (ρ i)) h = σ h ∘ₗ T := by
      refine DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun y ↦ ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, Representation.directSum_apply,
        DirectSum.lmap_lof, T, DirectSum.toModule_lof, indLift_ind]
    exact LinearMap.congr_fun this x
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro v _
    refine Submodule.span_le.2 ?_ (hspan v)
    rintro _ ⟨i, h, a, rfl⟩
    refine ⟨DirectSum.lof K ι _ i (IndV.mk φ (ρ i) h⁻¹ a), ?_⟩
    simp only [T, DirectSum.toModule_lof, indLift_mk, inv_inv]
  have hrank : Module.finrank K (DirectSum ι fun i ↦ IndV φ (ρ i)) = Module.finrank K V := by
    rw [Module.finrank_directSum, ← hdim]
    exact Finset.sum_congr rfl fun i _ ↦ finrank_indV hφ (ρ i)
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hsurj
  exact ⟨LinearEquiv.ofBijective T ⟨hinj, hsurj⟩, hT⟩

end DirectSum

end WeilConverse.Shared.Induction
