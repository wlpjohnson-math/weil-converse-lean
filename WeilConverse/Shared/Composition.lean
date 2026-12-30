module

public import WeilConverse.Shared.Induction
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic

/-! # Reduction of twist equivalence to irreducible twists

Multiplicativity of local constants in short exact sequences reduces equality of `ε(R ⊗ τ)` and
`ε(R' ⊗ τ)` for all Weil representations `τ` of bounded depth to irreducible `τ`, by induction on
the dimension of `τ` through a subrepresentation and its quotient.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory LocalConstants
open scoped WeilConverse.Shared

namespace WeilConverse.Shared

universe u

variable {W : WeilGroupData.{u}} {F : LocalField.{u}} {geometric : Bool}
  {C : Reciprocity W geometric}

section Trivial

/-- A finite-dimensional representation that is trivial wherever a Weil representation is trivial
is a Weil representation. -/
theorem IsWeilRep.of_eq_one {τ X : WeilRep W F} (hτ : IsWeilRep τ) [FiniteDimensional ℂ X.V]
    (h : ∀ g, τ.ρ g = 1 → X.ρ g = 1) : IsWeilRep X := by
  refine ⟨inferInstance, Subgroup.isOpen_mono (fun g hg ↦ ?_) hτ.2⟩
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.subtype_apply] at hg ⊢
  exact h _ hg

/-- A representation that is trivial wherever a Weil representation is trivial has at most its
depth. -/
theorem repDepth_le_of_eq_one {τ X : WeilRep W F} (hτ : IsWeilRep τ)
    (h : ∀ g, τ.ρ g = 1 → X.ρ g = 1) : repDepth X ≤ repDepth τ :=
  csInf_le (bddBelow_repDepth_set X)
    ⟨repDepth_nonneg τ, fun _ hv g hg ↦ h g (hτ.upper_eq_one hv g hg)⟩

end Trivial

section Subquotient

variable (τ : WeilRep W F) (U : Subrepresentation τ.ρ)

/-- The subrepresentation on an invariant subspace, as an object of `Rep ℂ W_F`. -/
noncomputable abbrev subrepRep : WeilRep W F := Rep.of U.toRepresentation

/-- The quotient by an invariant subspace, as an object of `Rep ℂ W_F`. -/
noncomputable abbrev quotientRep : WeilRep W F := Rep.of U.quotient

variable {τ U}

theorem subrepRep_eq_one {g : W.group F} (hg : τ.ρ g = 1) : (subrepRep τ U).ρ g = 1 := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change τ.ρ g x = x
  rw [hg, one_apply_eq_self]

theorem quotientRep_eq_one {g : W.group F} (hg : τ.ρ g = 1) : (quotientRep τ U).ρ g = 1 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change Submodule.Quotient.mk (τ.ρ g x) = Submodule.Quotient.mk (p := U.toSubmodule) x
    rw [hg, one_apply_eq_self]

/-- The inclusion of a subrepresentation. -/
noncomputable def subrepRepι (τ : WeilRep W F) (U : Subrepresentation τ.ρ) : subrepRep τ U ⟶ τ :=
  Rep.ofHom (⟨U.toSubmodule.subtype, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩ :
    U.toRepresentation.IntertwiningMap τ.ρ)

/-- The projection onto a quotient representation. -/
noncomputable def quotientRepπ (τ : WeilRep W F) (U : Subrepresentation τ.ρ) : τ ⟶ quotientRep τ U :=
  Rep.ofHom (⟨U.toSubmodule.mkQ, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩ :
    τ.ρ.IntertwiningMap U.quotient)

/-- The short complex `0 → U → τ → τ/U → 0`. -/
noncomputable def subquotientComplex (τ : WeilRep W F) (U : Subrepresentation τ.ρ) :
    ShortComplex (WeilRep W F) :=
  ShortComplex.mk (subrepRepι τ U) (quotientRepπ τ U) (by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).2 x.2)

theorem subquotientComplex_shortExact (τ : WeilRep W F) (U : Subrepresentation τ.ρ) :
    (subquotientComplex τ U).ShortExact where
  exact := (ShortComplex.exact_map_iff_of_faithful _
      (forget₂ (Rep ℂ (W.group F)) (ModuleCat ℂ))).1 <|
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦
      ⟨(⟨x, (Submodule.Quotient.mk_eq_zero _).1 hx⟩ : U.toSubmodule), rfl⟩
  mono_f := (Rep.mono_iff_injective _).2 fun _ _ h ↦ Subtype.ext h
  epi_g := (Rep.epi_iff_surjective _).2 <| Submodule.mkQ_surjective _

end Subquotient

section Tensor

/-- Tensoring a morphism on the left by `R`. -/
noncomputable def repTensorMap (R : WeilRep W F) {X Y : WeilRep W F} (f : X ⟶ Y) :
    R ⊗ X ⟶ R ⊗ Y :=
  Rep.ofHom (ρ := (R ⊗ X).ρ) (σ := (R ⊗ Y).ρ)
    { toLinearMap := f.hom.toLinearMap.lTensor R.V
      isIntertwining' := fun g ↦ by
        change _ ∘ₗ TensorProduct.map (R.ρ g) (X.ρ g) = TensorProduct.map (R.ρ g) (Y.ρ g) ∘ₗ _
        rw [LinearMap.lTensor, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
          f.hom.isIntertwining' g, LinearMap.id_comp, LinearMap.comp_id] }

/-- The short complex `R ⊗ S`. -/
noncomputable def tensorLeftComplex (R : WeilRep W F) (S : ShortComplex (WeilRep W F)) :
    ShortComplex (WeilRep W F) :=
  ShortComplex.mk (repTensorMap R S.f) (repTensorMap R S.g) (by
    have h : S.g.hom.toLinearMap ∘ₗ S.f.hom.toLinearMap = 0 :=
      congrArg (fun φ ↦ φ.hom.toLinearMap) S.zero
    refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
    change S.g.hom.toLinearMap.lTensor R.V ∘ₗ S.f.hom.toLinearMap.lTensor R.V = 0
    rw [← LinearMap.lTensor_comp, h, LinearMap.lTensor_zero])

/-- Tensoring with a complex vector space is exact. -/
theorem tensorLeftComplex_shortExact (R : WeilRep W F) {S : ShortComplex (WeilRep W F)}
    (hS : S.ShortExact) : (tensorLeftComplex R S).ShortExact := by
  have hf : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  have hg : Function.Surjective S.g.hom := (Rep.epi_iff_surjective _).1 hS.epi_g
  have hex : Function.Exact S.f.hom.toLinearMap S.g.hom.toLinearMap :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((ShortComplex.exact_map_iff_of_faithful S
        (forget₂ (Rep ℂ (W.group F)) (ModuleCat ℂ))).2 hS.exact)
  refine
    { exact := (ShortComplex.exact_map_iff_of_faithful _
        (forget₂ (Rep ℂ (W.group F)) (ModuleCat ℂ))).1 ?_
      mono_f := (Rep.mono_iff_injective _).2 ?_
      epi_g := (Rep.epi_iff_surjective _).2 ?_ }
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (lTensor_exact R.V hex hg)
  · exact Module.Flat.lTensor_preserves_injective_linearMap (M := R.V) _ hf
  · exact LinearMap.lTensor_surjective R.V hg

end Tensor

section Twist

/-- The local constant of the zero representation is `1`. -/
theorem DeligneLanglands.epsilon_eq_one_of_subsingleton (D : DeligneLanglands W C)
    {X : WeilRep W F} (hX : Subsingleton X.V) (s : ℂ) {ψ : AddChar F ℂ} (hψ : Continuous ψ)
    (hψ₁ : ψ ≠ 1) : D.epsilon X s ψ = 1 := by
  have hz : Limits.IsZero X := (Rep.isZero_iff X).2 hX
  have hXW : IsWeilRep X := by
    refine ⟨inferInstance, ?_⟩
    have hker : (X.ρ.comp (W.upper F 0).subtype).ker = ⊤ := by
      ext g
      simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
      ext x
      exact Subsingleton.elim _ _
    rw [hker, Subgroup.coe_top]
    exact isOpen_univ
  let S := ShortComplex.mk (0 : X ⟶ X) (0 : X ⟶ X) (by simp)
  have h := D.exactSequence S (ShortComplex.Splitting.ofIsZero S hz hz hz).shortExact
    hXW hXW hXW s ψ hψ hψ₁
  exact mul_eq_left.mp h.symm

/-- Twist equivalence against all irreducible representations of depth at most `r` extends to all
Weil representations of depth at most `r`, by multiplicativity in short exact sequences. -/
theorem twistEquivalent_of_irreducible_depth_le (D : DeligneLanglands W C) {ψ : AddChar F ℂ}
    (hψ : Continuous ψ) (hψ₁ : ψ ≠ 1) {R R' : WeilRep W F} (hR : IsWeilRep R)
    (hR' : IsWeilRep R') (r : ℝ)
    (hirr : TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDepth τ ≤ r}) :
    TwistEquivalent D ψ R R' {τ | IsWeilRep τ ∧ repDepth τ ≤ r} := by
  suffices key : ∀ n : ℕ, ∀ τ : WeilRep W F, repDim τ = n → IsWeilRep τ → repDepth τ ≤ r →
      ∀ s : ℂ, D.epsilon (R ⊗ τ) s ψ = D.epsilon (R' ⊗ τ) s ψ from
    fun τ hτ ↦ key _ τ rfl hτ.1 hτ.2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro τ hn hτ hd s
  have := hτ.1
  by_cases hirrτ : IsIrreducible τ
  · exact hirr τ ⟨hirrτ, hd⟩ s
  by_cases hnt : Nontrivial τ.V
  swap
  · have hsub : Subsingleton τ.V := not_nontrivial_iff_subsingleton.1 hnt
    have h₁ : Subsingleton (R ⊗ τ).V := by
      change Subsingleton (TensorProduct ℂ R.V τ.V); infer_instance
    have h₂ : Subsingleton (R' ⊗ τ).V := by
      change Subsingleton (TensorProduct ℂ R'.V τ.V); infer_instance
    rw [D.epsilon_eq_one_of_subsingleton h₁ s hψ hψ₁,
      D.epsilon_eq_one_of_subsingleton h₂ s hψ hψ₁]
  -- a nonzero proper invariant subspace
  obtain ⟨V, hVbot, hVtop⟩ : ∃ V : Submodule (MonoidAlgebra ℂ (W.group F)) τ.ρ.asModule,
      V ≠ ⊥ ∧ V ≠ ⊤ := by
    by_contra hcon
    push Not at hcon
    exact hirrτ ⟨hτ, hnt, fun V ↦ (em (V = ⊥)).imp id (hcon V)⟩
  let U : Subrepresentation τ.ρ := Subrepresentation.ofSubmodule' V
  have hUbot : U.toSubmodule ≠ ⊥ := fun h ↦ hVbot <| (Submodule.eq_bot_iff _).2 fun x hx ↦ by
    have : x ∈ U.toSubmodule := hx
    rw [h] at this
    exact (Submodule.mem_bot ℂ).1 this
  have hUtop : U.toSubmodule ≠ ⊤ := fun h ↦ hVtop <| Submodule.eq_top_iff'.2 fun x ↦ by
    have hx : ∀ y : τ.V, y ∈ U.toSubmodule := fun y ↦ by rw [h]; trivial
    exact hx x
  -- the subrepresentation and the quotient
  have hσ : IsWeilRep (subrepRep τ U) := hτ.of_eq_one fun _ ↦ subrepRep_eq_one
  have hQ : IsWeilRep (quotientRep τ U) := hτ.of_eq_one fun _ ↦ quotientRep_eq_one
  have hdσ : repDepth (subrepRep τ U) ≤ r :=
    (repDepth_le_of_eq_one hτ fun _ ↦ subrepRep_eq_one).trans hd
  have hdQ : repDepth (quotientRep τ U) ≤ r :=
    (repDepth_le_of_eq_one hτ fun _ ↦ quotientRep_eq_one).trans hd
  have hsum : repDim (quotientRep τ U) + Module.finrank ℂ U.toSubmodule =
      Module.finrank ℂ τ.V := Submodule.finrank_quotient_add_finrank _
  have hpos : 0 < Module.finrank ℂ U.toSubmodule :=
    Nat.pos_of_ne_zero fun h ↦ hUbot (Submodule.finrank_eq_zero.1 h)
  have hlt : Module.finrank ℂ U.toSubmodule < Module.finrank ℂ τ.V :=
    Submodule.finrank_lt hUtop
  have eσ := ih _ (hn ▸ hlt) (subrepRep τ U) rfl hσ hdσ s
  have eQ := ih _ (by rw [← hn]; change _ < Module.finrank ℂ τ.V; omega) (quotientRep τ U) rfl hQ
    hdQ s
  -- multiplicativity for `R ⊗ (0 → U → τ → τ/U → 0)` and the same for `R'`
  have hSE := subquotientComplex_shortExact τ U
  have mR := D.exactSequence _ (tensorLeftComplex_shortExact R hSE) (hR.tensor hσ)
    (hR.tensor hτ) (hR.tensor hQ) s ψ hψ hψ₁
  have mR' := D.exactSequence _ (tensorLeftComplex_shortExact R' hSE) (hR'.tensor hσ)
    (hR'.tensor hτ) (hR'.tensor hQ) s ψ hψ hψ₁
  change D.epsilon (R ⊗ τ) s ψ = D.epsilon (R ⊗ subrepRep τ U) s ψ *
    D.epsilon (R ⊗ quotientRep τ U) s ψ at mR
  change D.epsilon (R' ⊗ τ) s ψ = D.epsilon (R' ⊗ subrepRep τ U) s ψ *
    D.epsilon (R' ⊗ quotientRep τ U) s ψ at mR'
  rw [mR, mR', eσ, eQ]

/-- Twist equivalence against all irreducible depth-zero representations extends to all depth-zero
Weil representations. -/
theorem twistEquivalent_of_irreducible_depth_zero (D : DeligneLanglands W C) {ψ : AddChar F ℂ}
    (hψ : Continuous ψ) (hψ₁ : ψ ≠ 1) {R R' : WeilRep W F} (hR : IsWeilRep R)
    (hR' : IsWeilRep R')
    (hirr : TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDepth τ = 0}) :
    TwistEquivalent D ψ R R' {τ | IsWeilRep τ ∧ repDepth τ = 0} := by
  have hle : ∀ τ : WeilRep W F, repDepth τ ≤ 0 ↔ repDepth τ = 0 := fun τ ↦
    ⟨fun h ↦ le_antisymm h (repDepth_nonneg τ), le_of_eq⟩
  have h := twistEquivalent_of_irreducible_depth_le D hψ hψ₁ hR hR' 0
    (fun τ hτ ↦ hirr τ ⟨hτ.1, (hle τ).1 hτ.2⟩)
  exact fun τ hτ ↦ h τ ⟨hτ.1, (hle τ).2 hτ.2⟩

end Twist

end WeilConverse.Shared
