module

public import Mathlib

@[expose] public section

/-!
# Depth-bounded local converse: twists of dimension up to `n - 2` do not suffice

Theorem A and Corollary B of *Depth-bounded converse theorems fail up to rank `n - 2`* (Dec. 2026), for the
Weil group of a non-archimedean local field `F` of any characteristic.

**Conditional statements.** The classical inputs are explicit hypotheses of each theorem, never
axioms: a Weil group with its upper filtration (`W : WeilGroupData`), local reciprocity
(`C : Reciprocity W geometric`, either normalization), local constants of Weil representations
(`D : DeligneLanglands W C`) and the induction formula for Artin conductors
(`A : ArtinConductor W C`). The theorems hold for every structure satisfying these fields.

**Conventions.** `𝒪[K]`, `𝓂[K]`, `𝓀[K]` are Mathlib's; `𝓋[K]` is the normalized valuation,
`𝒰[K] m = U_K^m`, `𝔭[K] m = 𝔭_K^m`. `tateEpsilon θ ψ = ε(θ, 1/2, ψ)` by Tate's Gauss-sum formula.
-/

open CategoryTheory ValuativeRel

namespace LSRank

universe u

/-! ## Valuations, characters and Tate's local constant -/

section AddValuation

variable {K : Type*} [Field K]

/-- The unit filtration `U^m = {u : v u = 0, v (u - 1) ≥ m}`. -/
def unitFiltration (v : AddValuation K (WithTop ℤ)) (m : ℕ) : Subgroup Kˣ where
  carrier := {u | v (u : K) = 0 ∧ ((m : ℤ) : WithTop ℤ) ≤ v ((u : K) - 1)}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simp [ha, hb], ?_⟩
    have h : ((a * b : Kˣ) : K) - 1 = a * (b - 1) + (a - 1) := by push_cast; ring
    rw [h]
    exact v.map_le_add (by rwa [v.map_mul, ha, zero_add]) ha'
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    have hinv : v ((a⁻¹ : Kˣ) : K) = 0 := by
      have h : v ((a : K) * ((a⁻¹ : Kˣ) : K)) = 0 := by simp
      rwa [v.map_mul, ha, zero_add] at h
    refine ⟨hinv, ?_⟩
    have h : ((a⁻¹ : Kˣ) : K) - 1 = ((a⁻¹ : Kˣ) : K) * (1 - a) := by
      rw [mul_sub, mul_one, Units.inv_mul]
    rwa [h, v.map_mul, hinv, zero_add, v.map_sub_swap]

/-- The fractional ideal `𝔭^m = {x | v x ≥ m}`, `m ∈ ℤ`. -/
def primeZPow (v : AddValuation K (WithTop ℤ)) (m : ℤ) : AddSubgroup K where
  carrier := {x | (m : WithTop ℤ) ≤ v x}
  zero_mem' := by simp
  add_mem' := fun hx hy ↦ v.map_le_add hx hy
  neg_mem' := fun {x} hx ↦ by simpa [v.map_neg] using hx

end AddValuation

section Field

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

open scoped Classical in
/-- The normalized valuation: `v_K(0) = ∞`, `v_K(x) = -log |x|` in `ℤᵐ⁰` otherwise. -/
noncomputable def normalizedValuation : AddValuation K (WithTop ℤ) :=
  AddValuation.of
    (fun x ↦ if x = 0 then ⊤ else
      ((-WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x)) : ℤ) :
        WithTop ℤ))
    (by simp) (by simp)
    (fun x y ↦ by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      by_cases hxy : x + y = 0
      · simp [hxy]
      have h (z : K) (hz : z ≠ 0) :
          IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K z) ≠ 0 :=
        (_root_.map_ne_zero _).2 ((Valuation.ne_zero_iff _).2 hz)
      rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy, min_le_iff, WithTop.coe_le_coe,
        WithTop.coe_le_coe, neg_le_neg_iff, neg_le_neg_iff, WithZero.log_le_log (h _ hxy) (h _ hx),
        WithZero.log_le_log (h _ hxy) (h _ hy), map_le_map_iff, map_le_map_iff]
      exact (valuation K).map_add' x y)
    (fun x y ↦ by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have h (z : K) (hz : z ≠ 0) :
          IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K z) ≠ 0 :=
        (_root_.map_ne_zero _).2 ((Valuation.ne_zero_iff _).2 hz)
      rw [ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy, map_mul, map_mul,
        WithZero.log_mul (h _ hx) (h _ hy), neg_add, WithTop.coe_add])

@[inherit_doc] scoped notation "𝓋[" K "]" => normalizedValuation K
/-- `𝒰[K] m = U_K^m`. -/
scoped notation "𝒰[" K "]" => unitFiltration (normalizedValuation K)
/-- `𝔭[K] m = 𝔭_K^m`. -/
scoped notation "𝔭[" K "]" => primeZPow (normalizedValuation K)

end Field

/-- An extension of valuative fields makes `𝒪[L]` an `𝒪[K]`-algebra. -/
instance hasExtension_valuation {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] : (valuation K).HasExtension (valuation L) where
  val_isEquiv_comap x y := by
    rw [Valuation.comap_apply, Valuation.comap_apply, ← Valuation.Compatible.vle_iff_le,
      ← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

section Extension

variable (K L : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L]

/-- The ramification index `e(L/K)`. -/
noncomputable def ramificationIdx : ℕ :=
  𝓂[L].ramificationIdx 𝒪[K]

/-- `L/K` is tame: the residue characteristic does not divide `e(L/K)`. -/
def IsTame : Prop :=
  ¬ ringChar 𝓀[K] ∣ ramificationIdx K L

end Extension

/-- The additive character `ψ ∘ Tr_{K/k}`. -/
noncomputable def traceLift {k : Type*} [Field k] (K : Type*) [Field K] [Algebra k K] {R : Type*}
    [CommRing R] (ψ : AddChar k R) : AddChar K R :=
  ψ.compAddMonoidHom (Algebra.trace k K).toAddMonoidHom

section Characters

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- `θ` is smooth: trivial on some `U_K^m`. -/
def IsSmooth (θ : Kˣ →* ℂˣ) : Prop :=
  ∃ m : ℕ, ∀ u ∈ 𝒰[K] m, θ u = 1

/-- The conductor exponent `a(θ)` (junk value `0` if `θ` is not smooth). -/
noncomputable def conductorExponent (θ : Kˣ →* ℂˣ) : ℕ :=
  sInf {a | ∀ u ∈ 𝒰[K] a, θ u = 1}

/-- The depth `d(θ) = max(a(θ) - 1, 0)`. -/
noncomputable def depth (θ : Kˣ →* ℂˣ) : ℕ :=
  conductorExponent θ - 1

/-- `ψ` has level `ℓ`: trivial on `𝔭_K^ℓ`, not on `𝔭_K^(ℓ-1)`. -/
def HasLevel (ψ : AddChar K ℂ) (l : ℤ) : Prop :=
  (∀ x ∈ 𝔭[K] l, ψ x = 1) ∧ ∃ x ∈ 𝔭[K] (l - 1), ψ x ≠ 1

/-- The level of `ψ` (junk value `0` if there is none). -/
noncomputable def level (ψ : AddChar K ℂ) : ℤ :=
  sInf {l | ∀ x ∈ 𝔭[K] l, ψ x = 1}

variable (K) in
/-- `∑_{u ∈ U_K^m/U_K^n} f(u)`, cosets represented by `Quotient.out`. -/
noncomputable def unitQuotientSum (m n : ℕ) (f : Kˣ → ℂ) : ℂ :=
  ∑ᶠ x : 𝒰[K] m ⧸ (𝒰[K] n).subgroupOf (𝒰[K] m), f (x.out : 𝒰[K] m)

/-- Tate's sum `q_K^{-a/2} ∑_{u ∈ U_K/U_K^a} θ⁻¹(c u) ψ(c u)`, `a = a(θ)`. -/
noncomputable def tateGaussSum (θ : Kˣ →* ℂˣ) (ψ : AddChar K ℂ) (c : Kˣ) : ℂ :=
  (((Nat.card 𝓀[K] : ℝ) ^ (-(conductorExponent θ : ℝ) / 2) : ℝ) : ℂ) *
    unitQuotientSum K 0 (conductorExponent θ)
      (fun u ↦ ((θ⁻¹ (c * u) : ℂˣ) : ℂ) * ψ ((c * u : Kˣ) : K))

/-- Tate's local constant `ε(θ, 1/2, ψ)`, with a chosen `c`, `v_K(c) = ℓ(ψ) - a(θ)`. -/
noncomputable def tateEpsilon (θ : Kˣ →* ℂˣ) (ψ : AddChar K ℂ) : ℂ :=
  tateGaussSum θ ψ
    (Classical.epsilon fun c : Kˣ ↦ 𝓋[K] (c : K) = (level ψ - conductorExponent θ : ℤ))

end Characters

/-! ## Weil groups and their representations -/

/-- A non-archimedean local field, bundled. -/
structure LocalField where
  /-- The carrier field. -/
  carrier : Type u
  [field : Field carrier]
  [valuativeRel : ValuativeRel carrier]
  [topology : TopologicalSpace carrier]
  [isLocalField : IsNonarchimedeanLocalField carrier]

attribute [instance] LocalField.field LocalField.valuativeRel LocalField.topology
  LocalField.isLocalField

instance : CoeSort LocalField.{u} (Type u) := ⟨LocalField.carrier⟩

/-- Weil groups `W_F ⊆ G_F` with upper filtration, Frobenius degree and the subgroups `W_K`. -/
structure WeilGroupData where
  /-- `W_F ⊆ G_F`. -/
  group : ∀ F : LocalField.{u}, Subgroup (Field.absoluteGaloisGroup F)
  /-- `W_F` is dense in `G_F`. -/
  groupDense : ∀ F : LocalField.{u}, Dense (group F : Set (Field.absoluteGaloisGroup F))
  /-- The upper filtration `G_F^v`, `v ≥ 0`; `G_F^0 = I_F`. -/
  upper : ∀ F : LocalField.{u}, ℝ → Subgroup (group F)
  /-- Inertia is compact. -/
  inertiaCompact : ∀ F : LocalField.{u}, IsCompact (upper F 0 : Set (group F))
  /-- `G_F^v` is normal. -/
  upperNormal : ∀ (F : LocalField.{u}) (v : ℝ), 0 ≤ v → (upper F v).Normal
  /-- The filtration is decreasing. -/
  upperAntitone : ∀ (F : LocalField.{u}) {v w : ℝ}, 0 ≤ v → v ≤ w → upper F w ≤ upper F v
  /-- Every neighbourhood of `1` in inertia contains `G_F^v` for large `v`. -/
  upperCofinal : ∀ (F : LocalField.{u}) (U : Set (upper F 0)), IsOpen U → 1 ∈ U →
    ∃ r : ℝ, 0 ≤ r ∧ ∀ v > r, ∀ x : upper F 0, (x : group F) ∈ upper F v → x ∈ U
  /-- Wild inertia is pro-`p`. -/
  wildProP : ∀ (F : LocalField.{u}) (Q : Type u) [Group Q] [Finite Q]
    [TopologicalSpace Q] [DiscreteTopology Q],
    ∀ f : (⨆ v : {v : ℝ // 0 < v}, upper F v).topologicalClosure →* Q,
      Continuous f → Function.Surjective f → IsPGroup (ringChar 𝓀[F]) Q
  /-- Finite quotients of tame inertia are cyclic of order prime to `p`. -/
  tameProcyclic : ∀ (F : LocalField.{u}) (Q : Type u) [Group Q] [Finite Q]
    [TopologicalSpace Q] [DiscreteTopology Q], ∀ f : upper F 0 →* Q,
      Continuous f → Function.Surjective f →
      (∀ v > 0, ∀ x : upper F 0, (x : group F) ∈ upper F v → f x = 1) →
        IsCyclic Q ∧ (Nat.card Q).Coprime (ringChar 𝓀[F])
  /-- The degree `W_F → ℤ`; arithmetic Frobenius has degree `1`. -/
  frobeniusDegree : ∀ F : LocalField.{u}, group F →* Multiplicative ℤ
  /-- The valuative relation on `F̄`. -/
  closureValuativeRel : ∀ F : LocalField.{u}, ValuativeRel (AlgebraicClosure F)
  /-- It extends that of `F`. -/
  closureValuativeExtension : ∀ F : LocalField.{u},
    letI := closureValuativeRel F
    ValuativeExtension F (AlgebraicClosure F)
  /-- A degree-`d` element acts on the residue field of `F̄` by `x ↦ x ^ (q ^ d)`. -/
  frobeniusAction : ∀ (F : LocalField.{u}) (g : group F),
    letI := closureValuativeRel F
    let d := (frobeniusDegree F g).toAdd
    let q := Nat.card 𝓀[F]
    ∀ x : 𝒪[AlgebraicClosure F], ∃ y : 𝒪[AlgebraicClosure F],
      (y : AlgebraicClosure F) =
        (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g.val) x ∧
      IsLocalRing.residue _ y ^ (q ^ (-d).toNat) = IsLocalRing.residue _ x ^ (q ^ d.toNat)
  /-- The degree is surjective. -/
  frobeniusSurjective : ∀ F : LocalField.{u}, Function.Surjective (frobeniusDegree F)
  /-- Its kernel is inertia. -/
  frobeniusKernel : ∀ F : LocalField.{u}, (frobeniusDegree F).ker = upper F 0
  /-- The inclusion `W_K → W_F` for `K/F` finite separable. -/
  inclusion : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K], group K →* group F
  /-- The embedding `F̄ → K̄` underlying it. -/
  closureEmbedding : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K], AlgebraicClosure F →ₐ[F] AlgebraicClosure K
  /-- The inclusion is Galois restriction along that embedding. -/
  inclusionCommutes : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (σ : group K) (x : AlgebraicClosure F),
    closureEmbedding F K
      ((show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from (inclusion F K σ).val) x) =
      (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ.val) (closureEmbedding F K x)
  /-- Inclusions in towers agree up to conjugation in `W_F`. -/
  inclusionTower : ∀ (F E L : LocalField.{u}) [Algebra F E] [Algebra E L] [Algebra F L]
    [IsScalarTower F E L] [FiniteDimensional F E] [FiniteDimensional E L]
    [FiniteDimensional F L] [Algebra.IsSeparable F E] [Algebra.IsSeparable E L]
    [Algebra.IsSeparable F L],
    ∃ s : group F, ∀ σ : group L,
      inclusion F L σ = s * inclusion F E (inclusion E L σ) * s⁻¹
  /-- The inclusion is injective. -/
  inclusionInjective : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K], Function.Injective (inclusion F K)
  /-- `[W_F : W_K] = [K : F]`. -/
  inclusionIndex : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K], (inclusion F K).range.index = Module.finrank F K
  /-- `[I_F : I_F ∩ W_K] = e(K/F)`. -/
  inertiaIndex : ∀ (F K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K],
    ((inclusion F K).range.subgroupOf (upper F 0)).index = ramificationIdx F K
  /-- `W_K` is open. -/
  inclusionOpen : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K],
    IsOpen ((upper F 0).subtype ⁻¹' ((inclusion F K).range : Set (group F)))
  /-- Every open subgroup of finite index is some `W_K`. -/
  subgroupCorrespondence : ∀ (F : LocalField.{u}) (H : Subgroup (group F)), H.FiniteIndex →
    IsOpen ((upper F 0).subtype ⁻¹' (H : Set (group F))) →
    ∃ (K : LocalField.{u}) (a : Algebra F K) (f : @Module.Finite F K _ _ a.toModule)
      (s : @Algebra.IsSeparable F K _ _ a), (@inclusion F K a f s).range = H
  /-- For `K/F` tame and `v > 0`, `G_K^{e(K/F) v} = G_F^v`. -/
  upperTame : ∀ (F K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K], IsTame F K → ∀ v > 0,
      (upper K ((ramificationIdx F K : ℝ) * v)).map (inclusion F K) = upper F v

section Reps

variable {W : WeilGroupData.{u}} {F K : LocalField.{u}}

/-- Complex representations of `W_F`. -/
abbrev WeilRep (W : WeilGroupData.{u}) (F : LocalField.{u}) := Rep.{u} ℂ (W.group F)

/-- Finite-dimensional with open kernel on inertia. -/
def IsWeilRep (ρ : WeilRep W F) : Prop :=
  FiniteDimensional ℂ ρ.V ∧ IsOpen (((ρ.ρ.comp (W.upper F 0).subtype).ker) : Set (W.upper F 0))

/-- An irreducible Weil representation. -/
def IsIrreducible (ρ : WeilRep W F) : Prop :=
  IsWeilRep ρ ∧ Nontrivial ρ.V ∧
    ∀ U : Submodule (MonoidAlgebra ℂ (W.group F)) ρ.ρ.asModule, U = ⊥ ∨ U = ⊤

/-- The dimension. -/
noncomputable def repDim (ρ : WeilRep W F) : ℕ := Module.finrank ℂ ρ.V

/-- The determinant. -/
noncomputable def repDet (ρ : WeilRep W F) : W.group F →* ℂˣ := (LinearMap.det.comp ρ.ρ).toHomUnits

/-- The depth `inf {r ≥ 0 | ρ(G_F^v) = 1 for all v > r}`. -/
noncomputable def repDepth (ρ : WeilRep W F) : ℝ :=
  sInf {r | 0 ≤ r ∧ ∀ v > r, ∀ g ∈ W.upper F v, ρ.ρ g = 1}

/-- The Artin conductor: codimension of the inertia invariants plus the integral over `v > 0` of
the codimension of the `G_F^v`-invariants. -/
noncomputable def artinConductor (ρ : WeilRep W F) : ℝ :=
  ((repDim ρ : ℝ) - Module.finrank ℂ (Representation.invariants (ρ.ρ.comp (W.upper F 0).subtype))) +
    (∫ v in Set.Ioi (0 : ℝ),
      ((repDim ρ : ℝ) -
        Module.finrank ℂ (Representation.invariants (ρ.ρ.comp (W.upper F v).subtype))))

/-- Induction from `W_K` to `W_F`. -/
noncomputable def induce (W : WeilGroupData.{u}) (F K : LocalField.{u}) [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (ρ : WeilRep W K) : WeilRep W F :=
  Rep.ind (W.inclusion F K) ρ

/-- The tensor product. -/
noncomputable def repTensor (ρ σ : WeilRep W F) : WeilRep W F := Rep.of (ρ.ρ.tprod σ.ρ)

@[inherit_doc] scoped infixr:70 " ⊗ " => repTensor

end Reps

/-! ## The hypothesis packages -/

section Packages

variable {W : WeilGroupData.{u}} {F K : LocalField.{u}}

/-- The Hausdorff abelianization of `W_F`. -/
abbrev WeilAbelianization (W : WeilGroupData.{u}) (F : LocalField.{u}) :=
  TopologicalAbelianization (W.group F)

/-- The map `W_F → W_Fᵃᵇ`. -/
noncomputable def weilAbelianize (W : WeilGroupData.{u}) (F : LocalField.{u}) :
    W.group F →* WeilAbelianization W F :=
  QuotientGroup.mk' _

/-- The transfer `W_F → W_Kᵃᵇ`. -/
noncomputable def weilTransfer (W : WeilGroupData.{u}) (F K : LocalField.{u}) [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] :
    W.group F →* WeilAbelianization W K := by
  letI : (W.inclusion F K).range.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (W.inclusionIndex F K ▸ Module.finrank_pos.ne')
  exact MonoidHom.transfer ((weilAbelianize W K).comp
    (MonoidHom.ofInjective (W.inclusionInjective F K)).symm.toMonoidHom)

/-- Local reciprocity `Fˣ ≃ W_Fᵃᵇ` with Proposition 2.2(i)–(iv); `geometric` fixes the normalization. -/
structure Reciprocity (W : WeilGroupData.{u}) (geometric : Bool) where
  /-- The reciprocity isomorphism. -/
  art : ∀ F : LocalField.{u}, Fˣ ≃* WeilAbelianization W F
  /-- A uniformizer has Frobenius degree `-1` (geometric) or `1` (arithmetic). -/
  uniformizer : ∀ (F : LocalField.{u}) (π : Fˣ) (g : W.group F),
    𝓋[F] (π : F) = 1 → weilAbelianize W F g = art F π →
    W.frobeniusDegree F g = Multiplicative.ofAdd (if geometric then -1 else 1)
  /-- Proposition 2.2(i): inclusion corresponds to the norm. -/
  norm : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (g : W.group K),
    weilAbelianize W F (W.inclusion F K g) =
      art F (Units.map (Algebra.norm F : K →* F) ((art K).symm (weilAbelianize W K g)))
  /-- Proposition 2.2(ii): transfer corresponds to `Fˣ ⊆ Kˣ`. -/
  transfer : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (x : W.group F),
    weilTransfer W F K x =
      art K (Units.map (algebraMap F K) ((art F).symm (weilAbelianize W F x)))
  /-- Proposition 2.2(iii): compatibility with conjugation. -/
  conjugation : ∀ (F K K' : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] [Algebra F K'] [FiniteDimensional F K']
    [Algebra.IsSeparable F K'] (g : K ≃ₐ[F] K') (s : W.group F),
    (∀ (x : K) (y : AlgebraicClosure F),
      W.closureEmbedding F K y = algebraMap K (AlgebraicClosure K) x →
      W.closureEmbedding F K' ((show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from s.val) y) =
        algebraMap K' (AlgebraicClosure K') (g x)) →
    ∀ (h : W.group K) (h' : W.group K'), W.inclusion F K' h' = s * W.inclusion F K h * s⁻¹ →
      (art K').symm (weilAbelianize W K' h') =
        Units.map (g : K →* K') ((art K).symm (weilAbelianize W K h))
  /-- Proposition 2.2(iv): `U_F^m` corresponds to the image of `G_F^m`. -/
  unitImage : ∀ (F : LocalField.{u}) (m : ℕ),
    (𝒰[F] m).map (art F).toMonoidHom = (W.upper F m).map (weilAbelianize W F)
  /-- The inverse of reciprocity is continuous on inertia. -/
  unitPreimageOpen : ∀ (F : LocalField.{u}) (m : ℕ),
    IsOpen {x : W.upper F 0 | (art F).symm (weilAbelianize W F x) ∈ 𝒰[F] m}
  /-- Proposition 2.2(iv): the abelianized filtration jumps only at integers. -/
  upperImage : ∀ (F : LocalField.{u}) (v : ℝ), 0 ≤ v →
    (W.upper F v).map (weilAbelianize W F) =
      (W.upper F (⌈v⌉₊ : ℕ)).map (weilAbelianize W F)

variable {geometric : Bool}

/-- The one-dimensional representation of `W_F` attached to `χ : Fˣ →* ℂˣ` by reciprocity. -/
noncomputable def characterRep (C : Reciprocity W geometric) (χ : Fˣ →* ℂˣ) : WeilRep W F :=
  Rep.of ((algebraMap ℂ (Module.End ℂ (ULift.{u} ℂ))).toMonoidHom.comp
    ((Units.coeHom ℂ).comp (χ.comp ((C.art F).symm.toMonoidHom.comp (weilAbelianize W F)))))

/-- The residue degree `f(K/F)`. -/
noncomputable def residueDegree (F K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K] : ℕ :=
  Module.finrank 𝓀[F] 𝓀[K]

/-- The exponent of the different of `K/F`. -/
noncomputable def differentExponent (F K : LocalField.{u}) [Algebra F K]
    [ValuativeExtension F K] : ℕ :=
  (Module.length 𝒪[K] (𝒪[K] ⧸ differentIdeal 𝒪[F] 𝒪[K])).toNat

/-- The induction formula for Artin conductors. -/
structure ArtinConductor (W : WeilGroupData.{u}) (C : Reciprocity W geometric) : Prop where
  /-- `a(Ind ρ) = f(K/F) (a(ρ) + d(K/F) dim ρ)`. -/
  inductionFormula : ∀ (F K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (ρ : WeilRep W K), IsWeilRep ρ →
    artinConductor (induce W F K ρ) =
      residueDegree F K * (artinConductor ρ + differentExponent F K * repDim ρ)

/-- `|β|_F = q_F^{-v_F(β)}`. -/
noncomputable def normAbs (β : Fˣ) : ℝ :=
  (Nat.card 𝓀[F] : ℝ) ^ (-(𝓋[F] (β : F)).untopD 0)

/-- Local constants `ε(ρ, s, ψ)` of Weil representations (Deligne–Langlands). -/
structure DeligneLanglands (W : WeilGroupData.{u}) (C : Reciprocity W geometric) where
  /-- `ε(ρ, s, ψ)`. -/
  epsilon : ∀ {F : LocalField.{u}}, WeilRep W F → ℂ → AddChar F ℂ → ℂˣ
  /-- Proposition 2.6(i): multiplicativity in short exact sequences. -/
  exactSequence : ∀ {F : LocalField.{u}} (S : ShortComplex (WeilRep W F)), S.ShortExact →
    IsWeilRep S.X₁ → IsWeilRep S.X₂ → IsWeilRep S.X₃ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 →
      epsilon S.X₂ s ψ = epsilon S.X₁ s ψ * epsilon S.X₃ s ψ
  /-- Proposition 2.6(ii): on characters, the central value is Tate's local constant. -/
  tate : ∀ {F : LocalField.{u}} (χ : Fˣ →* ℂˣ) (ψ : AddChar F ℂ) (l : ℤ),
    IsSmooth χ → HasLevel ψ l → (epsilon (characterRep C χ) (1 / 2) ψ : ℂ) = tateEpsilon χ ψ
  /-- Proposition 2.6(iii): dependence on `s`. -/
  parameter : ∀ {F : LocalField.{u}} (ρ : WeilRep W F), IsWeilRep ρ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), HasLevel ψ 1 →
      (epsilon ρ s ψ : ℂ) = epsilon ρ (1 / 2) ψ *
        (Nat.card 𝓀[F] : ℂ) ^ ((↑(artinConductor ρ) - repDim ρ) * (1 / 2 - s))
  /-- Proposition 2.6(iv): dependence on `ψ`. -/
  additiveShift : ∀ {F : LocalField.{u}} (ρ : WeilRep W F), IsWeilRep ρ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 → ∀ (β : Fˣ) (g : W.group F),
      weilAbelianize W F g = C.art F β →
      (epsilon ρ s (ψ.mulShift (β : F)) : ℂ) =
        (repDet ρ g : ℂ) * (normAbs β : ℂ) ^ ((repDim ρ : ℂ) * (s - 1 / 2)) * epsilon ρ s ψ
  /-- Proposition 2.6(v): inductivity in degree zero. -/
  inductionDegreeZero : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (ρ σ : WeilRep W K), IsWeilRep ρ → IsWeilRep σ →
      repDim ρ = repDim σ → ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 →
        epsilon (induce W F K ρ) s ψ / epsilon (induce W F K σ) s ψ =
          epsilon ρ s (traceLift K ψ) / epsilon σ s (traceLift K ψ)

/-- `ρ` and `σ` have equal `ε(· ⊗ τ, s, ψ)` for every `τ` in `twists` and every `s`. -/
def TwistEquivalent {C : Reciprocity W geometric} (D : DeligneLanglands W C) (ψ : AddChar F ℂ)
    (ρ σ : WeilRep W F) (twists : Set (WeilRep W F)) : Prop :=
  ∀ τ ∈ twists, ∀ s : ℂ, D.epsilon (ρ ⊗ τ) s ψ = D.epsilon (σ ⊗ τ) s ψ

/-- No character twist lowers the depth of `ρ`. -/
def IsTwistMinimal (C : Reciprocity W geometric) (ρ : WeilRep W F) : Prop :=
  ∀ χ : Fˣ →* ℂˣ, IsSmooth χ → repDepth ρ ≤ repDepth (ρ ⊗ characterRep C χ)

end Packages

/-! # Statements -/

/-- **Theorem A.** For `3 ≤ n < p` and `μ_n ⊂ F`, and every `M ≥ 1`, there are non-isomorphic
irreducible, twist-minimal `R, R'` of dimension `n`, with equal determinant and depth `M - 1/n`,
whose local constants agree for all irreducible twists of dimension `≤ n - 2` and depth `< M`,
and differ at `s = 1/2` for a character twist of depth `M`. -/
theorem theorem_a {W : WeilGroupData.{u}} {F : LocalField.{u}} {geometric : Bool}
    {C : Reciprocity W geometric} {ψ : AddChar F ℂ} (D : DeligneLanglands W C)
    (A : ArtinConductor W C) (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1) {n M : ℕ} (hn : 3 ≤ n)
    (hp : n < ringChar 𝓀[F]) (hμ : ∃ ζ : F, IsPrimitiveRoot ζ n) (hM : 1 ≤ M) :
    ∃ R R' : WeilRep W F, IsIrreducible R ∧ IsIrreducible R' ∧ repDim R = n ∧ repDim R' = n ∧
      ¬Nonempty (R ≅ R') ∧ repDet R = repDet R' ∧
      repDepth R = (M : ℝ) - 1 / n ∧ repDepth R' = (M : ℝ) - 1 / n ∧
      IsTwistMinimal C R ∧ IsTwistMinimal C R' ∧
      TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n - 2 ∧ repDepth τ < M} ∧
      ∃ χ : Fˣ →* ℂˣ, IsSmooth χ ∧ depth χ = M ∧
        D.epsilon (R ⊗ characterRep C χ) (1 / 2) ψ ≠
          D.epsilon (R' ⊗ characterRep C χ) (1 / 2) ψ := by
  sorry

/-- **Corollary B.** For `3 ≤ n < p`, `μ_n ⊂ F` and `c < n/(n-1)`, at depth `d = 1 - 1/n` (and
`d = 2/n` for odd `n`) there are non-isomorphic irreducible `R, R'` of dimension `n` with equal
determinant whose local constants agree for all irreducible twists of dimension `≤ ⌊n/2⌋` and
depth `≤ c d`. -/
theorem corollary_b {W : WeilGroupData.{u}} {F : LocalField.{u}} {geometric : Bool}
    {C : Reciprocity W geometric} {ψ : AddChar F ℂ} (D : DeligneLanglands W C)
    (A : ArtinConductor W C) (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1) {n : ℕ} (hn : 3 ≤ n)
    (hp : n < ringChar 𝓀[F]) (hμ : ∃ ζ : F, IsPrimitiveRoot ζ n) {c : ℝ}
    (hc : c < (n : ℝ) / (n - 1)) :
    ∀ d : ℝ, (d = 1 - 1 / n ∨ Odd n ∧ d = 2 / n) →
      ∃ R R' : WeilRep W F, IsIrreducible R ∧ IsIrreducible R' ∧ repDim R = n ∧ repDim R' = n ∧
        ¬Nonempty (R ≅ R') ∧ repDet R = repDet R' ∧ repDepth R = d ∧
        TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
          repDepth τ ≤ c * repDepth R} := by
  sorry

end LSRank
