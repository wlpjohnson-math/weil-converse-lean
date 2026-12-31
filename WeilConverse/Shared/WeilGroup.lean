module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.DedekindDomain.Different
public import WeilConverse.Shared.LocalFields

/-! # Weil groups and their finite-dimensional complex representations

The fields of `WeilGroupData` are shared inputs. Depth and the Artin conductor are defined by the
upper filtration and the invariant subspaces of the actual Mathlib representation.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory ValuativeRel LocalConstants

namespace WeilConverse.Shared

universe u

/-- A non-archimedean local field with the valuation and topology of §2.1. Bundling lets the
Weil-group package range over fields and their finite extensions in one universe. -/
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

/-- The local Weil group and its extension subgroups, from John Tate, *Number theoretic
background* (1979), (1.1), (1.4.1) and (1.4.5), with the upper filtration from Jean-Pierre
Serre, *Local Fields*, Ch. IV, §§2–3 (in particular §2, Propositions 7 and 9).
The tame restriction identity is
Colin J. Bushnell and Guy Henniart,
*Higher ramification and the local Langlands correspondence*, §1.2, Lemma 1.
See also the depth-bounded paper, §2.2 and Lemma 2.3(iii). Frobenius degree is measured using arithmetic
Frobenius. The topology on inertia is its topology as a subgroup of the absolute Galois group. -/
structure WeilGroupData where
  /-- `W_F ⊆ G_F`. -/
  group : ∀ F : LocalField.{u}, Subgroup (Field.absoluteGaloisGroup F)
  /-- `W_F` is dense in `G_F` (Tate, *Number theoretic background* (1979), (1.4.1)). -/
  groupDense : ∀ F : LocalField.{u}, Dense (group F : Set (Field.absoluteGaloisGroup F))
  /-- `G_F^v ⊆ W_F` for `v ≥ 0`, with `G_F^0 = I_F`. -/
  upper : ∀ F : LocalField.{u}, ℝ → Subgroup (group F)
  /-- Inertia is compact for the induced Krull topology (Pierre Deligne, *Les constantes
  des équations fonctionnelles des fonctions L* (1973), §§2.2.2 and 2.2.4). -/
  inertiaCompact : ∀ F : LocalField.{u}, IsCompact (upper F 0 : Set (group F))
  /-- `G_F^v` is normal. -/
  upperNormal : ∀ (F : LocalField.{u}) (v : ℝ), 0 ≤ v → (upper F v).Normal
  /-- The upper filtration is decreasing on the nonnegative indices. -/
  upperAntitone : ∀ (F : LocalField.{u}) {v w : ℝ}, 0 ≤ v → v ≤ w → upper F w ≤ upper F v
  /-- Every open neighborhood of `1` in inertia contains `G_F^v` for large `v`. In the
  inverse-limit filtration, each finite Galois quotient has trivial upper groups for large `v`
  (Jean-Pierre Serre, *Local Fields*, Ch. IV, §3, Proposition 14 and Remark 1 after its proof). -/
  upperCofinal : ∀ (F : LocalField.{u}) (U : Set (upper F 0)), IsOpen U → 1 ∈ U →
    ∃ r : ℝ, 0 ≤ r ∧ ∀ v > r, ∀ x : upper F 0, (x : group F) ∈ upper F v → x ∈ U
  /-- The closure of the union of the positive upper groups is pro-`p`, expressed by its
  finite continuous quotients. -/
  wildProP : ∀ (F : LocalField.{u}) (Q : Type u) [Group Q] [Finite Q]
    [TopologicalSpace Q] [DiscreteTopology Q],
    ∀ f : (⨆ v : {v : ℝ // 0 < v}, upper F v).topologicalClosure →* Q,
      Continuous f → Function.Surjective f → IsPGroup (ringChar 𝓀[F]) Q
  /-- Every finite continuous quotient of tame inertia is cyclic of order prime to the residue
  characteristic `p` (Jean-Pierre Serre, *Local Fields*, Ch. IV, §2, Propositions 7 and 9 and their
  corollaries; see also §2.2 and the proof of Lemma 2.5(i) in the depth-bounded paper). A continuous
  homomorphism killing the positive upper groups kills their closure `P_F`. The quotient `I_F/P_F`
  is the same for either choice of Frobenius generator. -/
  tameProcyclic : ∀ (F : LocalField.{u}) (Q : Type u) [Group Q] [Finite Q]
    [TopologicalSpace Q] [DiscreteTopology Q], ∀ f : upper F 0 →* Q,
      Continuous f → Function.Surjective f →
      (∀ v > 0, ∀ x : upper F 0, (x : group F) ∈ upper F v → f x = 1) →
        IsCyclic Q ∧ (Nat.card Q).Coprime (ringChar 𝓀[F])
  /-- The degree homomorphism sends arithmetic Frobenius to `1` in `ℤ`. -/
  frobeniusDegree : ∀ F : LocalField.{u}, group F →* Multiplicative ℤ
  /-- The valuative relation on the algebraic closure, from the unique extension of the
  local-field valuation (Pierre Deligne, *Les constantes des équations fonctionnelles des
  fonctions L* (1973), §2.2.2). The extension from a separable closure through a purely
  inseparable extension is determined by taking powers and is independent of reciprocity. -/
  closureValuativeRel : ∀ F : LocalField.{u}, ValuativeRel (AlgebraicClosure F)
  /-- The closure valuation restricts to the valuation on `F` (Deligne, *Les constantes des
  équations fonctionnelles des fonctions L* (1973), §2.2.2), for either reciprocity convention. -/
  closureValuativeExtension : ∀ F : LocalField.{u},
    letI := closureValuativeRel F
    ValuativeExtension F (AlgebraicClosure F)
  /-- A degree-`d` element acts on the residue field of the closure by the `d`-th power of
  arithmetic Frobenius `x ↦ x ^ q` (Tate, *Number theoretic background* (1979), (1.4.1)).
  For negative `d` the equation applies the inverse iterate by moving the positive power to
  the image side. In particular degree `-1` gives geometric Frobenius. The degree and its
  residue action are fixed for both choices of reciprocity. -/
  frobeniusAction : ∀ (F : LocalField.{u}) (g : group F),
    letI := closureValuativeRel F
    let d := (frobeniusDegree F g).toAdd
    let q := Nat.card 𝓀[F]
    ∀ x : 𝒪[AlgebraicClosure F], ∃ y : 𝒪[AlgebraicClosure F],
      (y : AlgebraicClosure F) =
        (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g.val) x ∧
      IsLocalRing.residue _ y ^ (q ^ (-d).toNat) = IsLocalRing.residue _ x ^ (q ^ d.toNat)
  /-- `W_F / I_F ≃ ℤ`, with the indicated generator. -/
  frobeniusSurjective : ∀ F : LocalField.{u}, Function.Surjective (frobeniusDegree F)
  /-- `I_F` is the kernel of the Frobenius degree. -/
  frobeniusKernel : ∀ F : LocalField.{u}, (frobeniusDegree F).ker = upper F 0
  /-- The inclusion `W_K → W_F` for a finite separable extension. -/
  inclusion : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K], group K →* group F
  /-- The chosen embedding of the closures for the inclusion of `W_K` in `W_F`. -/
  closureEmbedding : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K], AlgebraicClosure F →ₐ[F] AlgebraicClosure K
  /-- The inclusion agrees with Galois restriction along that embedding. -/
  inclusionCommutes : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (σ : group K) (x : AlgebraicClosure F),
    closureEmbedding F K
      ((show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from (inclusion F K σ).val) x) =
      (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ.val) (closureEmbedding F K x)
  /-- Inclusions in finite separable towers agree up to conjugation by an element of `W_F`.
  This transports the subgroup inclusions of John Tate, *Number theoretic background*, (1.1),
  along separately chosen closure embeddings. In the classical model, identify the residue fields
  of the closures with a fixed `𝔽̄_p` for each residue characteristic `p`. Choose the closure
  embeddings to induce integral powers of the `p`-Frobenius under these identifications. Such
  powers can extend any given map on the finite residue fields and lift to closure embeddings
  by unramified extension theory (Jean-Pierre Serre, *Local Fields*, Ch. I, §7). The discrepancy
  in a tower fixes the residue field of `F`, so its residue action is an integral power of the
  `q_F`-Frobenius and it belongs to `W_F` by Tate (1.4.1). Arithmetic and geometric Frobenius
  generate the same subgroup of residue automorphisms. See the proof of Lemma 2.10 in the
  depth-bounded paper for the use of these tower inclusions. -/
  inclusionTower : ∀ (F E L : LocalField.{u}) [Algebra F E] [Algebra E L] [Algebra F L]
    [IsScalarTower F E L] [FiniteDimensional F E] [FiniteDimensional E L]
    [FiniteDimensional F L] [Algebra.IsSeparable F E] [Algebra.IsSeparable E L]
    [Algebra.IsSeparable F L],
    ∃ s : group F, ∀ σ : group L,
      inclusion F L σ = s * inclusion F E (inclusion E L σ) * s⁻¹
  /-- `W_K` is a subgroup of `W_F`. -/
  inclusionInjective : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K], Function.Injective (inclusion F K)
  /-- `W_K` has index `[K:F]` in `W_F`. -/
  inclusionIndex : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K], (inclusion F K).range.index = Module.finrank F K
  /-- The inertia index of the extension subgroup is the ramification index (Serre, Ch. IV,
  §1, Proposition 2, with the inertia identification of Ch. I, §7). -/
  inertiaIndex : ∀ (F K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K],
    ((inclusion F K).range.subgroupOf (upper F 0)).index = ramificationIdx F K
  /-- `W_K` is open in the Weil topology, in which inertia is open with its Krull topology
  (Tate, *Number theoretic background* (1979), (1.1) and (1.4.1)). -/
  inclusionOpen : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K],
    IsOpen ((upper F 0).subtype ⁻¹' ((inclusion F K).range : Set (group F)))
  /-- Every open subgroup of finite index arises from a finite separable extension. -/
  subgroupCorrespondence : ∀ (F : LocalField.{u}) (H : Subgroup (group F)), H.FiniteIndex →
    IsOpen ((upper F 0).subtype ⁻¹' (H : Set (group F))) →
    ∃ (K : LocalField.{u}) (a : Algebra F K) (f : @Module.Finite F K _ _ a.toModule)
      (s : @Algebra.IsSeparable F K _ _ a), (@inclusion F K a f s).range = H
  /-- For `v > 0` and `K/F` tame, `G_K^{e(K/F)v} = G_F^v` under inclusion. -/
  upperTame : ∀ (F K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K], IsTame F K → ∀ v > 0,
      (upper K ((ramificationIdx F K : ℝ) * v)).map (inclusion F K) = upper F v

variable {W : WeilGroupData.{u}} {F K : LocalField.{u}}

/-- A complex representation of `W_F`, before imposing finite dimension and open inertia kernel. -/
abbrev WeilRep (W : WeilGroupData.{u}) (F : LocalField.{u}) := Rep.{u} ℂ (W.group F)

/-- A representation as in §1.2 and §2.2: finite-dimensional with open kernel on inertia. -/
def IsWeilRep (ρ : WeilRep W F) : Prop :=
  FiniteDimensional ℂ ρ.V ∧ IsOpen (((ρ.ρ.comp (W.upper F 0).subtype).ker) : Set (W.upper F 0))

/-- Irreducibility of a Weil representation: it is nonzero with no proper nonzero invariant
subspace. The monoid-algebra module makes the invariant subspaces into ordinary submodules. -/
def IsIrreducible (ρ : WeilRep W F) : Prop :=
  IsWeilRep ρ ∧ Nontrivial ρ.V ∧
    ∀ U : Submodule (MonoidAlgebra ℂ (W.group F)) ρ.ρ.asModule, U = ⊥ ∨ U = ⊤

/-- The dimension of the underlying complex vector space. -/
noncomputable def repDim (ρ : WeilRep W F) : ℕ := Module.finrank ℂ ρ.V

/-- The determinant character of the underlying complex representation. -/
noncomputable def repDet (ρ : WeilRep W F) : W.group F →* ℂˣ := (LinearMap.det.comp ρ.ρ).toHomUnits

/-- The depth `inf {r ≥ 0 | ρ(G_F^v) = 1 for all v > r}` of §1.2 and §2.2. -/
noncomputable def repDepth (ρ : WeilRep W F) : ℝ :=
  sInf {r | 0 ≤ r ∧ ∀ v > r, ∀ g ∈ W.upper F v, ρ.ρ g = 1}

/-- The Artin conductor in §2.2, as inertia codimension plus the integral of the
upper-ramification codimensions. The ranks and subtraction in the integrand are real-valued. -/
noncomputable def artinConductor (ρ : WeilRep W F) : ℝ :=
  ((repDim ρ : ℝ) - Module.finrank ℂ (Representation.invariants (ρ.ρ.comp (W.upper F 0).subtype))) +
    (∫ v in Set.Ioi (0 : ℝ),
      ((repDim ρ : ℝ) -
        Module.finrank ℂ (Representation.invariants (ρ.ρ.comp (W.upper F v).subtype))))

/-- Induction of a representation from the finite-index subgroup `W_K` of `W_F`, §2.2. -/
noncomputable def induce (W : WeilGroupData.{u}) (F K : LocalField.{u}) [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (ρ : WeilRep W K) : WeilRep W F :=
  Rep.ind (W.inclusion F K) ρ

/-- The tensor product used for twisting Weil representations, §1.2. -/
noncomputable def repTensor (ρ σ : WeilRep W F) : WeilRep W F := Rep.of (ρ.ρ.tprod σ.ρ)

scoped infixr:70 " ⊗ " => repTensor

/-- The direct sum of two Weil representations, as in Proposition 2.6(i). -/
noncomputable def repSum (ρ σ : WeilRep W F) : WeilRep W F := Rep.of (ρ.ρ.prod σ.ρ)

/-- The direct sum over the finite set of Mackey representatives in Proposition 3.4(i). -/
noncomputable def repDirectSum {ι : Type u} (ρ : ι → WeilRep W F) : WeilRep W F :=
  Rep.of (Representation.directSum (fun i ↦ (ρ i).ρ))

end WeilConverse.Shared
