module

public import WeilConverse.Shared.WeilGroup

/-! # Reciprocity, the conductor formula, and Weil local constants

These packages record the classical inputs used in the depth-bounded paper. Its statements
use the existing character-level local constants from `LocalConstants` through `tate`.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory ValuativeRel LocalConstants

namespace WeilConverse.Shared

universe u

variable {W : WeilGroupData.{u}} {F K : LocalField.{u}}

/-- The Hausdorff abelianization used in Tate, *Number theoretic background*, §1.1.
The commutator lies in inertia, which is closed and has its Krull topology in both the
Weil and Galois topologies. Its closure can therefore be taken in the induced topology. -/
abbrev WeilAbelianization (W : WeilGroupData.{u}) (F : LocalField.{u}) :=
  TopologicalAbelianization (W.group F)

/-- The quotient homomorphism to the Hausdorff abelianization of `W_F`, §2.2. -/
noncomputable def weilAbelianize (W : WeilGroupData.{u}) (F : LocalField.{u}) :
    W.group F →* WeilAbelianization W F :=
  QuotientGroup.mk' _

/-- Transfer `W_F → W_Kᵃᵇ`, used in §2.2 (C2). This is Mathlib's transfer to the subgroup
which is the image of `W_K` under inclusion. -/
noncomputable def weilTransfer (W : WeilGroupData.{u}) (F K : LocalField.{u}) [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] :
    W.group F →* WeilAbelianization W K := by
  letI : (W.inclusion F K).range.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (W.inclusionIndex F K ▸ Module.finrank_pos.ne')
  exact MonoidHom.transfer ((weilAbelianize W K).comp
    (MonoidHom.ofInjective (W.inclusionInjective F K)).symm.toMonoidHom)

/-- Local reciprocity, as in John Tate, *Number theoretic background*, (1.2.2), (W₂) and (W₃),
and Jean-Pierre Serre, *Local Fields*, Ch. XV, §2, Theorem 2 and the following remark, together
with Hasse–Arf (Ch. IV, §3 and Ch. V, §7). See §2.2 (C1)–(C4) of the depth-bounded paper.
The parameter `geometric` records whether a uniformizer maps to geometric Frobenius. -/
structure Reciprocity (W : WeilGroupData.{u}) (geometric : Bool) where
  /-- The local reciprocity isomorphism `Fˣ ≃ W_Fᵃᵇ`. -/
  art : ∀ F : LocalField.{u}, Fˣ ≃* WeilAbelianization W F
  /-- A uniformizer has the chosen Frobenius degree. -/
  uniformizer : ∀ (F : LocalField.{u}) (π : Fˣ) (g : W.group F),
    𝓋[F] (π : F) = 1 → weilAbelianize W F g = art F π →
    W.frobeniusDegree F g = Multiplicative.ofAdd (if geometric then -1 else 1)
  /-- (C1): inclusion of Weil groups on abelianizations corresponds to norm. -/
  norm : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (g : W.group K),
    weilAbelianize W F (W.inclusion F K g) =
      art F (Units.map (Algebra.norm F : K →* F) ((art K).symm (weilAbelianize W K g)))
  /-- (C2): transfer corresponds to the inclusion of multiplicative groups. -/
  transfer : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (x : W.group F),
    weilTransfer W F K x =
      art K (Units.map (algebraMap F K) ((art F).symm (weilAbelianize W F x)))
  /-- (C3): transporting an embedded finite extension by conjugation transports its reciprocity
  map by the induced field isomorphism. -/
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
  /-- (C4): reciprocity sends `U_F^m` to the abelianized image of `G_F^m`. -/
  unitImage : ∀ (F : LocalField.{u}) (m : ℕ),
    (𝒰[F] m).map (art F).toMonoidHom = (W.upper F m).map (weilAbelianize W F)
  /-- The inverse reciprocity map on inertia is continuous for the unit filtration of `Fˣ`. -/
  unitPreimageOpen : ∀ (F : LocalField.{u}) (m : ℕ),
    IsOpen {x : W.upper F 0 | (art F).symm (weilAbelianize W F x) ∈ 𝒰[F] m}
  /-- (C4): in the abelianization, the upper filtration jumps only at integer indices. -/
  upperImage : ∀ (F : LocalField.{u}) (v : ℝ), 0 ≤ v →
    (W.upper F v).map (weilAbelianize W F) =
      (W.upper F (⌈v⌉₊ : ℕ)).map (weilAbelianize W F)

variable {geometric : Bool}

/-- The representation of `W_F` on one complex line attached to a character of `Fˣ` by reciprocity,
as in §2.2. The complex line is lifted to the carrier universe of the representation category. -/
noncomputable def characterRep (C : Reciprocity W geometric) (χ : Fˣ →* ℂˣ) : WeilRep W F :=
  Rep.of ((algebraMap ℂ (Module.End ℂ (ULift.{u} ℂ))).toMonoidHom.comp
    ((Units.coeHom ℂ).comp (χ.comp ((C.art F).symm.toMonoidHom.comp (weilAbelianize W F)))))

/-- The residue degree `[k_K : k_F]` of the extension, §2.1. -/
noncomputable def residueDegree (F K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K] : ℕ :=
  Module.finrank 𝓀[F] 𝓀[K]

/-- The exponent of the different ideal in the DVR `𝒪_K`, §2.1, computed as the length of its
quotient. -/
noncomputable def differentExponent (F K : LocalField.{u}) [Algebra F K]
    [ValuativeExtension F K] : ℕ :=
  (Module.length 𝒪[K] (𝒪[K] ⧸ differentIdeal 𝒪[F] 𝒪[K])).toNat

/-- The Artin conductor identities in Jean-Pierre Serre, *Local Fields*, Ch. VI, §2,
Theorem 1′, Corollary 1′ and the corollary to Proposition 4. These are the additivity,
rank-one and induction identities in §2.2 and (2.2). The conductor itself is defined by
`artinConductor`. -/
structure ArtinConductor (W : WeilGroupData.{u}) (C : Reciprocity W geometric) : Prop where
  /-- The conductor is additive in direct sums. -/
  additivity : ∀ {F : LocalField.{u}} (ρ σ : WeilRep W F), IsWeilRep ρ → IsWeilRep σ →
    artinConductor (repSum ρ σ) = artinConductor ρ + artinConductor σ
  /-- The conductor on characters agrees with the unit-filtration conductor. -/
  character : ∀ {F : LocalField.{u}} (χ : Fˣ →* ℂˣ), IsSmooth χ →
    artinConductor (characterRep C χ) = conductorExponent χ
  /-- The induction formula (2.2) applies to all finite separable extensions. -/
  inductionFormula : ∀ (F K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (ρ : WeilRep W K), IsWeilRep ρ →
    artinConductor (induce W F K ρ) =
      residueDegree F K * (artinConductor ρ + differentExponent F K * repDim ρ)

/-- The normalized absolute value of a nonzero element, used in (ε4). -/
noncomputable def normAbs (β : Fˣ) : ℝ :=
  (Nat.card 𝓀[F] : ℝ) ^ (-(𝓋[F] (β : F)).untopD 0)

/-- Local constants of Weil representations. Sources are Pierre Deligne, *Les constantes des
équations fonctionnelles des fonctions L*, Théorème 4.1 and §§5.4–5.6, and John Tate, *Number
theoretic background*, (3.2.6.2), (3.4.4)–(3.4.6) and (3.4.8). See §2.3 of the depth-bounded
paper. Inductivity is stated in degree zero, by writing the virtual representation as a
difference of two representations of equal dimension. The normalization on characters is the
existing Tate constant, including its unramified value. All identities apply to Weil
representations and nontrivial continuous additive characters. -/
structure DeligneLanglands (W : WeilGroupData.{u}) (C : Reciprocity W geometric) where
  /-- `ε(ρ,s,ψ)` is nonzero. Fields below specify its values on the paper's domain. -/
  epsilon : ∀ {F : LocalField.{u}}, WeilRep W F → ℂ → AddChar F ℂ → ℂˣ
  /-- Local constants are invariant under isomorphism. -/
  iso : ∀ {F : LocalField.{u}} {ρ σ : WeilRep W F}, IsWeilRep ρ → Nonempty (ρ ≅ σ) →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 → epsilon ρ s ψ = epsilon σ s ψ
  /-- (ε1): the local constant of a direct sum is the product. -/
  additivity : ∀ {F : LocalField.{u}} (ρ σ : WeilRep W F), IsWeilRep ρ → IsWeilRep σ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 →
      epsilon (repSum ρ σ) s ψ = epsilon ρ s ψ * epsilon σ s ψ
  /-- Multiplicativity in a short exact sequence (Deligne, Théorème 4.1(1) and (5.2)). -/
  exactSequence : ∀ {F : LocalField.{u}} (S : ShortComplex (WeilRep W F)), S.ShortExact →
    IsWeilRep S.X₁ → IsWeilRep S.X₂ → IsWeilRep S.X₃ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 →
      epsilon S.X₂ s ψ = epsilon S.X₁ s ψ * epsilon S.X₃ s ψ
  /-- (ε2): the rank-one central value is Tate's local constant. -/
  tate : ∀ {F : LocalField.{u}} (χ : Fˣ →* ℂˣ) (ψ : AddChar F ℂ) (l : ℤ),
    IsSmooth χ → HasLevel ψ l → (epsilon (characterRep C χ) (1 / 2) ψ : ℂ) = tateEpsilon χ ψ
  /-- (ε3): dependence on `s` for a level-one additive character. -/
  parameter : ∀ {F : LocalField.{u}} (ρ : WeilRep W F), IsWeilRep ρ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), HasLevel ψ 1 →
      (epsilon ρ s ψ : ℂ) = epsilon ρ (1 / 2) ψ *
        (Nat.card 𝓀[F] : ℂ) ^ ((↑(artinConductor ρ) - repDim ρ) * (1 / 2 - s))
  /-- (ε4): dependence on the additive character. -/
  additiveShift : ∀ {F : LocalField.{u}} (ρ : WeilRep W F), IsWeilRep ρ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 → ∀ (β : Fˣ) (g : W.group F),
      weilAbelianize W F g = C.art F β →
      (epsilon ρ s (ψ.mulShift (β : F)) : ℂ) =
        (repDet ρ g : ℂ) * (normAbs β : ℂ) ^ ((repDim ρ : ℂ) * (s - 1 / 2)) * epsilon ρ s ψ
  /-- Inductivity in degree zero, the input to (ε5). -/
  inductionDegreeZero : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (ρ σ : WeilRep W K), IsWeilRep ρ → IsWeilRep σ →
      repDim ρ = repDim σ → ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 →
        epsilon (induce W F K ρ) s ψ / epsilon (induce W F K σ) s ψ =
          epsilon ρ s (traceLift K ψ) / epsilon σ s (traceLift K ψ)

end WeilConverse.Shared
