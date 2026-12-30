module

public import WeilConverse.DepthBounded.CharacterForms
public import WeilConverse.DepthBounded.DepthTwoPairs
public import WeilConverse.Shared.Basic

/-! # Statements on Weil representations for the depth-bounded local converse paper

Theorem A, Corollary B and Theorem C use the nontrivial continuous additive character of §1.2.
The first assertion of Proposition 2.10 makes `LS` independent of that character. The explicit
formulas use the level-one normalization of §2.3. The character identities used by these
statements are in `Construction`, `CharacterForms` and `DepthTwoPairs`.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Polynomial ValuativeRel LocalConstants
open scoped WeilConverse.Shared

namespace WeilConverse.DepthBounded

open Shared

universe u

variable {W : WeilGroupData.{u}} {F E K L : LocalField.{u}} {geometric : Bool}
  {C : Reciprocity W geometric} {ψ : AddChar F ℂ}

/-- The first assertion of Proposition 2.10. `LS n F` is independent of the choice of nontrivial
continuous additive character. -/
theorem ls_iff_of_additive_character (D : DeligneLanglands W C) {n : ℕ} (hn : 2 ≤ n)
    {ψ' : AddChar F ℂ} (hψ : Continuous ψ) (hψ₁ : ψ ≠ 1)
    (hψ' : Continuous ψ') (hψ'₁ : ψ' ≠ 1) : LS n F D ψ ↔ LS n F D ψ' := by
  sorry

/-- Theorem A (§1.3) for any nontrivial continuous additive character, including the case
`(n, M) = (3, 1)`. The character forms are `exists_pair_of_three_le`,
`IsConstruction.prod_tateEpsilon_eq` and `IsConstruction.tateEpsilon_div_of_depth_eq`.
For the exceptional cubic pair they use `tateEpsilon_xib_eq_xib_neg` and
`IsSeparatingTwist.tateEpsilon_div`. -/
theorem theorem_a (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1) {n M : ℕ} (hn : 3 ≤ n)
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

/-- Corollary B (§1.3) for any nontrivial continuous additive character, with both depths of the
counterexamples. The representation inputs are `theorem_a` and the depth-two pairs of
`proposition_4_2`. -/
theorem corollary_b (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1) {n : ℕ} (hn : 3 ≤ n)
    (hp : n < ringChar 𝓀[F]) (hμ : ∃ ζ : F, IsPrimitiveRoot ζ n) {c : ℝ}
    (hc : c < (n : ℝ) / (n - 1)) :
    ∀ d : ℝ, (d = 1 - 1 / n ∨ Odd n ∧ d = 2 / n) →
      ∃ R R' : WeilRep W F, IsIrreducible R ∧ IsIrreducible R' ∧ repDim R = n ∧ repDim R' = n ∧
        ¬Nonempty (R ≅ R') ∧ repDet R = repDet R' ∧ repDepth R = d ∧
        TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
          repDepth τ ≤ c * repDepth R} := by
  sorry

/-- Theorem C(i) and (ii) (§1.3) for any nontrivial continuous additive character.
The character forms of (i) are `exists_pair_of_eq_two`,
`IsConstruction.tateEpsilon_eq_of_depth_le` and
`IsConstruction.tateEpsilon_div_of_depth_eq_sub_one`. The printed bound in (i) is `D - 1`,
and character depth is integral. -/
theorem theorem_c (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1) (hp : Odd (ringChar 𝓀[F])) :
    (∀ M : ℕ, 2 ≤ M → ∃ R R' : WeilRep W F,
      IsIrreducible R ∧ IsIrreducible R' ∧ repDim R = 2 ∧ repDim R' = 2 ∧
      ¬Nonempty (R ≅ R') ∧ repDet R = repDet R' ∧
      repDepth R = (M : ℝ) - 1 / 2 ∧ repDepth R' = (M : ℝ) - 1 / 2 ∧
      (∀ χ : Fˣ →* ℂˣ, IsSmooth χ → (depth χ : ℝ) ≤ (M : ℝ) - 1 / 2 - 1 →
        ∀ s : ℂ, D.epsilon (R ⊗ characterRep C χ) s ψ = D.epsilon (R' ⊗ characterRep C χ) s ψ) ∧
      ∃ χ : Fˣ →* ℂˣ, IsSmooth χ ∧ depth χ = M - 1 ∧
        D.epsilon (R ⊗ characterRep C χ) (1 / 2) ψ ≠
          D.epsilon (R' ⊗ characterRep C χ) (1 / 2) ψ) ∧
    ∀ c : ℝ, c < 1 → ¬DepthConverse 2 F D ψ (fun d ↦ c * d) := by
  sorry

section Construction

variable [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  {hψ : HasLevel ψ 1} {n M : ℕ} {ϖ : F} {t : Eˣ} {a₀ : 𝓀[F]} {ξ μ : Eˣ →* ℂˣ}

/-- Lemma 3.2(i)–(v). The character inputs are `IsConstruction.conductorExponent_mul`,
`IsConstruction.galConj_ne` and `IsConstruction.mul_apply_algebraMap`. -/
theorem lemma_3_2 (C : Reciprocity W geometric) (_A : ArtinConductor W C)
    (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    let w := n * M - 1
    let R := induce W F E (characterRep C ξ)
    let R' := induce W F E (characterRep C (ξ * μ))
    conductorExponent (ξ * μ) = w + 1 ∧
      IsLeadingElement (traceLift E ψ) (ξ * μ) (leadElt t w : Eˣ) ∧
      IsIrreducible R ∧ IsIrreducible R' ∧ ¬Nonempty (R ≅ R') ∧ repDet R = repDet R' ∧
      artinConductor R = (w : ℝ) + n ∧ artinConductor R' = (w : ℝ) + n ∧
      repDepth R = (w : ℝ) / n ∧ repDepth R' = (w : ℝ) / n ∧
      repDepth R = (M : ℝ) - 1 / n ∧ repDepth R' = (M : ℝ) - 1 / n ∧
      ∀ χ : Fˣ →* ℂˣ, IsSmooth χ →
        repDepth (R ⊗ characterRep C χ) = max (repDepth R) (depth χ : ℝ) ∧
        repDepth (R' ⊗ characterRep C χ) = max (repDepth R') (depth χ : ℝ) := by
  sorry

variable [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
  [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Algebra E L] [ValuativeExtension E L] [FiniteDimensional E L] [IsScalarTower F E L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsScalarTower F K L]

/-- Proposition 3.4(i)–(iii). Its character identities are `IsConstruction.tateEpsilon_twistChar`
and `IsConstruction.prod_tateEpsilon_div`. The twists can be reducible; the depth hypothesis
is on the actual induction. The elements at which multiplicative characters are evaluated are
exhibited as units. -/
theorem proposition_3_4 (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) (hK : IsTame F K)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ)
    (hd : repDepth (induce W F K (characterRep C χ)) < ((n * M - 1 : ℕ) : ℝ) / n)
    {b : K} (hb : IsLeadingElementOrZero (traceLift K ψ) χ b)
    {Γ : Finset (E ≃ₐ[F] E)} (hΓ : IsMackeyTransversal F E K L Γ)
    {P : F[X]}
    (hP : P.map (algebraMap F (AlgebraicClosure F)) = normPoly F (AlgebraicClosure F) b) :
    let w := n * M - 1
    let R := induce W F E (characterRep C ξ)
    let R' := induce W F E (characterRep C (ξ * μ))
    let τ := induce W F K (characterRep C χ)
    let θ := fun g ↦ twistChar L g ξ χ
    let θ' := fun g ↦ twistChar L g (ξ * μ) χ
    (Nonempty (R ⊗ τ ≅ repDirectSum (fun g : Γ ↦ induce W F L (characterRep C (θ g)))) ∧
      Nonempty (R' ⊗ τ ≅ repDirectSum (fun g : Γ ↦ induce W F L (characterRep C (θ' g))))) ∧
    (∀ g ∈ Γ, conductorExponent (θ g) = ramificationIdx E L * w + 1 ∧
      conductorExponent (θ' g) = ramificationIdx E L * w + 1 ∧
      ∃ c : Lˣ, (c : L) = algebraMap E L (g.symm (leadElt t w : E)) + algebraMap K L b ∧
        IsLeadingElement (traceLift L ψ) (θ g) c ∧
        (D.epsilon (characterRep C (θ' g)) (1 / 2) (traceLift L ψ) : ℂ) =
          ((normPullback L (galConj g μ) c)⁻¹ : ℂˣ) *
            (D.epsilon (characterRep C (θ g)) (1 / 2) (traceLift L ψ) : ℂ)) ∧
    artinConductor (R ⊗ τ) = artinConductor (R' ⊗ τ) ∧
    ∃ c : Eˣ, (c : E) = aeval (leadElt t w : E) P ∧
      ∀ s : ℂ, (D.epsilon (R' ⊗ τ) s ψ / D.epsilon (R ⊗ τ) s ψ) = (μ c)⁻¹ := by
  sorry

end Construction

section DepthTwo

variable [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  {n : ℕ} {ϖ : F} {t : Eˣ} {b : 𝓀[F]}

/-- The representation `R_b` of §4: induce the unique character `ξ_b` described by `IsXib`.
The character is supplied by `existsUnique_isXib`, the character form of Lemma 4.1. -/
noncomputable def depthTwoMember (C : Reciprocity W geometric) (hψ : HasLevel ψ 1)
    (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (b : 𝓀[F]) : WeilRep W F :=
  induce W F E (characterRep C (existsUnique_isXib h hn hodd (residueChar ψ hψ) b).exists.choose)

/-- Proposition 4.2(i) and (ii). The character inputs are `IsXib.conductorExponent_base`,
`IsXib.apply_algebraMap` and `tateEpsilon_xib_eq_xib_neg`. Part (ii) uses short exact sequence
multiplicativity to include all depth-zero twists. -/
theorem proposition_4_2 (D : DeligneLanglands W C) (_A : ArtinConductor W C) (hψ : HasLevel ψ 1)
    (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (b : 𝓀[F]) :
    let R := depthTwoMember C hψ h hn hodd
    IsIrreducible (R b) ∧ repDim (R b) = n ∧ artinConductor (R b) = (n : ℝ) + 2 ∧
      repDepth (R b) = 2 / (n : ℝ) ∧ IsTwistMinimal C (R b) ∧
      (∀ b' : 𝓀[F], repDet (R b) = repDet (R b') ∧ (Nonempty (R b ≅ R b') ↔ b = b')) ∧
      TwistEquivalent D ψ (R b) (R (-b)) {τ | IsWeilRep τ ∧ repDepth τ = 0} := by
  sorry

/-- Proposition 4.3(i)–(iii). The character identities are `IsSeparatingTwist.tateEpsilon_div`,
`exists_forall_tateEpsilon_div_ne_one` and `IsSeparatingTwist.tateEpsilon_div_ne_one_of_prime_card`.
Part (iii) uses the residue expression for the quotient in (ii) and includes existence of
twisting data for every pair of units. The extension comes from the Eisenstein polynomial
`X ^ k - vϖ` in the proof of (i), and §2.3 gives a character with the prescribed leading
element. -/
theorem proposition_4_3 (D : DeligneLanglands W C) (_A : ArtinConductor W C) (hψ : HasLevel ψ 1)
    {k : ℕ} (hk : 1 ≤ k) (h : IsKummerSetup (2 * k + 1) ϖ t) (hb : b ≠ 0) :
    let n := 2 * k + 1
    let R := depthTwoMember C hψ h (by omega) (by exact ⟨k, by omega⟩)
    (∀ (K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]
      [Algebra.IsSeparable F K] (v w : 𝒪[F]ˣ) (ϖK : K) (χ : Kˣ →* ℂˣ),
      IsSeparatingTwist ψ ϖ k v w ϖK χ →
      let τ := induce W F K (characterRep C χ)
      IsIrreducible τ ∧ repDim τ = k ∧ repDepth τ = 1 / (k : ℝ) ∧
        repDepth τ = 2 / ((n : ℝ) - 1) ∧
        repDepth τ = ((n : ℝ) / (n - 1)) * repDepth (R b) ∧
        artinConductor (R b ⊗ τ) = artinConductor (R (-b) ⊗ τ) ∧
        (D.epsilon (R b ⊗ τ) (1 / 2) ψ / D.epsilon (R (-b) ⊗ τ) (1 / 2) ψ : ℂ) =
          sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] (v : 𝒪[F]))
            (IsLocalRing.residue 𝒪[F] (w : 𝒪[F]))) ∧
    (∀ v w : 𝒪[F]ˣ, ∃ (K : LocalField.{u}) (a : Algebra F K)
      (ve : @ValuativeExtension F K _ _ _ _ a) (f : @Module.Finite F K _ _ a.toModule)
      (sep : @Algebra.IsSeparable F K _ _ a),
      letI : Algebra F K := a
      letI : ValuativeExtension F K := ve
      letI : FiniteDimensional F K := f
      letI : Algebra.IsSeparable F K := sep
      ∃ (ϖK : K) (χ : Kˣ →* ℂˣ), IsSeparatingTwist ψ ϖ k v w ϖK χ) ∧
    (∀ w : 𝒪[F]ˣ, ∃ v : 𝒪[F]ˣ,
      sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] (v : 𝒪[F]))
        (IsLocalRing.residue 𝒪[F] (w : 𝒪[F])) ≠ 1) ∧
    (Nat.card 𝓀[F] = ringChar 𝓀[F] → ∀ v w : 𝒪[F]ˣ,
      sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] (v : 𝒪[F]))
        (IsLocalRing.residue 𝒪[F] (w : 𝒪[F])) ≠ 1) := by
  sorry

/-- Corollary 4.4. The least separating depth is attained, and any twist at that depth in the
indicated rank range has dimension exactly `(n-1)/2`. The character input for attainment is
`exists_forall_tateEpsilon_div_ne_one`. -/
theorem corollary_4_4 (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (hψ : HasLevel ψ 1)
    (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (hb : b ≠ 0) :
    let k := (n - 1) / 2
    let R := depthTwoMember C hψ h hn hodd
    (∀ τ : WeilRep W F, IsIrreducible τ → repDim τ ≤ k →
      (∃ s : ℂ, D.epsilon (R b ⊗ τ) s ψ ≠ D.epsilon (R (-b) ⊗ τ) s ψ) →
      2 / ((n : ℝ) - 1) ≤ repDepth τ ∧ (repDepth τ = 2 / ((n : ℝ) - 1) → repDim τ = k)) ∧
    ∃ τ : WeilRep W F, IsIrreducible τ ∧ repDim τ = k ∧ repDepth τ = 2 / ((n : ℝ) - 1) ∧
      ∃ s : ℂ, D.epsilon (R b ⊗ τ) s ψ ≠ D.epsilon (R (-b) ⊗ τ) s ψ := by
  sorry

/-- Theorem D. This uses `proposition_4_3`, whose character form for the explicit quotient is
`IsSeparatingTwist.tateEpsilon_div`, together with `corollary_4_4`. -/
theorem theorem_d (D : DeligneLanglands W C) (_A : ArtinConductor W C) (hψ : HasLevel ψ 1)
    {k : ℕ} (hk : 1 ≤ k) (h : IsKummerSetup (2 * k + 1) ϖ t) (hb : b ≠ 0) :
    let n := 2 * k + 1
    let R := depthTwoMember C hψ h (by omega) (by exact ⟨k, by omega⟩)
    (∀ (K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]
      [Algebra.IsSeparable F K], IsTame F K → Module.finrank F K = k → ramificationIdx F K = k →
      ∀ χ : Kˣ →* ℂˣ, IsSmooth χ → depth χ = 1 →
        let τ := induce W F K (characterRep C χ)
        IsIrreducible τ ∧ repDim τ = k ∧ repDepth τ = 2 / ((n : ℝ) - 1) ∧
        ∃ (v w : 𝒪[F]ˣ) (ϖK : K), IsSeparatingTwist ψ ϖ k v w ϖK χ ∧
          (D.epsilon (R b ⊗ τ) (1 / 2) ψ / D.epsilon (R (-b) ⊗ τ) (1 / 2) ψ : ℂ) =
            sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] (v : 𝒪[F]))
              (IsLocalRing.residue 𝒪[F] (w : 𝒪[F]))) ∧
    (∃ (K : LocalField.{u}) (a : Algebra F K) (ve : @ValuativeExtension F K _ _ _ _ a)
      (f : @Module.Finite F K _ _ a.toModule) (sep : @Algebra.IsSeparable F K _ _ a),
      letI : Algebra F K := a
      letI : ValuativeExtension F K := ve
      letI : FiniteDimensional F K := f
      letI : Algebra.IsSeparable F K := sep
      IsTame F K ∧ Module.finrank F K = k ∧ ramificationIdx F K = k ∧
        ∃ χ : Kˣ →* ℂˣ, IsSmooth χ ∧ depth χ = 1 ∧
          let τ := induce W F K (characterRep C χ)
          D.epsilon (R b ⊗ τ) (1 / 2) ψ ≠ D.epsilon (R (-b) ⊗ τ) (1 / 2) ψ) ∧
    ∀ τ : WeilRep W F, IsIrreducible τ → repDim τ ≤ k →
      (∃ s : ℂ, D.epsilon (R b ⊗ τ) s ψ ≠ D.epsilon (R (-b) ⊗ τ) s ψ) →
      2 / ((n : ℝ) - 1) ≤ repDepth τ ∧ (repDepth τ = 2 / ((n : ℝ) - 1) → repDim τ = k) := by
  sorry

/-- Corollary 5.1(ii) and its two consequences for the depth-two pairs. The representation
inputs are `proposition_4_2` and `corollary_4_4`. -/
theorem corollary_5_1_depth_two (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (hψ : HasLevel ψ 1)
    (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (hb : b ≠ 0) {c : ℝ} (hc : 0 < c) :
    let R := depthTwoMember C hψ h hn hodd
    (TwistEquivalent D ψ (R b) (R (-b)) {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ c * repDepth (R b)} ↔ c < (n : ℝ) / (n - 1)) ∧
    ¬TwistEquivalent D ψ (R b) (R (-b)) {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ ((n : ℝ) / (n - 1)) * repDepth (R b)} ∧
    ¬TwistEquivalent D ψ (R b) (R (-b)) {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ (⌈repDepth (R b)⌉ : ℝ)} := by
  sorry

end DepthTwo

/-- Corollary 5.1(i) and its two consequences for the pairs of Theorem A. The hypotheses on
`R` and `R'` are the depth, agreement and separation clauses supplied by `theorem_a`. -/
theorem corollary_5_1_rank (D : DeligneLanglands W C) {n M : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ M)
    {R R' : WeilRep W F} (hd : repDepth R = (M : ℝ) - 1 / n)
    (hagree : TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n - 2 ∧ repDepth τ < M})
    (hsep : ∃ χ : Fˣ →* ℂˣ, IsSmooth χ ∧ depth χ = M ∧
      D.epsilon (R ⊗ characterRep C χ) (1 / 2) ψ ≠
        D.epsilon (R' ⊗ characterRep C χ) (1 / 2) ψ) {c : ℝ} (hc : 0 < c) :
    (TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ c * repDepth R} ↔ c < (n : ℝ) * M / ((n : ℝ) * M - 1)) ∧
    ¬TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ ((n : ℝ) / (n - 1)) * repDepth R} ∧
    ¬TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ (⌈repDepth R⌉ : ℝ)} := by
  sorry

end WeilConverse.DepthBounded
