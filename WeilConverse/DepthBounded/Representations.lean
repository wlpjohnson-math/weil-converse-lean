module

public import WeilConverse.DepthBounded.CharacterForms
public import WeilConverse.DepthBounded.DepthTwoPairs
public import WeilConverse.Shared.Basic
public import WeilConverse.Shared.RepTheory

import WeilConverse.DepthBounded.DepthArithmetic
import WeilConverse.DepthBounded.MackeyCompositum
import WeilConverse.DepthBounded.TotallyRamified
import WeilConverse.DepthBounded.SeparatingCompositum
import WeilConverse.Shared.DirectSum
import WeilConverse.Shared.Induction
import WeilConverse.Shared.TameProbes
import WeilConverse.Shared.Compositum
import WeilConverse.Shared.Composition

/-! # Statements on Weil representations for the depth-bounded local converse paper

Theorem A, Corollary B and Theorem C use the nontrivial continuous additive character of §1.2.
The first assertion of Proposition 2.12 makes `LS` independent of that character. The explicit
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
  have key {ψ₁ ψ₂ : AddChar F ℂ} (h₁c : Continuous ψ₁) (h₁ : ψ₁ ≠ 1) (h₂c : Continuous ψ₂)
      (h₂ : ψ₂ ≠ 1) (hLS : LS n F D ψ₁) : LS n F D ψ₂ := by
    intro ρ σ hρ hσ hdρ hdσ hdet htw
    obtain ⟨β, hβ, -⟩ := existsUnique_eq_mulShift_of_continuous h₁c h₁ h₂c h₂
    subst hβ
    refine hLS ρ σ hρ hσ hdρ hdσ hdet ?_
    refine (twistEquivalent_mulShift_iff D hρ.1 hσ.1 (hdρ.trans hdσ.symm) hdet h₁c h₁ β
      fun τ (hτ : IsIrreducible τ ∧ _) ↦ hτ.1.1).1 htw
  exact ⟨key hψ hψ₁ hψ' hψ'₁, key hψ' hψ'₁ hψ hψ₁⟩

section Construction

variable [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  {hψ : HasLevel ψ 1} {n M : ℕ} {ϖ : F} {t : Eˣ} {a₀ : 𝓀[F]} {ξ μ : Eˣ →* ℂˣ}

omit [Algebra.IsSeparable F E] in
/-- `E = F(t)` with `t ^ n = ϖ` is totally ramified of degree `n`: `e(E/F) = n`. -/
theorem IsKummerSetup.ramificationIdx_eq (h : IsKummerSetup n ϖ t) : ramificationIdx F E = n := by
  have h1 := normalizedValuation_algebraMap E ϖ
  rw [h.normalizedValuation_eq_one, ← h.pow_eq, AddValuation.map_pow,
    h.normalizedValuation_t] at h1
  have h2 : ((n : ℤ) : WithTop ℤ) = ((ramificationIdx F E : ℤ) : WithTop ℤ) := by
    simpa using h1
  exact_mod_cast (WithTop.coe_inj.1 h2).symm

omit [Algebra.IsSeparable F E] in
/-- `E = F(t)` with `t ^ n = ϖ` has residue degree one. -/
theorem IsKummerSetup.residueDegree_eq (h : IsKummerSetup n ϖ t) : residueDegree F E = 1 := by
  let e : 𝓀[F] ≃ₗ[𝓀[F]] 𝓀[E] :=
    LinearEquiv.ofBijective (Algebra.linearMap 𝓀[F] 𝓀[E]) h.bijective_residueMap
  rw [residueDegree, ← e.finrank_eq, Module.finrank_self]

omit [ValuativeExtension F E] [Algebra.IsSeparable F E] in
/-- `E = F(t)` with `t ^ n = ϖ` has degree `n` over `F`. -/
theorem IsKummerSetup.finrank_eq (h : IsKummerSetup n ϖ t) : Module.finrank F E = n := by
  have hn0 : n ≠ 0 := by have := h.two_le; omega
  have hirr := irreducible_X_pow_sub_C_of_normalizedValuation_eq_one (K := F) hn0
    h.normalizedValuation_eq_one
  have hint : IsIntegral F (t : E) := Algebra.IsIntegral.isIntegral _
  have hmin : X ^ n - C ϖ = minpoly F (t : E) :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [h.pow_eq]) (monic_X_pow_sub_C ϖ hn0)
  rw [← IntermediateField.finrank_top', ← h.adjoin_eq_top, IntermediateField.adjoin.finrank hint,
    ← hmin, natDegree_X_pow_sub_C]

/-- The Artin conductor of a representation induced from a character of `E = F(t)`:
`a(Ind θ) = a(θ) + n - 1`, by (2.2) and the tame different. -/
theorem IsKummerSetup.artinConductor_induce (C : Reciprocity W geometric) (A : ArtinConductor W C)
    (h : IsKummerSetup n ϖ t) {θ : Eˣ →* ℂˣ} (hθ : IsSmooth θ) :
    artinConductor (induce W F E (characterRep C θ)) = conductorExponent θ + (n : ℝ) - 1 := by
  rw [A.inductionFormula F E _ (isWeilRep_characterRep hθ), ArtinConductor.character C θ hθ,
    differentExponent_eq_ramificationIdx_sub_one h.isTame, h.ramificationIdx_eq,
    h.residueDegree_eq, repDim_characterRep, Nat.cast_sub (by have := h.two_le; omega)]
  push_cast
  ring

/-- Lemma 3.2(iv), conductor part: `a(R) = a(R') = W + n`. -/
theorem IsConstruction.artinConductor_induce (C : Reciprocity W geometric)
    (A : ArtinConductor W C) (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    artinConductor (induce W F E (characterRep C ξ)) = ((n * M - 1 : ℕ) : ℝ) + n ∧
      artinConductor (induce W F E (characterRep C (ξ * μ))) = ((n * M - 1 : ℕ) : ℝ) + n := by
  have hξ := h.isXi.conductorExponent_eq
  have hξμ := h.conductorExponent_mul.1
  refine ⟨?_, ?_⟩
  · rw [h.isKummerSetup.artinConductor_induce C A
      (isSmooth_of_conductorExponent_pos (by omega)), hξ]
    push_cast
    ring
  · rw [h.isKummerSetup.artinConductor_induce C A
      (isSmooth_of_conductorExponent_pos (by omega)), hξμ]
    push_cast
    ring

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
  intro w R R'
  have hK := h.isKummerSetup
  have : IsGalois F E := hK.isGalois
  have hn2 := hK.two_le
  have hW3 := h.three_le
  have hξc := h.isXi.conductorExponent_eq
  obtain ⟨hξμc, hξμl⟩ := h.conductorExponent_mul
  have hξs : IsSmooth ξ := isSmooth_of_conductorExponent_pos (by omega)
  have hξμs : IsSmooth (ξ * μ) := isSmooth_of_conductorExponent_pos (by omega)
  obtain ⟨hgal1, hgal2⟩ := h.galConj_ne
  have hR : IsIrreducible R :=
    isIrreducible_induce_of_comp_ne C hξs fun σ hσ ↦ (hgal1 σ hσ).1
  have hR' : IsIrreducible R' :=
    isIrreducible_induce_of_comp_ne C hξμs fun σ hσ ↦ (hgal1 σ hσ).2
  obtain ⟨hcond, hcond'⟩ := h.artinConductor_induce C _A
  have hdep (θ : Eˣ →* ℂˣ) (hθ : IsSmooth θ) (hc : conductorExponent θ = w + 1) :
      repDepth (induce W F E (characterRep C θ)) = (w : ℝ) / n := by
    rw [repDepth_induce_of_isTame hK.isTame, repDepth_characterRep hθ, hK.ramificationIdx_eq,
      depth, hc, Nat.add_sub_cancel]
  have hdR := hdep ξ hξs hξc
  have hdR' := hdep (ξ * μ) hξμs hξμc
  have hwn : (w : ℝ) / n = M - 1 / n := by
    have h1 : 1 ≤ n * M := by omega
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp only [w]
    rw [Nat.cast_sub h1]
    push_cast
    field_simp
  have htw (R₀ : WeilRep W F) (hR₀ : IsIrreducible R₀) (hd : repDepth R₀ = M - 1 / n)
      (χ : Fˣ →* ℂˣ) (hχ : IsSmooth χ) :
      repDepth (R₀ ⊗ characterRep C χ) = max (repDepth R₀) (depth χ : ℝ) := by
    have : Nontrivial R₀.V := hR₀.2.1
    have : Nontrivial (characterRep C χ).V := show Nontrivial (ULift.{u} ℂ) from inferInstance
    rw [repDepth_tensor_of_ne hR₀.1 (isWeilRep_characterRep hχ), repDepth_characterRep hχ]
    rw [hd, repDepth_characterRep hχ]
    intro heq
    have hpos : (0 : ℝ) < 1 / n := by positivity
    have hlt : (1 : ℝ) / n < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : 1 < n)
    have hk : (((M : ℤ) - (depth χ : ℤ) : ℤ) : ℝ) = 1 / n := by push_cast; linarith
    have h1 : (0 : ℤ) < (M : ℤ) - (depth χ : ℤ) := by exact_mod_cast hk ▸ hpos
    have h2 : (M : ℤ) - (depth χ : ℤ) < 1 := by exact_mod_cast hk ▸ hlt
    omega
  refine ⟨hξμc, hξμl, hR, hR', not_iso_induce_of_ne_comp C hgal2,
    repDet_induce_characterRep_eq C fun x ↦ (h.mul_apply_algebraMap x).symm, hcond, hcond',
    hdR, hdR', hdR.trans hwn, hdR'.trans hwn, fun χ hχ ↦
      ⟨htw R hR (hdR.trans hwn) χ hχ, htw R' hR' (hdR'.trans hwn) χ hχ⟩⟩

variable [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
  [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Algebra E L] [ValuativeExtension E L] [FiniteDimensional E L] [IsScalarTower F E L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsScalarTower F K L]

/-- Representations induced from two characters with the same conductor, for an additive character
whose trace lift has level one: the quotient of their local constants is the quotient of the Tate
constants, by Proposition 2.6(ii), (iii), and (v). -/
theorem epsilon_induce_characterRep_div_eq (D : DeligneLanglands W C) {F' K' : LocalField.{u}}
    [Algebra F' K'] [FiniteDimensional F' K'] [Algebra.IsSeparable F' K'] {ψ' : AddChar F' ℂ}
    {θ θ' : K'ˣ →* ℂˣ} (hθ : IsSmooth θ) (hθ' : IsSmooth θ') (hψc : Continuous ψ')
    (hψ₁ : ψ' ≠ 1) (hψK : HasLevel (traceLift K' ψ') 1)
    (hc : conductorExponent θ' = conductorExponent θ) (s : ℂ) :
    ((D.epsilon (induce W F' K' (characterRep C θ')) s ψ' /
        D.epsilon (induce W F' K' (characterRep C θ)) s ψ' : ℂˣ) : ℂ) =
      tateEpsilon θ' (traceLift K' ψ') / tateEpsilon θ (traceLift K' ψ') := by
  rw [epsilon_induce_characterRep_div C D hθ' hθ s hψc hψ₁, Units.val_div_eq_div_val,
    D.parameter _ (isWeilRep_characterRep hθ') s _ hψK,
    D.parameter _ (isWeilRep_characterRep hθ) s _ hψK, D.tate θ' _ 1 hθ' hψK, D.tate θ _ 1 hθ hψK,
    ArtinConductor.character C θ' hθ', ArtinConductor.character C θ hθ, hc]
  refine mul_div_mul_right _ _ fun h0 ↦ ?_
  have hq : (Nat.card 𝓀[K'] : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := 𝓀[K'])).ne'
  exact hq ((Complex.cpow_eq_zero_iff _ _).1 h0).1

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
  intro w R R' τ θ θ'
  classical
  have hKS := h.isKummerSetup
  have : IsGalois F E := hKS.isGalois
  have : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable F E L
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_top_of_isSeparable F K L
  have : ValuativeExtension F L := ⟨fun {a b} ↦ by
    rw [IsScalarTower.algebraMap_apply F E L a, IsScalarTower.algebraMap_apply F E L b,
      ValuativeExtension.vle_iff_vle, ValuativeExtension.vle_iff_vle]⟩
  obtain ⟨hψc, hψ₁⟩ := exists_hasLevel_iff.1 ⟨1, hψ⟩
  have hFL : IsTame F L := IsTame.of_sup_eq_top hKS.isTame hK hL
  have hψL : HasLevel (traceLift L ψ) 1 := by simpa using hFL.hasLevel_traceLift hψ
  have hd' : (depth χ : ℚ) / ramificationIdx F K < ((n * M - 1 : ℕ) : ℚ) / n := by
    rw [repDepth_induce_of_isTame hK, repDepth_characterRep hχ] at hd
    have hd2 : (((depth χ : ℚ) / ramificationIdx F K : ℚ) : ℝ) <
        ((((n * M - 1 : ℕ) : ℚ) / n : ℚ) : ℝ) := by
      push_cast
      exact hd
    exact_mod_cast hd2
  have hiso (ξ' : Eˣ →* ℂˣ) := induce_tensor_induce_iso C hKS.mul_comm hL hΓ ξ' χ
  have htw (g : E ≃ₐ[F] E) := h.tateEpsilon_twistChar hK hL hχ hd' hb g
  have hsm (g : E ≃ₐ[F] E) : IsSmooth (θ g) ∧ IsSmooth (θ' g) :=
    ⟨isSmooth_of_conductorExponent_pos (by rw [(htw g).1]; omega),
      isSmooth_of_conductorExponent_pos (by rw [(htw g).2.1]; omega)⟩
  have hW (θ₀ : Lˣ →* ℂˣ) (h₀ : IsSmooth θ₀) : IsWeilRep (induce W F L (characterRep C θ₀)) :=
    isWeilRep_induce C (isWeilRep_characterRep h₀)
  obtain ⟨I⟩ := hiso ξ
  obtain ⟨I'⟩ := hiso (ξ * μ)
  obtain ⟨hS1, hS2, hS3⟩ := repDirectSum_facts D hψc hψ₁ Γ
    (fun g : Γ ↦ induce W F L (characterRep C (θ g))) fun g ↦ hW _ (hsm g).1
  obtain ⟨hS1', hS2', hS3'⟩ := repDirectSum_facts D hψc hψ₁ Γ
    (fun g : Γ ↦ induce W F L (characterRep C (θ' g))) fun g ↦ hW _ (hsm g).2
  have hRτ : IsWeilRep (R ⊗ τ) := isWeilRep_of_iso I.symm hS1
  have hRτ' : IsWeilRep (R' ⊗ τ) := isWeilRep_of_iso I'.symm hS1'
  refine ⟨⟨⟨I⟩, ⟨I'⟩⟩, fun g _ ↦ ?_, ?_, ?_⟩
  · obtain ⟨c1, c2, C', hC', hlead, heps⟩ := htw g
    refine ⟨c1, c2, C', hC', hlead, ?_⟩
    rw [D.tate _ _ 1 (hsm g).2 hψL, D.tate _ _ 1 (hsm g).1 hψL]
    exact heps
  · rw [artinConductor_eq_of_iso I, artinConductor_eq_of_iso I', hS2, hS2']
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [_A.inductionFormula F L _ (isWeilRep_characterRep (hsm g).1),
      _A.inductionFormula F L _ (isWeilRep_characterRep (hsm g).2),
      ArtinConductor.character C _ (hsm g).1, ArtinConductor.character C _ (hsm g).2,
      (htw g).1, (htw g).2.1, repDim_characterRep, repDim_characterRep]
  · obtain ⟨c, hc, hprod⟩ := h.prod_tateEpsilon_div hK hL hχ hd' hb hΓ (AlgebraicClosure F) hP
    refine ⟨c, hc, fun s ↦ Units.ext ?_⟩
    rw [D.iso hRτ ⟨I⟩ s ψ hψc hψ₁, D.iso hRτ' ⟨I'⟩ s ψ hψc hψ₁, hS3 s, hS3' s,
      ← Finset.prod_div_distrib, Units.coe_prod, ← hprod, ← Finset.prod_coe_sort Γ]
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    exact epsilon_induce_characterRep_div_eq D (hsm g).1 (hsm g).2 hψc hψ₁ hψL
      (by rw [(htw g).1, (htw g).2.1]) s

end Construction

section DepthTwo

variable [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  {n : ℕ} {ϖ : F} {t : Eˣ} {b : 𝓀[F]}

/-- The representation `R_b` of §4: induce the unique character `ξ_b` described by `IsXib`.
The character is supplied by `existsUnique_isXib`, the character form of Lemma 4.1. -/
noncomputable def depthTwoMember (C : Reciprocity W geometric) (hψ : HasLevel ψ 1)
    (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (b : 𝓀[F]) : WeilRep W F :=
  induce W F E (characterRep C (existsUnique_isXib h hn hodd (residueChar ψ hψ) b).exists.choose)

/-- The member `R_b` is induced from the character `ξ_b` of Lemma 4.1. -/
theorem depthTwoMember_isXib (C : Reciprocity W geometric) (hψ : HasLevel ψ 1)
    (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (b : 𝓀[F]) :
    ∃ η : Eˣ →* ℂˣ, IsXib (residueChar ψ hψ) n b t η ∧
      depthTwoMember C hψ h hn hodd b = induce W F E (characterRep C η) :=
  ⟨_, (existsUnique_isXib h hn hodd (residueChar ψ hψ) b).exists.choose_spec, rfl⟩

/-- Proposition 4.2(i), conductor part: `a(R_b) = n + 2`. -/
theorem artinConductor_depthTwoMember (C : Reciprocity W geometric) (A : ArtinConductor W C)
    (hψ : HasLevel ψ 1) (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (b : 𝓀[F]) :
    artinConductor (depthTwoMember C hψ h hn hodd b) = (n : ℝ) + 2 := by
  obtain ⟨η, hη, heq⟩ := depthTwoMember_isXib C hψ h hn hodd b
  have h3 := (hη.conductorExponent_base h hn).1
  rw [heq, h.artinConductor_induce C A (isSmooth_of_conductorExponent_pos (by omega)), h3]
  push_cast
  ring

omit [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] in
/-- Proposition 4.3(iii), on the residue quotients: for each `w` some `v` separates, and every
`v, w` separates if `k_F` has prime order. -/
theorem sepQuotient_separates (hψ : HasLevel ψ 1) {k : ℕ} (hk : 1 ≤ k)
    (h : IsKummerSetup (2 * k + 1) ϖ t) (hb : b ≠ 0) :
    (∀ w : 𝒪[F]ˣ, ∃ v : 𝒪[F]ˣ,
      sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] (v : 𝒪[F]))
        (IsLocalRing.residue 𝒪[F] (w : 𝒪[F])) ≠ 1) ∧
    (Nat.card 𝓀[F] = ringChar 𝓀[F] → ∀ v w : 𝒪[F]ˣ,
      sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] (v : 𝒪[F]))
        (IsLocalRing.residue 𝒪[F] (w : 𝒪[F])) ≠ 1) := by
  have h2 := h.two_ne_zero (by omega)
  have hres (u : 𝒪[F]ˣ) : IsLocalRing.residue 𝒪[F] (u : 𝒪[F]) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).2 u.isUnit
  refine ⟨fun w ↦ ?_, fun hcard v w ↦ ?_⟩
  · obtain ⟨vbar, hvbar, hne⟩ :=
      exists_sepQuotient_ne_one h2 (residueChar_ne_one ψ hψ) k hb (hres w)
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective vbar
    have hxu : IsUnit x := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (hx ▸ hvbar)
    refine ⟨hxu.unit, ?_⟩
    rwa [IsUnit.unit_spec, hx]
  · have hp : (Nat.card 𝓀[F]).Prime := by
      rw [hcard]
      exact CharP.char_is_prime 𝓀[F] _
    exact sepQuotient_ne_one_of_prime_card hp h2 (residueChar_ne_one ψ hψ) k hb (hres v) (hres w)

/-- Products of local constants of inductions from characters with equal conductors agree when
the products of their Tate constants agree. -/
theorem prod_epsilon_induce_eq_of_prod_tateEpsilon_eq (D : DeligneLanglands W C)
    {F' L' : LocalField.{u}} [Algebra F' L'] [FiniteDimensional F' L'] [Algebra.IsSeparable F' L']
    {ψ' : AddChar F' ℂ} (hψc : Continuous ψ') (hψ₁ : ψ' ≠ 1)
    (hψL : HasLevel (traceLift L' ψ') 1) {ι : Type*} [Fintype ι] (θ θ' : ι → L'ˣ →* ℂˣ)
    (hθ : ∀ i, IsSmooth (θ i)) (hθ' : ∀ i, IsSmooth (θ' i))
    (hc : ∀ i, conductorExponent (θ' i) = conductorExponent (θ i))
    (hprod : ∏ i, tateEpsilon (θ' i) (traceLift L' ψ') = ∏ i, tateEpsilon (θ i) (traceLift L' ψ'))
    (s : ℂ) :
    ∏ i, D.epsilon (induce W F' L' (characterRep C (θ i))) s ψ' =
      ∏ i, D.epsilon (induce W F' L' (characterRep C (θ' i))) s ψ' := by
  have hratio : ∏ i, ((D.epsilon (induce W F' L' (characterRep C (θ' i))) s ψ' /
      D.epsilon (induce W F' L' (characterRep C (θ i))) s ψ' : ℂˣ) : ℂ) = 1 := by
    rw [Finset.prod_congr rfl fun i _ ↦ epsilon_induce_characterRep_div_eq D (hθ i) (hθ' i) hψc
      hψ₁ hψL (hc i) s, Finset.prod_div_distrib, hprod]
    exact div_self (Finset.prod_ne_zero_iff.2 fun i _ ↦ tateEpsilon_ne_zero (hθ i) hψL)
  have hu : (∏ i, D.epsilon (induce W F' L' (characterRep C (θ' i))) s ψ') /
      (∏ i, D.epsilon (induce W F' L' (characterRep C (θ i))) s ψ') = 1 := by
    rw [← Finset.prod_div_distrib]
    exact Units.ext (by rw [Units.coe_prod, hratio, Units.val_one])
  exact (div_eq_one.1 hu).symm

/-- Lemma 2.10 applied to a twist induced from a character: let `τ ≅ Ind_{K/F} χ` with `K/F` tame.
If, for a compositum `L = EK` and a Mackey transversal `Γ`, the characters `θ_g = ξ^g_L χ_L` and
`θ'_g = ξ'^g_L χ_L` have the same conductor exponents and the same product of Tate constants, then
`Ind ξ ⊗ τ` and `Ind ξ' ⊗ τ` have the same local constants. -/
theorem epsilon_tensor_eq_of_induce (D : DeligneLanglands W C) (hK : IsKummerSetup n ϖ t)
    {ψ' : AddChar F ℂ} (hψ' : HasLevel ψ' 1) {ξ ξ' : Eˣ →* ℂˣ}
    (hξs : IsSmooth ξ) (hξ's : IsSmooth ξ')
    [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (hKt : IsTame F K) {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ)
    (hiii : ∀ (L : LocalField.{u}) [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L]
      [Algebra E L] [ValuativeExtension E L] [FiniteDimensional E L] [IsScalarTower F E L]
      [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsScalarTower F K L],
      (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤ →
      ∀ Γ : Finset (E ≃ₐ[F] E), IsMackeyTransversal F E K L Γ →
        (∀ g ∈ Γ, conductorExponent (twistChar L g ξ' χ) =
          conductorExponent (twistChar L g ξ χ)) ∧
        ∏ g ∈ Γ, tateEpsilon (twistChar L g ξ' χ) (traceLift L ψ') =
          ∏ g ∈ Γ, tateEpsilon (twistChar L g ξ χ) (traceLift L ψ'))
    {τ : WeilRep W F} (hτ : IsWeilRep τ) (e : τ ≅ induce W F K (characterRep C χ)) (s : ℂ) :
    D.epsilon (induce W F E (characterRep C ξ) ⊗ τ) s ψ' =
      D.epsilon (induce W F E (characterRep C ξ') ⊗ τ) s ψ' := by
  classical
  have : IsGalois F E := hK.isGalois
  obtain ⟨hψ'c, hψ'₁⟩ := exists_hasLevel_iff.1 ⟨1, hψ'⟩
  have hR := isWeilRep_induce (F := F) (K := E) C (isWeilRep_characterRep (C := C) hξs)
  have hR' := isWeilRep_induce (F := F) (K := E) C (isWeilRep_characterRep (C := C) hξ's)
  obtain ⟨L, _, _, _, _, _, _, _, _, _, _, _, _, hL⟩ := exists_compositum (F := F) E K
  have : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable F E L
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_top_of_isSeparable F K L
  obtain ⟨S, hS, -⟩ := ((interField F E K L).fixingSubgroup).exists_isComplement_left 1
  set Γ : Finset (E ≃ₐ[F] E) := (Set.toFinite S).toFinset
  have hΓ : IsMackeyTransversal F E K L Γ := by
    unfold IsMackeyTransversal
    rwa [Set.Finite.coe_toFinset]
  obtain ⟨hcond, hprod⟩ := hiii L hL Γ hΓ
  have hFL : IsTame F L := IsTame.of_sup_eq_top hK.isTame hKt hL
  have hψL : HasLevel (traceLift L ψ') 1 := by simpa using hFL.hasLevel_traceLift hψ'
  have hθs (θ : Eˣ →* ℂˣ) (hθ : IsSmooth θ) (g : E ≃ₐ[F] E) :
      IsSmooth (twistChar L g θ χ) :=
    ((isSmooth_galConj g hθ).normPullback L).mul (hχ.normPullback L)
  have hW (θ₀ : Lˣ →* ℂˣ) (h₀ : IsSmooth θ₀) : IsWeilRep (induce W F L (characterRep C θ₀)) :=
    isWeilRep_induce C (isWeilRep_characterRep h₀)
  obtain ⟨eR⟩ := nonempty_tensor_iso (induce W F E (characterRep C ξ)) e
  obtain ⟨eR'⟩ := nonempty_tensor_iso (induce W F E (characterRep C ξ')) e
  obtain ⟨I⟩ := induce_tensor_induce_iso C hK.mul_comm hL hΓ ξ χ
  obtain ⟨I'⟩ := induce_tensor_induce_iso C hK.mul_comm hL hΓ ξ' χ
  obtain ⟨hS1, -, hS3⟩ := repDirectSum_facts D hψ'c hψ'₁ Γ
    (fun g : Γ ↦ induce W F L (characterRep C (twistChar L (g : E ≃ₐ[F] E) ξ χ)))
    fun g ↦ hW _ (hθs ξ hξs g)
  obtain ⟨hS1', -, hS3'⟩ := repDirectSum_facts D hψ'c hψ'₁ Γ
    (fun g : Γ ↦ induce W F L (characterRep C (twistChar L (g : E ≃ₐ[F] E) ξ' χ)))
    fun g ↦ hW _ (hθs ξ' hξ's g)
  rw [D.iso (hR.tensor hτ) ⟨eR⟩ s _ hψ'c hψ'₁, D.iso (hR'.tensor hτ) ⟨eR'⟩ s _ hψ'c hψ'₁,
    D.iso (isWeilRep_of_iso I.symm hS1) ⟨I⟩ s _ hψ'c hψ'₁,
    D.iso (isWeilRep_of_iso I'.symm hS1') ⟨I'⟩ s _ hψ'c hψ'₁, hS3 s, hS3' s]
  exact prod_epsilon_induce_eq_of_prod_tateEpsilon_eq D hψ'c hψ'₁ hψL
    (fun g : Γ ↦ twistChar L (g : E ≃ₐ[F] E) ξ χ) (fun g : Γ ↦ twistChar L (g : E ≃ₐ[F] E) ξ' χ)
    (fun g ↦ hθs ξ hξs g) (fun g ↦ hθs ξ' hξ's g) (fun g ↦ hcond g g.property)
    ((Finset.prod_coe_sort Γ _).trans (hprod.trans (Finset.prod_coe_sort Γ _).symm)) s

/-- Proposition 4.2(ii) for irreducible twists: `R_b` and `R_{-b}` have the same local constants
against every irreducible `τ` of depth zero. By Lemma 2.5(ii) `τ ≅ Ind_{K/F} χ` with `K/F`
unramified and `a(χ) ≤ 1`; Lemma 2.10 and `tateEpsilon_xib_eq_xib_neg`, applied to each conjugate
`ξ_b^g`, compare the summands. -/
theorem twistEquivalent_depthTwoMember_irreducible (D : DeligneLanglands W C) (hψ : HasLevel ψ 1)
    (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (b : 𝓀[F]) :
    TwistEquivalent D ψ (depthTwoMember C hψ h hn hodd b) (depthTwoMember C hψ h hn hodd (-b))
      {τ | IsIrreducible τ ∧ repDepth τ = 0} := by
  rintro τ ⟨hτ, hτ0⟩ s
  obtain ⟨η, hη, he⟩ := depthTwoMember_isXib C hψ h hn hodd b
  obtain ⟨η', hη', he'⟩ := depthTwoMember_isXib C hψ h hn hodd (-b)
  rw [he, he']
  have hηs : IsSmooth η :=
    isSmooth_of_conductorExponent_pos (by rw [(hη.conductorExponent_base h hn).1]; omega)
  have hη's : IsSmooth η' :=
    isSmooth_of_conductorExponent_pos (by rw [(hη'.conductorExponent_base h hn).1]; omega)
  obtain ⟨K, _, _, _, _, χ, -, hKe, hχ, hχa, ⟨e⟩⟩ := tame_probe_of_repDepth_eq_zero C hτ hτ0
  have hKt : IsTame F K := by
    rw [IsTame, hKe]
    intro hd
    exact CharP.ringChar_ne_one (Nat.dvd_one.1 hd)
  refine epsilon_tensor_eq_of_induce D h hψ hηs hη's hKt hχ ?_ hτ.1 e s
  intro L _ _ _ _ _ _ _ _ _ _ _ hL Γ _
  have hterm (g : E ≃ₐ[F] E) := tateEpsilon_xib_eq_xib_neg (h.map g.symm) hn hodd hKe hL
    (hη.galConj g) (hη'.galConj g) hχ hχa
  exact ⟨fun g _ ↦ (hterm g).2.1.trans (hterm g).1.symm,
    Finset.prod_congr rfl fun g _ ↦ (hterm g).2.2.symm⟩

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
  intro R
  have : IsGalois F E := h.isGalois
  obtain ⟨hψc, hψ₁⟩ := exists_hasLevel_iff.1 ⟨1, hψ⟩
  have key (b : 𝓀[F]) : ∃ η : Eˣ →* ℂˣ, IsXib (residueChar ψ hψ) n b t η ∧
      R b = induce W F E (characterRep C η) ∧ IsSmooth η ∧ conductorExponent η = 3 ∧
      IsLeadingElement (traceLift E ψ) η (leadElt t 2 : E) := by
    obtain ⟨η, hη, he⟩ := depthTwoMember_isXib C hψ h hn hodd b
    obtain ⟨hc, hl⟩ := hη.conductorExponent_base h hn
    exact ⟨η, hη, he, isSmooth_of_conductorExponent_pos (by omega), hc, hl⟩
  have hirr (b : 𝓀[F]) : IsIrreducible (R b) := by
    obtain ⟨η, -, he, hηs, hc, hl⟩ := key b
    rw [he]
    exact isIrreducible_induce_of_comp_ne C hηs fun σ hσ heq ↦
      hσ (galConj_eq_one_of_leading_two hψ h hodd hc hl hl σ heq)
  have hn0 : (0 : ℝ) < n := by positivity
  have hdep : repDepth (R b) = 2 / (n : ℝ) := by
    obtain ⟨η, -, he, hηs, hc, -⟩ := key b
    rw [he, repDepth_induce_of_isTame h.isTame, repDepth_characterRep hηs, h.ramificationIdx_eq,
      depth, hc]
    norm_num
  refine ⟨hirr b, ?_, artinConductor_depthTwoMember C _A hψ h hn hodd b, hdep, ?_, fun b' ↦ ?_, ?_⟩
  · obtain ⟨η, -, he, hηs, -⟩ := key b
    have := (isWeilRep_characterRep (C := C) hηs).1
    rw [he, repDim_induce, repDim_characterRep, h.finrank_eq, mul_one]
  · -- twist-minimality: the depth `2/n` is not an integer
    intro χ hχ
    have : Nontrivial (R b).V := (hirr b).2.1
    have : Nontrivial (characterRep C χ).V := show Nontrivial (ULift.{u} ℂ) from inferInstance
    rw [repDepth_tensor_of_ne (hirr b).1 (isWeilRep_characterRep hχ), repDepth_characterRep hχ]
    · exact le_max_left _ _
    rw [hdep, repDepth_characterRep hχ]
    intro heq
    have hpos : (0 : ℝ) < 2 / n := by positivity
    have hlt : (2 : ℝ) / n < 1 := by
      rw [div_lt_one hn0]
      exact_mod_cast (by omega : 2 < n)
    have h1 : (0 : ℤ) < (depth χ : ℤ) := by exact_mod_cast heq ▸ hpos
    have h2 : (depth χ : ℤ) < 1 := by exact_mod_cast heq ▸ hlt
    omega
  · obtain ⟨η, hη, he, -, -, hl⟩ := key b
    obtain ⟨η', hη', he', -, hc', hl'⟩ := key b'
    refine ⟨?_, ⟨fun ⟨I⟩ ↦ ?_, fun hbb ↦ hbb ▸ ⟨Iso.refl _⟩⟩⟩
    · rw [he, he']
      exact repDet_induce_characterRep_eq C fun x ↦
        (hη.apply_algebraMap h hn x).trans (hη'.apply_algebraMap h hn x).symm
    · by_contra hne
      rw [he, he'] at I
      refine not_iso_induce_of_ne_comp C (fun σ heq ↦ hne ?_) ⟨I⟩
      have hσ := galConj_eq_one_of_leading_two hψ h hodd hc' hl hl' σ heq.symm
      subst hσ
      have hgid : galConj (1 : E ≃ₐ[F] E) η = η :=
        MonoidHom.ext fun x ↦ congrArg η (Units.ext rfl)
      have hηη : η' = η := heq.trans hgid
      rw [hηη] at hη'
      exact hη.eq_of_isXib h (residueChar_ne_one ψ hψ) hη'
  · exact twistEquivalent_of_irreducible_depth_zero D hψc hψ₁ (hirr b).1 (hirr (-b)).1
      (twistEquivalent_depthTwoMember_irreducible D hψ h hn hodd b)

omit [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] in
/-- Proposition 4.3, existence of the twisting data: `K = F(ϖ_K)` with `ϖ_K ^ k = vϖ` exists as a
local field, and it carries a character of depth one with leading element `w ϖ_K⁻¹` (§2.3). -/
theorem exists_isSeparatingTwist (hψ : HasLevel ψ 1) {k : ℕ} (hk : 1 ≤ k)
    (h : IsKummerSetup (2 * k + 1) ϖ t) (v w : 𝒪[F]ˣ) :
    ∃ (K : LocalField.{u}) (a : Algebra F K) (ve : @ValuativeExtension F K _ _ _ _ a)
      (f : @Module.Finite F K _ _ a.toModule) (sep : @Algebra.IsSeparable F K _ _ a),
      letI : Algebra F K := a
      letI : ValuativeExtension F K := ve
      letI : FiniteDimensional F K := f
      letI : Algebra.IsSeparable F K := sep
      ∃ (ϖK : K) (χ : Kˣ →* ℂˣ), IsSeparatingTwist ψ ϖ k v w ϖK χ := by
  set c : F := ((v : 𝒪[F]) : F) * ϖ with hc
  have hvc : 𝓋[F] c = 1 := by
    rw [hc, AddValuation.map_mul, integer_isUnit_iff.1 v.isUnit, h.normalizedValuation_eq_one,
      zero_add]
  have hk0 : k ≠ 0 := by omega
  have hc0 : c ≠ 0 := by
    rintro h0
    rw [h0, AddValuation.map_zero] at hvc
    exact absurd hvc (by decide)
  have hkF : (k : F) ≠ 0 := by
    intro h0
    have h1 : ((k : 𝒪[F]) : F) = 0 := by simpa using h0
    have h2 : IsLocalRing.residue 𝒪[F] (k : 𝒪[F]) = 0 := by
      rw [show (k : 𝒪[F]) = 0 from Subtype.ext h1, map_zero]
    rw [map_natCast, CharP.cast_eq_zero_iff 𝓀[F] (ringChar 𝓀[F])] at h2
    have := Nat.le_of_dvd (by omega) h2
    have := h.lt_ringChar
    omega
  let P : F[X] := X ^ k - Polynomial.C c
  have hirr : Irreducible P := irreducible_X_pow_sub_C_of_normalizedValuation_eq_one hk0 hvc
  have : Fact (Irreducible P) := ⟨hirr⟩
  have hfin : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  obtain ⟨vr, tp, hloc, hve⟩ := exists_isNonarchimedeanLocalField F (AdjoinRoot P)
  let K : LocalField.{u} := @LocalField.mk (AdjoinRoot P) _ vr tp hloc
  let ϖK : K := AdjoinRoot.root P
  have hpow : ϖK ^ k = algebraMap F K c := by
    have h0 := AdjoinRoot.eval₂_root P
    simp only [P, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0
    rw [← AdjoinRoot.algebraMap_eq] at h0
    exact h0
  have hadj : IntermediateField.adjoin F {ϖK} = ⊤ := by
    rw [← IntermediateField.toSubalgebra_eq_top,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic _)]
    exact AdjoinRoot.adjoinRoot_eq_top
  have hsepP : P.Separable := separable_X_pow_sub_C c hkF hc0
  have hsep : Algebra.IsSeparable F K := by
    have hx : IsSeparable F ϖK := by
      refine hsepP.of_dvd (minpoly.dvd F ϖK ?_)
      simpa [P, aeval_def, sub_eq_zero] using hpow
    have h1 := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F K).2 hx
    rw [hadj] at h1
    exact Algebra.IsSeparable.of_algHom F (⊤ : IntermediateField F K)
      (IntermediateField.topEquiv (F := F) (E := K)).symm.toAlgHom
  have hϖK : 𝓋[K] ϖK = 1 := normalizedValuation_eq_one_of_pow_eq_uniformizer hvc hpow hadj
  have htame : IsTame F K := by
    refine (isTame_iff_of_pow_eq_uniformizer hvc hpow hadj).2 fun hd ↦ ?_
    have := Nat.le_of_dvd (by omega) hd
    have := h.lt_ringChar
    omega
  have hψK : HasLevel (traceLift K ψ) 1 := by simpa using htame.hasLevel_traceLift hψ
  have hϖK0 : ϖK ≠ 0 := by
    rintro h0
    rw [h0, AddValuation.map_zero] at hϖK
    exact absurd hϖK (by decide)
  set lead : K := algebraMap F K ((w : 𝒪[F]) : F) * ϖK⁻¹ with hlead
  have hvlead : 𝓋[K] lead = ((1 : ℤ) - (2 : ℕ) : ℤ) := by
    have hinv : 𝓋[K] ϖK⁻¹ = ((-1 : ℤ) : WithTop ℤ) := by
      have h1 := (𝓋[K]).map_mul ϖK ϖK⁻¹
      rw [mul_inv_cancel₀ hϖK0, AddValuation.map_one, hϖK] at h1
      generalize 𝓋[K] ϖK⁻¹ = x at h1 ⊢
      induction x using WithTop.recTopCoe with
      | top => exact absurd h1 (by decide)
      | coe x =>
        have h2 : (0 : ℤ) = 1 + x := by exact_mod_cast h1
        rw [show x = -1 by omega]
    rw [hlead, AddValuation.map_mul, normalizedValuation_algebraMap,
      integer_isUnit_iff.1 w.isUnit, smul_zero, zero_add, hinv]
    norm_num
  obtain ⟨χ, hχa, hχl, -, -⟩ := exists_character_of_isLeadingElement hψK le_rfl hvlead
    (ϖ := Units.mk0 ϖK hϖK0) hϖK 1 1
  refine ⟨K, inferInstance, hve, hfin, hsep, ϖK, χ, hpow, hadj, ?_, hχl⟩
  rw [depth, hχa]

/-! ### Irreducibility from the tame probes -/

section Irreducible

variable (C) [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]
  [Algebra.IsSeparable F K]

/-- For `K/F` tame with ramification index `e` and `χ` of depth one, every nonzero vector of
`Ind_{K/F} χ` is moved by `G_F^{1/e} = G_K^1`: the conjugates of `χ` are nontrivial on it. -/
theorem exists_upper_apply_ne (hK : IsTame F K) {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ)
    (hd : depth χ = 1) {x : (induce W F K (characterRep C χ)).V} (hx : x ≠ 0) :
    ∃ n ∈ W.upper F (1 / (ramificationIdx F K : ℝ)),
      (induce W F K (characterRep C χ)).ρ n x ≠ x := by
  classical
  have hφ := W.inclusionInjective F K
  have he : (0 : ℝ) < ramificationIdx F K := by exact_mod_cast ramificationIdx_pos F K
  have hNn : (W.upper F (1 / (ramificationIdx F K : ℝ))).Normal :=
    W.upperNormal F _ (by positivity)
  have hNmap : (W.upper K 1).map (W.inclusion F K) = W.upper F (1 / (ramificationIdx F K : ℝ)) := by
    have := W.upperTame F K hK (1 / (ramificationIdx F K : ℝ)) (by positivity)
    rwa [mul_one_div_cancel he.ne'] at this
  have hNle : W.upper F (1 / (ramificationIdx F K : ℝ)) ≤ (W.inclusion F K).range :=
    hNmap ▸ Subgroup.map_le_range _ _
  have hχa : conductorExponent χ = 2 := by
    unfold depth at hd
    omega
  obtain ⟨g0, hg0, hne⟩ : ∃ g ∈ W.upper K 1, (characterRep C χ).ρ g ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have := (characterRep_upper_trivial_iff hχ zero_le_one).1 hcon
    rw [Nat.ceil_one] at this
    omega
  rw [Ne, characterRep_eq_one_iff] at hne
  have hc : ((χ ((C.art K).symm (weilAbelianize W K g0)) : ℂˣ) : ℂ) ≠ 1 :=
    fun h1 ↦ hne (Units.ext h1)
  set f := Induction.toFinsupp hφ (characterRep C χ).ρ x with hfdef
  have hf : f ≠ 0 := by
    intro h0
    apply hx
    rw [← Induction.ofFinsupp_toFinsupp hφ (characterRep C χ).ρ x, ← hfdef, h0, map_zero]
    rfl
  obtain ⟨q, hq⟩ := Finsupp.ne_iff.1 hf
  replace hq : f q ≠ 0 := by simpa using hq
  have hm : W.inclusion F K g0 ∈ W.upper F (1 / (ramificationIdx F K : ℝ)) :=
    hNmap ▸ Subgroup.mem_map_of_mem _ hg0
  obtain ⟨r, hr⟩ : ∃ r, r = Induction.rep (W.inclusion F K) q := ⟨_, rfl⟩
  have hmem : r⁻¹ * W.inclusion F K g0 * r ∈ W.upper F (1 / (ramificationIdx F K : ℝ)) := by
    simpa using hNn.conj_mem _ hm r⁻¹
  refine ⟨_, hmem, fun heq ↦ ?_⟩
  have hn (h : W.group F) : h * (r⁻¹ * W.inclusion F K g0 * r) * h⁻¹ ∈ (W.inclusion F K).range :=
    hNle (hNn.conj_mem _ hmem h)
  have h1 := Induction.toFinsupp_ind_apply hφ (characterRep C χ).ρ _ hn q g0 (by rw [← hr]; group) x
  change Induction.toFinsupp hφ _
    ((induce W F K (characterRep C χ)).ρ (r⁻¹ * W.inclusion F K g0 * r) x) q = _ at h1
  rw [heq, characterRep_smul, ← hfdef] at h1
  have h2 : ((((χ ((C.art K).symm (weilAbelianize W K g0)) : ℂˣ) : ℂ)) - 1) • f q = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  exact hq ((smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hc))

/-- **Proposition 4.3(i), irreducibility**, from Lemma 2.5(iii) in dimensions `< [K:F]`: for `K/F`
tame and totally ramified and `χ` of depth one, `Ind_{K/F} χ` is irreducible. An irreducible
invariant subspace `σ` of smaller dimension `j` would have depth `≤ d(τ) = 1/k`, and depth `≥ 1/k`
by `exists_upper_apply_ne`, contradicting `d(σ) ≥ 1/j`. -/
theorem isIrreducible_induce_of_probes
    (hprobes : ∀ σ : WeilRep W F, IsIrreducible σ → repDim σ < Module.finrank F K →
      0 < repDepth σ → 1 / (repDim σ : ℝ) ≤ repDepth σ)
    (hK : IsTame F K) (he : ramificationIdx F K = Module.finrank F K)
    {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ) (hd : depth χ = 1) :
    IsIrreducible (induce W F K (characterRep C χ)) := by
  classical
  set τ := induce W F K (characterRep C χ) with hτdef
  have hτW : IsWeilRep τ := isWeilRep_induce C (isWeilRep_characterRep hχ)
  have : FiniteDimensional ℂ τ.V := hτW.1
  have : FiniteDimensional ℂ (characterRep C χ).V := (isWeilRep_characterRep hχ).1
  have hk0 : 0 < Module.finrank F K := Module.finrank_pos
  have hdimτ : Module.finrank ℂ τ.V = Module.finrank F K := by
    have := repDim_induce (W := W) (F := F) (K := K) (characterRep C χ)
    rw [repDim_characterRep, mul_one] at this
    exact this
  have hdepτ : repDepth τ = 1 / (Module.finrank F K : ℝ) := by
    rw [hτdef, repDepth_induce_of_isTame hK, repDepth_characterRep hχ, hd, he]
    simp
  refine ⟨hτW, nontrivial_induce_characterRep C χ,
    Induction.asModule_eq_bot_or_eq_top _ fun U hU ↦ ?_⟩
  by_contra hU'
  push Not at hU'
  let P : ℕ → Prop := fun d ↦ ∃ U' : Submodule ℂ τ.V,
    (∀ g, ∀ x ∈ U', τ.ρ g x ∈ U') ∧ U' ≠ ⊥ ∧ Module.finrank ℂ U' = d
  have hP : ∃ d, P d := ⟨_, U, hU, hU'.1, rfl⟩
  obtain ⟨U0, hU0, hU0b, hU0d⟩ := Nat.find_spec hP
  have hmin (U' : Submodule ℂ τ.V) (hinv : ∀ g, ∀ x ∈ U', τ.ρ g x ∈ U') (hle : U' ≤ U0) :
      U' = ⊥ ∨ U' = U0 := by
    by_contra hcon
    push Not at hcon
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hcon.2)
    have := Nat.find_min' hP ⟨U', hinv, hcon.1, rfl⟩
    omega
  have hU0lt : Module.finrank ℂ U0 < Module.finrank F K := by
    rw [hU0d, ← hdimτ]
    exact lt_of_le_of_lt (Nat.find_min' hP ⟨U, hU, hU'.1, rfl⟩) (Submodule.finrank_lt hU'.2)
  have hU0pos : 0 < Module.finrank ℂ U0 :=
    Nat.pos_of_ne_zero fun h0 ↦ hU0b (Submodule.finrank_eq_zero.1 h0)
  let S : Subrepresentation τ.ρ := ⟨U0, fun g x hx ↦ hU0 g x hx⟩
  let σ : WeilRep W F := Rep.of S.toRepresentation
  have hσρ (g : W.group F) (x : U0) : ((σ.ρ g x : U0) : τ.V) = τ.ρ g x := rfl
  have hσ1 (g : W.group F) (hg : τ.ρ g = 1) : σ.ρ g = 1 :=
    LinearMap.ext fun x ↦ Subtype.ext (by rw [hσρ, hg]; rfl)
  have hσW : IsWeilRep σ := by
    refine ⟨inferInstanceAs (FiniteDimensional ℂ U0), ?_⟩
    refine Subgroup.isOpen_mono (fun g hg ↦ ?_) hτW.2
    rw [MonoidHom.mem_ker] at hg ⊢
    exact hσ1 _ hg
  have hσI : IsIrreducible σ := by
    refine ⟨hσW, Submodule.nontrivial_iff_ne_bot.2 hU0b,
      Induction.asModule_eq_bot_or_eq_top _ fun U' hU' ↦ ?_⟩
    have hinv : ∀ g, ∀ x ∈ U'.map U0.subtype, τ.ρ g x ∈ U'.map U0.subtype := by
      rintro g _ ⟨y, hy, rfl⟩
      exact ⟨σ.ρ g y, hU' g y hy, rfl⟩
    rcases hmin _ hinv (Submodule.map_subtype_le _ _) with h0 | h0
    · exact Or.inl (Submodule.map_injective_of_injective U0.injective_subtype
        (h0.trans (Submodule.map_bot _).symm))
    · exact Or.inr (Submodule.map_injective_of_injective U0.injective_subtype
        (h0.trans (Submodule.map_subtype_top U0).symm))
  have hle : repDepth σ ≤ repDepth τ :=
    csInf_le_csInf (bddBelow_repDepth_set σ) hτW.repDepth_set_nonempty
      fun r ⟨hr0, hr⟩ ↦ ⟨hr0, fun v hv g hg ↦ hσ1 g (hr v hv g hg)⟩
  have hge : 1 / (Module.finrank F K : ℝ) ≤ repDepth σ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0b
    obtain ⟨n, hn, hne⟩ := exists_upper_apply_ne C hK hχ hd hx0
    rw [he] at hn
    have := hσW.upper_eq_one hlt n hn
    exact hne (congrArg Subtype.val (LinearMap.congr_fun this ⟨x, hx⟩))
  have hpos : 0 < repDepth σ := lt_of_lt_of_le (by positivity) hge
  have hp := hprobes σ hσI hU0lt hpos
  have hj : (0 : ℝ) < Module.finrank ℂ U0 := by exact_mod_cast hU0pos
  have h1 : 1 / (Module.finrank ℂ U0 : ℝ) ≤ 1 / (Module.finrank F K : ℝ) :=
    hp.trans (hle.trans hdepτ.le)
  rw [one_div_le_one_div hj (by positivity)] at h1
  have h2 : Module.finrank F K ≤ Module.finrank ℂ U0 := by exact_mod_cast h1
  omega

end Irreducible

/-! ### Proposition 4.3(i) -/

section PropositionFourThree

/-- Proposition 4.3(i), from Lemma 2.5(iii) for representations of dimension `< p` (the form in
which `TameProbes` states it). Only dimensions `< k` are probed. Irreducibility is
`isIrreducible_induce_of_probes`; the rest uses the compositum `L = E(ϖ_K)` (`compositum`),
Lemma 2.10 with `Γ = {1}` and `IsSeparatingTwist.tateEpsilon_div`. -/
theorem proposition_4_3_part_one_of_probes_lt (D : DeligneLanglands W C) (A : ArtinConductor W C)
    (hψ : HasLevel ψ 1) {k : ℕ} (hk : 1 ≤ k) (h : IsKummerSetup (2 * k + 1) ϖ t)
    (hprobes : ∀ τ : WeilRep W F, IsIrreducible τ → repDim τ < ringChar 𝓀[F] →
      0 < repDepth τ → 1 / (repDim τ : ℝ) ≤ repDepth τ) :
    let n := 2 * k + 1
    let R := depthTwoMember C hψ h (by omega) (by exact ⟨k, by omega⟩)
    ∀ (K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]
      [Algebra.IsSeparable F K] (v w : 𝒪[F]ˣ) (ϖK : K) (χ : Kˣ →* ℂˣ),
      IsSeparatingTwist ψ ϖ k v w ϖK χ →
      let τ := induce W F K (characterRep C χ)
      IsIrreducible τ ∧ repDim τ = k ∧ repDepth τ = 1 / (k : ℝ) ∧
        repDepth τ = 2 / ((n : ℝ) - 1) ∧
        repDepth τ = ((n : ℝ) / (n - 1)) * repDepth (R b) ∧
        artinConductor (R b ⊗ τ) = artinConductor (R (-b) ⊗ τ) ∧
        (D.epsilon (R b ⊗ τ) (1 / 2) ψ / D.epsilon (R (-b) ⊗ τ) (1 / 2) ψ : ℂ) =
          sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] (v : 𝒪[F]))
            (IsLocalRing.residue 𝒪[F] (w : 𝒪[F])) := by
  intro n R K _ _ _ _ v w ϖK χ hχ τ
  classical
  have hpow := hχ.pow_eq
  have hadj := hχ.adjoin_eq_top
  have : IsGalois F E := h.isGalois
  obtain ⟨hψc, hψ₁⟩ := exists_hasLevel_iff.1 ⟨1, hψ⟩
  have hn : (n : ℝ) = 2 * k + 1 := by simp [n]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- the twist `τ`
  have hχa : conductorExponent χ = 2 := by
    have := hχ.depth_eq
    unfold depth at this
    omega
  have hχs : IsSmooth χ := isSmooth_of_conductorExponent_pos (by omega)
  have hKt : IsTame F K := isTame_of_pow_eq h hk hpow hadj
  have hfin : Module.finrank F K = k := finrank_of_pow_eq h hk hpow hadj
  have heK : ramificationIdx F K = k :=
    ramificationIdx_eq_of_pow_eq_uniformizer (normalizedValuation_unit_mul_uniformizer h) hpow hadj
  have hirr : IsIrreducible τ :=
    isIrreducible_induce_of_probes C (fun σ hσ hlt hpos ↦ hprobes σ hσ
      (by have := h.lt_ringChar; omega) hpos) hKt
      (heK.trans hfin.symm) hχs hχ.depth_eq
  have hdim : repDim τ = k := by
    have : FiniteDimensional ℂ (characterRep C χ).V := (isWeilRep_characterRep hχs).1
    rw [repDim_induce, repDim_characterRep, hfin, mul_one]
  have hdep : repDepth τ = 1 / (k : ℝ) := by
    rw [repDepth_induce_of_isTame hKt, repDepth_characterRep hχs, hχ.depth_eq, heK]
    simp
  -- the pair `R_{±b}`
  obtain ⟨η, hη, hRη⟩ := depthTwoMember_isXib C hψ h (by omega) ⟨k, by omega⟩ b
  obtain ⟨η', hη', hRη'⟩ := depthTwoMember_isXib C hψ h (by omega) ⟨k, by omega⟩ (-b)
  have hRb : R b = induce W F E (characterRep C η) := hRη
  have hRb' : R (-b) = induce W F E (characterRep C η') := hRη'
  have hηa := (hη.conductorExponent_base h (by omega)).1
  have hηs : IsSmooth η := isSmooth_of_conductorExponent_pos (by omega)
  have hRdep : repDepth (R b) = 2 / (n : ℝ) := by
    rw [hRb, repDepth_induce_of_isTame h.isTame, repDepth_characterRep hηs, h.ramificationIdx_eq]
    simp [depth, hηa, n]
  -- the compositum `L = E K`
  have hL := compositum_sup_eq_top h hk hpow hadj
  have hFL : IsTame F (compositum h hk hpow hadj) := compositum.isTame h hk hpow hadj
  have : Algebra.IsSeparable F (compositum h hk hpow hadj) := isSeparable_of_isTame hFL
  have : Algebra.IsSeparable E (compositum h hk hpow hadj) :=
    Algebra.isSeparable_tower_top_of_isSeparable F E _
  have : Algebra.IsSeparable K (compositum h hk hpow hadj) :=
    Algebra.isSeparable_tower_top_of_isSeparable F K _
  have hψL : HasLevel (traceLift (compositum h hk hpow hadj) ψ) 1 := by
    simpa using hFL.hasLevel_traceLift hψ
  have hΓ : IsMackeyTransversal F E K (compositum h hk hpow hadj) {1} :=
    isMackeyTransversal_singleton_one hL (compositum.finrank_K h hk hpow hadj)
  obtain ⟨hc1, hc2, hquot⟩ :=
    hχ.tateEpsilon_div (L := compositum h hk hpow hadj) (hψ := hψ) hk h hL hη hη'
  have htw (ξ : Eˣ →* ℂˣ) (g : ({1} : Finset (E ≃ₐ[F] E))) :
      twistChar (compositum h hk hpow hadj) (g : E ≃ₐ[F] E) ξ χ =
        normPullback (compositum h hk hpow hadj) ξ *
          normPullback (compositum h hk hpow hadj) χ := by
    obtain ⟨g, hg⟩ := g
    rw [Finset.mem_singleton] at hg
    subst hg
    rfl
  have hθs : IsSmooth (normPullback (compositum h hk hpow hadj) η *
      normPullback (compositum h hk hpow hadj) χ) :=
    isSmooth_of_conductorExponent_pos (by omega)
  have hθ's : IsSmooth (normPullback (compositum h hk hpow hadj) η' *
      normPullback (compositum h hk hpow hadj) χ) :=
    isSmooth_of_conductorExponent_pos (by omega)
  -- Lemma 2.10 with `Γ = {1}`: `R_{±b} ⊗ τ ≅ Ind_{L/F} θ_{±b}`
  have hfacts (ξ : Eˣ →* ℂˣ)
      (hξ : IsSmooth (normPullback (compositum h hk hpow hadj) ξ *
        normPullback (compositum h hk hpow hadj) χ)) :
      IsWeilRep (induce W F E (characterRep C ξ) ⊗ τ) ∧
      artinConductor (induce W F E (characterRep C ξ) ⊗ τ) =
        artinConductor (induce W F (compositum h hk hpow hadj) (characterRep C
          (normPullback (compositum h hk hpow hadj) ξ *
            normPullback (compositum h hk hpow hadj) χ))) ∧
      ∀ s, D.epsilon (induce W F E (characterRep C ξ) ⊗ τ) s ψ =
        D.epsilon (induce W F (compositum h hk hpow hadj) (characterRep C
          (normPullback (compositum h hk hpow hadj) ξ *
            normPullback (compositum h hk hpow hadj) χ))) s ψ := by
    obtain ⟨I⟩ := induce_tensor_induce_iso (L := compositum h hk hpow hadj) C h.mul_comm hL hΓ ξ χ
    obtain ⟨hS1, hS2, hS3⟩ := repDirectSum_facts D hψc hψ₁ ({1} : Finset (E ≃ₐ[F] E))
      (fun g ↦ induce W F (compositum h hk hpow hadj)
        (characterRep C (twistChar (compositum h hk hpow hadj) (g : E ≃ₐ[F] E) ξ χ)))
      fun g ↦ by
        rw [htw]
        exact isWeilRep_induce C (isWeilRep_characterRep hξ)
    have hW : IsWeilRep (induce W F E (characterRep C ξ) ⊗ τ) := isWeilRep_of_iso I.symm hS1
    refine ⟨hW, ?_, fun s ↦ ?_⟩
    · rw [artinConductor_eq_of_iso I, hS2,
        Finset.sum_coe_sort ({1} : Finset (E ≃ₐ[F] E)) (fun g ↦ artinConductor
          (induce W F (compositum h hk hpow hadj)
            (characterRep C (twistChar (compositum h hk hpow hadj) g ξ χ)))),
        Finset.sum_singleton]
      rfl
    · rw [D.iso hW ⟨I⟩ s ψ hψc hψ₁, hS3 s,
        Finset.prod_coe_sort ({1} : Finset (E ≃ₐ[F] E)) (fun g ↦ D.epsilon
          (induce W F (compositum h hk hpow hadj)
            (characterRep C (twistChar (compositum h hk hpow hadj) g ξ χ))) s ψ),
        Finset.prod_singleton]
      rfl
  obtain ⟨-, hA, hE⟩ := hfacts η hθs
  obtain ⟨-, hA', hE'⟩ := hfacts η' hθ's
  refine ⟨hirr, hdim, hdep, ?_, ?_, ?_, ?_⟩
  · rw [hdep, hn]
    field_simp
    ring
  · rw [hdep, hRdep, hn]
    field_simp
    ring
  · rw [hRb, hRb', hA, hA', A.inductionFormula F _ _ (isWeilRep_characterRep hθs),
      A.inductionFormula F _ _ (isWeilRep_characterRep hθ's), ArtinConductor.character C _ hθs,
      ArtinConductor.character C _ hθ's, hc1, hc2, repDim_characterRep, repDim_characterRep]
  · rw [hRb, hRb', hE, hE', ← Units.val_div_eq_div_val,
      epsilon_induce_characterRep_div_eq D hθ's hθs hψc hψ₁ hψL (by rw [hc1, hc2]), hquot]

end PropositionFourThree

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
  intro n R
  obtain ⟨hs1, hs2⟩ := sepQuotient_separates hψ hk h hb
  refine ⟨?_, fun v w ↦ exists_isSeparatingTwist hψ hk h v w, hs1, hs2⟩
  exact proposition_4_3_part_one_of_probes_lt D _A hψ hk h
    fun τ hτ hp hpos ↦ one_div_le_repDepth C hτ hp hpos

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
  intro k R
  obtain ⟨m, hm⟩ := hodd
  have hp : n < ringChar 𝓀[F] := h.lt_ringChar
  have hkm : k = m := by simp only [k]; omega
  have hm1 : 1 ≤ m := by omega
  have hk2 : (2 : ℝ) / ((n : ℝ) - 1) = 1 / (k : ℝ) := by
    rw [hkm, hm]
    push_cast
    field_simp
    ring
  have hk0 : (0 : ℝ) < k := by rw [hkm]; exact_mod_cast hm1
  obtain ⟨-, -, -, -, -, -, h42⟩ := proposition_4_2 D _A hψ h hn ⟨m, hm⟩ b
  refine ⟨fun τ hτ hdim hne ↦ ?_, ?_⟩
  · -- a separating twist has positive depth (Proposition 4.2(ii)), hence depth at least `1/dim τ`
    have hpos : 0 < repDepth τ := by
      rcases (repDepth_nonneg τ).lt_or_eq with h0 | h0
      · exact h0
      · exfalso
        obtain ⟨s, hs⟩ := hne
        exact hs (h42 τ ⟨hτ.1, h0.symm⟩ s)
    have hd0 : 0 < repDim τ := by
      have := hτ.1.1
      have := hτ.2.1
      exact Module.finrank_pos
    have hkn : k < n := by omega
    have hbound := one_div_le_repDepth C hτ (by omega) hpos
    have hd0' : (0 : ℝ) < repDim τ := by exact_mod_cast hd0
    have hdk : (repDim τ : ℝ) ≤ k := by exact_mod_cast hdim
    rw [hk2]
    refine ⟨(one_div_le_one_div_of_le hd0' hdk).trans hbound, fun heq ↦ ?_⟩
    by_contra hne'
    have hlt : (repDim τ : ℝ) < k := by exact_mod_cast lt_of_le_of_ne hdim hne'
    have := (one_div_lt_one_div_of_lt hd0' hlt).trans_le hbound
    rw [heq] at this
    exact lt_irrefl _ this
  · -- Proposition 4.3 gives a separating twist of dimension `k` and depth `1/k`
    subst hm
    obtain ⟨h1, h2, h3, -⟩ := proposition_4_3 D _A hψ hm1 h hb
    obtain ⟨v, hv⟩ := h3 1
    obtain ⟨K, a, ve, f, sep, ϖK, χ, hχ⟩ := h2 v 1
    obtain ⟨hirr, hdim, -, hdep, -, -, hq⟩ := h1 K v 1 ϖK χ hχ
    refine ⟨_, hirr, hdim.trans hkm.symm, hdep, 1 / 2, fun heq ↦ hv ?_⟩
    rw [← hq]
    change (D.epsilon (R b ⊗ _) (1 / 2) ψ / D.epsilon (R (-b) ⊗ _) (1 / 2) ψ : ℂ) = 1
    rw [heq, div_self (Units.ne_zero _)]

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
  intro n R
  have hk' : (n - 1) / 2 = k := by omega
  refine ⟨?_, ?_, fun τ hτ hdim hne ↦ ?_⟩
  · intro K _ _ _ _ _ hdeg he χ _ hχd
    obtain ⟨v, w, ϖK, hsep⟩ := exists_isSeparatingTwist_of_ramificationIdx_eq hψ hk
      (by have := h.lt_ringChar; omega) h.normalizedValuation_eq_one hdeg he hχd
    obtain ⟨hirr, hdim, -, hdep, -, -, hq⟩ := (proposition_4_3 D _A hψ hk h hb).1 K v w ϖK χ hsep
    exact ⟨hirr, hdim, hdep, v, w, ϖK, hsep, hq⟩
  · obtain ⟨h1, h2, h3, -⟩ := proposition_4_3 D _A hψ hk h hb
    obtain ⟨v, hv⟩ := h3 1
    obtain ⟨K, a, ve, f, sep, ϖK, χ, hχ⟩ := h2 v 1
    have hvϖ : 𝓋[F] (((v : 𝒪[F]) : F) * ϖ) = 1 := by
      rw [AddValuation.map_mul, integer_isUnit_iff.1 v.isUnit, h.normalizedValuation_eq_one,
        zero_add]
    have htame : IsTame F K := by
      refine (isTame_iff_of_pow_eq_uniformizer hvϖ hχ.pow_eq hχ.adjoin_eq_top).2 fun hd ↦ ?_
      have := Nat.le_of_dvd (by omega) hd
      have := h.lt_ringChar
      omega
    have hcond : conductorExponent χ = 2 := by
      have := hχ.depth_eq
      rw [depth] at this
      have : conductorExponent χ ≠ 0 := fun h0 ↦ by rw [h0] at this; exact absurd this (by decide)
      omega
    refine ⟨K, a, ve, f, sep, htame,
      finrank_eq_of_pow_eq_uniformizer hvϖ hχ.pow_eq hχ.adjoin_eq_top,
      ramificationIdx_eq_of_pow_eq_uniformizer hvϖ hχ.pow_eq hχ.adjoin_eq_top, χ,
      isSmooth_of_conductorExponent_pos (by omega), hχ.depth_eq, fun heq ↦ hv ?_⟩
    obtain ⟨-, -, -, -, -, -, hq⟩ := h1 K v 1 ϖK χ hχ
    rw [← hq, heq, div_self (Units.ne_zero _)]
  · obtain ⟨h44, -⟩ := corollary_4_4 D _A hψ h (by omega) ⟨k, by omega⟩ hb
    have := h44 τ hτ (by rw [hk']; exact hdim) hne
    rwa [hk'] at this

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
  intro R
  obtain ⟨-, -, -, hdep, -⟩ := proposition_4_2 D _A hψ h hn hodd b
  obtain ⟨hsep, τ₀, hτ₀, hdim₀, hdep₀, hne₀⟩ := corollary_4_4 D _A hψ h hn hodd hb
  have hk : (n - 1) / 2 = n / 2 := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  have hnot (B : ℝ) (hB : 2 / ((n : ℝ) - 1) ≤ B) : ¬TwistEquivalent D ψ (R b) (R (-b))
      {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧ repDepth τ ≤ B} := fun htw ↦ by
    obtain ⟨s, hs⟩ := hne₀
    exact hs (htw τ₀ ⟨hτ₀, by rw [hdim₀, hk], hdep₀ ▸ hB⟩ s)
  have hyes (B : ℝ) (hB : B < 2 / ((n : ℝ) - 1)) : TwistEquivalent D ψ (R b) (R (-b))
      {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧ repDepth τ ≤ B} := fun τ hτ s ↦ by
    by_contra hs
    have := (hsep τ hτ.1 (by rw [hk]; exact hτ.2.1) ⟨s, hs⟩).1
    linarith [hτ.2.2]
  have harith := one_div_half_eq hn hodd
  have hceil := two_div_sub_one_le_one_and_ceil_eq hn
  refine ⟨⟨fun htw ↦ ?_, fun hc' ↦ hyes _ ?_⟩, hnot _ ?_, hnot _ ?_⟩
  · by_contra hc'
    refine hnot _ ?_ htw
    rw [hdep]
    exact not_lt.1 fun h ↦ hc' ((mul_two_div_lt_iff hn c).1 h)
  · rw [hdep]
    exact (mul_two_div_lt_iff hn c).2 hc'
  · rw [hdep, harith.2]
  · rw [hdep, hceil.2, Int.cast_one]
    exact hceil.1

end DepthTwo

/-- The Kummer extension `E = F(t)`, `t ^ n = ϖ`, as a bundled local field. -/
theorem exists_localField_isKummerSetup {n : ℕ} (hn : 2 ≤ n) (hp : n < ringChar 𝓀[F])
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ n) {ϖ : F} (hϖ : 𝓋[F] ϖ = 1) :
    ∃ (E : LocalField.{u}) (_ : Algebra F E) (_ : ValuativeExtension F E)
      (_ : FiniteDimensional F E) (t : Eˣ), IsKummerSetup n ϖ t := by
  obtain ⟨E, _, _, _, _, a, v, f, t, ht⟩ := exists_isKummerSetup hn hp hζ hϖ
  exact ⟨⟨E⟩, a, v, f, t, ht⟩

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
  -- the residue characteristic is odd, so `-1` is a primitive square root of unity in `F`
  have hp2 : ringChar 𝓀[F] ≠ 2 := fun h ↦ by
    rw [h] at hp
    exact (Nat.not_even_iff_odd.2 hp) even_two
  have hp3 : 2 < ringChar 𝓀[F] := by
    have hprime : (ringChar 𝓀[F]).Prime := CharP.char_is_prime 𝓀[F] _
    have := hprime.two_le
    omega
  have hζ : ∃ ζ : F, IsPrimitiveRoot ζ 2 := by
    have hF : ringChar F ≠ 2 := by
      intro h
      have h0 : (2 : F) = 0 := by
        have := (ringChar.spec F 2).2 (by rw [h])
        simpa using this
      have hd : ringChar 𝓀[F] ∣ 2 := by
        refine (ringChar.spec 𝓀[F] 2).1 ?_
        have : ((2 : ℕ) : 𝒪[F]) = 0 := by
          apply FaithfulSMul.algebraMap_injective 𝒪[F] F
          rw [map_natCast, map_zero]
          exact_mod_cast h0
        rw [← map_natCast (IsLocalRing.residue 𝒪[F]) 2, this, map_zero]
      have := Nat.le_of_dvd two_pos hd
      omega
    exact ⟨-1, IsPrimitiveRoot.neg_one (ringChar F) hF⟩
  -- a level-one additive character `ψ' = ψ(β ·)` and the quadratic extension `E = F(√ϖ)`
  obtain ⟨l, hl⟩ := exists_hasLevel_iff.2 ⟨hψc, hψ₁⟩
  obtain ⟨β, hβ⟩ := exists_normalizedValuation_eq F (l - 1)
  have hψ' : HasLevel (ψ.mulShift (β : F)) 1 := by
    have := hl.mulShift hβ
    rwa [sub_sub_cancel] at this
  obtain ⟨hψ'c, hψ'₁⟩ := exists_hasLevel_iff.1 ⟨1, hψ'⟩
  obtain ⟨ϖ, hϖ⟩ := exists_normalizedValuation_eq F 1
  obtain ⟨E, _, _, _, t, hK⟩ := exists_localField_isKummerSetup le_rfl hp3 hζ hϖ
  have : Algebra.IsSeparable F E := isSeparable_of_isTame hK.isTame
  have hψE := hK.hasLevel_traceLift hψ'
  have hfin : Module.finrank F E = 2 := hK.finrank_eq
  have hϖ1 : 𝓋[F] (ϖ : F) = 1 := by simpa using hϖ
  have main : ∀ P Q : Prop, P → (P → Q) → P ∧ Q := fun _ _ hP hQ ↦ ⟨hP, hQ hP⟩
  refine main _ _ ?_ fun hi ↦ ?_
  · intro M hM
    have hW : 3 ≤ 2 * M - 1 := by omega
    obtain ⟨a₀, ξ, μ, h⟩ := exists_isConstruction (n := 2) (M := M) hψ' hK hW
    obtain ⟨hξμc, -, hR, hR', hiso, hdet, -, -, -, -, hdRM, hdR'M, -⟩ := lemma_3_2 C _A h
    have hξs : IsSmooth ξ :=
      isSmooth_of_conductorExponent_pos (by rw [h.isXi.conductorExponent_eq]; omega)
    have hξμs : IsSmooth (ξ * μ) := isSmooth_of_conductorExponent_pos (by omega)
    have hdim (θ : Eˣ →* ℂˣ) (hθ : IsSmooth θ) :
        repDim (induce W F E (characterRep C θ)) = 2 := by
      have := (isWeilRep_characterRep (C := C) hθ).1
      rw [repDim_induce, repDim_characterRep, hfin]
    have hdims := (hdim ξ hξs).trans (hdim (ξ * μ) hξμs).symm
    refine ⟨_, _, hR, hR', hdim ξ hξs, hdim (ξ * μ) hξμs, hiso, hdet, ?_, ?_, ?_, ?_⟩
    · rw [hdRM]
      norm_num
    · rw [hdR'M]
      norm_num
    · -- agreement for twists of depth at most `M - 2`
      intro χ hχ hd s
      have hdn : depth χ ≤ M - 2 := by
        have h2 : (depth χ : ℝ) + 1 < M := by linarith
        have h3 : depth χ + 1 < M := by exact_mod_cast h2
        omega
      obtain ⟨hc, ht⟩ := h.tateEpsilon_eq_of_depth_le hχ hdn
      have hτ := isWeilRep_characterRep (C := C) hχ
      have hχE : IsSmooth (normPullback E χ) := hχ.normPullback E
      refine (D.epsilon_tensor_mulShift_eq_iff hR.1 hR'.1 hτ hdims hdet s hψc hψ₁ β).1 ?_
      obtain ⟨e1⟩ := induce_tensor_characterRep C ξ χ
      obtain ⟨e2⟩ := induce_tensor_characterRep C (ξ * μ) χ
      rw [D.iso (hR.1.tensor hτ) ⟨e1⟩ s _ hψ'c hψ'₁, D.iso (hR'.1.tensor hτ) ⟨e2⟩ s _ hψ'c hψ'₁]
      exact epsilon_induce_characterRep_eq C D (hξs.mul hχE) (hξμs.mul hχE) hψ'c hψ'₁ hψE
        hc.symm ht.symm s
    · -- a character of depth `M - 1` with leading element `ϖ^{1 - M}` separates
      have hϖv : 𝓋[F] ((ϖ : F) ^ (M - 1)) = (((M - 1 : ℕ) : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_pow, hϖ1, ← WithTop.coe_one, ← WithTop.coe_nsmul]
        simp
      have hval : 𝓋[F] ((ϖ : F) ^ (1 - (M : ℤ))) = (((1 : ℤ) - (M : ℕ) : ℤ) : WithTop ℤ) := by
        have e1 : (1 - (M : ℤ)) = -((M - 1 : ℕ) : ℤ) := by omega
        have hne : (ϖ : F) ^ (M - 1) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
        rw [e1, zpow_neg, zpow_natCast, normalizedValuation_inv_eq hne hϖv]
      obtain ⟨χ, hχc, hχl, -, -⟩ := exists_character_of_isLeadingElement (l := 1) hψ'
        (a := M) hM (c := (ϖ : F) ^ (1 - (M : ℤ))) hval (ϖ := ϖ) hϖ1 1 1
      have hdep : depth χ = M - 1 := by unfold depth; rw [hχc]
      have hχ : IsSmooth χ := isSmooth_of_conductorExponent_pos (by omega)
      have hτ := isWeilRep_characterRep (C := C) hχ
      have hχE : IsSmooth (normPullback E χ) := hχ.normPullback E
      refine ⟨χ, hχ, hdep, fun heq ↦ ?_⟩
      have heq' := (D.epsilon_tensor_mulShift_eq_iff hR.1 hR'.1 hτ hdims hdet (1 / 2) hψc hψ₁
        β).2 heq
      obtain ⟨e1⟩ := induce_tensor_characterRep C ξ χ
      obtain ⟨e2⟩ := induce_tensor_characterRep C (ξ * μ) χ
      rw [D.iso (hR.1.tensor hτ) ⟨e1⟩ _ _ hψ'c hψ'₁,
        D.iso (hR'.1.tensor hτ) ⟨e2⟩ _ _ hψ'c hψ'₁] at heq'
      have ht := tateEpsilon_eq_of_epsilon_induce_eq C D (hξs.mul hχE) (hξμs.mul hχE) hψ'c hψ'₁
        hψE heq'
      obtain ⟨u, -, hμu, hratio⟩ := h.tateEpsilon_div_of_depth_eq_sub_one hdep hχl
      change tateEpsilon (ξ * normPullback E χ) (traceLift E (ψ.mulShift (β : F))) =
        tateEpsilon (ξ * μ * normPullback E χ) (traceLift E (ψ.mulShift (β : F))) at ht
      rcases eq_or_ne (tateEpsilon (ξ * normPullback E χ) (traceLift E (ψ.mulShift (β : F)))) 0
        with h0 | h0
      · rw [← ht, h0, div_zero] at hratio
        exact (Units.ne_zero _) hratio.symm
      · rw [← ht, div_self h0] at hratio
        apply hμu
        have : ((μ u)⁻¹ : ℂˣ) = 1 := Units.ext hratio.symm
        simpa using this
  · -- (ii): a bound `c · d` with `c < 1` admits the pairs of (i) for large `M`
    intro c hc hDC
    obtain ⟨M, hM2, hMc⟩ : ∃ M : ℕ, 2 ≤ M ∧ c * ((M : ℝ) - 1 / 2) < M - 1 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - c))
      refine ⟨N + 2, by omega, ?_⟩
      push_cast
      have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
      rcases le_or_gt c 0 with h0 | h0
      · nlinarith
      · have h1 : 2 < N * (1 - c) := by rwa [div_lt_iff₀ (by linarith)] at hN
        nlinarith
    obtain ⟨R, R', hR, hR', hdR, hdR', hiso, hdet, hdep, -, hagree, -⟩ := hi M hM2
    apply hiso
    refine hDC R R' hR hR' hdR hdR' hdet fun τ hτ s ↦ ?_
    obtain ⟨hτi, hτd, hτdep⟩ := hτ
    have h1 : repDim τ = 1 := by
      have := hτi.1.1
      have := hτi.2.1
      have hpos : 0 < repDim τ := Module.finrank_pos
      have : repDim τ ≤ 1 := by simpa using hτd
      omega
    obtain ⟨χ, hχ, ⟨e⟩⟩ := exists_iso_characterRep C hτi.1 h1
    obtain ⟨eR⟩ := nonempty_tensor_iso R e
    obtain ⟨eR'⟩ := nonempty_tensor_iso R' e
    rw [D.iso (hR.1.tensor hτi.1) ⟨eR⟩ s ψ hψc hψ₁, D.iso (hR'.1.tensor hτi.1) ⟨eR'⟩ s ψ hψc hψ₁]
    refine hagree χ hχ ?_ s
    rw [repDepth_eq_of_iso e, repDepth_characterRep hχ, hdep] at hτdep
    have h2 : (depth χ : ℝ) + 1 < M := by linarith
    have h3 : depth χ + 2 ≤ M := by
      have : depth χ + 1 < M := by exact_mod_cast h2
      omega
    have h4 : ((depth χ + 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast h3
    push_cast at h4
    linarith

/-- Theorem A(iii), for a level-one additive character: if the twisted characters attached to
every tame `K/F` of degree at most `n - 2` and every compositum have the same conductors and the
same product of Tate constants, then `Ind ξ` and `Ind ξ'` have the same local constants against
every irreducible twist of dimension at most `n - 2` and depth less than `M`. The twist is induced
from a tame extension by Lemma 2.5, and Lemma 2.10 decomposes the tensor product. -/
theorem epsilon_tensor_eq_of_tame_twists (D : DeligneLanglands W C) [Algebra F E]
    [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] {n M : ℕ} {ϖ : F} {t : Eˣ}
    (hK : IsKummerSetup n ϖ t) {ψ' : AddChar F ℂ} (hψ' : HasLevel ψ' 1) {ξ ξ' : Eˣ →* ℂˣ}
    (hξs : IsSmooth ξ) (hξ's : IsSmooth ξ')
    (hiii : ∀ (K L : LocalField.{u}) [Algebra F K] [ValuativeExtension F K]
      [FiniteDimensional F K] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L]
      [Algebra E L] [ValuativeExtension E L] [FiniteDimensional E L] [IsScalarTower F E L]
      [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsScalarTower F K L],
      IsTame F K → Module.finrank F K ≤ n - 2 →
      (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤ →
      ∀ χ : Kˣ →* ℂˣ, IsSmooth χ → (depth χ : ℚ) / ramificationIdx F K < M →
      ∀ Γ : Finset (E ≃ₐ[F] E), IsMackeyTransversal F E K L Γ →
        (∀ g ∈ Γ, conductorExponent (twistChar L g ξ' χ) =
          conductorExponent (twistChar L g ξ χ)) ∧
        ∏ g ∈ Γ, tateEpsilon (twistChar L g ξ' χ) (traceLift L ψ') =
          ∏ g ∈ Γ, tateEpsilon (twistChar L g ξ χ) (traceLift L ψ'))
    (hp : n < ringChar 𝓀[F]) {τ : WeilRep W F} (hτ : IsIrreducible τ) (hτdim : repDim τ ≤ n - 2)
    (hτdep : repDepth τ < M) (s : ℂ) :
    D.epsilon (induce W F E (characterRep C ξ) ⊗ τ) s ψ' =
      D.epsilon (induce W F E (characterRep C ξ') ⊗ τ) s ψ' := by
  obtain ⟨K, _, _, _, _, χ, hdeg, hKt, hχ, ⟨e⟩⟩ := tame_probe C hτ (by omega)
  have hd : (depth χ : ℚ) / ramificationIdx F K < M := by
    rw [repDepth_eq_of_iso e, repDepth_induce_of_isTame hKt, repDepth_characterRep hχ] at hτdep
    have h2 : (((depth χ : ℚ) / ramificationIdx F K : ℚ) : ℝ) < ((M : ℚ) : ℝ) := by
      push_cast
      exact hτdep
    exact_mod_cast h2
  exact epsilon_tensor_eq_of_induce D hK hψ' hξs hξ's hKt hχ
    (fun L _ _ _ _ _ _ _ _ _ _ _ hL Γ hΓ ↦ hiii K L hKt (hdeg ▸ hτdim) hL χ hχ hd Γ hΓ) hτ.1 e s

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
  -- a level-one additive character `ψ' = ψ(β ·)` and the Kummer extension `E = F(t)`
  obtain ⟨l, hl⟩ := exists_hasLevel_iff.2 ⟨hψc, hψ₁⟩
  obtain ⟨β, hβ⟩ := exists_normalizedValuation_eq F (l - 1)
  have hψ' : HasLevel (ψ.mulShift (β : F)) 1 := by
    have := hl.mulShift hβ
    rwa [sub_sub_cancel] at this
  obtain ⟨hψ'c, hψ'₁⟩ := exists_hasLevel_iff.1 ⟨1, hψ'⟩
  obtain ⟨ϖ, hϖ⟩ := exists_normalizedValuation_eq F 1
  obtain ⟨E, _, _, _, t, hK⟩ := exists_localField_isKummerSetup (by omega) hp hμ hϖ
  have : Algebra.IsSeparable F E := isSeparable_of_isTame hK.isTame
  have : IsGalois F E := hK.isGalois
  have hψE := hK.hasLevel_traceLift hψ'
  -- the character pair
  obtain ⟨ξ, ξ', ⟨hc, hc'⟩, hgal, hsep, hres, hiii, χ₀, hdep₀, hne₀⟩ :=
    exists_pair_of_three_le hψ' hn hM hK
  have hnM : 3 ≤ n * M := le_trans hn (Nat.le_mul_of_pos_right n hM)
  have hξs : IsSmooth ξ := isSmooth_of_conductorExponent_pos (by omega)
  have hξ's : IsSmooth ξ' := isSmooth_of_conductorExponent_pos (by omega)
  have hR : IsIrreducible (induce W F E (characterRep C ξ)) :=
    isIrreducible_induce_of_comp_ne C hξs fun σ hσ ↦ (hgal σ hσ).1
  have hR' : IsIrreducible (induce W F E (characterRep C ξ')) :=
    isIrreducible_induce_of_comp_ne C hξ's fun σ hσ ↦ (hgal σ hσ).2
  have hdim (θ : Eˣ →* ℂˣ) (hθ : IsSmooth θ) :
      repDim (induce W F E (characterRep C θ)) = n := by
    have := (isWeilRep_characterRep (C := C) hθ).1
    rw [repDim_induce, repDim_characterRep, hK.finrank_eq, mul_one]
  have hdims := (hdim ξ hξs).trans (hdim ξ' hξ's).symm
  have hdet : repDet (induce W F E (characterRep C ξ)) =
      repDet (induce W F E (characterRep C ξ')) :=
    repDet_induce_characterRep_eq C fun x ↦ (hres x).symm
  have hdep (θ : Eˣ →* ℂˣ) (hθ : IsSmooth θ) (hcθ : conductorExponent θ = n * M) :
      repDepth (induce W F E (characterRep C θ)) = (M : ℝ) - 1 / n := by
    rw [repDepth_induce_of_isTame hK.isTame, repDepth_characterRep hθ, hK.ramificationIdx_eq,
      depth, hcθ]
    have h1 : 1 ≤ n * M := by omega
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub h1]
    push_cast
    field_simp
  -- twist-minimality: the depth `M - 1/n` is not an integer
  have hmin (R₀ : WeilRep W F) (hR₀ : IsIrreducible R₀) (hd : repDepth R₀ = M - 1 / n) :
      IsTwistMinimal C R₀ := by
    intro χ hχ
    have : Nontrivial R₀.V := hR₀.2.1
    have : Nontrivial (characterRep C χ).V := show Nontrivial (ULift.{u} ℂ) from inferInstance
    rw [repDepth_tensor_of_ne hR₀.1 (isWeilRep_characterRep hχ), repDepth_characterRep hχ]
    · exact le_max_left _ _
    rw [hd, repDepth_characterRep hχ]
    intro heq
    have hpos : (0 : ℝ) < 1 / n := by positivity
    have hlt : (1 : ℝ) / n < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : 1 < n)
    have hk : (((M : ℤ) - (depth χ : ℤ) : ℤ) : ℝ) = 1 / n := by push_cast; linarith
    have h1 : (0 : ℤ) < (M : ℤ) - (depth χ : ℤ) := by exact_mod_cast hk ▸ hpos
    have h2 : (M : ℤ) - (depth χ : ℤ) < 1 := by exact_mod_cast hk ▸ hlt
    omega
  refine ⟨_, _, hR, hR', hdim ξ hξs, hdim ξ' hξ's, not_iso_induce_of_ne_comp C hsep, hdet,
    hdep ξ hξs hc, hdep ξ' hξ's hc', hmin _ hR (hdep ξ hξs hc), hmin _ hR' (hdep ξ' hξ's hc'),
    ?_, ?_⟩
  · -- (iii): a twist of dimension at most `n - 2` is induced from a tame extension (Lemma 2.5)
    rintro τ ⟨hτ, hτdim, hτdep⟩ s
    refine (D.epsilon_tensor_mulShift_eq_iff hR.1 hR'.1 hτ.1 hdims hdet s hψc hψ₁ β).1 ?_
    exact epsilon_tensor_eq_of_tame_twists D hK hψ' hξs hξ's
      (fun K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ hiii K L) hp hτ hτdim hτdep s
  · -- (iv): a character of depth `M` with leading element `ϖ^{-M}` separates
    have hχ₀ : IsSmooth χ₀ := isSmooth_of_conductorExponent_pos (by unfold depth at hdep₀; omega)
    refine ⟨χ₀, hχ₀, hdep₀, fun heq ↦ ?_⟩
    have hτ := isWeilRep_characterRep (C := C) hχ₀
    have hχE : IsSmooth (normPullback E χ₀) := hχ₀.normPullback E
    have heq' := (D.epsilon_tensor_mulShift_eq_iff hR.1 hR'.1 hτ hdims hdet (1 / 2) hψc hψ₁
      β).2 heq
    obtain ⟨e1⟩ := induce_tensor_characterRep C ξ χ₀
    obtain ⟨e2⟩ := induce_tensor_characterRep C ξ' χ₀
    rw [D.iso (hR.1.tensor hτ) ⟨e1⟩ _ _ hψ'c hψ'₁,
      D.iso (hR'.1.tensor hτ) ⟨e2⟩ _ _ hψ'c hψ'₁] at heq'
    have ht := tateEpsilon_eq_of_epsilon_induce_eq C D (hξs.mul hχE) (hξ's.mul hχE) hψ'c hψ'₁
      hψE heq'
    exact hne₀ ht.symm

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
  intro d hd
  rcases hd with rfl | ⟨hodd, rfl⟩
  · obtain ⟨R, R', hR, hR', hdR, hdR', hiso, hdet, hdepR, -, -, -, hagree, -⟩ :=
      theorem_a (M := 1) D _A hψc hψ₁ hn hp hμ le_rfl
    rw [Nat.cast_one] at hdepR
    refine ⟨R, R', hR, hR', hdR, hdR', hiso, hdet, hdepR, fun τ hτ s ↦ ?_⟩
    obtain ⟨hτ, hdim, hdep⟩ := hτ
    refine hagree τ ⟨hτ, hdim.trans (half_le_sub_two hn), ?_⟩ s
    rw [hdepR] at hdep
    have := mul_one_sub_inv_lt_one hn hc
    rw [Nat.cast_one]
    linarith
  · obtain ⟨ϖ, hϖ⟩ := exists_normalizedValuation_eq F 1
    obtain ⟨E, _, _, _, t, hK⟩ := exists_localField_isKummerSetup (by omega) hp hμ hϖ
    have : Algebra.IsSeparable F E := isSeparable_of_isTame hK.isTame
    obtain ⟨l, hl⟩ := exists_hasLevel_iff.2 ⟨hψc, hψ₁⟩
    obtain ⟨β, hβ⟩ := exists_normalizedValuation_eq F (l - 1)
    have hψ' : HasLevel (ψ.mulShift (β : F)) 1 := by
      have := hl.mulShift hβ
      rwa [sub_sub_cancel] at this
    have h1 : (1 : 𝓀[F]) ≠ -1 := by
      intro h1
      exact hK.two_ne_zero hn (by linear_combination h1)
    obtain ⟨hR1, hd1, -, hdep1, -, hb1, -⟩ := proposition_4_2 D _A hψ' hK hn hodd 1
    obtain ⟨hR2, hd2, -, -, -, -, -⟩ := proposition_4_2 D _A hψ' hK hn hodd (-1)
    obtain ⟨hsep, -⟩ := corollary_4_4 (b := 1) D _A hψ' hK hn hodd one_ne_zero
    set R := depthTwoMember C hψ' hK hn hodd
    refine ⟨R 1, R (-1), hR1, hR2, hd1, hd2, fun h ↦ h1 ((hb1 (-1)).2.1 h), (hb1 (-1)).1,
      hdep1, ?_⟩
    refine (twistEquivalent_mulShift_iff D hR1.1 hR2.1 (hd1.trans hd2.symm) (hb1 (-1)).1 hψc hψ₁
      β fun τ (hτ : IsIrreducible τ ∧ _) ↦ hτ.1.1).1 fun τ hτ s ↦ ?_
    obtain ⟨hτ, hdim, hdep⟩ := hτ
    by_contra hne
    have hk : repDim τ ≤ (n - 1) / 2 := by
      obtain ⟨m, rfl⟩ := hodd
      omega
    have h2 := (hsep τ hτ hk ⟨s, hne⟩).1
    rw [hdep1] at hdep
    have := (mul_two_div_lt_iff hn c).2 hc
    linarith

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
  obtain ⟨χ, hχ, hdχ, hne⟩ := hsep
  have hdimχ : repDim (characterRep C χ) ≤ n / 2 := by
    rw [repDim_characterRep]
    omega
  have hdepχ : repDepth (characterRep C χ) = M := by
    rw [repDepth_characterRep hχ, hdχ]
  -- a bound of at least `M` allows the separating character twist
  have hnot (b : ℝ) (hb : (M : ℝ) ≤ b) : ¬TwistEquivalent D ψ R R'
      {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧ repDepth τ ≤ b} := fun htw ↦
    hne (htw _ ⟨isIrreducible_characterRep hχ, hdimχ, hdepχ ▸ hb⟩ (1 / 2))
  -- a bound below `M` only allows twists covered by the agreement hypothesis
  have hyes (b : ℝ) (hb : b < M) : TwistEquivalent D ψ R R'
      {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧ repDepth τ ≤ b} := fun τ hτ s ↦
    hagree τ ⟨hτ.1, hτ.2.1.trans (half_le_sub_two hn), lt_of_le_of_lt hτ.2.2 hb⟩ s
  have hceil := le_mul_sub_inv_and_ceil_eq hn hM
  refine ⟨⟨fun htw ↦ ?_, fun hc' ↦ hyes _ ?_⟩, hnot _ ?_, hnot _ ?_⟩
  · by_contra hc'
    refine hnot _ ?_ htw
    rw [hd]
    exact not_lt.1 fun h ↦ hc' ((mul_sub_inv_lt_iff hn hM c).1 h)
  · rw [hd]
    exact (mul_sub_inv_lt_iff hn hM c).2 hc'
  · rw [hd]
    exact hceil.1
  · rw [hd, hceil.2, Int.cast_natCast]

end WeilConverse.DepthBounded
