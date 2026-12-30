module

public import WeilConverse.Shared.LocalConstants

/-! Shared twist equivalence, twist-minimality and the Galois-side proposition `LS n F`. -/

@[expose] public section

set_option autoImplicit false

open CategoryTheory LocalConstants
open scoped WeilConverse.Shared

namespace WeilConverse.Shared

universe u

variable {W : WeilGroupData.{u}} {F : LocalField.{u}} {geometric : Bool}
  {C : Reciprocity W geometric}

/-- Two representations have the same epsilon functions against every twist in the given set,
as in §1.2. Agreement means equality for every `s : ℂ`. -/
def TwistEquivalent (D : DeligneLanglands W C) (ψ : AddChar F ℂ) (ρ σ : WeilRep W F)
    (twists : Set (WeilRep W F)) : Prop :=
  ∀ τ ∈ twists, ∀ s : ℂ, D.epsilon (ρ ⊗ τ) s ψ = D.epsilon (σ ⊗ τ) s ψ

/-- A representation is twist-minimal if no character twist lowers its depth, Theorem A(ii). -/
def IsTwistMinimal (C : Reciprocity W geometric) (ρ : WeilRep W F) : Prop :=
  ∀ χ : Fˣ →* ℂˣ, IsSmooth χ → repDepth ρ ≤ repDepth (ρ ⊗ characterRep C χ)

/-- The Galois-side converse with a prescribed depth bound depending on the depth of the first
representation, as in §1.5. -/
def DepthConverse (n : ℕ) (F : LocalField.{u}) (D : DeligneLanglands W C) (ψ : AddChar F ℂ)
    (bound : ℝ → ℝ) : Prop :=
  ∀ ρ σ : WeilRep W F, IsIrreducible ρ → IsIrreducible σ → repDim ρ = n → repDim σ = n →
    repDet ρ = repDet σ →
    TwistEquivalent D ψ ρ σ {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ bound (repDepth ρ)} → Nonempty (ρ ≅ σ)

/-- `LS n F` is the proposition in §1.2 for irreducible representations of `W_F`: equal
determinants and equal epsilon functions for twists of rank at most `⌊n/2⌋` and depth at most
that of the first representation imply isomorphism. The remaining arguments supply local
constants and the additive character. -/
def LS (n : ℕ) (F : LocalField.{u}) (D : DeligneLanglands W C) (ψ : AddChar F ℂ) : Prop :=
  DepthConverse n F D ψ id

end WeilConverse.Shared
