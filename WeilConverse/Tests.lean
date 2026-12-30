module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Tactic.NormNum
public import WeilConverse.DepthBounded.DepthArithmetic
public import WeilConverse.DepthBounded.NormPolynomial
public import WeilConverse.DepthBounded.QuadraticCharacter
public import WeilConverse.DepthBounded.SeparatingTwist
public import WeilConverse.DepthBounded.Construction
public import WeilConverse.DepthBounded.CharacterForms
public import WeilConverse.DepthBounded.DepthTwoPairs
public import WeilConverse.DepthBounded.Representations

/-!
# Sanity tests

Small cases and evaluations that check the definitions of this library. No test uses a theorem
whose proof is still open.
-/

public section

namespace WeilConverse.Tests

open DepthBounded Polynomial

/-! ## Depth-bounded paper -/

section UnitFiltration

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem addValuation_three : Padic.addValuation (3 : ℚ_[3]) = ((1 : ℤ) : WithTop ℤ) := by
  rw [Padic.addValuation.apply (by norm_num)]
  exact congrArg _ (Padic.valuation_p (p := 3))

/-- In `ℚ_3`, `4 = 1 + 3` lies in `U^1`. -/
example : Units.mk0 (4 : ℚ_[3]) (by norm_num) ∈ unitFiltration Padic.addValuation 1 := by
  rw [mem_unitFiltration_of_pos one_pos, Units.val_mk0, show (4 : ℚ_[3]) - 1 = 3 by norm_num,
    addValuation_three]
  rfl

/-- In `ℚ_3`, `4 = 1 + 3` does not lie in `U^2`. -/
example : Units.mk0 (4 : ℚ_[3]) (by norm_num) ∉ unitFiltration Padic.addValuation 2 := by
  rw [mem_unitFiltration_of_pos two_pos, Units.val_mk0, show (4 : ℚ_[3]) - 1 = 3 by norm_num,
    addValuation_three, WithTop.coe_le_coe]
  norm_num

/-- In `ℚ_3`, `3` is not in `U^0 = 𝒪^×`. -/
example : Units.mk0 (3 : ℚ_[3]) (by norm_num) ∉ unitFiltration Padic.addValuation 0 := by
  rw [mem_unitFiltration_zero, Units.val_mk0, addValuation_three, ← WithTop.coe_zero,
    WithTop.coe_inj]
  norm_num

end UnitFiltration

section NormPolynomial

/-- For `K = F` the norm polynomial is `X + b`, as in the proof of Theorem C. -/
example {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (b : F) :
    normPoly F Ω b = X + C (algebraMap F Ω b) := by
  have h (ι : F →ₐ[F] Ω) : ι = Algebra.ofId F Ω := Subsingleton.elim _ _
  rw [normPoly, Fintype.prod_eq_single (Algebra.ofId F Ω) fun ι hι => absurd (h ι) hι]
  rfl

/-- For `b = 0` and `K = F` the norm polynomial is `X`. -/
example : normPoly ℚ ℂ (0 : ℚ) = X := by
  have h (ι : ℚ →ₐ[ℚ] ℂ) : ι = Algebra.ofId ℚ ℂ := Subsingleton.elim _ _
  rw [normPoly, Fintype.prod_eq_single (Algebra.ofId ℚ ℂ) fun ι hι => absurd (h ι) hι]
  simp

/-- The estimate `n(1 - jM) + j(nM - 1) = n - j` in the proof of Lemma 3.3. -/
example (n j M : ℤ) : n * (1 - j * M) + j * (n * M - 1) = n - j := by ring

end NormPolynomial

section Characters

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `φ(1, 1) = 2 + 3(1 - 1/2) = 0` in `𝔽_7`, for `n = 3` and `b = 2`. -/
example : phi 3 (2 : ZMod 7) 1 1 = 0 := by
  have h : (1 : ZMod 7) / 2 = 4 := by rw [div_eq_iff (by decide)]; decide
  rw [phi, one_pow, h]
  decide

/-- For `K = F`, `ξ_b(1 + xt + yt²) = λ(bx + n(y - x²/2))`. -/
example {k : Type*} [Field k] (lam : AddChar k ℂ) (n : ℕ) (b x y : k) :
    xi lam n b x y = lam (b * x + n * (y - x ^ 2 / 2)) := by
  simp [xi, traceChar, phi]

/-- For the trivial character the quadratic sum counts the residue field. -/
example (b : ZMod 7) : quadSum (ZMod 7) (1 : AddChar (ZMod 7) ℂ) 3 b = 7 := by
  simp [quadSum, traceChar]

/-- The congruence modulo `t³` for integers: `t = 2`, `(x, y) = (1, 3)`, `(x', y') = (5, 7)`. -/
example : (2 : ℤ) ^ 3 ∣ (1 + 1 * 2 + 3 * 2 ^ 2) * (1 + 5 * 2 + 7 * 2 ^ 2)
    - (1 + (1 + 5) * 2 + (3 + 7 + 1 * 5) * 2 ^ 2) := by
  decide

end Characters

section SeparatingTwist

/-- The Vieta identity for `X² - 4 = (X - 2)(X + 2)` and `c = 3`. -/
example : ((1 : ℚ) + 3 * 2) * (1 + 3 * (-2)) = 1 - (-3) ^ 2 * 4 := by norm_num

/-- For `n = 3`, `k = 1`, the quotient of Proposition 4.3(ii) is `λ(-2b v̄/w̄)`. -/
example {κ : Type*} [Field κ] (lam : AddChar κ ℂ) (b v w : κ) :
    sepQuotient lam 1 b v w = lam (-(2 * b * v / w)) := by
  simp [sepQuotient, div_eq_mul_inv]

end SeparatingTwist

section Arithmetic

/-- For `(n, M) = (3, 1)` the constant `nM/(nM-1)` of Corollary 5.1 is `3/2`. -/
example : ((3 : ℕ) * (1 : ℕ) : ℝ) / ((3 : ℕ) * (1 : ℕ) - 1) = 3 / 2 := by norm_num

/-- For `n = 5`, `k = 2`: `1/k = 2/(n-1) = n/(n-1) · 2/n = 1/2`. -/
example : (2 : ℝ) / ((5 : ℕ) - 1) = 1 / (2 : ℕ) ∧
    ((5 : ℕ) : ℝ) / ((5 : ℕ) - 1) * (2 / (5 : ℕ)) = 1 / 2 := by norm_num

/-- In Theorem C(ii) with `C = 9/10`, `M = 6` works and `M = 5` does not. -/
example : (9 / 10 : ℝ) * ((6 : ℕ) - 1 / 2) < (6 : ℕ) - 1 ∧
    ¬ (9 / 10 : ℝ) * ((5 : ℕ) - 1 / 2) < (5 : ℕ) - 1 := by norm_num

/-- For `n = 2` and an integral depth `d`, the bound `d < W/n = (2M - 1)/2` of Proposition 3.4 is
`d ≤ M - 1`. -/
example (M d : ℕ) (hM : 1 ≤ M) : (d : ℚ) < ((2 * M - 1 : ℕ) : ℚ) / (2 : ℕ) ↔ d ≤ M - 1 := by
  rw [lt_div_iff₀ (by norm_num)]
  norm_cast
  omega

end Arithmetic

section Construction

open ValuativeRel LocalConstants

/-- `c = t^{-3}` for `W = 3`. -/
example {E : Type*} [Field E] (t : Eˣ) : leadElt t 3 * t ^ 3 = 1 := by
  rw [leadElt, zpow_neg, zpow_natCast, inv_mul_cancel]

/-- For `ℂ/ℝ`, the conjugate of the identity character of `ℂ^×` is complex conjugation. -/
example (u : ℂˣ) :
    (galConj Complex.conjAe (MonoidHom.id ℂˣ) u : ℂ) = (starRingEnd ℂ) (u : ℂ) :=
  rfl

section Galois

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- `θ^1 = θ`. -/
example (θ : Eˣ →* ℂˣ) : galConj (1 : E ≃ₐ[F] E) θ = θ :=
  MonoidHom.ext fun _ ↦ congrArg θ (Units.ext rfl)

/-- With `θ^g = θ ∘ g`, `(θ^h)^g = θ^{hg}`. -/
example (g h : E ≃ₐ[F] E) (θ : Eˣ →* ℂˣ) : galConj g (galConj h θ) = galConj (h * g) θ :=
  MonoidHom.ext fun _ ↦ congrArg θ (Units.ext rfl)

theorem interField_self_left : interField F E F E = ⊥ := by
  ext x
  rw [IntermediateField.mem_bot]
  exact Iff.rfl

theorem interField_self_right : interField F E E E = ⊤ :=
  top_le_iff.1 fun x _ ↦ ⟨x, rfl⟩

/-- For `K = F` (so `L = E`) the set `Γ = {1}` is a transversal: `R ⊗ χ` is `Ind (ξ χ_E)`. -/
example : IsMackeyTransversal F E F E {1} := by
  rw [IsMackeyTransversal, interField_self_left, IntermediateField.fixingSubgroup_bot,
    Finset.coe_singleton, Subgroup.isComplement_singleton_left, Subgroup.coe_top]

/-- For `K = E = L` the only transversal is the whole Galois group. -/
example (Γ : Finset (E ≃ₐ[F] E)) :
    IsMackeyTransversal F E E E Γ ↔ (Γ : Set (E ≃ₐ[F] E)) = Set.univ := by
  rw [IsMackeyTransversal, interField_self_right, IntermediateField.fixingSubgroup_top,
    Subgroup.coe_bot, Subgroup.isComplement_singleton_right]

/-- For `K = F`, `L = E` and `g = 1`, `θ_g = ξ χ_E`, the character of Theorem A(iv). -/
example (ξ : Eˣ →* ℂˣ) (χ : Fˣ →* ℂˣ) :
    twistChar E (1 : E ≃ₐ[F] E) ξ χ = ξ * normPullback E χ :=
  MonoidHom.ext fun x ↦ congrArg (· * normPullback E χ x)
    (congrArg ξ (Units.ext (DFunLike.congr_fun (Algebra.norm_self E) (x : E))))

end Galois

variable {F E : Type*}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] {ψ : AddChar F ℂ} {hψ : HasLevel ψ 1} {ϖ : F} {t : Eˣ}

/-- `λ(1) = ψ(1)`. -/
example : residueChar ψ hψ 1 = ψ 1 :=
  residueChar_residue ψ hψ 1

/-- For `a₀ = 0` the character `μ` of Construction 3.1 is trivial. -/
example (lam : AddChar 𝓀[F] ℂ) : IsMu lam 0 t (1 : Eˣ →* ℂˣ) where
  map_t := rfl
  map_teichmuller _ := rfl
  map_unitFiltration_two _ _ := rfl
  map_one_add_mul _ _ _ := by simp

/-- For the trivial `λ` the character `ξ_b` is trivial. -/
example (n : ℕ) (b : 𝓀[F]) : IsXib (1 : AddChar 𝓀[F] ℂ) n b t (1 : Eˣ →* ℂˣ) where
  map_t := rfl
  map_teichmuller _ := rfl
  map_one_add _ _ _ _ _ _ := by simp

/-- Construction 3.1 excludes `(n, M) = (3, 1)`, where `W = 2`. -/
example (a₀ : 𝓀[F]) (ξ μ : Eˣ →* ℂˣ) : ¬ IsConstruction ψ hψ 3 1 ϖ t a₀ ξ μ :=
  fun h ↦ absurd h.three_le (by decide)

/-- Construction 3.1 excludes `(n, M) = (2, 1)`, where `W = 1`. -/
example (a₀ : 𝓀[F]) (ξ μ : Eˣ →* ℂˣ) : ¬ IsConstruction ψ hψ 2 1 ϖ t a₀ ξ μ :=
  fun h ↦ absurd h.three_le (by decide)

/-- The remaining pairs are allowed: `W = nM - 1 ≥ 3` for `n ≥ 3`, `(n, M) ≠ (3, 1)`, and for
`n = 2`, `M ≥ 2`. -/
example (n M : ℕ) (hM : 1 ≤ M) (h : 3 ≤ n ∧ (n, M) ≠ (3, 1) ∨ n = 2 ∧ 2 ≤ M) :
    3 ≤ n * M - 1 := by
  suffices 4 ≤ n * M by omega
  rcases h with ⟨hn, h⟩ | ⟨rfl, h⟩
  · rcases hn.eq_or_lt with rfl | hn
    · have : M ≠ 1 := fun hM ↦ h (by rw [hM])
      omega
    · nlinarith
  · omega

/-- For `k = 1` the field `K` of Proposition 4.3 is `F`, with uniformizer `vϖ`. -/
example (v w : 𝒪[F]ˣ) (ϖK : F) (χ : Fˣ →* ℂˣ) (h : IsSeparatingTwist ψ ϖ 1 v w ϖK χ) :
    ϖK = ((v : 𝒪[F]) : F) * ϖ := by
  simpa using h.pow_eq

end Construction

section Representations

open CategoryTheory LocalConstants Shared ValuativeRel

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private noncomputable def Q3 : LocalField := ⟨ℚ_[3]⟩

/-- A concrete local field admits the standing level-one character. -/
example : ∃ ψ : AddChar Q3 ℂ, HasLevel ψ 1 :=
  exists_hasLevel_one Q3

/-- A nontrivial continuous character of `ℚ_3` is rescaled to itself by `1`. -/
example : ∃ ψ : AddChar Q3 ℂ, Continuous ψ ∧ ψ ≠ 1 ∧ ψ = ψ.mulShift (↑(1 : Q3ˣ) : Q3) := by
  obtain ⟨ψ, hψ⟩ := exists_hasLevel_one Q3
  obtain ⟨hc, hn⟩ := exists_hasLevel_iff.mp ⟨1, hψ⟩
  exact ⟨ψ, hc, hn, by simp [AddChar.mulShift_one]⟩

/-- The degree-one extension of `ℚ_3` is tame with `e - 1 = 0`. -/
example :
    letI : ValuativeExtension Q3 Q3 := ⟨Iff.rfl⟩
    IsTame Q3 Q3 ∧ ramificationIdx Q3 Q3 - 1 = 0 := by
  exact ⟨isTame_self, by rw [ramificationIdx_self_eq]⟩

/-- With arithmetic reciprocity a uniformizer acts by the residue-field Frobenius. -/
example {W : WeilGroupData.{0}} (C : Reciprocity W false) (π : Q3ˣ) (g : W.group Q3)
    (hπ : 𝓋[Q3] (π : Q3) = 1) (hg : weilAbelianize W Q3 g = C.art Q3 π) :
    letI := W.closureValuativeRel Q3
    ∀ x : 𝒪[AlgebraicClosure Q3], ∃ y : 𝒪[AlgebraicClosure Q3],
      (y : AlgebraicClosure Q3) =
        (show AlgebraicClosure Q3 ≃ₐ[Q3] AlgebraicClosure Q3 from g.val) x ∧
        IsLocalRing.residue _ y = IsLocalRing.residue _ x ^ Nat.card 𝓀[Q3] := by
  simpa [C.uniformizer Q3 π g hπ hg] using W.frobeniusAction Q3 g

/-- With geometric reciprocity the residue-field Frobenius reverses the uniformizer action. -/
example {W : WeilGroupData.{0}} (C : Reciprocity W true) (π : Q3ˣ) (g : W.group Q3)
    (hπ : 𝓋[Q3] (π : Q3) = 1) (hg : weilAbelianize W Q3 g = C.art Q3 π) :
    letI := W.closureValuativeRel Q3
    ∀ x : 𝒪[AlgebraicClosure Q3], ∃ y : 𝒪[AlgebraicClosure Q3],
      (y : AlgebraicClosure Q3) =
        (show AlgebraicClosure Q3 ≃ₐ[Q3] AlgebraicClosure Q3 from g.val) x ∧
        IsLocalRing.residue _ y ^ Nat.card 𝓀[Q3] = IsLocalRing.residue _ x := by
  simpa [C.uniformizer Q3 π g hπ hg] using W.frobeniusAction Q3 g

/-- In the degree-one `ℚ_3` tower, one inner automorphism conjugates the iterated inclusion
to the direct inclusion. -/
example (W : WeilGroupData.{0}) :
    ∃ s : W.group Q3,
      W.inclusion Q3 Q3 = (MulAut.conj s).toMonoidHom.comp
        ((W.inclusion Q3 Q3).comp (W.inclusion Q3 Q3)) := by
  obtain ⟨s, hs⟩ := W.inclusionTower Q3 Q3 Q3
  exact ⟨s, MonoidHom.ext hs⟩

/-- The trivial character is smooth and has conductor and depth zero. -/
example : IsSmooth (1 : Q3ˣ →* ℂˣ) ∧ conductorExponent (1 : Q3ˣ →* ℂˣ) = 0 ∧
    depth (1 : Q3ˣ →* ℂˣ) = 0 := by
  have ha : conductorExponent (1 : Q3ˣ →* ℂˣ) = 0 := by
    simp [conductorExponent]
  exact ⟨⟨0, by simp⟩, ha, by simp [depth, ha]⟩

/-- The trivial complex line has depth zero in the upper filtration, for any Weil-group data. -/
example (W : WeilGroupData.{0}) :
    repDepth (Rep.trivial ℂ (W.group Q3) ℂ) = 0 := by
  unfold repDepth
  convert csInf_Ici (α := ℝ) (a := 0) using 2
  ext r
  simp [Set.mem_Ici, Representation.trivial]

/-- The zero representation is excluded by irreducibility. -/
example (W : WeilGroupData.{0}) :
    ¬IsIrreducible (Rep.trivial ℂ (W.group Q3) PUnit) := by
  intro h
  obtain ⟨x, y, hxy⟩ := h.2.1.exists_pair_ne
  exact hxy (Subsingleton.elim x y)

/-- The absolute value of the unit element is one. -/
example : normAbs (F := Q3) 1 = 1 := by
  simp [normAbs, AddValuation.map_one]

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The central quotient for the cubic formula with `b = v = w = 1` over the residue field
`ZMod 7` differs from one. -/
example : sepQuotient (ZMod.stdAddChar (N := 7)) 1 (1 : ZMod 7) 1 1 ≠ 1 := by
  rw [sepQuotient, ← (ZMod.stdAddChar (N := 7)).map_zero_eq_one,
    ZMod.injective_stdAddChar.ne_iff]
  simp only [pow_one, mul_one, inv_one, neg_one_mul, neg_ne_zero]
  decide

end Representations

end WeilConverse.Tests
