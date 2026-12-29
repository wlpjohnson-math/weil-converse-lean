module

public import LocalConstants.Local.Kummer
public import LocalConstants.Local.TateConstant
public import WeilConverse.DepthBounded.Basic

/-!
# The characters `ξ` and `ξ' = ξμ` (paper, beginning of §3, Construction 3.1 and Lemma 3.2)

Let `F` be a non-archimedean local field of residue characteristic `p > n ≥ 2` that contains the
`n`-th roots of unity, let `ϖ` be a uniformizer of `F`, and `E = F(t)` with `t ^ n = ϖ`. Let `ψ` be
an additive character of `F` of level one, and `W = nM - 1 ≥ 3`. The paper chooses

* a character `ξ` of `E^×` with `a(ξ) = W + 1`, leading element `c = t^{-W}` and `ξ(t) = 1`;
* the character `μ` of `E^×` that is trivial on `t`, on the Teichmüller group and on `U_E^2`, with
  `μ(1 + xt) = λ(a₀ x̄)` for `x ∈ 𝒪_F`, where `λ(a₀) ≠ 1`;

and puts `ξ' = ξμ`. The character `ξ` is not unique; the statements hold for every choice, so the
construction is a predicate (`IsConstruction`), with an existence theorem.

The representations `R = Ind ξ` and `R' = Ind ξ'` do not occur. Lemma 3.2(i)–(iii) is stated for the
characters: by Mackey's criterion and Lemma 2.7 of the paper, the assertions here on Galois
conjugates and on restrictions to `F^×` are those that give irreducibility, `R ≇ R'` and
`det R = det R'`.

The field `E` is a variable with its structure of a local field; it exists by
`exists_isKummerSetup`. Its Teichmüller group is written as the group of `(q_E - 1)`-th roots of
unity of `E`; it is the image of that of `F`, because `E/F` is totally ramified.
-/

@[expose] public section

open ValuativeRel LocalConstants

namespace WeilConverse.DepthBounded

/-- The unit filtration of the finite core agrees with that of `LocalConstants`. For a local field
`E` and `v = 𝓋[E]` it is `𝒰[E] m`. -/
theorem unitFiltration_eq {E : Type*} [Field E] (v : AddValuation E (WithTop ℤ)) (m : ℕ) :
    unitFiltration v m = LocalConstants.unitFiltration v m :=
  rfl

/-! ### The residue character `λ` -/

section ResidueChar

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The character `λ` of the residue field `k_F`, `λ(x̄) = ψ(x)` for `x ∈ 𝒪_F`, attached to an
additive character `ψ` of `F` of level one (paper, standing conventions of §2.3). -/
noncomputable def residueChar (ψ : AddChar F ℂ) (hψ : HasLevel ψ 1) : AddChar 𝓀[F] ℂ :=
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift 𝓂[F].toAddSubgroup
      (AddChar.toAddMonoidHomEquiv (ψ.compAddMonoidHom 𝒪[F].subtype.toAddMonoidHom))
      fun x hx ↦ by
        change Additive.ofMul (ψ (x : F)) = 0
        rw [hψ.1 _ (mem_primeZPow.2 (mem_maximalIdeal_iff_normalizedValuation.1 hx)), ofMul_one])

/-- `λ(x̄) = ψ(x)` for `x ∈ 𝒪_F`. -/
theorem residueChar_residue (ψ : AddChar F ℂ) (hψ : HasLevel ψ 1) (x : 𝒪[F]) :
    residueChar ψ hψ (IsLocalRing.residue 𝒪[F] x) = ψ x :=
  rfl

/-- The character `λ` is not trivial. -/
theorem residueChar_ne_one (ψ : AddChar F ℂ) (hψ : HasLevel ψ 1) : residueChar ψ hψ ≠ 1 := by
  sorry

end ResidueChar

variable {F E : Type*}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E]

/-! ### The extension `E = F(t)`, `t ^ n = ϖ` -/

/-- The standing assumptions of §3 of the paper: `n ≥ 2`, the residue characteristic of `F` is
larger than `n`, `F` contains the `n`-th roots of unity (that is, a primitive one), `ϖ` is a
uniformizer of `F`, and `E = F(t)` with `t ^ n = ϖ`. -/
structure IsKummerSetup (n : ℕ) (ϖ : F) (t : Eˣ) : Prop where
  /-- `n ≥ 2`. -/
  two_le : 2 ≤ n
  /-- `p > n`. -/
  lt_ringChar : n < ringChar 𝓀[F]
  /-- `μ_n ⊂ F`. -/
  exists_isPrimitiveRoot : ∃ ζ : F, IsPrimitiveRoot ζ n
  /-- `ϖ` is a uniformizer of `F`. -/
  normalizedValuation_eq_one : 𝓋[F] ϖ = 1
  /-- `t ^ n = ϖ`. -/
  pow_eq : (t : E) ^ n = algebraMap F E ϖ
  /-- `E = F(t)`. -/
  adjoin_eq_top : IntermediateField.adjoin F {(t : E)} = ⊤

/-- The extension `E = F(t)` exists, with its structure of a local field. -/
theorem exists_isKummerSetup.{u} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 2 ≤ n) (hp : n < ringChar 𝓀[F])
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ n) {ϖ : F} (hϖ : 𝓋[F] ϖ = 1) :
    ∃ (E : Type u) (_ : Field E) (_ : ValuativeRel E) (_ : TopologicalSpace E)
      (_ : IsNonarchimedeanLocalField E) (_ : Algebra F E) (_ : ValuativeExtension F E)
      (_ : FiniteDimensional F E) (t : Eˣ), IsKummerSetup n ϖ t := by
  sorry

/-- For `n = 2` the assumptions reduce to `p ≠ 2`, since `-1 ∈ F` (paper, proof of Theorem C). -/
theorem isKummerSetup_two (hp : ringChar 𝓀[F] ≠ 2) {ϖ : F} (hϖ : 𝓋[F] ϖ = 1) {t : Eˣ}
    (ht : (t : E) ^ 2 = algebraMap F E ϖ)
    (hE : IntermediateField.adjoin F {(t : E)} = ⊤) : IsKummerSetup 2 ϖ t := by
  sorry

/-! ### The characters -/

/-- The Galois conjugate `θ^g = θ ∘ g` of a character `θ` of `E^×`, for `g ∈ Gal(E/F)`. -/
def galConj (g : E ≃ₐ[F] E) (θ : Eˣ →* ℂˣ) : Eˣ →* ℂˣ :=
  θ.comp (Units.map (g : E →* E))

/-- The element `c = t^{-W}` of `E^×`. -/
def leadElt (t : Eˣ) (W : ℕ) : Eˣ :=
  t ^ (-(W : ℤ))

/-- Construction 3.1(a): `ξ` has conductor exponent `W + 1`, leading element `c = t^{-W}` with
respect to `ψ_E = ψ ∘ Tr_{E/F}`, and `ξ(t) = 1`. -/
structure IsXi (ψ : AddChar F ℂ) (t : Eˣ) (W : ℕ) (ξ : Eˣ →* ℂˣ) : Prop where
  /-- `a(ξ) = W + 1`. -/
  conductorExponent_eq : conductorExponent ξ = W + 1
  /-- `t^{-W}` is a leading element of `ξ`. -/
  isLeadingElement : IsLeadingElement (traceLift E ψ) ξ (leadElt t W : E)
  /-- `ξ(t) = 1`. -/
  map_t : ξ t = 1

/-- Construction 3.1(b): `μ` is trivial on `t`, on the Teichmüller group of `E` and on `U_E^2`, and
`μ(1 + xt) = λ(a₀ x̄)` for `x ∈ 𝒪_F`. Here `lam` is the character `λ` of `k_F` and `a₀ ∈ k_F`. -/
structure IsMu (lam : AddChar 𝓀[F] ℂ) (a₀ : 𝓀[F]) (t : Eˣ) (μ : Eˣ →* ℂˣ) : Prop where
  /-- `μ(t) = 1`. -/
  map_t : μ t = 1
  /-- `μ` is trivial on the Teichmüller group. -/
  map_teichmuller : ∀ ζ : rootsOfUnity (Nat.card 𝓀[E] - 1) E, μ (ζ : Eˣ) = 1
  /-- `μ` is trivial on `U_E^2`. -/
  map_unitFiltration_two : ∀ u ∈ 𝒰[E] 2, μ u = 1
  /-- `μ(1 + xt) = λ(a₀ x̄)` for `x ∈ 𝒪_F`. -/
  map_one_add_mul : ∀ (x : 𝒪[F]) (u : Eˣ), (u : E) = 1 + algebraMap F E x * t →
    (μ u : ℂ) = lam (a₀ * IsLocalRing.residue 𝒪[F] x)

/-- The data of **Construction 3.1** of the paper: `E = F(t)` with `t ^ n = ϖ` as in §3,
`W = nM - 1 ≥ 3`, a character `ξ` as in (a), an element `a₀ ∈ k_F` with `λ(a₀) ≠ 1` and the
character `μ` as in (b). The second character of the pair is `ξ' = ξμ`. -/
structure IsConstruction (ψ : AddChar F ℂ) (hψ : HasLevel ψ 1) (n M : ℕ) (ϖ : F) (t : Eˣ)
    (a₀ : 𝓀[F]) (ξ μ : Eˣ →* ℂˣ) : Prop where
  /-- The assumptions on `n`, `F` and `E = F(t)`. -/
  isKummerSetup : IsKummerSetup n ϖ t
  /-- `W = nM - 1 ≥ 3`. -/
  three_le : 3 ≤ n * M - 1
  /-- `ξ` is as in (a), for `W = nM - 1`. -/
  isXi : IsXi ψ t (n * M - 1) ξ
  /-- `λ(a₀) ≠ 1`. -/
  residueChar_ne_one : residueChar ψ hψ a₀ ≠ 1
  /-- `μ` is as in (b). -/
  isMu : IsMu (residueChar ψ hψ) a₀ t μ

variable [ValuativeExtension F E] [FiniteDimensional F E]
  {ψ : AddChar F ℂ} {hψ : HasLevel ψ 1} {n M : ℕ} {ϖ : F} {t : Eˣ} {a₀ : 𝓀[F]} {ξ μ : Eˣ →* ℂˣ}

/-- Construction 3.1(b): the character `μ` exists and is unique, for every `a₀ ∈ k_F`. -/
theorem existsUnique_isMu (h : IsKummerSetup n ϖ t) (lam : AddChar 𝓀[F] ℂ) (a₀ : 𝓀[F]) :
    ∃! μ : Eˣ →* ℂˣ, IsMu lam a₀ t μ := by
  sorry

/-- **Construction 3.1**: `ξ`, `a₀` and `μ` exist. -/
theorem exists_isConstruction (hψ : HasLevel ψ 1) (h : IsKummerSetup n ϖ t)
    (hW : 3 ≤ n * M - 1) :
    ∃ (a₀ : 𝓀[F]) (ξ μ : Eˣ →* ℂˣ), IsConstruction ψ hψ n M ϖ t a₀ ξ μ := by
  sorry

/-- Construction 3.1(b), last assertion: `a(μ) = 2` and `μ(1 + t) = λ(a₀) ≠ 1`. -/
theorem IsConstruction.conductorExponent_mu (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    conductorExponent μ = 2 ∧
      ∃ u : Eˣ, (u : E) = 1 + t ∧ (μ u : ℂ) = residueChar ψ hψ a₀ ∧ μ u ≠ 1 := by
  sorry

/-! ### Lemma 3.2, in terms of characters -/

/-- **Lemma 3.2(i)**: `a(ξ') = W + 1`, and `c = t^{-W}` is a leading element of `ξ' = ξμ`. -/
theorem IsConstruction.conductorExponent_mul (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    conductorExponent (ξ * μ) = n * M - 1 + 1 ∧
      IsLeadingElement (traceLift E ψ) (ξ * μ) (leadElt t (n * M - 1) : E) := by
  sorry

/-- **Lemma 3.2(ii)**, character form: no conjugate `ξ^g` or `ξ'^g` with `g ≠ 1` equals `ξ`
respectively `ξ'`, and `ξ'` is not a conjugate of `ξ`. (By Mackey's criterion this says that
`Ind ξ` and `Ind ξ'` are irreducible and not isomorphic.) -/
theorem IsConstruction.galConj_ne (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    (∀ g : E ≃ₐ[F] E, g ≠ 1 → galConj g ξ ≠ ξ ∧ galConj g (ξ * μ) ≠ ξ * μ) ∧
      ∀ g : E ≃ₐ[F] E, ξ * μ ≠ galConj g ξ := by
  sorry

/-- **Lemma 3.2(iii)**, character form: `ξ` and `ξ'` have the same restriction to `F^×`. (By
Lemma 2.7 this gives `det Ind ξ = det Ind ξ'`.) -/
theorem IsConstruction.mul_apply_algebraMap (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) (x : Fˣ) :
    (ξ * μ) (Units.map (algebraMap F E : F →* E) x) =
      ξ (Units.map (algebraMap F E : F →* E) x) := by
  sorry

end WeilConverse.DepthBounded
