module

public import Mathlib.GroupTheory.Complement
public import WeilConverse.DepthBounded.Construction
public import WeilConverse.DepthBounded.NormPolynomial

/-!
# Character forms of Proposition 3.4, Theorem A(iii),(iv) and Theorem C(i)

The paper compares the local constants of `R ⊗ τ` and `R' ⊗ τ` for `R = Ind_{E/F} ξ`,
`R' = Ind_{E/F} ξ'`, `ξ' = ξμ`, and `τ = Ind_{K/F} χ` with `K/F` tame. By Mackey's formula
(Lemma 2.8) `R ⊗ τ` is the sum over `g ∈ Γ` of the `Ind_{L/F} θ_g`, where `L = EK`,
`θ_g = ξ^g_L χ_L` and `Γ` is a set of representatives of `Gal(E/F)/Gal(E/E ∩ K)`; and the constants
`λ^ind_{L/F}` of the induction property cancel in every quotient. The *character form* of a
statement about these representations is the statement about the characters `θ_g`, `θ'_g` of `L^×`,
with

* `∏_{g ∈ Γ} ε_L(θ'_g) / ε_L(θ_g)` for `ε(1/2, R' ⊗ τ, ψ) / ε(1/2, R ⊗ τ, ψ)`;
* the equality of conductor exponents `a(θ'_g) = a(θ_g)` for `a(R' ⊗ τ) = a(R ⊗ τ)`, which by
  equation (2.3) of the paper carries the comparison from `s = 1/2` to every `s`;
* `d(χ)/e(K/F)` for the depth `d(τ)` (Lemma 2.4(i)).

Here `ε_L(θ)` is `tateEpsilon θ (traceLift L ψ)`, Tate's constant at `s = 1/2` *defined* by its
Gauss-sum formula, for `ψ_L = ψ ∘ Tr_{L/F}`. No assumption package is used.

The compositum `L = EK` is a variable: a local field with embeddings of `E` and `K` over `F` whose
images generate it. The intersection `E ∩ K` is taken in `L` (`interField`).
-/

@[expose] public section

open ValuativeRel LocalConstants Polynomial

namespace WeilConverse.DepthBounded

/-! ### The characters `θ_g` and the set `Γ` -/

section Defs

variable {F E K : Type*} (L : Type*) [Field F] [Field E] [Field K] [Field L] [Algebra F E]
  [Algebra F K] [Algebra F L] [Algebra E L] [IsScalarTower F E L] [Algebra K L]
  [IsScalarTower F K L]

variable (F E K) in
/-- The intersection `E ∩ K` in `L`, as a subfield of `E` containing `F`. -/
def interField : IntermediateField F E :=
  (IsScalarTower.toAlgHom F K L).fieldRange.comap (IsScalarTower.toAlgHom F E L)

variable (F E K) in
/-- `Γ` is a set of representatives of `Gal(E/F)/Gal(E/E ∩ K)` (paper, Lemma 2.8): every element of
`Gal(E/F)` is `g h` for unique `g ∈ Γ` and `h ∈ Gal(E/E ∩ K)`. -/
def IsMackeyTransversal (Γ : Finset (E ≃ₐ[F] E)) : Prop :=
  Subgroup.IsComplement (Γ : Set (E ≃ₐ[F] E))
    ((interField F E K L).fixingSubgroup : Set (E ≃ₐ[F] E))

/-- The character `θ_g = ξ^g_L χ_L` of `L^×` (paper, Proposition 3.4(i)), where
`ξ^g_L = ξ ∘ g ∘ Nm_{L/E}` and `χ_L = χ ∘ Nm_{L/K}`. The character `θ'_g = θ_g μ^g_L` is
`twistChar L g (ξ * μ) χ`. -/
noncomputable def twistChar (g : E ≃ₐ[F] E) (ξ : Eˣ →* ℂˣ) (χ : Kˣ →* ℂˣ) : Lˣ →* ℂˣ :=
  normPullback L (galConj g ξ) * normPullback L χ

end Defs

/-- The element `b` that Proposition 3.4 attaches to a character `χ` of `K^×`: a leading element of
`χ` if `a(χ) ≥ 2`, and `b = 0` if `a(χ) ≤ 1`. -/
def IsLeadingElementOrZero {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ψK : AddChar K ℂ) (χ : Kˣ →* ℂˣ) (b : K) : Prop :=
  (2 ≤ conductorExponent χ ∧ IsLeadingElement ψK χ b) ∨ (conductorExponent χ ≤ 1 ∧ b = 0)

variable {F E K L : Type*}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L]
  [Algebra E L] [ValuativeExtension E L] [FiniteDimensional E L] [IsScalarTower F E L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsScalarTower F K L]
  {ψ : AddChar F ℂ} {hψ : HasLevel ψ 1} {n M : ℕ} {ϖ : F} {t : Eˣ} {a₀ : 𝓀[F]} {ξ μ : Eˣ →* ℂˣ}

/-! ### Proposition 3.4 -/

/-- **Proposition 3.4(ii)**, for every `g ∈ Gal(E/F)`. Let `K/F` be tame, `L = EK`, `e = e(L/E)`,
`χ` a character of `K^×` with `d(χ)/e(K/F) < W/n`, and `b` as in `IsLeadingElementOrZero`. Then
`a(θ_g) = a(θ'_g) = eW + 1`, the element `C = g⁻¹(c) + b` is a leading element of `θ_g`, and
`ε_L(θ'_g) = μ^g_L(C)⁻¹ ε_L(θ_g)`. -/
theorem IsConstruction.tateEpsilon_twistChar (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ)
    (hK : IsTame F K) (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ)
    (hd : (depth χ : ℚ) / ramificationIdx F K < ((n * M - 1 : ℕ) : ℚ) / n)
    {b : K} (hb : IsLeadingElementOrZero (traceLift K ψ) χ b) (g : E ≃ₐ[F] E) :
    conductorExponent (twistChar L g ξ χ) = ramificationIdx E L * (n * M - 1) + 1 ∧
      conductorExponent (twistChar L g (ξ * μ) χ) = ramificationIdx E L * (n * M - 1) + 1 ∧
      ∃ C : Lˣ,
        (C : L) = algebraMap E L (g.symm (leadElt t (n * M - 1) : E)) + algebraMap K L b ∧
        IsLeadingElement (traceLift L ψ) (twistChar L g ξ χ) C ∧
        tateEpsilon (twistChar L g (ξ * μ) χ) (traceLift L ψ) =
          ((normPullback L (galConj g μ) C)⁻¹ : ℂˣ) *
            tateEpsilon (twistChar L g ξ χ) (traceLift L ψ) := by
  sorry

/-- **Proposition 3.4(iii)**, character form. In the situation of (ii), let
`P(X) = ∏_ι (X + ι(b)) ∈ F[X]` be the norm polynomial of Lemma 3.3. Then `P(c) ≠ 0` and
`∏_{g ∈ Γ} ε_L(θ'_g) / ε_L(θ_g) = μ(P(c))⁻¹`. The degree `[K : F]` is arbitrary. -/
theorem IsConstruction.prod_tateEpsilon_div (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ)
    (hK : IsTame F K) (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ)
    (hd : (depth χ : ℚ) / ramificationIdx F K < ((n * M - 1 : ℕ) : ℚ) / n)
    {b : K} (hb : IsLeadingElementOrZero (traceLift K ψ) χ b)
    {Γ : Finset (E ≃ₐ[F] E)} (hΓ : IsMackeyTransversal F E K L Γ)
    (Ω : Type*) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    {P : F[X]} (hP : P.map (algebraMap F Ω) = normPoly F Ω b) :
    ∃ C : Eˣ, (C : E) = aeval (leadElt t (n * M - 1) : E) P ∧
      ∏ g ∈ Γ, tateEpsilon (twistChar L g (ξ * μ) χ) (traceLift L ψ) /
        tateEpsilon (twistChar L g ξ χ) (traceLift L ψ) = ((μ C)⁻¹ : ℂˣ) := by
  sorry

/-! ### Theorem A -/

/-- **Theorem A(iii)**, character form, for `(n, M) ≠ (3, 1)`. Let `K/F` be tame of degree
`k ≤ n - 2` and `χ` a character of `K^×` with `d(χ)/e(K/F) < M`. Then `a(θ'_g) = a(θ_g)` for
`g ∈ Γ`, and `∏_{g ∈ Γ} ε_L(θ'_g) = ∏_{g ∈ Γ} ε_L(θ_g)`. -/
theorem IsConstruction.prod_tateEpsilon_eq (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) (hn : 3 ≤ n)
    (hK : IsTame F K) (hk : Module.finrank F K ≤ n - 2)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ) (hd : (depth χ : ℚ) / ramificationIdx F K < M)
    {Γ : Finset (E ≃ₐ[F] E)} (hΓ : IsMackeyTransversal F E K L Γ) :
    (∀ g ∈ Γ, conductorExponent (twistChar L g (ξ * μ) χ) =
      conductorExponent (twistChar L g ξ χ)) ∧
      ∏ g ∈ Γ, tateEpsilon (twistChar L g (ξ * μ) χ) (traceLift L ψ) =
        ∏ g ∈ Γ, tateEpsilon (twistChar L g ξ χ) (traceLift L ψ) := by
  sorry

/-- **Theorem A(iv)**, character form, for `(n, M) ≠ (3, 1)`. If `χ` is a character of `F^×` of
depth `M` with leading element `ϖ^{-M}`, then
`ε_E(ξ'χ_E) / ε_E(ξχ_E) = μ(1 + t)⁻¹ ≠ 1`. -/
theorem IsConstruction.tateEpsilon_div_of_depth_eq (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ)
    {χ : Fˣ →* ℂˣ} (hχ : depth χ = M) (hc : IsLeadingElement ψ χ (ϖ ^ (-(M : ℤ)))) :
    ∃ u : Eˣ, (u : E) = 1 + t ∧ μ u ≠ 1 ∧
      tateEpsilon (ξ * μ * normPullback E χ) (traceLift E ψ) /
        tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) = ((μ u)⁻¹ : ℂˣ) := by
  sorry

/-- **Theorem A**, character form, for all `n ≥ 3` and `M ≥ 1`, including `(n, M) = (3, 1)`. Let
`p > n`, `μ_n ⊂ F` and `E = F(t)`, `t ^ n = ϖ`. There are characters `ξ`, `ξ'` of `E^×` such that

* `a(ξ) = a(ξ') = nM`, that is, `d(ξ)/n = d(ξ')/n = M - 1/n`; they are not fixed by any `g ≠ 1` in
  `Gal(E/F)`, are not conjugate, and agree on `F^×` (parts (i), and irreducibility and `R ≇ R'`);
* for every tame `K/F` of degree at most `n - 2` and every character `χ` of `K^×` with
  `d(χ)/e(K/F) < M`, the products of local constants over `Γ` agree, as do the conductor exponents
  (part (iii));
* there is a character `χ` of `F^×` of depth `M` with `ε_E(ξ'χ_E) ≠ ε_E(ξχ_E)` (part (iv)).

Part (ii), twist-minimality of `Ind ξ` and `Ind ξ'`, is not stated. -/
theorem exists_pair_of_three_le.{uF, uE, uK, uL} {F : Type uF} {E : Type uE}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
    {ψ : AddChar F ℂ} (hψ : HasLevel ψ 1) {n M : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ M) {ϖ : F} {t : Eˣ}
    (h : IsKummerSetup n ϖ t) :
    ∃ ξ ξ' : Eˣ →* ℂˣ,
      (conductorExponent ξ = n * M ∧ conductorExponent ξ' = n * M) ∧
      (∀ g : E ≃ₐ[F] E, g ≠ 1 → galConj g ξ ≠ ξ ∧ galConj g ξ' ≠ ξ') ∧
      (∀ g : E ≃ₐ[F] E, ξ' ≠ galConj g ξ) ∧
      (∀ x : Fˣ, ξ' (Units.map (algebraMap F E : F →* E) x) =
        ξ (Units.map (algebraMap F E : F →* E) x)) ∧
      (∀ (K : Type uK) (L : Type uL)
        [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
        [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]
        [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
        [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L]
        [Algebra E L] [ValuativeExtension E L] [FiniteDimensional E L] [IsScalarTower F E L]
        [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsScalarTower F K L],
        IsTame F K → Module.finrank F K ≤ n - 2 →
        (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤ →
        ∀ χ : Kˣ →* ℂˣ, IsSmooth χ → (depth χ : ℚ) / ramificationIdx F K < M →
        ∀ Γ : Finset (E ≃ₐ[F] E), IsMackeyTransversal F E K L Γ →
          (∀ g ∈ Γ, conductorExponent (twistChar L g ξ' χ) =
            conductorExponent (twistChar L g ξ χ)) ∧
          ∏ g ∈ Γ, tateEpsilon (twistChar L g ξ' χ) (traceLift L ψ) =
            ∏ g ∈ Γ, tateEpsilon (twistChar L g ξ χ) (traceLift L ψ)) ∧
      ∃ χ : Fˣ →* ℂˣ, depth χ = M ∧
        tateEpsilon (ξ' * normPullback E χ) (traceLift E ψ) ≠
          tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) := by
  sorry

/-! ### Theorem C(i) -/

/-- **Theorem C(i)**, character form, first part: Construction 3.1 with `n = 2` (so `p` is odd and
`M ≥ 2`). For every character `χ` of `F^×` of depth at most `M - 2`,
`a(ξ'χ_E) = a(ξχ_E)` and `ε_E(ξ'χ_E) = ε_E(ξχ_E)`. -/
theorem IsConstruction.tateEpsilon_eq_of_depth_le (h : IsConstruction ψ hψ 2 M ϖ t a₀ ξ μ)
    {χ : Fˣ →* ℂˣ} (hχ : IsSmooth χ) (hd : depth χ ≤ M - 2) :
    conductorExponent (ξ * μ * normPullback E χ) = conductorExponent (ξ * normPullback E χ) ∧
      tateEpsilon (ξ * μ * normPullback E χ) (traceLift E ψ) =
        tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) := by
  sorry

/-- **Theorem C(i)**, character form, second part: if `χ` is a character of `F^×` of depth `M - 1`
with leading element `ϖ^{1-M}`, then `ε_E(ξ'χ_E) / ε_E(ξχ_E) = μ(1 + t)⁻¹ ≠ 1`. -/
theorem IsConstruction.tateEpsilon_div_of_depth_eq_sub_one
    (h : IsConstruction ψ hψ 2 M ϖ t a₀ ξ μ) {χ : Fˣ →* ℂˣ} (hχ : depth χ = M - 1)
    (hc : IsLeadingElement ψ χ (ϖ ^ (1 - (M : ℤ)))) :
    ∃ u : Eˣ, (u : E) = 1 + t ∧ μ u ≠ 1 ∧
      tateEpsilon (ξ * μ * normPullback E χ) (traceLift E ψ) /
        tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) = ((μ u)⁻¹ : ℂˣ) := by
  sorry

/-- **Theorem C(i)**, character form, as an existence statement. Let `p` be odd, `M ≥ 2` and
`E = F(t)` with `t ^ 2 = ϖ`. There are characters `ξ`, `ξ'` of `E^×` such that

* `a(ξ) = a(ξ') = 2M`, that is, `d(ξ)/2 = d(ξ')/2 = M - 1/2`; they are not fixed by any `g ≠ 1` in
  `Gal(E/F)`, are not conjugate, and agree on `F^×`;
* `a(ξ'χ_E) = a(ξχ_E)` and `ε_E(ξ'χ_E) = ε_E(ξχ_E)` for every character `χ` of `F^×` of depth at
  most `M - 2`;
* `ε_E(ξ'χ_E) ≠ ε_E(ξχ_E)` for some character `χ` of `F^×` of depth `M - 1`. -/
theorem exists_pair_of_eq_two (hp : ringChar 𝓀[F] ≠ 2) (hψ : HasLevel ψ 1) (hM : 2 ≤ M)
    (hϖ : 𝓋[F] ϖ = 1) (ht : (t : E) ^ 2 = algebraMap F E ϖ)
    (hE : IntermediateField.adjoin F {(t : E)} = ⊤) :
    ∃ ξ ξ' : Eˣ →* ℂˣ,
      (conductorExponent ξ = 2 * M ∧ conductorExponent ξ' = 2 * M) ∧
      (∀ g : E ≃ₐ[F] E, g ≠ 1 → galConj g ξ ≠ ξ ∧ galConj g ξ' ≠ ξ') ∧
      (∀ g : E ≃ₐ[F] E, ξ' ≠ galConj g ξ) ∧
      (∀ x : Fˣ, ξ' (Units.map (algebraMap F E : F →* E) x) =
        ξ (Units.map (algebraMap F E : F →* E) x)) ∧
      (∀ χ : Fˣ →* ℂˣ, IsSmooth χ → depth χ ≤ M - 2 →
        conductorExponent (ξ' * normPullback E χ) = conductorExponent (ξ * normPullback E χ) ∧
        tateEpsilon (ξ' * normPullback E χ) (traceLift E ψ) =
          tateEpsilon (ξ * normPullback E χ) (traceLift E ψ)) ∧
      ∃ χ : Fˣ →* ℂˣ, IsSmooth χ ∧ depth χ = M - 1 ∧
        tateEpsilon (ξ' * normPullback E χ) (traceLift E ψ) ≠
          tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) := by
  sorry

end WeilConverse.DepthBounded
