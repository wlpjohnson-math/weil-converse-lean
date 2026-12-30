module

public import WeilConverse.DepthBounded.Construction
public import WeilConverse.DepthBounded.QuadraticCharacter
public import WeilConverse.DepthBounded.SeparatingTwist

/-!
# The depth-`2/n` pairs: character forms of Lemma 4.1, Proposition 4.2(ii) and Proposition 4.3

Let `n ≥ 3` be odd and `F`, `E = F(t)`, `t ^ n = ϖ`, as in §3 of the paper (`IsKummerSetup`). For
`b ∈ k_F` the paper defines a character `ξ_b` of `E^×`, trivial on `t` and on the Teichmüller group,
by `ξ_b(1 + xt + yt² + z) = λ(bx̄ + n(ȳ - x̄²/2))` for `x, y ∈ 𝒪_F`, `z ∈ 𝔭_E^3`, and studies the
representations `R_b = Ind_{E/F} ξ_b` of depth `2/n`.

As in `CharacterForms`, the statements about `R_b ⊗ Ind_{K/F} χ` are stated for characters of
`L^×`, `L = EK`. In both propositions `E ∩ K = F`, so that `Γ = {1}` in Mackey's formula, and the
character of `L^×` is `θ_b = (ξ_b)_L χ_L`.

The finite formulas `phi`, `xi`, `quadSum` and `sepQuotient` are those of the finite core.
-/

@[expose] public section

open ValuativeRel LocalConstants

namespace WeilConverse.DepthBounded

/-- The character `ξ_b` of `E^×` (paper, beginning of §4 and Lemma 4.1(ii)), for `b ∈ k_F`:
it is trivial on `t` and on the Teichmüller group of `E`, and
`ξ_b(1 + xt + yt² + z) = λ(bx̄ + n(ȳ - x̄²/2))` for `x, y ∈ 𝒪_F` and `z ∈ 𝔭_E^3`. Here `lam` is the
character `λ` of `k_F`. -/
structure IsXib {F E : Type*}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] (lam : AddChar 𝓀[F] ℂ) (n : ℕ) (b : 𝓀[F]) (t : Eˣ) (η : Eˣ →* ℂˣ) : Prop where
  /-- `ξ_b(t) = 1`. -/
  map_t : η t = 1
  /-- `ξ_b` is trivial on the Teichmüller group. -/
  map_teichmuller : ∀ ζ : rootsOfUnity (Nat.card 𝓀[E] - 1) E, η (ζ : Eˣ) = 1
  /-- `ξ_b(1 + xt + yt² + z) = λ(bx̄ + n(ȳ - x̄²/2))`. -/
  map_one_add : ∀ (x y : 𝒪[F]), ∀ z ∈ 𝔭[E] 3, ∀ u : Eˣ,
    (u : E) = 1 + algebraMap F E x * t + algebraMap F E y * (t : E) ^ 2 + z →
      (η u : ℂ) = lam (phi n b (IsLocalRing.residue 𝒪[F] x) (IsLocalRing.residue 𝒪[F] y))

/-- The twisting data of Proposition 4.3: `K = F(ϖ_K)` with `ϖ_K ^ k = vϖ`, and a character `χ` of
`K^×` of depth one with leading element `w ϖ_K⁻¹`, where `v, w ∈ U_F`. -/
structure IsSeparatingTwist {F K : Type*}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra F K] (ψ : AddChar F ℂ) (ϖ : F) (k : ℕ) (v w : 𝒪[F]ˣ) (ϖK : K) (χ : Kˣ →* ℂˣ) :
    Prop where
  /-- `ϖ_K ^ k = vϖ`. -/
  pow_eq : ϖK ^ k = algebraMap F K (((v : 𝒪[F]) : F) * ϖ)
  /-- `K = F(ϖ_K)`. -/
  adjoin_eq_top : IntermediateField.adjoin F {ϖK} = ⊤
  /-- `χ` has depth one. -/
  depth_eq : depth χ = 1
  /-- `w ϖ_K⁻¹` is a leading element of `χ`. -/
  isLeadingElement :
    IsLeadingElement (traceLift K ψ) χ (algebraMap F K ((w : 𝒪[F]) : F) * ϖK⁻¹)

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
  {ψ : AddChar F ℂ} {hψ : HasLevel ψ 1} {n : ℕ} {ϖ : F} {t : Eˣ}

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E] [FiniteDimensional F E] in
/-- `2 ≠ 0` in `k_F` if `p > n ≥ 3`. -/
theorem IsKummerSetup.two_ne_zero (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) :
    (2 : 𝓀[F]) ≠ 0 := by
  intro h0
  have h1 : ringChar 𝓀[F] ∣ 2 := (ringChar.spec 𝓀[F] 2).1 (by exact_mod_cast h0)
  have h2 := Nat.le_of_dvd two_pos h1
  have h3 := h.lt_ringChar
  omega

/-! ### Lemma 4.1 -/

/-- **Lemma 4.1(i)** for `K = F`, with the extension to `E^×` of (ii): the character `ξ_b` exists
and is unique. -/
theorem existsUnique_isXib (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n)
    (lam : AddChar 𝓀[F] ℂ) (b : 𝓀[F]) : ∃! η : Eˣ →* ℂˣ, IsXib lam n b t η := by
  sorry

/-- **Lemma 4.1(ii)**. Let `K/F` be unramified and `L = EK`. Then `(ξ_b)_L = ξ_b ∘ Nm_{L/E}` is
trivial on `t` and on the Teichmüller group of `L`, and equals `ξ_{b,K}` on `U_L^1`:
`(ξ_b)_L(1 + xt + yt² + z) = λ_K(bx̄ + n(ȳ - x̄²/2))` for `x, y ∈ 𝒪_K`, `z ∈ 𝔭_L^3`, with
`λ_K = λ ∘ Tr_{k_K/k_F}`. -/
theorem IsXib.normPullback (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n)
    (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {lam : AddChar 𝓀[F] ℂ} {b : 𝓀[F]} {η : Eˣ →* ℂˣ} (hη : IsXib lam n b t η) :
    LocalConstants.normPullback L η (Units.map (algebraMap E L : E →* L) t) = 1 ∧
      (∀ ζ : rootsOfUnity (Nat.card 𝓀[L] - 1) L,
        LocalConstants.normPullback L η (ζ : Lˣ) = 1) ∧
      ∀ (x y : 𝒪[K]), ∀ z ∈ 𝔭[L] 3, ∀ u : Lˣ,
        (u : L) = 1 + algebraMap K L x * algebraMap E L t +
          algebraMap K L y * algebraMap E L t ^ 2 + z →
          (LocalConstants.normPullback L η u : ℂ) =
            xi lam n b (IsLocalRing.residue 𝒪[K] x) (IsLocalRing.residue 𝒪[K] y) := by
  sorry

/-- **Lemma 4.1(iii)**: `a((ξ_b)_L) = 3`, and `t^{-2}` is a leading element of `(ξ_b)_L`, for `K/F`
unramified and `L = EK`. For `K = F` this is the statement for `ξ_b` itself. -/
theorem IsXib.conductorExponent_normPullback (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n)
    (hodd : Odd n) (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {b : 𝓀[F]} {η : Eˣ →* ℂˣ} (hη : IsXib (residueChar ψ hψ) n b t η) :
    conductorExponent (LocalConstants.normPullback L η) = 3 ∧
      IsLeadingElement (traceLift L ψ) (LocalConstants.normPullback L η)
        (algebraMap E L (leadElt t 2 : E)) := by
  sorry

/-! ### Proposition 4.2(ii) -/

/-- The formula in the proof of **Proposition 4.2(ii)**: for `K/F` unramified and `L = EK`,
`ε_L((ξ_b)_L) = q_L^{-1/2} ∑_{x ∈ k_K} λ_K(nx²/2 - bx)`. -/
theorem IsXib.tateEpsilon_normPullback (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n)
    (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤) [Fintype 𝓀[K]]
    {b : 𝓀[F]} {η : Eˣ →* ℂˣ} (hη : IsXib (residueChar ψ hψ) n b t η) :
    tateEpsilon (LocalConstants.normPullback L η) (traceLift L ψ) =
      (((Nat.card 𝓀[L] : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) *
        quadSum 𝓀[K] (residueChar ψ hψ) n b := by
  sorry

/-- **Proposition 4.2(ii)**, character form. Let `K/F` be unramified, `L = EK`, and `χ` a character
of `K^×` with `a(χ) ≤ 1` (depth zero). Then `θ_b = (ξ_b)_L χ_L` and `θ_{-b} = (ξ_{-b})_L χ_L` have
conductor exponent `3` and `ε_L(θ_b) = ε_L(θ_{-b})`. -/
theorem tateEpsilon_xib_eq_xib_neg (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n)
    (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {b : 𝓀[F]} {η η' : Eˣ →* ℂˣ} (hη : IsXib (residueChar ψ hψ) n b t η)
    (hη' : IsXib (residueChar ψ hψ) n (-b) t η')
    {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ) (ha : conductorExponent χ ≤ 1) :
    conductorExponent (normPullback L η * normPullback L χ) = 3 ∧
      conductorExponent (normPullback L η' * normPullback L χ) = 3 ∧
      tateEpsilon (normPullback L η * normPullback L χ) (traceLift L ψ) =
        tateEpsilon (normPullback L η' * normPullback L χ) (traceLift L ψ) := by
  have hKt : IsTame F K := by
    rw [IsTame, hK]
    intro hd
    exact CharP.ringChar_ne_one (Nat.dvd_one.1 hd)
  have hFL : IsTame F L := IsTame.of_sup_eq_top h.isTame hKt hL
  have hψL : HasLevel (traceLift L ψ) 1 := by simpa using hFL.hasLevel_traceLift hψ
  obtain ⟨hc, hl⟩ := hη.conductorExponent_normPullback h hn hodd hK hL
  obtain ⟨hc', hl'⟩ := hη'.conductorExponent_normPullback h hn hodd hK hL
  have hχsm : IsSmooth (normPullback L χ) :=
    ⟨1, fun u hu ↦ normPullback_apply_eq_one L hχ ha hu⟩
  have hχa : conductorExponent (normPullback L χ) ≤ 1 :=
    (conductorExponent_le_iff hχsm).2 fun u hu ↦ normPullback_apply_eq_one L hχ ha hu
  have hηsm : IsSmooth (normPullback L η) := isSmooth_of_conductorExponent_pos (by omega)
  have hη'sm : IsSmooth (normPullback L η') := isSmooth_of_conductorExponent_pos (by omega)
  have hle : conductorExponent (normPullback L χ) ≤ conductorExponent (normPullback L η) / 2 := by
    omega
  have hle' : conductorExponent (normPullback L χ) ≤ conductorExponent (normPullback L η') / 2 := by
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [conductorExponent_mul_of_le_half (by omega) hχsm hle, hc]
  · rw [conductorExponent_mul_of_le_half (by omega) hχsm hle', hc']
  · have e1 := tateEpsilon_mul_of_le_half hψL (by omega) (c := Units.map
      (algebraMap E L : E →* L) (leadElt t 2)) hl hχsm hle
    have e2 := tateEpsilon_mul_of_le_half hψL (by omega) (c := Units.map
      (algebraMap E L : E →* L) (leadElt t 2)) hl' hχsm hle'
    have := Fintype.ofFinite 𝓀[K]
    have f1 := hη.tateEpsilon_normPullback h hn hodd hK hL
    have f2 := hη'.tateEpsilon_normPullback h hn hodd hK hL
    rw [e1, e2, f1, f2, quadSum_neg]

/-! ### Proposition 4.3 -/

/-- **Proposition 4.3(ii)**, character form, for `n = 2k + 1`. With `K`, `χ` as in
`IsSeparatingTwist` and `L = EK`, the characters `θ_{±b} = (ξ_{±b})_L χ_L` have conductor exponent
`n + 1` and `ε_L(θ_b) / ε_L(θ_{-b}) = λ((-1)^k 2b v̄ w̄^{-k})`. (The value is `sepQuotient`.) -/
theorem IsSeparatingTwist.tateEpsilon_div {k : ℕ} (hk : 1 ≤ k)
    (h : IsKummerSetup (2 * k + 1) ϖ t)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {b : 𝓀[F]} {η η' : Eˣ →* ℂˣ} (hη : IsXib (residueChar ψ hψ) (2 * k + 1) b t η)
    (hη' : IsXib (residueChar ψ hψ) (2 * k + 1) (-b) t η')
    {v w : 𝒪[F]ˣ} {ϖK : K} {χ : Kˣ →* ℂˣ} (hχ : IsSeparatingTwist ψ ϖ k v w ϖK χ) :
    conductorExponent (normPullback L η * normPullback L χ) = 2 * k + 1 + 1 ∧
      conductorExponent (normPullback L η' * normPullback L χ) = 2 * k + 1 + 1 ∧
      tateEpsilon (normPullback L η * normPullback L χ) (traceLift L ψ) /
          tateEpsilon (normPullback L η' * normPullback L χ) (traceLift L ψ) =
        sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] v)
          (IsLocalRing.residue 𝒪[F] w) := by
  sorry

/-- **Proposition 4.3(iii)**, character form, first assertion: let `b ≠ 0`. For every `w ∈ U_F`
there is `v ∈ U_F` such that, for every `K = F(ϖ_K)`, `ϖ_K ^ k = vϖ`, and every character `χ` of
`K^×` of depth one with leading element `w ϖ_K⁻¹`, the quotient `ε_L(θ_b) / ε_L(θ_{-b})` is not
`1`. -/
theorem exists_forall_tateEpsilon_div_ne_one.{uF, uE, uK, uL} {F : Type uF} {E : Type uE}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
    {ψ : AddChar F ℂ} {hψ : HasLevel ψ 1} {ϖ : F} {t : Eˣ} {k : ℕ} (hk : 1 ≤ k)
    (h : IsKummerSetup (2 * k + 1) ϖ t) {b : 𝓀[F]} (hb : b ≠ 0) {η η' : Eˣ →* ℂˣ}
    (hη : IsXib (residueChar ψ hψ) (2 * k + 1) b t η)
    (hη' : IsXib (residueChar ψ hψ) (2 * k + 1) (-b) t η') (w : 𝒪[F]ˣ) :
    ∃ v : 𝒪[F]ˣ, ∀ (K : Type uK) (L : Type uL)
      [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
      [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]
      [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
      [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L]
      [Algebra E L] [ValuativeExtension E L] [FiniteDimensional E L] [IsScalarTower F E L]
      [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsScalarTower F K L],
      (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤ →
      ∀ (ϖK : K) (χ : Kˣ →* ℂˣ), IsSeparatingTwist ψ ϖ k v w ϖK χ →
        tateEpsilon (normPullback L η * normPullback L χ) (traceLift L ψ) /
          tateEpsilon (normPullback L η' * normPullback L χ) (traceLift L ψ) ≠ 1 := by
  have hw : IsLocalRing.residue 𝒪[F] (w : 𝒪[F]) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).2 w.isUnit
  obtain ⟨vbar, hvbar, hne⟩ := exists_sepQuotient_ne_one (h.two_ne_zero (by omega))
    (residueChar_ne_one ψ hψ) k hb hw
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective vbar
  have hxu : IsUnit x := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (hx ▸ hvbar)
  refine ⟨hxu.unit, fun K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL ϖK χ hχ ↦ ?_⟩
  rw [(hχ.tateEpsilon_div hk h hL hη hη').2.2]
  have : IsLocalRing.residue 𝒪[F] ((hxu.unit : 𝒪[F]ˣ) : 𝒪[F]) = vbar := hx
  rw [this]
  exact hne

/-- **Proposition 4.3(iii)**, character form, second assertion: if `k_F` has prime order and
`b ≠ 0`, the quotient `ε_L(θ_b) / ε_L(θ_{-b})` is not `1` for any `v, w ∈ U_F`. -/
theorem IsSeparatingTwist.tateEpsilon_div_ne_one_of_prime_card {k : ℕ} (hk : 1 ≤ k)
    (h : IsKummerSetup (2 * k + 1) ϖ t)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    (hF : (Nat.card 𝓀[F]).Prime) {b : 𝓀[F]} (hb : b ≠ 0) {η η' : Eˣ →* ℂˣ}
    (hη : IsXib (residueChar ψ hψ) (2 * k + 1) b t η)
    (hη' : IsXib (residueChar ψ hψ) (2 * k + 1) (-b) t η')
    {v w : 𝒪[F]ˣ} {ϖK : K} {χ : Kˣ →* ℂˣ} (hχ : IsSeparatingTwist ψ ϖ k v w ϖK χ) :
    tateEpsilon (normPullback L η * normPullback L χ) (traceLift L ψ) /
      tateEpsilon (normPullback L η' * normPullback L χ) (traceLift L ψ) ≠ 1 := by
  have hv : IsLocalRing.residue 𝒪[F] (v : 𝒪[F]) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).2 v.isUnit
  have hw : IsLocalRing.residue 𝒪[F] (w : 𝒪[F]) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).2 w.isUnit
  rw [(hχ.tateEpsilon_div hk h hL hη hη').2.2]
  exact sepQuotient_ne_one_of_prime_card hF (h.two_ne_zero (by omega))
    (residueChar_ne_one ψ hψ) k hb hv hw

end WeilConverse.DepthBounded
