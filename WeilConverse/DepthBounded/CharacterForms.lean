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

theorem traceLift_traceLift {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L] [FiniteDimensional F E]
    [FiniteDimensional E L] (ψ : AddChar F ℂ) :
    traceLift L (traceLift E ψ) = traceLift L ψ := by
  ext x
  simp [traceLift, Algebra.trace_trace]

/-- A leading element of a product `θ θ'` with `a(θ') ≤ a(θ) = a(θθ')`: the sum of the leading
elements. -/
theorem isLeadingElement_mul_of_le {Λ : Type*} [Field Λ] [ValuativeRel Λ] [TopologicalSpace Λ]
    [IsNonarchimedeanLocalField Λ] {ψ' : AddChar Λ ℂ} {θ θ' : Λˣ →* ℂˣ} {c c' : Λ}
    (hc : IsLeadingElement ψ' θ c) (hc' : IsLeadingElementOrZero ψ' θ' c') (hsm' : IsSmooth θ')
    (ha : 2 ≤ conductorExponent θ) (hle : conductorExponent θ' ≤ conductorExponent θ)
    (hmul : conductorExponent (θ * θ') = conductorExponent θ) :
    IsLeadingElement ψ' (θ * θ') (c + c') := by
  intro u hu
  rw [hmul] at hu
  have hθ := hc u hu
  have hθ' : (θ' u : ℂ) = ψ' (c' * ((u : Λ) - 1)) := by
    rcases hc' with ⟨ha', hc'⟩ | ⟨ha', rfl⟩
    · exact hc' u (unitFiltration_antitone _ (by omega) hu)
    · have hu1 : u ∈ 𝒰[Λ] 1 := unitFiltration_antitone _ (by omega) hu
      rw [(conductorExponent_le_iff hsm').1 ha' u hu1]
      simp
  rw [MonoidHom.mul_apply, Units.val_mul, hθ, hθ', ← AddChar.map_add_eq_mul, add_mul]

section Tame

variable (hψ' : HasLevel ψ 1)
include hψ'

omit [ValuativeExtension F L] [FiniteDimensional F L] in
/-- The facts on `χ_L = χ ∘ Nm_{L/K}` that Proposition 3.4 uses. -/
theorem normPullback_facts (hK : IsTame F K) (hKL : IsTame K L)
    {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ) {b : K}
    (hb : IsLeadingElementOrZero (traceLift K ψ) χ b) {B : ℕ}
    (hB : ramificationIdx K L * depth χ < B) :
    IsSmooth (normPullback L χ) ∧ conductorExponent (normPullback L χ) ≤ B ∧
      IsLeadingElementOrZero (traceLift L ψ) (normPullback L χ) (algebraMap K L b) ∧
      ((-(B : ℤ) : ℤ) : WithTop ℤ) < 𝓋[L] (algebraMap K L b) := by
  have hψK : HasLevel (traceLift K ψ) 1 := by simpa using hK.hasLevel_traceLift hψ'
  have htr : traceLift L (traceLift K ψ) = traceLift L ψ := traceLift_traceLift ψ
  rcases hb with ⟨ha, hlead⟩ | ⟨ha, rfl⟩
  · have hd1 : 1 ≤ depth χ := by unfold depth; omega
    have hdep : conductorExponent (normPullback L χ) - 1 = ramificationIdx K L * depth χ :=
      hKL.depth_normPullback hχ
    have hpos := Nat.mul_pos (ramificationIdx_pos K L) hd1
    have hcond : conductorExponent (normPullback L χ) = ramificationIdx K L * depth χ + 1 := by
      omega
    have hsm : IsSmooth (normPullback L χ) := isSmooth_of_conductorExponent_pos (by omega)
    refine ⟨hsm, by omega, Or.inl ⟨by omega, ?_⟩, ?_⟩
    · have := hKL.isLeadingElement_normPullback hd1 hlead
      rwa [htr] at this
    · have hv := hlead.normalizedValuation_eq hψK ha
      rw [normalizedValuation_algebraMap, hv, ← WithTop.coe_nsmul, WithTop.coe_lt_coe,
        nsmul_eq_mul]
      have h1 : ((conductorExponent χ : ℕ) : ℤ) - 1 = (depth χ : ℤ) := by unfold depth; omega
      have h2 : ((ramificationIdx K L * depth χ : ℕ) : ℤ) < B := by exact_mod_cast hB
      push_cast at h2
      have h3 : (ramificationIdx K L : ℤ) * (1 - conductorExponent χ) =
          -((ramificationIdx K L : ℤ) * (depth χ : ℤ)) := by rw [← h1]; ring
      rw [h3]
      linarith
  · have hsm : IsSmooth (normPullback L χ) := ⟨1, fun u hu ↦ normPullback_apply_eq_one L hχ ha hu⟩
    have hle := (conductorExponent_le_iff hsm (m := 1)).2
      fun u hu ↦ normPullback_apply_eq_one L hχ ha hu
    refine ⟨hsm, by omega, Or.inr ⟨hle, map_zero _⟩, ?_⟩
    rw [map_zero, AddValuation.map_zero]
    exact WithTop.coe_lt_top _

end Tame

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
  classical
  have hKS := h.isKummerSetup
  have hE : IsTame F E := hKS.isTame
  have hFL : IsTame F L := IsTame.of_sup_eq_top hE hK hL
  have hEL : IsTame E L := ((isTame_iff_of_tower F E L).1 hFL).2
  have hKL : IsTame K L := ((isTame_iff_of_tower F K L).1 hFL).2
  have hψL : HasLevel (traceLift L ψ) 1 := by simpa using hFL.hasLevel_traceLift hψ
  have hW3 := h.three_le
  set W := n * M - 1 with hWdef
  set e := ramificationIdx E L with he
  have he0 : 0 < e := ramificationIdx_pos E L
  have hn0 : 0 < n := by have := hKS.two_le; omega
  have hnum : ramificationIdx K L * depth χ < e * W := by
    have hF : ramificationIdx F E = n :=
      ramificationIdx_eq_of_pow_eq_uniformizer hKS.normalizedValuation_eq_one hKS.pow_eq
        hKS.adjoin_eq_top
    have h1 := ramificationIdx_mul_ramificationIdx F E L
    have h2 := ramificationIdx_mul_ramificationIdx F K L
    have heF : (0 : ℚ) < ramificationIdx F K := by exact_mod_cast ramificationIdx_pos F K
    rw [div_lt_div_iff₀ heF (by exact_mod_cast hn0)] at hd
    have hd' : depth χ * n < W * ramificationIdx F K := by exact_mod_cast hd
    rw [hF] at h1
    by_contra hcon
    push Not at hcon
    have h0 : n * (e * W) ≤ n * (ramificationIdx K L * depth χ) := Nat.mul_le_mul_left _ hcon
    have h3 : ramificationIdx K L * (depth χ * n) <
        ramificationIdx K L * (W * ramificationIdx F K) :=
      Nat.mul_lt_mul_of_pos_left hd' (ramificationIdx_pos K L)
    have h4 : n * e = ramificationIdx F K * ramificationIdx K L := h1.trans h2.symm
    have h5 : n * e * W = ramificationIdx F K * ramificationIdx K L * W := by rw [h4]
    nlinarith [h0, h3, h5]
  obtain ⟨hχsm, hχcond, hχlead, hχval⟩ := normPullback_facts hψ hK hKL hχ hb hnum
  have hξsm : IsSmooth ξ :=
    isSmooth_of_conductorExponent_pos (by rw [h.isXi.conductorExponent_eq]; omega)
  have hξg_cond : conductorExponent (galConj g ξ) = W + 1 := by
    rw [conductorExponent_galConj, h.isXi.conductorExponent_eq]
  have hξgsm := isSmooth_galConj g hξsm
  have hdξ : depth (galConj g ξ) = W := by unfold depth; omega
  have hdeg : conductorExponent (normPullback L (galConj g ξ)) - 1 = e * W := by
    have := hEL.depth_normPullback hξgsm
    rw [hdξ] at this
    exact this
  have hpos : 0 < e * W := Nat.mul_pos he0 (by omega)
  have hξL_cond : conductorExponent (normPullback L (galConj g ξ)) = e * W + 1 := by omega
  have hξL_sm : IsSmooth (normPullback L (galConj g ξ)) :=
    isSmooth_of_conductorExponent_pos (by omega)
  have hξL_lead : IsLeadingElement (traceLift L ψ) (normPullback L (galConj g ξ))
      (algebraMap E L (g.symm (leadElt t W : E))) := by
    have := hEL.isLeadingElement_normPullback (ψ := traceLift E ψ) (θ := galConj g ξ)
      (by rw [hdξ]; omega) (isLeadingElement_galConj h.isXi.isLeadingElement g)
    rwa [traceLift_traceLift] at this
  have hv1 : 𝓋[L] (algebraMap E L (g.symm (leadElt t W : E))) =
      ((-((e * W : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [normalizedValuation_algebraMap, normalizedValuation_algEquiv,
      hKS.normalizedValuation_leadElt, ← WithTop.coe_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hlt : 𝓋[L] (algebraMap E L (g.symm (leadElt t W : E))) <
      𝓋[L] ((algebraMap E L (g.symm (leadElt t W : E)) + algebraMap K L b) -
        algebraMap E L (g.symm (leadElt t W : E))) := by
    rw [add_sub_cancel_left, hv1]
    exact hχval
  have hCval := (𝓋[L]).map_eq_of_lt_sub hlt
  rw [hv1] at hCval
  have hC0 : (algebraMap E L (g.symm (leadElt t W : E)) + algebraMap K L b) ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hCval
    exact WithTop.top_ne_coe hCval
  have hθ_def : twistChar L g ξ χ = normPullback L (galConj g ξ) * normPullback L χ := rfl
  have hcθ : conductorExponent (twistChar L g ξ χ) = e * W + 1 := by
    rw [hθ_def, conductorExponent_mul_of_ne hξL_sm hχsm (by omega), hξL_cond]
    exact max_eq_left (by omega)
  have hθlead : IsLeadingElement (traceLift L ψ) (twistChar L g ξ χ)
      (algebraMap E L (g.symm (leadElt t W : E)) + algebraMap K L b) := by
    rw [hθ_def]
    exact isLeadingElement_mul_of_le hξL_lead hχlead hχsm (by omega) (by omega)
      (by rw [← hθ_def, hcθ, hξL_cond])
  have hμ2 := h.conductorExponent_mu.1
  have hμg_cond : conductorExponent (galConj g μ) = 2 := by
    rw [conductorExponent_galConj, hμ2]
  have hμgsm : IsSmooth (galConj g μ) :=
    isSmooth_galConj g (isSmooth_of_conductorExponent_pos (by omega))
  have hβdeg : conductorExponent (normPullback L (galConj g μ)) - 1 = e * 1 := by
    have h1 : depth (galConj g μ) = 1 := by unfold depth; omega
    have := hEL.depth_normPullback hμgsm
    rw [h1] at this
    exact this
  have hβcond : conductorExponent (normPullback L (galConj g μ)) = e + 1 := by omega
  have hβsm : IsSmooth (normPullback L (galConj g μ)) :=
    isSmooth_of_conductorExponent_pos (by omega)
  have h3e : 3 * e ≤ e * W := by
    calc 3 * e = e * 3 := mul_comm _ _
      _ ≤ e * W := Nat.mul_le_mul_left e (by omega)
  have hβle : conductorExponent (normPullback L (galConj g μ)) ≤
      conductorExponent (twistChar L g ξ χ) / 2 := by
    rw [hβcond, hcθ]
    omega
  have hθ'_def : twistChar L g (ξ * μ) χ =
      twistChar L g ξ χ * normPullback L (galConj g μ) := by
    have e1 : galConj g (ξ * μ) = galConj g ξ * galConj g μ := MonoidHom.mul_comp _ _ _
    have e2 : ∀ A B : Eˣ →* ℂˣ, normPullback L (A * B) = normPullback L A * normPullback L B :=
      fun A B ↦ MonoidHom.mul_comp _ _ _
    rw [twistChar, twistChar, e1, e2]
    exact mul_right_comm (normPullback L (galConj g ξ)) (normPullback L (galConj g μ))
      (normPullback L χ)
  refine ⟨hcθ, ?_, Units.mk0 _ hC0, rfl, hθlead, ?_⟩
  · rw [hθ'_def, conductorExponent_mul_of_le_half (by omega) hβsm hβle, hcθ]
  · rw [hθ'_def]
    exact tateEpsilon_mul_of_le_half hψL (by omega) (c := Units.mk0 _ hC0) hθlead hβsm hβle

theorem exists_unit_one_add_of {Λ : Type*} [Field Λ] [ValuativeRel Λ] [TopologicalSpace Λ]
    [IsNonarchimedeanLocalField Λ] {m : ℕ} (hm : 0 < m) {x : Λ}
    (hx : ((m : ℤ) : WithTop ℤ) ≤ 𝓋[Λ] x) :
    ∃ w : Λˣ, (w : Λ) = 1 + x ∧ w ∈ 𝒰[Λ] m := by
  have hlt : 𝓋[Λ] (1 : Λ) < 𝓋[Λ] ((1 + x) - 1) := by
    rw [AddValuation.map_one, add_sub_cancel_left]
    refine lt_of_lt_of_le ?_ hx
    exact_mod_cast hm
  have hv : 𝓋[Λ] (1 + x) = 0 := by
    rw [(𝓋[Λ]).map_eq_of_lt_sub hlt, AddValuation.map_one]
  have hne : (1 + x : Λ) ≠ 0 := by
    intro h0
    rw [h0] at hv
    simp at hv
  refine ⟨Units.mk0 _ hne, rfl, ?_⟩
  exact (mem_unitFiltration_of_pos hm).2 (by simpa using hx)

/-! ### The case `K = F`, `L = E`, `g = 1` -/

section SelfExtension

local instance valuativeExtension_self {Λ : Type*} [Field Λ] [ValuativeRel Λ] :
    ValuativeExtension Λ Λ := ⟨Iff.rfl⟩

theorem ramificationIdx_self_eq {Λ : Type*} [Field Λ] [ValuativeRel Λ] [TopologicalSpace Λ]
    [IsNonarchimedeanLocalField Λ] : ramificationIdx Λ Λ = 1 := by
  obtain ⟨x, hx⟩ := exists_normalizedValuation_eq Λ 1
  have h := normalizedValuation_algebraMap Λ (x : Λ)
  rw [Algebra.algebraMap_self, RingHom.id_apply, hx, ← WithTop.coe_nsmul, WithTop.coe_inj] at h
  simpa using h.symm

theorem isTame_self {Λ : Type*} [Field Λ] [ValuativeRel Λ] [TopologicalSpace Λ]
    [IsNonarchimedeanLocalField Λ] : IsTame Λ Λ := by
  rw [IsTame, ramificationIdx_self_eq]
  intro hd
  exact CharP.ringChar_ne_one (Nat.dvd_one.1 hd)

theorem traceLift_self {Λ : Type*} [Field Λ] (ψ' : AddChar Λ ℂ) : traceLift Λ ψ' = ψ' := by
  ext x
  simp [traceLift]

theorem normPullback_self {Λ : Type*} [Field Λ] [ValuativeRel Λ] [TopologicalSpace Λ]
    [IsNonarchimedeanLocalField Λ] (θ : Λˣ →* ℂˣ) : normPullback Λ θ = θ := by
  ext u
  simp [normPullback, Algebra.norm_self]

/-- **Proposition 3.4(ii)** for `K = F`, `L = E`, `g = 1`. -/
theorem IsConstruction.tateEpsilon_mul_normPullback
    (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) {χ : Fˣ →* ℂˣ} (hχ : IsSmooth χ)
    (hd : (depth χ : ℚ) < ((n * M - 1 : ℕ) : ℚ) / n) {b : F}
    (hb : IsLeadingElementOrZero ψ χ b) :
    conductorExponent (ξ * μ * normPullback E χ) = n * M - 1 + 1 ∧
      conductorExponent (ξ * normPullback E χ) = n * M - 1 + 1 ∧
      ∃ C : Eˣ, (C : E) = (leadElt t (n * M - 1) : E) + algebraMap F E b ∧
        tateEpsilon (ξ * μ * normPullback E χ) (traceLift E ψ) =
          ((μ C)⁻¹ : ℂˣ) * tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) := by
  have hL : (algebraMap E E).fieldRange ⊔ (algebraMap F E).fieldRange = ⊤ :=
    top_unique fun x _ ↦ (le_sup_left : (algebraMap E E).fieldRange ≤
      (algebraMap E E).fieldRange ⊔ (algebraMap F E).fieldRange)
      (RingHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have key := h.tateEpsilon_twistChar (K := F) (L := E) isTame_self hL hχ
    (by rw [ramificationIdx_self_eq]; simpa using hd) (by simpa [traceLift_self] using hb) 1
  have e1 : ∀ θ : Eˣ →* ℂˣ, twistChar E (1 : E ≃ₐ[F] E) θ χ = θ * normPullback E χ := by
    intro θ
    simp only [twistChar]
    congr 1
    exact normPullback_self _
  simp only [ramificationIdx_self_eq, one_mul] at key
  rw [e1, e1] at key
  obtain ⟨c1, c2, C, hC, -, heps⟩ := key
  have hs : ∀ x : E, (1 : E ≃ₐ[F] E).symm x = x := fun x ↦ rfl
  have hu : ∀ C : Eˣ, Units.map ((1 : E ≃ₐ[F] E) : E →* E) C = C := fun C ↦ Units.ext rfl
  refine ⟨c2, c1, C, by simpa [hs] using hC, ?_⟩
  simpa [galConj, normPullback_self, hu] using heps

end SelfExtension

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
  have hKS := h.isKummerSetup
  have hW3 := h.three_le
  have hn2 := hKS.two_le
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0
      simp at hW3
    · exact h0
  have hnM : n * M = (n * M - 1) + 1 := by omega
  have hE : IsTame F E := hKS.isTame
  have hF : ramificationIdx F E = n :=
    ramificationIdx_eq_of_pow_eq_uniformizer hKS.normalizedValuation_eq_one hKS.pow_eq
      hKS.adjoin_eq_top
  have hψE : HasLevel (traceLift E ψ) 1 := hKS.hasLevel_traceLift hψ
  have ha : conductorExponent χ = M + 1 := by unfold depth at hχ; omega
  have hsm : IsSmooth χ := isSmooth_of_conductorExponent_pos (by omega)
  have hdepE : conductorExponent (normPullback E χ) - 1 = ramificationIdx F E * M := by
    have := hE.depth_normPullback hsm
    rw [hχ] at this
    exact this
  rw [hF] at hdepE
  have hposnM : 0 < n * M := Nat.mul_pos (by omega) hM1
  have hcondE : conductorExponent (normPullback E χ) = n * M + 1 := by omega
  have hsmE : IsSmooth (normPullback E χ) := isSmooth_of_conductorExponent_pos (by omega)
  have hleadE : IsLeadingElement (traceLift E ψ) (normPullback E χ)
      (algebraMap F E (ϖ ^ (-(M : ℤ)))) :=
    hE.isLeadingElement_normPullback (by unfold depth; omega) hc
  have hξc : conductorExponent ξ = n * M := by rw [h.isXi.conductorExponent_eq]; omega
  have hξsm : IsSmooth ξ := isSmooth_of_conductorExponent_pos (by omega)
  have hmulc : conductorExponent (normPullback E χ * ξ) = n * M + 1 := by
    rw [conductorExponent_mul_of_ne hsmE hξsm (by omega), hcondE, hξc]
    exact max_eq_left (by omega)
  have hlead : IsLeadingElement (traceLift E ψ) (normPullback E χ * ξ)
      (algebraMap F E (ϖ ^ (-(M : ℤ))) + (leadElt t (n * M - 1) : E)) :=
    isLeadingElement_mul_of_le hleadE (Or.inl ⟨by omega, h.isXi.isLeadingElement⟩) hξsm
      (by omega) (by omega) (by rw [hmulc, hcondE])
  -- the sum is nonzero
  have hϖM : 𝓋[F] (ϖ ^ M) = ((M : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hKS.normalizedValuation_eq_one, ← WithTop.coe_one,
      ← WithTop.coe_nsmul]
    simp
  have hv1 : 𝓋[E] (algebraMap F E (ϖ ^ (-(M : ℤ)))) = ((-((n * M : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    have h0 : ϖ ^ (-(M : ℤ)) = (ϖ ^ M)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hϖ0 : ϖ ^ M ≠ 0 := by
      intro h0'
      rw [h0', AddValuation.map_zero] at hϖM
      exact WithTop.top_ne_coe hϖM
    rw [h0, normalizedValuation_algebraMap, hF, normalizedValuation_inv_eq hϖ0 hϖM,
      ← WithTop.coe_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hlt : 𝓋[E] (algebraMap F E (ϖ ^ (-(M : ℤ)))) <
      𝓋[E] ((algebraMap F E (ϖ ^ (-(M : ℤ))) + (leadElt t (n * M - 1) : E)) -
        algebraMap F E (ϖ ^ (-(M : ℤ)))) := by
    rw [add_sub_cancel_left, hv1, hKS.normalizedValuation_leadElt, WithTop.coe_lt_coe]
    omega
  have hCval := (𝓋[E]).map_eq_of_lt_sub hlt
  have hC0 : (algebraMap F E (ϖ ^ (-(M : ℤ))) + (leadElt t (n * M - 1) : E)) ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero, hv1] at hCval
    exact WithTop.top_ne_coe hCval
  have hμ2 := h.conductorExponent_mu.1
  have hμsm : IsSmooth μ := isSmooth_of_conductorExponent_pos (by omega)
  have hμle : conductorExponent μ ≤ conductorExponent (normPullback E χ * ξ) / 2 := by
    rw [hμ2, hmulc]
    omega
  have heps := tateEpsilon_mul_of_le_half hψE (by omega) (c := Units.mk0 _ hC0) hlead hμsm hμle
  obtain ⟨-, u, hu, -, hμu⟩ := h.conductorExponent_mu
  have ht0 : (t : E) ≠ 0 := t.ne_zero
  have hCu : Units.mk0 _ hC0 = leadElt t (n * M) * u := by
    apply Units.ext
    rw [Units.val_mk0, Units.val_mul, hu, leadElt_coe, leadElt_coe]
    have hϖ : algebraMap F E ϖ = (t : E) ^ n := hKS.pow_eq.symm
    have hp : ((t : E) ^ n) ^ (-(M : ℤ)) = ((t : E) ^ (n * M))⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← pow_mul]
    rw [map_zpow₀, hϖ, hp]
    have key : ∀ N : ℕ, ((t : E) ^ (N + 1))⁻¹ + ((t : E) ^ N)⁻¹ =
        ((t : E) ^ (N + 1))⁻¹ * (1 + t) := fun N ↦ by
      field_simp
      ring
    have := key (n * M - 1)
    rwa [← hnM] at this
  have hμC : μ (Units.mk0 _ hC0) = μ u := by
    rw [hCu, map_mul]
    have : μ (leadElt t (n * M)) = 1 := by simp [leadElt, h.isMu.map_t]
    rw [this, one_mul]
  refine ⟨u, hu, hμu, ?_⟩
  have e1 : ξ * μ * normPullback E χ = normPullback E χ * ξ * μ := by
    rw [mul_right_comm ξ μ (normPullback E χ), mul_comm ξ (normPullback E χ)]
  have e2 : ξ * normPullback E χ = normPullback E χ * ξ := mul_comm ξ (normPullback E χ)
  rw [e1, e2]
  have hne : tateEpsilon (normPullback E χ * ξ) (traceLift E ψ) ≠ 0 :=
    tateEpsilon_ne_zero (isSmooth_of_conductorExponent_pos (by omega)) hψE
  rw [div_eq_iff hne, heps, hμC]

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
  have hKS := h.isKummerSetup
  have hW3 := h.three_le
  have hM : 2 ≤ M := by omega
  have hd' : (depth χ : ℚ) < ((2 * M - 1 : ℕ) : ℚ) / 2 := by
    rw [lt_div_iff₀ (by norm_num)]
    have h1 : depth χ + 2 ≤ M := by omega
    have h2 : ((2 * M - 1 : ℕ) : ℚ) = 2 * M - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h2]
    have : ((depth χ : ℕ) : ℚ) + 2 ≤ M := by exact_mod_cast h1
    linarith
  obtain ⟨b, hb, hbval⟩ : ∃ b : F, IsLeadingElementOrZero ψ χ b ∧
      (b = 0 ∨ 𝓋[F] b = ((1 - (conductorExponent χ : ℤ) : ℤ) : WithTop ℤ)) := by
    by_cases ha : 2 ≤ conductorExponent χ
    · obtain ⟨c, hc⟩ := exists_isLeadingElement hψ ha
      exact ⟨c, Or.inl ⟨ha, hc⟩, Or.inr (hc.normalizedValuation_eq hψ ha)⟩
    · exact ⟨0, Or.inr ⟨by omega, rfl⟩, Or.inl rfl⟩
  obtain ⟨c1, c2, C, hC, heps⟩ := h.tateEpsilon_mul_normPullback hχ hd' hb
  have hF : ramificationIdx F E = 2 :=
    ramificationIdx_eq_of_pow_eq_uniformizer hKS.normalizedValuation_eq_one hKS.pow_eq
      hKS.adjoin_eq_top
  have ht0 : (t : E) ≠ 0 := t.ne_zero
  have hx : (((2 : ℕ) : ℤ) : WithTop ℤ) ≤
      𝓋[E] ((t : E) ^ (2 * M - 1) * algebraMap F E b) := by
    rcases hbval with rfl | hv
    · simp
    · rw [AddValuation.map_mul, AddValuation.map_pow, hKS.normalizedValuation_t,
        normalizedValuation_algebraMap, hF, hv, ← WithTop.coe_nsmul]
      have e1 : (2 * M - 1) • (1 : WithTop ℤ) = (((2 * M - 1 : ℕ) : ℤ) : WithTop ℤ) := by
        rw [nsmul_one]
        rfl
      rw [e1, ← WithTop.coe_add]
      have ha : conductorExponent χ ≤ M - 1 := by unfold depth at hd; omega
      have : ((2 : ℕ) : ℤ) ≤ ((2 * M - 1 : ℕ) : ℤ) + 2 • (1 - (conductorExponent χ : ℤ)) := by
        simp only [nsmul_eq_mul]
        have h3 : ((2 * M - 1 : ℕ) : ℤ) = 2 * M - 1 := by omega
        omega
      exact WithTop.coe_le_coe.2 this
  obtain ⟨w, hw, hwmem⟩ := exists_unit_one_add_of (m := 2) two_pos
    (x := (t : E) ^ (2 * M - 1) * algebraMap F E b) hx
  have hCw : C = leadElt t (2 * M - 1) * w := by
    apply Units.ext
    rw [Units.val_mul, hC, hw, leadElt_coe]
    field_simp
  have hμC : μ C = 1 := by
    rw [hCw, map_mul, h.isMu.map_unitFiltration_two w hwmem]
    simp [leadElt, h.isMu.map_t]
  refine ⟨c1.trans c2.symm, ?_⟩
  rw [heps, hμC]
  simp

/-- **Theorem C(i)**, character form, second part: if `χ` is a character of `F^×` of depth `M - 1`
with leading element `ϖ^{1-M}`, then `ε_E(ξ'χ_E) / ε_E(ξχ_E) = μ(1 + t)⁻¹ ≠ 1`. -/
theorem IsConstruction.tateEpsilon_div_of_depth_eq_sub_one
    (h : IsConstruction ψ hψ 2 M ϖ t a₀ ξ μ) {χ : Fˣ →* ℂˣ} (hχ : depth χ = M - 1)
    (hc : IsLeadingElement ψ χ (ϖ ^ (1 - (M : ℤ)))) :
    ∃ u : Eˣ, (u : E) = 1 + t ∧ μ u ≠ 1 ∧
      tateEpsilon (ξ * μ * normPullback E χ) (traceLift E ψ) /
        tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) = ((μ u)⁻¹ : ℂˣ) := by
  have hKS := h.isKummerSetup
  have hW3 := h.three_le
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hW : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hdep : depth χ = k := by omega
  have ha : 2 ≤ conductorExponent χ := by unfold depth at hdep; omega
  have hsm : IsSmooth χ := isSmooth_of_conductorExponent_pos (by omega)
  have hd : (depth χ : ℚ) < ((2 * (k + 1) - 1 : ℕ) : ℚ) / 2 := by
    rw [hdep, hW]
    push_cast
    rw [lt_div_iff₀ (by norm_num)]
    have : (1 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨c1, c2, C, hC, heps⟩ := h.tateEpsilon_mul_normPullback hsm hd
    (b := ϖ ^ (1 - ((k + 1 : ℕ) : ℤ))) (Or.inl ⟨ha, hc⟩)
  obtain ⟨-, u, hu, -, hμu⟩ := h.conductorExponent_mu
  have ht0 : (t : E) ≠ 0 := t.ne_zero
  have hCu : C = leadElt t (2 * (k + 1) - 1) * u := by
    apply Units.ext
    rw [Units.val_mul, hC, hu, leadElt_coe]
    have hϖ : algebraMap F E ϖ = (t : E) ^ 2 := by simpa using hKS.pow_eq.symm
    have hp : (1 - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) := by push_cast; ring
    rw [map_zpow₀, hϖ, hW, hp, zpow_neg, zpow_natCast]
    field_simp
    ring
  have hμC : μ C = μ u := by
    rw [hCu, map_mul]
    have : μ (leadElt t (2 * (k + 1) - 1)) = 1 := by
      simp [leadElt, h.isMu.map_t]
    rw [this, one_mul]
  refine ⟨u, hu, hμu, ?_⟩
  have hne : tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) ≠ 0 :=
    tateEpsilon_ne_zero (isSmooth_of_conductorExponent_pos (by omega))
      (hKS.hasLevel_traceLift hψ)
  rw [div_eq_iff hne, heps, hμC]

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
  have hK := isKummerSetup_two hp hϖ ht hE
  have hW : 3 ≤ 2 * M - 1 := by omega
  obtain ⟨a₀, ξ, μ, h⟩ := exists_isConstruction (n := 2) (M := M) hψ hK hW
  obtain ⟨hgal1, hgal2⟩ := h.galConj_ne
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hϖ
    exact absurd hϖ (by decide)
  refine ⟨ξ, ξ * μ, ⟨?_, ?_⟩, hgal1, hgal2, h.mul_apply_algebraMap,
    fun χ hχ hd ↦ ?_, ?_⟩
  · rw [h.isXi.conductorExponent_eq]
    omega
  · rw [h.conductorExponent_mul.1]
    omega
  · exact (h.tateEpsilon_eq_of_depth_le hχ hd).imp_left fun h1 ↦ h1
  · -- a character of depth `M - 1` with leading element `ϖ^{1 - M}`
    have hϖv : 𝓋[F] (ϖ ^ (M - 1)) = (((M - 1 : ℕ) : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_pow, hϖ, ← WithTop.coe_one, ← WithTop.coe_nsmul]
      simp
    have hval : 𝓋[F] (ϖ ^ (1 - (M : ℤ))) = (((1 : ℤ) - (M : ℕ) : ℤ) : WithTop ℤ) := by
      have e1 : (1 - (M : ℤ)) = -((M - 1 : ℕ) : ℤ) := by omega
      have hne : ϖ ^ (M - 1) ≠ 0 := pow_ne_zero _ hϖ0
      rw [e1, zpow_neg, zpow_natCast, normalizedValuation_inv_eq hne hϖv]
    obtain ⟨χ, hχc, hχl, -, -⟩ := exists_character_of_isLeadingElement (ψ := ψ) (l := 1) hψ
      (a := M) hM (c := ϖ ^ (1 - (M : ℤ))) hval (ϖ := Units.mk0 ϖ hϖ0) hϖ 1 1
    have hdep : depth χ = M - 1 := by unfold depth; rw [hχc]
    refine ⟨χ, isSmooth_of_conductorExponent_pos (by omega), hdep, ?_⟩
    obtain ⟨u, -, hμu, hratio⟩ := h.tateEpsilon_div_of_depth_eq_sub_one hdep hχl
    intro heq
    rcases eq_or_ne (tateEpsilon (ξ * normPullback E χ) (traceLift E ψ)) 0 with h0 | h0
    · rw [heq, h0, div_zero] at hratio
      exact (Units.ne_zero _) hratio.symm
    · rw [heq, div_self h0] at hratio
      apply hμu
      have : ((μ u)⁻¹ : ℂˣ) = 1 := Units.ext hratio.symm
      simpa using this

end WeilConverse.DepthBounded
