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
  intro h
  obtain ⟨x, hx, hne⟩ := hψ.2
  have hx0 : x ∈ 𝒪[F] := by
    refine zero_le_normalizedValuation_iff.1 ?_
    simpa [mem_primeZPow] using hx
  apply hne
  have := congrArg (fun f : AddChar 𝓀[F] ℂ ↦ f (IsLocalRing.residue 𝒪[F] ⟨x, hx0⟩)) h
  simpa [residueChar_residue] using this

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

open Polynomial in
/-- The extension `E = F(t)` exists, with its structure of a local field. -/
theorem exists_isKummerSetup.{u} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 2 ≤ n) (hp : n < ringChar 𝓀[F])
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ n) {ϖ : F} (hϖ : 𝓋[F] ϖ = 1) :
    ∃ (E : Type u) (_ : Field E) (_ : ValuativeRel E) (_ : TopologicalSpace E)
      (_ : IsNonarchimedeanLocalField E) (_ : Algebra F E) (_ : ValuativeExtension F E)
      (_ : FiniteDimensional F E) (t : Eˣ), IsKummerSetup n ϖ t := by
  have hn0 : n ≠ 0 := by omega
  have hirr := irreducible_X_pow_sub_C_of_normalizedValuation_eq_one (K := F) hn0 hϖ
  have : Fact (Irreducible (Polynomial.X ^ n - Polynomial.C ϖ : F[X])) := ⟨hirr⟩
  have : FiniteDimensional F (AdjoinRoot (Polynomial.X ^ n - Polynomial.C ϖ : F[X])) :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finite
  obtain ⟨vr, tp, hloc, hve⟩ := exists_isNonarchimedeanLocalField F
    (AdjoinRoot (Polynomial.X ^ n - Polynomial.C ϖ : F[X]))
  have hpow : (AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C ϖ : F[X])) ^ n =
      algebraMap F _ ϖ := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ n - Polynomial.C ϖ : F[X])
    simpa [sub_eq_zero] using h
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hϖ
    exact absurd hϖ (by decide)
  have hroot : AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C ϖ : F[X]) ≠ 0 := by
    intro h
    rw [h, zero_pow hn0] at hpow
    refine hϖ0 ((map_eq_zero_iff (algebraMap F
      (AdjoinRoot (Polynomial.X ^ n - Polynomial.C ϖ : Polynomial F)))
      (algebraMap F _).injective).1 hpow.symm)
  refine ⟨AdjoinRoot (Polynomial.X ^ n - Polynomial.C ϖ : F[X]), inferInstance, vr, tp, hloc,
    inferInstance, hve, inferInstance, Units.mk0 _ hroot, hn, hp, hζ, hϖ, hpow, ?_⟩
  rw [← IntermediateField.toSubalgebra_eq_top,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)]
  exact AdjoinRoot.adjoinRoot_eq_top

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
/-- For `n = 2` the assumptions reduce to `p ≠ 2`, since `-1 ∈ F` (paper, proof of Theorem C). -/
theorem isKummerSetup_two (hp : ringChar 𝓀[F] ≠ 2) {ϖ : F} (hϖ : 𝓋[F] ϖ = 1) {t : Eˣ}
    (ht : (t : E) ^ 2 = algebraMap F E ϖ)
    (hE : IntermediateField.adjoin F {(t : E)} = ⊤) : IsKummerSetup 2 ϖ t := by
  have hp2 : ringChar 𝓀[F] ∣ 2 → False := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
    · exact CharP.ringChar_ne_one h1
    · exact hp h2
  have hF : ringChar F ≠ 2 := by
    intro h
    have h0 : (2 : F) = 0 := by
      have := (ringChar.spec F 2).2 (by rw [h])
      simpa using this
    apply hp2
    refine (ringChar.spec 𝓀[F] 2).1 ?_
    have : ((2 : ℕ) : 𝒪[F]) = 0 := by
      apply FaithfulSMul.algebraMap_injective 𝒪[F] F
      rw [map_natCast, map_zero]
      exact_mod_cast h0
    rw [← map_natCast (IsLocalRing.residue 𝒪[F]) 2, this, map_zero]
  refine ⟨le_rfl, ?_, ⟨-1, IsPrimitiveRoot.neg_one (ringChar F) hF⟩, hϖ, ht, hE⟩
  have hprime : (ringChar 𝓀[F]).Prime := CharP.char_is_prime 𝓀[F] _
  rcases hprime.eq_two_or_odd' with h | h
  · exact absurd h hp
  · have := hprime.two_le
    obtain ⟨k, hk⟩ := h
    omega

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

/-! ### Auxiliary facts on `E = F(t)` and on `U_E^1 / U_E^2` -/

/-- If `v a ≤ v b` and `a ≠ 0`, then `b / a` is an integer. -/
theorem exists_eq_mul_integer {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {a b : K} (ha : a ≠ 0) (h : 𝓋[K] a ≤ 𝓋[K] b) :
    ∃ c : 𝒪[K], b = a * c := by
  refine ⟨⟨b / a, ?_⟩, by simp [mul_div_cancel₀ _ ha]⟩
  rw [← zero_le_normalizedValuation_iff]
  have h1 := (normalizedValuation_le_iff (x := (1 : K)) (y := b / a)).2
  rw [AddValuation.map_one] at h1
  refine h1 ?_
  rw [map_div₀, map_one]
  have h2 := (normalizedValuation_le_iff).1 h
  have ha' : 0 < valuation K a := pos_iff_ne_zero.2 (by simpa using ha)
  exact (div_le_one₀ ha').2 h2

theorem IsKummerSetup.normalizedValuation_t (h : IsKummerSetup n ϖ t) : 𝓋[E] (t : E) = 1 :=
  normalizedValuation_eq_one_of_pow_eq_uniformizer h.normalizedValuation_eq_one h.pow_eq
    h.adjoin_eq_top

theorem IsKummerSetup.bijective_residueMap (h : IsKummerSetup n ϖ t) :
    Function.Bijective (IsLocalRing.ResidueField.map (algebraMap 𝒪[F] 𝒪[E])) := by
  have hcard : Nat.card 𝓀[E] = Nat.card 𝓀[F] :=
    card_residueField_eq_of_pow_eq_uniformizer h.normalizedValuation_eq_one h.pow_eq
      h.adjoin_eq_top
  exact (IsLocalRing.ResidueField.map (algebraMap 𝒪[F] 𝒪[E])).injective.bijective_of_nat_card_le
    hcard.le

variable (t) in
/-- The residue class of `y / t`, for `y` with `v(y) ≥ 1`. -/
noncomputable def quotRes (y : E) : 𝓀[E] :=
  if hy : 𝓋[E] (t : E) ≤ 𝓋[E] y then
    IsLocalRing.residue 𝒪[E] (Classical.choose (exists_eq_mul_integer t.ne_zero hy))
  else 0

theorem quotRes_eq {y : E} {c : 𝒪[E]} (hy : y = t * c) :
    quotRes t y = IsLocalRing.residue 𝒪[E] c := by
  have hle : 𝓋[E] (t : E) ≤ 𝓋[E] y := by
    rw [hy, AddValuation.map_mul]
    exact le_add_of_nonneg_right (zero_le_normalizedValuation_coe c)
  simp only [quotRes, hle, ↓reduceDIte]
  have hspec := Classical.choose_spec (exists_eq_mul_integer t.ne_zero hle)
  congr 1
  exact (Subtype.ext (mul_left_cancel₀ t.ne_zero (hy.symm.trans hspec)).symm)

theorem IsKummerSetup.exists_sub_one_eq (h : IsKummerSetup n ϖ t) {u : Eˣ} (hu : u ∈ 𝒰[E] 1) :
    ∃ c : 𝒪[E], (u : E) - 1 = t * c := by
  refine exists_eq_mul_integer t.ne_zero ?_
  rw [h.normalizedValuation_t]
  have := (mem_unitFiltration_of_pos one_pos).1 hu
  simpa using this

/-- `t` as an element of `𝒪_E`. -/
noncomputable def IsKummerSetup.uniformizerInt (h : IsKummerSetup n ϖ t) : 𝒪[E] :=
  ⟨t, zero_le_normalizedValuation_iff.1 (h.normalizedValuation_t ▸ zero_le_one)⟩

theorem IsKummerSetup.residue_uniformizerInt (h : IsKummerSetup n ϖ t) :
    IsLocalRing.residue 𝒪[E] h.uniformizerInt = 0 :=
  (IsLocalRing.residue_eq_zero_iff _).2 (mem_maximalIdeal_iff_normalizedValuation.2
    (le_of_eq (h.normalizedValuation_t).symm))

/-- The class `(u - 1) / t` of `u ∈ U_E^1`, as an element of `k_F`. -/
noncomputable def IsKummerSetup.unitQuot (h : IsKummerSetup n ϖ t) (u : 𝒰[E] 1) : 𝓀[F] :=
  (RingEquiv.ofBijective _ h.bijective_residueMap).symm (quotRes t (((u : Eˣ) : E) - 1))

theorem IsKummerSetup.unitQuot_mul (h : IsKummerSetup n ϖ t) (u v : 𝒰[E] 1) :
    h.unitQuot (u * v) = h.unitQuot u + h.unitQuot v := by
  obtain ⟨c, hc⟩ := h.exists_sub_one_eq u.2
  obtain ⟨d, hd⟩ := h.exists_sub_one_eq v.2
  have hu : ((u : Eˣ) : E) = 1 + t * c := by linear_combination hc
  have hv : ((v : Eˣ) : E) = 1 + t * d := by linear_combination hd
  have hmul : (((u * v : 𝒰[E] 1) : Eˣ) : E) - 1 =
      t * ((c + d + h.uniformizerInt * c * d : 𝒪[E]) : E) := by
    have : (((u * v : 𝒰[E] 1) : Eˣ) : E) = ((u : Eˣ) : E) * ((v : Eˣ) : E) := rfl
    rw [this, hu, hv]
    change _ = (t : E) * ((c : E) + d + t * c * d)
    ring
  unfold IsKummerSetup.unitQuot
  rw [← map_add, quotRes_eq hmul, quotRes_eq hc, quotRes_eq hd]
  congr 1
  simp [h.residue_uniformizerInt]

/-- The character of `U_E^1` that is trivial on `U_E^2` and given by `x t ↦ λ(a₀ x̄)`. -/
noncomputable def IsKummerSetup.muChar (h : IsKummerSetup n ϖ t) (lam : AddChar 𝓀[F] ℂ)
    (a₀ : 𝓀[F]) : 𝒰[E] 1 →* ℂˣ :=
  MonoidHom.mk' (fun u ↦ (lam.val_isUnit (a₀ * h.unitQuot u)).unit) fun u v ↦ by
    ext
    simp [h.unitQuot_mul, mul_add, AddChar.map_add_eq_mul]

theorem IsKummerSetup.exists_unit_one_add (h : IsKummerSetup n ϖ t) (x : 𝒪[F]) :
    ∃ u : Eˣ, (u : E) = 1 + algebraMap F E x * t ∧ u ∈ 𝒰[E] 1 := by
  have h0 : 0 ≤ 𝓋[E] (algebraMap F E x) := by
    rw [normalizedValuation_algebraMap]
    exact nsmul_nonneg (zero_le_normalizedValuation_coe x) _
  have h1 : 1 ≤ 𝓋[E] (algebraMap F E x * t) := by
    rw [AddValuation.map_mul, h.normalizedValuation_t]
    exact le_add_of_nonneg_left h0
  have hlt : 𝓋[E] (1 : E) < 𝓋[E] ((1 + algebraMap F E x * t) - 1) := by
    rw [AddValuation.map_one, add_sub_cancel_left]
    exact lt_of_lt_of_le zero_lt_one h1
  have hv : 𝓋[E] (1 + algebraMap F E x * t) = 0 := by
    rw [(𝓋[E]).map_eq_of_lt_sub hlt, AddValuation.map_one]
  have hne : (1 + algebraMap F E x * t : E) ≠ 0 := by
    intro h0'
    rw [h0'] at hv
    simp at hv
  refine ⟨Units.mk0 _ hne, rfl, ?_⟩
  exact (mem_unitFiltration_of_pos one_pos).2 (by simpa using h1)

theorem IsKummerSetup.unitQuot_of_eq (h : IsKummerSetup n ϖ t) (x : 𝒪[F]) (u : 𝒰[E] 1)
    (hu : ((u : Eˣ) : E) = 1 + algebraMap F E x * t) :
    h.unitQuot u = IsLocalRing.residue 𝒪[F] x := by
  have hc : ((u : Eˣ) : E) - 1 = t * ((algebraMap 𝒪[F] 𝒪[E] x : 𝒪[E]) : E) := by
    rw [hu]
    change _ = (t : E) * algebraMap F E x
    ring
  unfold IsKummerSetup.unitQuot
  rw [quotRes_eq hc, ← IsLocalRing.ResidueField.map_residue]
  exact (RingEquiv.ofBijective _ h.bijective_residueMap).symm_apply_apply
    (IsLocalRing.residue 𝒪[F] x)

theorem IsKummerSetup.unitQuot_eq_zero (h : IsKummerSetup n ϖ t) (u : 𝒰[E] 1)
    (hu : ((u : Eˣ)) ∈ 𝒰[E] 2) : h.unitQuot u = 0 := by
  obtain ⟨c, hc⟩ := h.exists_sub_one_eq u.2
  have hc0 : IsLocalRing.residue 𝒪[E] c = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation]
    have h2 := (mem_unitFiltration_of_pos two_pos).1 hu
    by_cases hz : (c : E) = 0
    · simp [hz]
    obtain ⟨m, hm⟩ := exists_normalizedValuation_coe hz
    rw [hc, AddValuation.map_mul, h.normalizedValuation_t, hm] at h2
    rw [hm]
    have : (2 : ℤ) ≤ 1 + m := by exact_mod_cast h2
    exact_mod_cast (by omega : (1 : ℤ) ≤ m)
  unfold IsKummerSetup.unitQuot
  rw [quotRes_eq hc, hc0, map_zero]

/-- A character `μ` as in Construction 3.1(b) is determined on `U_E^1`. -/
theorem IsMu.apply_eq {lam : AddChar 𝓀[F] ℂ} {a₀ : 𝓀[F]} {μ' : Eˣ →* ℂˣ}
    (hμ : IsMu lam a₀ t μ') (h : IsKummerSetup n ϖ t) (u : 𝒰[E] 1) :
    μ' u = h.muChar lam a₀ u := by
  obtain ⟨c, hc⟩ := h.exists_sub_one_eq u.2
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective
    ((RingEquiv.ofBijective _ h.bijective_residueMap).symm (IsLocalRing.residue 𝒪[E] c))
  obtain ⟨u0, hu0, hu0mem⟩ := h.exists_unit_one_add x
  have hκ : IsLocalRing.residue 𝒪[E] (algebraMap 𝒪[F] 𝒪[E] x) = IsLocalRing.residue 𝒪[E] c := by
    rw [← IsLocalRing.ResidueField.map_residue]
    have := (RingEquiv.ofBijective _ h.bijective_residueMap).apply_symm_apply
      (IsLocalRing.residue 𝒪[E] c)
    rw [← hx] at this
    exact this
  have hw : u0⁻¹ * (u : Eˣ) ∈ 𝒰[E] 2 := by
    refine (mem_unitFiltration_of_pos two_pos).2 ?_
    have hd : IsLocalRing.residue 𝒪[E] (c - algebraMap 𝒪[F] 𝒪[E] x) = 0 := by
      rw [map_sub, hκ, sub_self]
    have hd1 : 1 ≤ 𝓋[E] (((c - algebraMap 𝒪[F] 𝒪[E] x : 𝒪[E])) : E) :=
      mem_maximalIdeal_iff_normalizedValuation.1 ((IsLocalRing.residue_eq_zero_iff _).1 hd)
    have heq : (((u0⁻¹ * (u : Eˣ) : Eˣ)) : E) - 1 =
        ((u0⁻¹ : Eˣ) : E) * (t * ((c - algebraMap 𝒪[F] 𝒪[E] x : 𝒪[E]) : E)) := by
      have hu0' : (u0 : E) ≠ 0 := u0.ne_zero
      have hc' : ((u : Eˣ) : E) = 1 + t * c := by linear_combination hc
      have hxx : ((algebraMap 𝒪[F] 𝒪[E] x : 𝒪[E]) : E) = algebraMap F E x := rfl
      have hsub : ((c - algebraMap 𝒪[F] 𝒪[E] x : 𝒪[E]) : E) = c - algebraMap F E x := by
        push_cast
        rfl
      rw [Units.val_mul, Units.val_inv_eq_inv_val, hsub, hc']
      field_simp
      rw [hu0]
      ring
    rw [heq, AddValuation.map_mul, AddValuation.map_mul, (inv_mem hu0mem).1,
      h.normalizedValuation_t, zero_add]
    calc (((2 : ℕ) : ℤ) : WithTop ℤ) = 1 + 1 := by norm_num
      _ ≤ 1 + _ := add_le_add_right hd1 1
  have hq : h.unitQuot u = IsLocalRing.residue 𝒪[F] x := by
    unfold IsKummerSetup.unitQuot
    rw [quotRes_eq hc]
    exact hx.symm ▸ rfl
  have h1 : μ' u = μ' u0 := by
    calc μ' u = μ' (u0 * (u0⁻¹ * (u : Eˣ))) := by simp
      _ = μ' u0 * μ' (u0⁻¹ * (u : Eˣ)) := map_mul _ _ _
      _ = μ' u0 := by rw [hμ.map_unitFiltration_two _ hw, mul_one]
  rw [h1]
  apply Units.ext
  rw [hμ.map_one_add_mul x u0 hu0]
  simp [IsKummerSetup.muChar, hq]

/-- Construction 3.1(b): the character `μ` exists and is unique, for every `a₀ ∈ k_F`. -/
theorem existsUnique_isMu (h : IsKummerSetup n ϖ t) (lam : AddChar 𝓀[F] ℂ) (a₀ : 𝓀[F]) :
    ∃! μ : Eˣ →* ℂˣ, IsMu lam a₀ t μ := by
  obtain ⟨μ, ⟨hμt, hμζ, hμu⟩, huniq⟩ := existsUnique_character_extension (K := E) (ϖ := t)
    h.normalizedValuation_t 1 1 (h.muChar lam a₀)
  refine ⟨μ, ⟨hμt, fun ζ ↦ by simpa using hμζ ζ, fun u hu ↦ ?_, fun x u hu ↦ ?_⟩, ?_⟩
  · have hu1 : u ∈ 𝒰[E] 1 := unitFiltration_antitone _ (by norm_num) hu
    have := hμu ⟨u, hu1⟩
    rw [this]
    apply Units.ext
    simp [IsKummerSetup.muChar, h.unitQuot_eq_zero ⟨u, hu1⟩ hu]
  · obtain ⟨u1, hu1, hu1mem⟩ := h.exists_unit_one_add x
    have huu : u = u1 := Units.ext (hu.trans hu1.symm)
    subst huu
    rw [hμu ⟨u, hu1mem⟩]
    simp [IsKummerSetup.muChar, h.unitQuot_of_eq x ⟨u, hu1mem⟩ hu]
  · intro μ' hμ'
    exact huniq μ' ⟨hμ'.map_t, fun ζ ↦ by simpa using hμ'.map_teichmuller ζ,
      fun u ↦ hμ'.apply_eq h u⟩

theorem IsKummerSetup.isTame (h : IsKummerSetup n ϖ t) : IsTame F E := by
  refine (isTame_iff_of_pow_eq_uniformizer h.normalizedValuation_eq_one h.pow_eq
    h.adjoin_eq_top).2 fun hd ↦ ?_
  have h2 := h.two_le
  have h3 := h.lt_ringChar
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem IsKummerSetup.hasLevel_traceLift (h : IsKummerSetup n ϖ t) {ψ : AddChar F ℂ}
    (hψ : HasLevel ψ 1) : HasLevel (traceLift E ψ) 1 := by
  simpa using h.isTame.hasLevel_traceLift hψ

/-- `v(x⁻¹) = -v(x)`. -/
theorem normalizedValuation_inv_eq {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x : K} (hx : x ≠ 0) {m : ℤ} (h : 𝓋[K] x = m) :
    𝓋[K] x⁻¹ = ((-m : ℤ) : WithTop ℤ) := by
  obtain ⟨k, hk⟩ := exists_normalizedValuation_coe (inv_ne_zero hx)
  have := (𝓋[K]).map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, AddValuation.map_one, h, hk] at this
  have h2 : m + k = 0 := by exact_mod_cast this.symm
  rw [hk]
  congr 1
  omega

theorem IsKummerSetup.normalizedValuation_leadElt (h : IsKummerSetup n ϖ t) (W : ℕ) :
    𝓋[E] ((leadElt t W : Eˣ) : E) = ((-(W : ℤ) : ℤ) : WithTop ℤ) := by
  have h1 : 𝓋[E] ((t : E) ^ W) = ((W : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, h.normalizedValuation_t]
    simp
  have h2 : ((leadElt t W : Eˣ) : E) = ((t : E) ^ W)⁻¹ := by
    simp [leadElt, zpow_neg]
  rw [h2]
  exact normalizedValuation_inv_eq (pow_ne_zero _ t.ne_zero) h1

/-- **Construction 3.1**: `ξ`, `a₀` and `μ` exist. -/
theorem exists_isConstruction (hψ : HasLevel ψ 1) (h : IsKummerSetup n ϖ t)
    (hW : 3 ≤ n * M - 1) :
    ∃ (a₀ : 𝓀[F]) (ξ μ : Eˣ →* ℂˣ), IsConstruction ψ hψ n M ϖ t a₀ ξ μ := by
  have ha₀ : ∃ a₀ : 𝓀[F], residueChar ψ hψ a₀ ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact residueChar_ne_one ψ hψ (DFunLike.ext _ _ fun a ↦ by simpa using hcon a)
  obtain ⟨a₀, ha₀⟩ := ha₀
  obtain ⟨μ, hμ, -⟩ := existsUnique_isMu h (residueChar ψ hψ) a₀
  obtain ⟨ξ, hξ1, hξ2, hξ3, -⟩ := exists_character_of_isLeadingElement
    (h.hasLevel_traceLift hψ) (a := n * M - 1 + 1) (by omega)
    (c := ((leadElt t (n * M - 1) : Eˣ) : E))
    (by rw [h.normalizedValuation_leadElt]; congr 1; omega) h.normalizedValuation_t 1 1
  exact ⟨a₀, ξ, μ, h, hW, ⟨hξ1, hξ2, hξ3⟩, ha₀, hμ⟩

/-- Construction 3.1(b), last assertion: `a(μ) = 2` and `μ(1 + t) = λ(a₀) ≠ 1`. -/
theorem IsConstruction.conductorExponent_mu (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    conductorExponent μ = 2 ∧
      ∃ u : Eˣ, (u : E) = 1 + t ∧ (μ u : ℂ) = residueChar ψ hψ a₀ ∧ μ u ≠ 1 := by
  have hK := h.isKummerSetup
  obtain ⟨u, hu, hu1⟩ := hK.exists_unit_one_add (1 : 𝒪[F])
  have hu' : (u : E) = 1 + t := by simpa using hu
  have hval : (μ u : ℂ) = residueChar ψ hψ a₀ := by
    rw [h.isMu.map_one_add_mul 1 u hu]
    simp
  have hne : μ u ≠ 1 := by
    intro h1
    rw [h1] at hval
    exact h.residueChar_ne_one (by simpa using hval.symm)
  have hsm : IsSmooth μ := ⟨2, h.isMu.map_unitFiltration_two⟩
  refine ⟨le_antisymm ((conductorExponent_le_iff hsm).2 h.isMu.map_unitFiltration_two) ?_,
    u, hu', hval, hne⟩
  by_contra hlt
  push Not at hlt
  exact hne ((conductorExponent_le_iff hsm (m := 1)).1 (by omega) u hu1)

/-! ### Lemma 3.2, in terms of characters -/

/-- **Lemma 3.2(i)**: `a(ξ') = W + 1`, and `c = t^{-W}` is a leading element of `ξ' = ξμ`. -/
theorem IsConstruction.conductorExponent_mul (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    conductorExponent (ξ * μ) = n * M - 1 + 1 ∧
      IsLeadingElement (traceLift E ψ) (ξ * μ) (leadElt t (n * M - 1) : E) := by
  have hμ2 := h.conductorExponent_mu.1
  have hsm : IsSmooth μ := isSmooth_of_conductorExponent_pos (by omega)
  have ha : 2 ≤ conductorExponent ξ := by rw [h.isXi.conductorExponent_eq]; have := h.three_le; omega
  have hle : conductorExponent μ ≤ conductorExponent ξ / 2 := by
    rw [hμ2, h.isXi.conductorExponent_eq]; have := h.three_le; omega
  exact ⟨by rw [conductorExponent_mul_of_le_half ha hsm hle, h.isXi.conductorExponent_eq],
    h.isXi.isLeadingElement.mul_of_le_half ha hsm hle⟩

/-! ### Galois conjugation -/

theorem map_mem_unitFiltration (g : E ≃ₐ[F] E) {m : ℕ} {u : Eˣ} (hu : u ∈ 𝒰[E] m) :
    Units.map (g : E →* E) u ∈ 𝒰[E] m := by
  refine ⟨?_, ?_⟩
  · simpa [normalizedValuation_algEquiv] using hu.1
  · have := hu.2
    rw [← normalizedValuation_algEquiv g] at this
    simpa using this

theorem galConj_apply_eq_one_iff (g : E ≃ₐ[F] E) (θ : Eˣ →* ℂˣ) (m : ℕ) :
    (∀ u ∈ 𝒰[E] m, galConj g θ u = 1) ↔ ∀ u ∈ 𝒰[E] m, θ u = 1 := by
  constructor
  · intro H u hu
    have := H (Units.map (g.symm : E →* E) u) (map_mem_unitFiltration g.symm hu)
    have e : Units.map (g : E →* E) (Units.map (g.symm : E →* E) u) = u := Units.ext (by simp)
    simpa [galConj, e] using this
  · intro H u hu
    exact H _ (map_mem_unitFiltration g hu)

theorem conductorExponent_galConj (g : E ≃ₐ[F] E) (θ : Eˣ →* ℂˣ) :
    conductorExponent (galConj g θ) = conductorExponent θ := by
  unfold conductorExponent
  simp only [galConj_apply_eq_one_iff]

theorem isSmooth_galConj (g : E ≃ₐ[F] E) {θ : Eˣ →* ℂˣ} (hθ : IsSmooth θ) :
    IsSmooth (galConj g θ) := by
  obtain ⟨m, hm⟩ := hθ
  exact ⟨m, (galConj_apply_eq_one_iff g θ m).2 hm⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension F E]
  [FiniteDimensional F E] in
theorem traceLift_algEquiv (g : E ≃ₐ[F] E) (ψ : AddChar F ℂ) (x : E) :
    traceLift E ψ (g x) = traceLift E ψ x := by
  simp [traceLift, ← Algebra.trace_eq_of_algEquiv g x]

theorem isLeadingElement_galConj {θ : Eˣ →* ℂˣ} {c : E}
    (hc : IsLeadingElement (traceLift E ψ) θ c) (g : E ≃ₐ[F] E) :
    IsLeadingElement (traceLift E ψ) (galConj g θ) (g.symm c) := by
  intro u hu
  rw [conductorExponent_galConj] at hu
  have h1 := hc _ (map_mem_unitFiltration g hu)
  change ((θ (Units.map (g : E →* E) u) : ℂˣ) : ℂ) = _
  rw [h1]
  have h2 : ((Units.map (g : E →* E) u : Eˣ) : E) = g (u : E) := rfl
  have h3 : c * (g (u : E) - 1) = g (g.symm c * ((u : E) - 1)) := by simp [map_mul]
  rw [h2, h3, traceLift_algEquiv]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension F E]
  [FiniteDimensional F E] in
theorem leadElt_coe (t : Eˣ) (W : ℕ) : ((leadElt t W : Eˣ) : E) = ((t : E) ^ W)⁻¹ := by
  simp [leadElt, zpow_neg]

/-- An `n`-th root of unity in `U_E^1` is trivial, if `p > n`. -/
theorem IsKummerSetup.eq_one_of_pow_eq_one (h : IsKummerSetup n ϖ t) {z : Eˣ} (hz : z ∈ 𝒰[E] 1)
    (hzn : z ^ n = 1) : z = 1 := by
  have hn0 : 0 < n := by have := h.two_le; omega
  have hz1 : 1 ≤ 𝓋[E] ((z : E) - 1) := by
    have := (mem_unitFiltration_of_pos one_pos).1 hz
    simpa using this
  have hzO : (z : E) ∈ 𝒪[E] := zero_le_normalizedValuation_iff.1 (by rw [hz.1])
  let Z : 𝒪[E] := ⟨z, hzO⟩
  have hZe : algebraMap 𝒪[E] E Z = (z : E) := rfl
  have hres : IsLocalRing.residue 𝒪[E] Z = 1 := by
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪[E]), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation]
    exact hz1
  have hZn : Z ^ n = 1 := by
    apply FaithfulSMul.algebraMap_injective 𝒪[E] E
    rw [map_pow, hZe, map_one, ← Units.val_pow_eq_pow_val, hzn, Units.val_one]
  have hS : IsLocalRing.residue 𝒪[E] (∑ i ∈ Finset.range n, Z ^ i) = (n : 𝓀[E]) := by
    simp [map_sum, map_pow, hres]
  have hn : (n : 𝓀[E]) ≠ 0 := by
    intro h0
    have hinj := h.bijective_residueMap.1
    have : (n : 𝓀[F]) = 0 := by
      apply hinj
      rw [map_natCast, map_zero]
      exact h0
    have := Nat.le_of_dvd hn0 ((ringChar.spec 𝓀[F] n).1 this)
    have := h.lt_ringChar
    omega
  have hS0 : (∑ i ∈ Finset.range n, Z ^ i) ≠ 0 := fun h0 ↦ hn (by rw [← hS, h0, map_zero])
  have hmul := geom_sum_mul Z n
  rw [hZn, sub_self] at hmul
  have hZ1 : Z - 1 = 0 := (mul_eq_zero.1 hmul).resolve_left hS0
  have := congrArg (algebraMap 𝒪[E] E) hZ1
  rw [map_sub, hZe, map_one, map_zero] at this
  exact Units.ext (sub_eq_zero.1 this)

/-- If `σ c / c ∈ U_E^1` for `c = t^{-W}`, `W = nM - 1`, then `σ = 1`. -/
theorem IsKummerSetup.eq_one_of_leadElt (h : IsKummerSetup n ϖ t) {M : ℕ} (hM : 1 ≤ M)
    (σ : E ≃ₐ[F] E)
    (hσ : (leadElt t (n * M - 1))⁻¹ * Units.map (σ : E →* E) (leadElt t (n * M - 1)) ∈ 𝒰[E] 1) :
    σ = 1 := by
  have hn2 := h.two_le
  have hnM : n * M = (n * M - 1) + 1 := by
    have : 0 < n * M := Nat.mul_pos (by omega) hM
    omega
  set W := n * M - 1 with hW
  set w := (leadElt t W)⁻¹ * Units.map (σ : E →* E) (leadElt t W) with hwdef
  have ht0 : (t : E) ≠ 0 := t.ne_zero
  have hbn : (σ (t : E)) ^ n = (t : E) ^ n := by
    rw [← map_pow, h.pow_eq, AlgEquiv.commutes]
  have hwe : (w : E) = ((t : E) ^ W) * ((σ (t : E)) ^ W)⁻¹ := by
    rw [hwdef, Units.val_mul, Units.val_inv_eq_inv_val, leadElt_coe]
    simp [leadElt_coe, map_inv₀, map_pow]
  have hwn : w ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hwe, Units.val_one, mul_pow, inv_pow, ← pow_mul, ← pow_mul,
      mul_comm W n, pow_mul, pow_mul, hbn]
    field_simp
  have hw1 : w = 1 := h.eq_one_of_pow_eq_one hσ hwn
  have hab : (t : E) ^ W = (σ (t : E)) ^ W := by
    have := congrArg (fun u : Eˣ => (u : E)) hw1
    simp only [hwe, Units.val_one] at this
    field_simp at this
    exact this
  have hz : (σ (t : E)) = (t : E) := by
    have h1 : (σ (t : E)) ^ (W + 1) = (t : E) ^ (W + 1) := by
      rw [← hnM, pow_mul, pow_mul, hbn]
    have h2 : (σ (t : E)) ^ (W + 1) = (σ (t : E)) ^ W * σ (t : E) := pow_succ _ _
    have h3 : (t : E) ^ (W + 1) = (t : E) ^ W * t := pow_succ _ _
    rw [h2, h3, ← hab] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ ht0) h1
  have hA : Algebra.adjoin F {(t : E)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _), h.adjoin_eq_top]
    rfl
  refine AlgEquiv.ext fun x ↦ ?_
  have := AlgHom.ext_of_adjoin_eq_top hA (φ₁ := (σ : E →ₐ[F] E)) (φ₂ := AlgHom.id F E)
    (by simpa using hz)
  exact DFunLike.congr_fun this x

/-- **Lemma 3.2(ii)**, character form: no conjugate `ξ^g` or `ξ'^g` with `g ≠ 1` equals `ξ`
respectively `ξ'`, and `ξ'` is not a conjugate of `ξ`. (By Mackey's criterion this says that
`Ind ξ` and `Ind ξ'` are irreducible and not isomorphic.) -/
theorem IsConstruction.galConj_ne (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    (∀ g : E ≃ₐ[F] E, g ≠ 1 → galConj g ξ ≠ ξ ∧ galConj g (ξ * μ) ≠ ξ * μ) ∧
      ∀ g : E ≃ₐ[F] E, ξ * μ ≠ galConj g ξ := by
  have hK := h.isKummerSetup
  have hW3 := h.three_le
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0
      simp at hW3
    · exact h0
  have hψE : HasLevel (traceLift E ψ) 1 := hK.hasLevel_traceLift hψ
  have hξc := h.isXi.conductorExponent_eq
  obtain ⟨hξμc, hξμlead⟩ := h.conductorExponent_mul
  -- if `ξ^g` is a character with leading element `c` and `a = W + 1`, then `g = 1`
  have crit : ∀ θ θ' : Eˣ →* ℂˣ, conductorExponent θ' = n * M - 1 + 1 →
      IsLeadingElement (traceLift E ψ) θ (leadElt t (n * M - 1) : E) →
      IsLeadingElement (traceLift E ψ) θ' (leadElt t (n * M - 1) : E) →
      ∀ g : E ≃ₐ[F] E, galConj g θ = θ' → g = 1 := by
    intro θ θ' hθc hθl hθ'l g hg
    have hl2 : IsLeadingElement (traceLift E ψ) θ' (g.symm (leadElt t (n * M - 1) : E)) := by
      have := isLeadingElement_galConj hθl g
      rwa [hg] at this
    have h1 := (IsLeadingElement.isLeadingElement_iff hψE (by omega : 2 ≤ conductorExponent θ')
      hθ'l (Units.map (g.symm : E →* E) (leadElt t (n * M - 1)))).1 hl2
    have h2 : (leadElt t (n * M - 1))⁻¹ *
        Units.map (g.symm : E →* E) (leadElt t (n * M - 1)) ∈ 𝒰[E] 1 :=
      unitFiltration_antitone _ (by rw [hθc]; omega) h1
    have h3 := hK.eq_one_of_leadElt hM g.symm h2
    refine AlgEquiv.ext fun x ↦ ?_
    have h4 := DFunLike.congr_fun h3 (g x)
    simpa using h4.symm
  refine ⟨fun g hg ↦ ⟨fun hgξ ↦ hg (crit ξ ξ (by omega) h.isXi.isLeadingElement
    h.isXi.isLeadingElement g hgξ), fun hgξ ↦ hg (crit (ξ * μ) (ξ * μ) hξμc hξμlead hξμlead g
    hgξ)⟩, fun g hg ↦ ?_⟩
  have h1 : g = 1 := crit ξ (ξ * μ) hξμc h.isXi.isLeadingElement hξμlead g hg.symm
  subst h1
  have h2 : galConj (1 : E ≃ₐ[F] E) ξ = ξ := MonoidHom.ext fun x ↦ congrArg ξ (Units.ext rfl)
  rw [h2] at hg
  have h3 : μ = 1 := mul_left_cancel (a := ξ) (hg.trans (mul_one ξ).symm)
  obtain ⟨-, u, -, -, hμu⟩ := h.conductorExponent_mu
  exact hμu (by rw [h3]; rfl)

/-- **Lemma 3.2(iii)**, character form: `ξ` and `ξ'` have the same restriction to `F^×`. (By
Lemma 2.7 this gives `det Ind ξ = det Ind ξ'`.) -/
theorem IsConstruction.mul_apply_algebraMap (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) (x : Fˣ) :
    (ξ * μ) (Units.map (algebraMap F E : F →* E) x) =
      ξ (Units.map (algebraMap F E : F →* E) x) := by
  have hK := h.isKummerSetup
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    have := hK.normalizedValuation_eq_one
    rw [AddValuation.map_zero] at this
    exact absurd this (by decide)
  have hcard : Nat.card 𝓀[E] = Nat.card 𝓀[F] :=
    card_residueField_eq_of_pow_eq_uniformizer hK.normalizedValuation_eq_one hK.pow_eq
      hK.adjoin_eq_top
  have he : ramificationIdx F E = n :=
    ramificationIdx_eq_of_pow_eq_uniformizer hK.normalizedValuation_eq_one hK.pow_eq
      hK.adjoin_eq_top
  obtain ⟨θ, -, huniq⟩ := existsUnique_character_extension (K := F) (ϖ := Units.mk0 ϖ hϖ0)
    hK.normalizedValuation_eq_one 1 1 1
  have h1 : (1 : Fˣ →* ℂˣ) = θ := huniq 1 ⟨by simp, by simp, by simp⟩
  have h2 : μ.comp (Units.map (algebraMap F E : F →* E)) = θ := by
    refine huniq _ ⟨?_, fun ζ ↦ ?_, fun u ↦ ?_⟩
    · have : Units.map (algebraMap F E : F →* E) (Units.mk0 ϖ hϖ0) = t ^ n :=
        Units.ext (by simp [hK.pow_eq])
      simp [this, h.isMu.map_t]
    · have hmem : (Units.map (algebraMap F E : F →* E) (ζ : Fˣ)) ^ (Nat.card 𝓀[E] - 1) = 1 := by
        rw [hcard, ← map_pow, (mem_rootsOfUnity ..).1 ζ.2, map_one]
      have := h.isMu.map_teichmuller ⟨Units.map (algebraMap F E : F →* E) (ζ : Fˣ),
        (mem_rootsOfUnity ..).2 hmem⟩
      simpa using this
    · have hu := (mem_unitFiltration_of_pos one_pos).1 u.2
      refine h.isMu.map_unitFiltration_two _ ((mem_unitFiltration_of_pos two_pos).2 ?_)
      have hsub : (((Units.map (algebraMap F E : F →* E) (u : Fˣ) : Eˣ)) : E) - 1 =
          algebraMap F E (((u : Fˣ) : F) - 1) := by simp
      rw [hsub, normalizedValuation_algebraMap, he]
      have hn := hK.two_le
      calc (((2 : ℕ) : ℤ) : WithTop ℤ) ≤ n • (1 : WithTop ℤ) := by
            rw [nsmul_one]; exact_mod_cast hn
        _ ≤ n • 𝓋[F] (((u : Fˣ) : F) - 1) := nsmul_le_nsmul_right (by simpa using hu) n
  have h3 : μ (Units.map (algebraMap F E : F →* E) x) = 1 := by
    have := DFunLike.congr_fun h2 x
    rw [← h1] at this
    simpa using this
  rw [MonoidHom.mul_apply, h3, mul_one]

theorem traceLift_traceLift {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L] [FiniteDimensional F E]
    [FiniteDimensional E L] (ψ : AddChar F ℂ) :
    traceLift L (traceLift E ψ) = traceLift L ψ := by
  ext x
  simp [traceLift, Algebra.trace_trace]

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

section SelfExtension

local instance constructionValuativeExtensionSelf {Λ : Type*} [Field Λ] [ValuativeRel Λ] :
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

end SelfExtension

theorem IsKummerSetup.isGalois (h : IsKummerSetup n ϖ t) : IsGalois F E := by
  obtain ⟨ζ, hζ⟩ := h.exists_isPrimitiveRoot
  exact (isGalois_and_exists_generator_of_pow_eq_uniformizer h.normalizedValuation_eq_one
    h.pow_eq h.adjoin_eq_top hζ).1

theorem isSeparable_of_isTame (h : IsTame F E) : Algebra.IsSeparable F E := by
  by_contra hn
  have htrace := Algebra.trace_eq_zero_of_not_isSeparable hn
  have hm := h.map_trace_primeZPow 0
  simp only [Int.cast_zero, zero_div, Int.ceil_zero] at hm
  have h1 : (1 : F) ∈ 𝔭[F] 0 := by
    rw [mem_primeZPow]
    simp
  rw [← hm] at h1
  obtain ⟨x, -, hx⟩ := AddSubgroup.mem_map.mp h1
  simp [htrace] at hx

end WeilConverse.DepthBounded
