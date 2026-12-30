module

public import WeilConverse.DepthBounded.Construction
public import WeilConverse.DepthBounded.NormCompositum
public import WeilConverse.DepthBounded.LocalNormPolynomial
import Mathlib.FieldTheory.AlgebraicClosure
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

open ValuativeRel LocalConstants Polynomial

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

/-- Match the residue of an integer of `E` by an integer of `F`, then divide the difference by
the uniformizer. -/
private theorem IsKummerSetup.exists_digit (h : IsKummerSetup n ϖ t) (c : 𝒪[E]) :
    ∃ x : 𝒪[F], ∃ d : 𝒪[E], (c : E) = algebraMap F E x + (t : E) * d := by
  obtain ⟨r, hr⟩ := h.bijective_residueMap.surjective (IsLocalRing.residue 𝒪[E] c)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[F]) r
  have hr₀ : IsLocalRing.residue 𝒪[E] (c - algebraMap 𝒪[F] 𝒪[E] x) = 0 := by
    rw [map_sub, ← IsLocalRing.ResidueField.map_residue, hr, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation,
    ← h.normalizedValuation_t] at hr₀
  obtain ⟨d, hd⟩ := exists_eq_mul_integer t.ne_zero hr₀
  exact ⟨x, d, by
    change (c : E) - algebraMap F E x = (t : E) * d at hd
    linear_combination hd⟩

/-- Principal units have two digits in the base field, modulo the third power of the prime ideal. -/
theorem IsKummerSetup.exists_digits (h : IsKummerSetup n ϖ t) (u : 𝒰[E] 1) :
    ∃ x y : 𝒪[F], ∃ z ∈ 𝔭[E] 3, ((u : Eˣ) : E) =
      1 + algebraMap F E x * t + algebraMap F E y * (t : E) ^ 2 + z := by
  obtain ⟨c, hc⟩ := h.exists_sub_one_eq u.property
  obtain ⟨x, d, hd⟩ := h.exists_digit c
  obtain ⟨y, e, he⟩ := h.exists_digit d
  refine ⟨x, y, (t : E) ^ 3 * e, ?_, ?_⟩
  · rw [mem_primeZPow, AddValuation.map_mul, AddValuation.map_pow, h.normalizedValuation_t,
      nsmul_one]
    exact le_add_of_nonneg_right (zero_le_normalizedValuation_coe e)
  · rw [hd, he] at hc
    linear_combination hc

/-- Terms in two digit expansions give the same residues if their difference is in `𝔭_E³`. -/
private theorem IsKummerSetup.digits_unique (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n)
    {x y x' y' : 𝒪[F]} {z z' : E} (hz : z ∈ 𝔭[E] 3) (hz' : z' ∈ 𝔭[E] 3)
    (heq : 1 + algebraMap F E x * t + algebraMap F E y * (t : E) ^ 2 + z =
      1 + algebraMap F E x' * t + algebraMap F E y' * (t : E) ^ 2 + z') :
    IsLocalRing.residue 𝒪[F] x = IsLocalRing.residue 𝒪[F] x' ∧
      IsLocalRing.residue 𝒪[F] y = IsLocalRing.residue 𝒪[F] y' := by
  have he : ramificationIdx F E = n :=
    ramificationIdx_eq_of_pow_eq_uniformizer h.normalizedValuation_eq_one h.pow_eq h.adjoin_eq_top
  let A := algebraMap F E ((x - x' : 𝒪[F]) : F) * (t : E)
  let B := algebraMap F E ((y - y' : 𝒪[F]) : F) * (t : E) ^ 2
  have hsum : A + B = z' - z := by
    dsimp [A, B]
    push_cast
    linear_combination heq
  have h₃ : (3 : WithTop ℤ) ≤ 𝓋[E] (A + B) :=
    hsum ▸ (𝔭[E] 3).sub_mem hz' hz
  have hB : (2 : WithTop ℤ) ≤ 𝓋[E] B := by
    dsimp [B]
    rw [AddValuation.map_mul, AddValuation.map_pow, h.normalizedValuation_t, nsmul_one,
      normalizedValuation_algebraMap]
    exact le_add_of_nonneg_left (nsmul_nonneg (zero_le_normalizedValuation_coe (y - y')) _)
  have hv (r : 𝒪[F]) (m : ℕ) (hr : (((m + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      𝓋[E] (algebraMap F E r * (t : E) ^ m)) : 1 ≤ 𝓋[F] (r : F) := by
    rw [AddValuation.map_mul, AddValuation.map_pow, h.normalizedValuation_t, nsmul_one] at hr
    have hr' : (1 : WithTop ℤ) + ((m : ℤ) : WithTop ℤ) ≤
        𝓋[E] (algebraMap F E r) + ((m : ℤ) : WithTop ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_one, WithTop.coe_add, WithTop.coe_one,
        WithTop.coe_natCast, add_comm] using hr
    have hnc : ((m : ℤ) : WithTop ℤ) ≠ ⊤ := WithTop.coe_ne_top
    have hr := (WithTop.add_le_add_iff_right hnc).1 hr'
    rw [normalizedValuation_algebraMap] at hr
    by_contra hc
    have h0 : 𝓋[F] (r : F) ≤ 0 := by
      generalize 𝓋[F] (r : F) = v at hc ⊢
      cases v with
      | top => exact False.elim (hc le_top)
      | coe v =>
        rw [← WithTop.coe_one, WithTop.coe_le_coe] at hc
        exact WithTop.coe_le_coe.mpr (by omega)
    exact (not_le_of_gt (zero_lt_one : (0 : WithTop ℤ) < 1))
      (hr.trans (by simpa using nsmul_le_nsmul_right h0 (ramificationIdx F E)))
  have hrA : 1 ≤ 𝓋[F] ((x - x' : 𝒪[F]) : F) := by
    apply hv _ 1
    have h' := (𝓋[E]).map_le_add (x := A + B) (y := -B)
      (show (2 : WithTop ℤ) ≤ 𝓋[E] (A + B) from le_trans (by decide) h₃)
      (show (2 : WithTop ℤ) ≤ 𝓋[E] (-B) by rwa [AddValuation.map_neg])
    rw [add_neg_cancel_right] at h'
    simpa [A, pow_one] using h'
  have hA : (3 : WithTop ℤ) ≤ 𝓋[E] A := by
    dsimp [A]
    rw [AddValuation.map_mul, normalizedValuation_algebraMap, h.normalizedValuation_t, he]
    refine le_trans ?_ (add_le_add_left (nsmul_le_nsmul_right hrA n) 1)
    rw [nsmul_one]
    exact_mod_cast (by omega : 3 ≤ n + 1)
  have hrB : 1 ≤ 𝓋[F] ((y - y' : 𝒪[F]) : F) := by
    apply hv _ 2
    have h' := (𝓋[E]).map_le_add (x := A + B) (y := -A) h₃
      (show (3 : WithTop ℤ) ≤ 𝓋[E] (-A) by rwa [AddValuation.map_neg])
    rw [add_comm A B, add_neg_cancel_right] at h'
    simpa [B] using h'
  constructor
  · rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      mem_maximalIdeal_iff_normalizedValuation]
    exact hrA
  · rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      mem_maximalIdeal_iff_normalizedValuation]
    exact hrB

/-- Multiplication of principal units adds first digits and adds second digits with a cross term. -/
private theorem IsKummerSetup.digits_mul (h : IsKummerSetup n ϖ t)
    {x y x' y' : 𝒪[F]} {z z' : E} (hz : z ∈ 𝔭[E] 3) (hz' : z' ∈ 𝔭[E] 3)
    {u v : Eˣ}
    (hu : (u : E) = 1 + algebraMap F E x * t + algebraMap F E y * (t : E) ^ 2 + z)
    (hv : (v : E) = 1 + algebraMap F E x' * t + algebraMap F E y' * (t : E) ^ 2 + z') :
    ∃ r ∈ 𝔭[E] 3, ((u * v : Eˣ) : E) =
      1 + algebraMap F E (x + x' : 𝒪[F]) * t +
        algebraMap F E (y + y' + x * x' : 𝒪[F]) * (t : E) ^ 2 + r := by
  let T := h.uniformizerInt
  let a := algebraMap 𝒪[F] 𝒪[E] x
  let b := algebraMap 𝒪[F] 𝒪[E] y
  let a' := algebraMap 𝒪[F] 𝒪[E] x'
  let b' := algebraMap 𝒪[F] 𝒪[E] y'
  have hT : 𝓋[E] ((t : E) ^ 3) = 3 := by
    rw [AddValuation.map_pow, h.normalizedValuation_t, nsmul_one]
    rfl
  obtain ⟨c, hc⟩ := exists_eq_mul_integer (b := z) (pow_ne_zero 3 t.ne_zero) (by
    rw [hT]
    exact hz)
  obtain ⟨c', hc'⟩ := exists_eq_mul_integer (b := z') (pow_ne_zero 3 t.ne_zero) (by
    rw [hT]
    exact hz')
  obtain ⟨d, hd⟩ := pow_three_dvd_mul_sub T a b a' b'
  let r := d + c * (1 + a' * T + b' * T ^ 2) + c' * (1 + a * T + b * T ^ 2) +
    T ^ 3 * c * c'
  refine ⟨(t : E) ^ 3 * r, ?_, ?_⟩
  · rw [mem_primeZPow, AddValuation.map_mul, hT]
    exact le_add_of_nonneg_right (zero_le_normalizedValuation_coe r)
  · have hd' := congrArg (algebraMap 𝒪[E] E) hd
    simp only [map_add, map_sub, map_mul, map_pow, map_one] at hd'
    change (1 + algebraMap F E x * t + algebraMap F E y * (t : E)^2) *
        (1 + algebraMap F E x' * t + algebraMap F E y' * (t : E)^2) -
        (1 + (algebraMap F E x + algebraMap F E x') * t +
          (algebraMap F E y + algebraMap F E y' + algebraMap F E x * algebraMap F E x') *
            (t : E)^2) = (t : E)^3 * d at hd'
    rw [Units.val_mul, hu, hv, hc, hc']
    dsimp [r, T, a, b, a', b', IsKummerSetup.uniformizerInt]
    push_cast
    linear_combination hd'

/-- The character prescribed by the two digit formula on the first principal units. -/
private noncomputable def IsKummerSetup.xibChar (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n)
    (lam : AddChar 𝓀[F] ℂ) (b : 𝓀[F]) : 𝒰[E] 1 →* ℂˣ := by
  classical
  choose x y z hz hd using h.exists_digits
  let arg (u : 𝒰[E] 1) := phi n b (IsLocalRing.residue 𝒪[F] (x u))
    (IsLocalRing.residue 𝒪[F] (y u))
  refine MonoidHom.mk' (fun u ↦ (lam.val_isUnit (arg u)).unit) fun u v ↦ ?_
  apply Units.ext
  change lam (arg (u * v)) = lam (arg u) * lam (arg v)
  obtain ⟨r, hr, huv⟩ := h.digits_mul (hz u) (hz v) (hd u) (hd v)
  obtain ⟨hx, hy⟩ := h.digits_unique hn (hz (u * v)) hr ((hd (u * v)).symm.trans huv)
  dsimp [arg]
  rw [hx, hy, map_add, map_add, map_add, map_mul, phi_add (h.two_ne_zero hn),
    AddChar.map_add_eq_mul]

/-- The choice of representatives does not affect the character on the first principal units. -/
private theorem IsKummerSetup.xibChar_apply (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n)
    (lam : AddChar 𝓀[F] ℂ) (b : 𝓀[F]) (u : 𝒰[E] 1) (x y : 𝒪[F]) {z : E}
    (hz : z ∈ 𝔭[E] 3)
    (hu : ((u : Eˣ) : E) = 1 + algebraMap F E x * t + algebraMap F E y * (t : E) ^ 2 + z) :
    (h.xibChar hn lam b u : ℂ) =
      lam (phi n b (IsLocalRing.residue 𝒪[F] x) (IsLocalRing.residue 𝒪[F] y)) := by
  classical
  unfold IsKummerSetup.xibChar
  have hι := (h.exists_digits u).choose_spec.choose_spec.choose_spec
  obtain ⟨hx, hy⟩ := h.digits_unique hn hι.1 hz (hι.2.symm.trans hu)
  change lam (phi n b _ _) = _
  rw [hx, hy]

/-- **Lemma 4.1(i)** for `K = F`, with the extension to `E^×` of (ii): the character `ξ_b` exists
and is unique. -/
theorem existsUnique_isXib (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n)
    (lam : AddChar 𝓀[F] ℂ) (b : 𝓀[F]) : ∃! η : Eˣ →* ℂˣ, IsXib lam n b t η := by
  have mem₁ (x y : 𝒪[F]) {z : E} (hz : z ∈ 𝔭[E] 3) {u : Eˣ}
      (hu : (u : E) = 1 + algebraMap F E x * t + algebraMap F E y * (t : E) ^ 2 + z) :
      u ∈ 𝒰[E] 1 := by
    have hx (x : 𝒪[F]) : 0 ≤ 𝓋[E] (algebraMap F E x) := by
      rw [normalizedValuation_algebraMap]
      exact nsmul_nonneg (zero_le_normalizedValuation_coe x) _
    apply (mem_unitFiltration_of_pos one_pos).2
    rw [hu, show 1 + algebraMap F E x * (t : E) + algebraMap F E y * (t : E) ^ 2 + z - 1 =
      algebraMap F E x * (t : E) + algebraMap F E y * (t : E) ^ 2 + z by ring]
    refine (𝓋[E]).map_le_add ((𝓋[E]).map_le_add ?_ ?_) ((by decide : (1 : WithTop ℤ) ≤ 3).trans hz)
    · rw [AddValuation.map_mul, h.normalizedValuation_t]
      exact le_add_of_nonneg_left (hx x)
    · rw [AddValuation.map_mul, AddValuation.map_pow, h.normalizedValuation_t, nsmul_one]
      exact (by decide : (1 : WithTop ℤ) ≤ 2).trans (le_add_of_nonneg_left (hx y))
  obtain ⟨η, ⟨ht, hζ, hu⟩, huniq⟩ := existsUnique_character_extension
    h.normalizedValuation_t 1 1 (h.xibChar hn lam b)
  refine ⟨η, ⟨ht, fun ζ ↦ by simpa using hζ ζ, ?_⟩, ?_⟩
  · intro x y z hz u hzu
    rw [hu ⟨u, mem₁ x y hz hzu⟩]
    exact h.xibChar_apply hn lam b _ x y hz hzu
  · intro η' hη'
    refine huniq η' ⟨hη'.map_t, fun ζ ↦ by simpa using hη'.map_teichmuller ζ, fun u ↦ ?_⟩
    obtain ⟨x, y, z, hz, hzu⟩ := h.exists_digits u
    exact Units.ext ((hη'.map_one_add x y z hz u hzu).trans
      (h.xibChar_apply hn lam b u x y hz hzu).symm)

/-- In an unramified extension, the trace on integers induces the residue-field trace. -/
theorem residue_trace (hK : ramificationIdx F K = 1) (x : 𝒪[K]) :
    ∃ y : 𝒪[F], (y : F) = Algebra.trace F K (x : K) ∧
      IsLocalRing.residue 𝒪[F] y = Algebra.trace 𝓀[F] 𝓀[K] (IsLocalRing.residue 𝒪[K] x) := by
  classical
  obtain ⟨f, P, bk, b, B, -, hb, hB, hf⟩ := exists_adaptedBasis_valuation (K := F) (L := K)
  have hj (j : Fin (ramificationIdx F K)) : (j : ℕ) = 0 := by omega
  let e : Fin f × Fin (ramificationIdx F K) ≃ Fin f :=
    { toFun := Prod.fst
      invFun := fun i ↦ (i, ⟨0, by omega⟩)
      left_inv := fun p ↦ Prod.ext rfl (Fin.ext (hj p.2).symm)
      right_inv := fun _ ↦ rfl }
  let B' := B.reindex e
  have hB' (i : Fin f) : B' i = (b i : K) := by
    rw [Module.Basis.reindex_apply, hB, hj, pow_zero, mul_one]
    rfl
  have hc (i j : Fin f) : 0 ≤ 𝓋[F] (B'.repr ((x : K) * B' j) i) := by
    have hval : (0 : WithTop ℤ) ≤ 𝓋[K] ((x : K) * B' j) := by
      rw [hB', AddValuation.map_mul]
      exact add_nonneg (zero_le_normalizedValuation_coe x) (zero_le_normalizedValuation_coe (b j))
    have hrepr := (hf (B.repr ((x : K) * B' j)) 0).1
      (by rw [B.sum_repr]; exact hval) (e.symm i)
    simpa only [hK, one_nsmul, hj, Nat.cast_zero, WithTop.coe_zero, add_zero,
      B', Module.Basis.repr_reindex_apply] using hrepr
  let c (i j : Fin f) : 𝒪[F] := ⟨B'.repr ((x : K) * B' j) i,
    zero_le_normalizedValuation_iff.mp (hc i j)⟩
  have hcol (j : Fin f) : x * b j = ∑ i, algebraMap 𝒪[F] 𝒪[K] (c i j) * b i := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change (x : K) * (b j : K) = ∑ i, algebraMap F K (c i j : F) * (b i : K)
    simp_rw [← hB', ← Algebra.smul_def]
    exact (B'.sum_repr ((x : K) * B' j)).symm
  have hcbar (i j : Fin f) : IsLocalRing.residue 𝒪[F] (c i j) =
      bk.repr (IsLocalRing.residue 𝒪[K] x * bk j) i := by
    have hr := congrArg (IsLocalRing.residue 𝒪[K]) (hcol j)
    simp only [map_mul, hb, map_sum] at hr
    have hmap (z : 𝒪[F]) :
        algebraMap 𝓀[F] 𝓀[K] (IsLocalRing.residue 𝒪[F] z) =
          IsLocalRing.residue 𝒪[K] (algebraMap 𝒪[F] 𝒪[K] z) := by
      rw [← IsLocalRing.ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply 𝒪[F] 𝒪[K] 𝓀[K], IsLocalRing.ResidueField.algebraMap_eq]
    simp_rw [← hmap, ← Algebra.smul_def] at hr
    rw [hr, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨∑ i, c i i, ?_, ?_⟩
  · rw [Algebra.trace_eq_matrix_trace B', AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ (Algebra.leftMulMatrix_eq_repr_mul B' _ i i).symm
  · rw [map_sum, Algebra.trace_eq_matrix_trace bk]
    exact Finset.sum_congr rfl fun i _ ↦ (hcbar i i).trans
      (Algebra.leftMulMatrix_eq_repr_mul bk _ i i).symm

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E] [FiniteDimensional F E]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension F L] [FiniteDimensional F L] [ValuativeExtension E L]
  [FiniteDimensional E L] [ValuativeExtension K L] [FiniteDimensional K L] in
/-- The Kummer presentation persists after an unramified base change. -/
theorem IsKummerSetup.baseChange (h : IsKummerSetup n ϖ t) (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤) :
    IsKummerSetup n (algebraMap F K ϖ) (Units.map (algebraMap E L : E →* L) t) := by
  refine ⟨h.two_le, ?_, ?_, ?_, ?_, adjoin_singleton_eq_top_of_sup _ h.adjoin_eq_top hL⟩
  · rw [← Algebra.ringChar_eq 𝓀[F] 𝓀[K]]
    exact h.lt_ringChar
  · obtain ⟨ζ, hζ⟩ := h.exists_isPrimitiveRoot
    exact ⟨algebraMap F K ζ, hζ.map_of_injective (algebraMap F K).injective⟩
  · rw [normalizedValuation_algebraMap, hK, one_nsmul, h.normalizedValuation_eq_one]
  · change algebraMap E L (t : E) ^ n = algebraMap K L (algebraMap F K ϖ)
    rw [← map_pow, h.pow_eq, ← IsScalarTower.algebraMap_apply F E L,
      IsScalarTower.algebraMap_apply F K L]

/-- The extension of the other factor in an unramified base change is unramified. -/
private theorem IsKummerSetup.ramificationIdx_baseChange (h : IsKummerSetup n ϖ t)
    (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤) :
    ramificationIdx E L = 1 := by
  have h' := h.baseChange hK hL
  have h₁ := ramificationIdx_mul_ramificationIdx F E L
  have h₂ := ramificationIdx_mul_ramificationIdx F K L
  rw [ramificationIdx_eq_of_pow_eq_uniformizer h.normalizedValuation_eq_one
    h.pow_eq h.adjoin_eq_top] at h₁
  rw [hK, one_mul, ramificationIdx_eq_of_pow_eq_uniformizer h'.normalizedValuation_eq_one
    h'.pow_eq h'.adjoin_eq_top] at h₂
  have hn : n ≠ 0 := by have := h.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (by rw [h₁, ← h₂, Nat.mul_one])

/-- The second elementary symmetric function in terms of the first two power sums. -/
private theorem two_esymm_two {R : Type*} [CommRing R] (s : Multiset R) :
    2 * s.esymm 2 = s.sum ^ 2 - (s.map fun x ↦ x ^ 2).sum := by
  induction s using Multiset.induction with
  | empty => simp [Multiset.esymm_of_card_lt (by simp : (0 : Multiset R).card < 2)]
  | cons a s ih =>
    have h : (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.sum := by
      simp only [Multiset.esymm, show (2 : ℕ) = 1 + 1 from rfl,
        Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
        Multiset.powersetCard_one, Function.comp_apply, Multiset.prod_cons,
        Multiset.prod_singleton]
      simpa using (Multiset.sum_map_mul_left (s := s) (a := a) (f := id))
    rw [h, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    linear_combination ih

omit [ValuativeExtension F L] [ValuativeExtension E L] in
/-- The first three terms of the norm of `1 + x t^m`, with the higher terms in `𝔭_E³`. -/
private theorem IsKummerSetup.norm_one_add_pow_digits (h : IsKummerSetup n ϖ t)
    (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    (x : 𝒪[K]) {m : ℕ} (hm : 1 ≤ m) :
    ∃ A B : 𝒪[F], ∃ z ∈ 𝔭[E] 3,
      (A : F) = Algebra.trace F K (x : K) ∧
      2 * (B : F) = (A : F)^2 - Algebra.trace F K ((x : K)^2) ∧
      Algebra.norm E (1 + algebraMap K L x * algebraMap E L (t : E)^m) =
        1 + algebraMap F E A * (t : E)^m + algebraMap F E B * (t : E)^(2 * m) + z := by
  classical
  have : IsGalois F E := h.isGalois
  have hKt : IsTame F K := by
    rw [IsTame, hK]
    exact fun hd ↦ CharP.ringChar_ne_one (Nat.dvd_one.1 hd)
  have : Algebra.IsSeparable F K := isSeparable_of_isTame hKt
  have h' := h.baseChange hK hL
  have hd : Module.finrank K L = Module.finrank F E :=
    (finrank_eq_of_pow_eq_uniformizer h'.normalizedValuation_eq_one h'.pow_eq
      h'.adjoin_eq_top).trans
      (finrank_eq_of_pow_eq_uniformizer h.normalizedValuation_eq_one h.pow_eq h.adjoin_eq_top).symm
  let f := Module.finrank F K
  have hf : Module.finrank E L = f := by
    have h₁ := Module.finrank_mul_finrank F E L
    have h₂ := Module.finrank_mul_finrank F K L
    rw [hd, mul_comm (Module.finrank F K)] at h₂
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h₁.trans h₂.symm)
  let Ω := AlgebraicClosure F
  obtain ⟨P, hP⟩ := normPoly_mem_lifts (F := F) Ω (x : K)
  change P.map (algebraMap F Ω) = normPoly F Ω (x : K) at hP
  let s := (Finset.univ : Finset (K →ₐ[F] Ω)).val.map fun ι ↦ ι (x : K)
  have hs : s.card = f := by
    simpa only [s, Multiset.card_map, Finset.card_val, Finset.card_univ] using AlgHom.card F K Ω
  have hsplit : P.map (algebraMap F Ω) = (s.map fun r ↦ X + C r).prod := by
    rw [hP, normPoly, Finset.prod]
    simp only [s, Multiset.map_map, Function.comp_def]
  have hdeg : P.natDegree = f := by
    rw [← natDegree_map (algebraMap F Ω), hsplit, natDegree_multiset_prod_of_monic]
    · simp [Multiset.map_map, hs]
    · intro q hq
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hq
      exact monic_X_add_C r
  have hcoeff (j : ℕ) : algebraMap F Ω (P.reverse.coeff j) = s.esymm j := by
    by_cases hj : j ≤ f
    · rw [coeff_reverse, hdeg, revAt_le hj, ← coeff_map, hsplit,
        Multiset.prod_X_add_C_coeff s (by omega : f - j ≤ s.card), hs, Nat.sub_sub_self hj]
    · rw [coeff_eq_zero_of_natDegree_lt (by have := P.reverse_natDegree_le; omega), map_zero,
        Multiset.esymm_of_card_lt (by omega : s.card < j)]
  have hval (j : ℕ) : 0 ≤ 𝓋[F] (P.reverse.coeff j) := by
    by_cases hj : j ≤ f
    · have hbound := le_normalizedValuation_coeff_normPoly Ω
        (s := 0) (by simpa using zero_le_normalizedValuation_coe x) hP hj
      simpa [coeff_reverse, hdeg, revAt_le hj, hK] using hbound
    · rw [coeff_eq_zero_of_natDegree_lt (by have := P.reverse_natDegree_le; omega)]
      simp
  let A (j : ℕ) : 𝒪[F] := ⟨P.reverse.coeff j, zero_le_normalizedValuation_iff.mp (hval j)⟩
  have htrace : algebraMap F Ω (Algebra.trace F K (x : K)) = s.sum :=
    trace_eq_sum_embeddings Ω
  have htracesq : algebraMap F Ω (Algebra.trace F K ((x : K)^2)) =
      (s.map fun y ↦ y^2).sum := by
    rw [trace_eq_sum_embeddings Ω]
    simp only [s, Multiset.map_map, Function.comp_apply, ← map_pow]
    rfl
  have hA₀ : (A 0 : F) = 1 := (algebraMap F Ω).injective (by
    change algebraMap F Ω (P.reverse.coeff 0) = _
    simpa using hcoeff 0)
  have hA₁ : (A 1 : F) = Algebra.trace F K (x : K) := by
    apply (algebraMap F Ω).injective
    change algebraMap F Ω (P.reverse.coeff 1) = _
    rw [htrace]
    simpa [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map, Function.comp_def]
      using hcoeff 1
  have hA₂ : 2 * (A 2 : F) = (A 1 : F)^2 - Algebra.trace F K ((x : K)^2) := by
    apply (algebraMap F Ω).injective
    simp only [map_mul, map_ofNat, map_pow, map_sub, hA₁, htrace, htracesq]
    change 2 * algebraMap F Ω (P.reverse.coeff 2) = _
    rw [hcoeff]
    exact two_esymm_two s
  let T := (t : E)^m
  have hT : T ≠ 0 := pow_ne_zero _ t.ne_zero
  have hnorm : Algebra.norm E (1 + algebraMap K L x * algebraMap E L T) = aeval T P.reverse := by
    have hfactor : 1 + algebraMap K L x * algebraMap E L T =
        algebraMap E L T * (algebraMap E L T⁻¹ + algebraMap K L x) := by
      rw [mul_add, ← map_mul, mul_inv_cancel₀ hT, map_one, mul_comm (algebraMap E L T)]
    rw [hfactor, map_mul, Algebra.norm_algebraMap, hf,
      norm_add_eq_aeval_normPoly hL hd Ω (x : K) T⁻¹ hP]
    let : Invertible T⁻¹ := invertibleOfNonzero (inv_ne_zero hT)
    have heval := eval₂_reverse_mul_pow (algebraMap F E) T⁻¹ P
    rw [invOf_eq_inv, inv_inv] at heval
    change eval₂ (algebraMap F E) T P.reverse * (T⁻¹)^P.natDegree = _ at heval
    rw [hdeg, ← aeval_def, ← aeval_def] at heval
    rw [← heval, ← mul_assoc, mul_comm (T ^ f), mul_assoc, ← mul_pow, mul_inv_cancel₀ hT]
    ring
  let z := ∑ j ∈ Finset.range P.reverse.natDegree, algebraMap F E (A (3 + j) : F) * T ^ (3 + j)
  refine ⟨A 1, A 2, z, ?_, hA₁, hA₂, ?_⟩
  · rw [mem_primeZPow]
    apply (𝓋[E]).map_le_sum
    intro j _
    rw [AddValuation.map_mul, normalizedValuation_algebraMap, AddValuation.map_pow,
      show 𝓋[E] T = (m : WithTop ℤ) by simp [T, AddValuation.map_pow, h.normalizedValuation_t,
        nsmul_one]]
    refine le_trans ?_ (le_add_of_nonneg_left (nsmul_nonneg (hval (3 + j)) _))
    rw [← WithTop.coe_natCast, ← WithTop.coe_nsmul, nsmul_eq_mul]
    exact_mod_cast (show 3 ≤ (3 + j) * m by
      exact (by omega : 3 ≤ 3 + j).trans (Nat.le_mul_of_pos_right _ hm))
  · rw [← map_pow (algebraMap E L), hnorm, aeval_eq_sum_range' (by omega : P.reverse.natDegree <
      3 + P.reverse.natDegree), Finset.sum_range_add]
    simp only [Algebra.smul_def]
    change (∑ j ∈ Finset.range 3, algebraMap F E (A j : F) * T ^ j) + z = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hA₀,
      map_one, pow_zero, one_mul, pow_one, ← pow_mul, mul_comm m 2]

omit [ValuativeExtension F E] [FiniteDimensional F E] in
/-- The two digit characters are trivial on the third principal units. -/
theorem IsXib.map_unitFiltration_three {lam : AddChar 𝓀[F] ℂ} {b : 𝓀[F]} {η : Eˣ →* ℂˣ}
    (hη : IsXib lam n b t η) {u : Eˣ} (hu : u ∈ 𝒰[E] 3) : η u = 1 := by
  apply Units.ext
  simpa [phi] using hη.map_one_add 0 0 ((u : E) - 1)
    ((mem_unitFiltration_of_pos (by decide : 0 < 3)).1 hu) u (by simp)

/-- A unit of finite order prime to the residue characteristic is Teichmüller. -/
private theorem mem_teichmuller_of_pow_eq_one {N : ℕ} (hN : ¬ ringChar 𝓀[E] ∣ N)
    {u : Eˣ} (hu : u ^ N = 1) : u ∈ rootsOfUnity (Nat.card 𝓀[E] - 1) E := by
  have hn : N ≠ 0 := fun he ↦ hN (he ▸ dvd_zero _)
  obtain ⟨i, hi⟩ := exists_normalizedValuation_coe u.ne_zero
  have hv := congrArg (fun a : Eˣ ↦ 𝓋[E] (a : E)) hu
  rw [Units.val_pow_eq_pow_val, AddValuation.map_pow, hi, ← WithTop.coe_nsmul,
    Units.val_one, AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_inj,
    nsmul_eq_mul, mul_eq_zero] at hv
  have hi₀ := hv.resolve_left (by exact_mod_cast hn)
  rw [hi₀, WithTop.coe_zero] at hi
  let a : 𝒪[E] := ⟨u, zero_le_normalizedValuation_iff.mp hi.ge⟩
  have ha : IsUnit a := integer_isUnit_iff.mpr hi
  let q := Nat.card 𝓀[E] - 1
  have hres : IsLocalRing.residue 𝒪[E] a ^ q = 1 := by
    let := Fintype.ofFinite 𝓀[E]
    dsimp [q]
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _
      ((IsLocalRing.residue_ne_zero_iff_isUnit a).2 ha)
  apply (mem_rootsOfUnity ..).2
  apply eq_one_of_pow_eq_one_of_mem_unitFiltration hN
  · rw [← pow_mul, mul_comm q N, pow_mul, hu, one_pow]
  · apply (mem_unitFiltration_of_pos one_pos).2
    have hr : IsLocalRing.residue 𝒪[E] (a^q - 1) = 0 := by simp [hres]
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation] at hr
    exact hr

/-- The order of the Teichmüller group is prime to the residue characteristic. -/
private theorem not_dvd_card_residue_sub_one :
    ¬ ringChar 𝓀[L] ∣ Nat.card 𝓀[L] - 1 := by
  intro h
  let := Fintype.ofFinite 𝓀[L]
  have hq := Finite.one_lt_card (α := 𝓀[L])
  rw [← ringChar.spec, Nat.cast_sub hq.le, Nat.cast_one, Nat.card_eq_fintype_card,
    Nat.cast_card_eq_zero] at h
  exact one_ne_zero (sub_eq_zero.mp h).symm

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
  have h' := h.baseChange hK hL
  let T := Units.map (algebraMap E L : E →* L) t
  have hT : 𝓋[L] (T : L) = 1 := h'.normalizedValuation_t
  have hTL (x : 𝒪[K]) : 0 ≤ 𝓋[L] (algebraMap K L x) := by
    rw [normalizedValuation_algebraMap]
    exact nsmul_nonneg (zero_le_normalizedValuation_coe x) _
  have heL := h.ramificationIdx_baseChange hK hL
  let θ := LocalConstants.normPullback L η
  have hθ₃ (u : Lˣ) (hu : u ∈ 𝒰[L] 3) : θ u = 1 := by
    change η (Units.map (Algebra.norm E) u) = 1
    apply hη.map_unitFiltration_three
    have hm := map_norm_unitFiltration_le E L 3 (Subgroup.mem_map.mpr ⟨u, hu, rfl⟩)
    simpa [heL] using hm
  refine ⟨?_, ?_, ?_⟩
  · change η (Units.map (Algebra.norm E) T) = 1
    have ht : Units.map (Algebra.norm E) T = t ^ Module.finrank E L :=
      Units.ext (by change Algebra.norm E (algebraMap E L (t : E)) = _; simp)
    rw [ht, map_pow, hη.map_t, one_pow]
  · intro ζ
    change η (Units.map (Algebra.norm E) ζ.val) = 1
    have hp : ¬ ringChar 𝓀[E] ∣ Nat.card 𝓀[L] - 1 := by
      rw [Algebra.ringChar_eq 𝓀[E] 𝓀[L]]
      exact not_dvd_card_residue_sub_one (L := L)
    have hz := (mem_rootsOfUnity ..).1 ζ.property
    have hpow : (Units.map (Algebra.norm E) ζ.val) ^ (Nat.card 𝓀[L] - 1) = 1 := by
      rw [← map_pow, hz, map_one]
    exact hη.map_teichmuller ⟨_, mem_teichmuller_of_pow_eq_one hp hpow⟩
  · intro x y z hz u hu
    obtain ⟨u₁, hu₁, hu₁mem⟩ := h'.exists_unit_one_add x
    change (u₁ : L) = 1 + algebraMap K L x * (T : L) at hu₁
    obtain ⟨u₂, hu₂, hu₂mem⟩ := exists_unit_one_add_of (Λ := L) (by decide : 0 < 2)
      (x := algebraMap K L y * (T : L)^2) (by
        rw [AddValuation.map_mul, AddValuation.map_pow, hT, nsmul_one]
        exact le_add_of_nonneg_left (hTL y))
    have huv₂ : u₂ ∈ 𝒰[L] 1 := unitFiltration_antitone _ (by decide) hu₂mem
    have hprod : (u₁ * u₂ : Lˣ) ∈ 𝒰[L] 1 := (𝒰[L] 1).mul_mem hu₁mem huv₂
    have hun : 𝓋[L] (((u₁ * u₂ : Lˣ) : L)⁻¹) = 0 := by
      rw [AddValuation.map_inv, hprod.1, neg_zero]
    have hrem : (u₁ * u₂)⁻¹ * u ∈ 𝒰[L] 3 := by
      apply (mem_unitFiltration_of_pos (by decide : 0 < 3)).2
      have heq : ((((u₁ * u₂)⁻¹ * u : Lˣ) : L) - 1) =
          ((u₁ * u₂ : Lˣ) : L)⁻¹ * ((u : L) - ((u₁ * u₂ : Lˣ) : L)) := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_sub,
          inv_mul_cancel₀ (u₁ * u₂).ne_zero]
      rw [heq, AddValuation.map_mul, hun, zero_add]
      have hdiff : (u : L) - ((u₁ * u₂ : Lˣ) : L) =
          z - (algebraMap K L x * algebraMap K L y * (T : L)^3) := by
        rw [hu, Units.val_mul, hu₁, hu₂]
        change _ = z - (algebraMap K L x * algebraMap K L y * (algebraMap E L (t : E))^3)
        dsimp [T]
        ring
      rw [hdiff]
      apply (𝓋[L]).map_le_sub hz
      rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, hT, nsmul_one]
      exact le_add_of_nonneg_left (add_nonneg (hTL x) (hTL y))
    have huProd : θ u = θ u₁ * θ u₂ := by
      have htriv := hθ₃ _ hrem
      calc
        θ u = θ ((u₁ * u₂) * ((u₁ * u₂)⁻¹ * u)) := by
          rw [← mul_assoc, mul_inv_cancel, one_mul]
        _ = θ u₁ * θ u₂ := by rw [map_mul, htriv, mul_one, map_mul]
    have htA (r : 𝒪[K]) {A : 𝒪[F]} (hA : (A : F) = Algebra.trace F K (r : K)) :
        IsLocalRing.residue 𝒪[F] A = Algebra.trace 𝓀[F] 𝓀[K] (IsLocalRing.residue 𝒪[K] r) := by
      obtain ⟨a, ha, ha'⟩ := residue_trace hK r
      exact (congrArg (IsLocalRing.residue 𝒪[F]) (Subtype.ext (hA.trans ha.symm))).trans ha'
    obtain ⟨A, B, z₁, hz₁, hA, hB, hn₁⟩ := h.norm_one_add_pow_digits hK hL x (m := 1) le_rfl
    obtain ⟨D, Q, z₂, hz₂, hD, -, hn₂⟩ := h.norm_one_add_pow_digits hK hL y (m := 2) (by decide)
    have hval₁ : (θ u₁ : ℂ) = xi lam n b (IsLocalRing.residue 𝒪[K] x) 0 := by
      have hη₁ := hη.map_one_add A B z₁ hz₁ (Units.map (Algebra.norm E) u₁) (by
        change Algebra.norm E (u₁ : L) = _
        rw [hu₁]
        simpa [T] using hn₁)
      change (θ u₁ : ℂ) = _ at hη₁
      rw [hη₁]
      have hBbar : 2 * IsLocalRing.residue 𝒪[F] B =
          (IsLocalRing.residue 𝒪[F] A)^2 -
            Algebra.trace 𝓀[F] 𝓀[K] (IsLocalRing.residue 𝒪[K] x ^ 2) := by
        obtain ⟨a₂, ha₂, -⟩ := residue_trace hK (x^2)
        have heq : 2 * B = A^2 - a₂ := Subtype.ext (by
          change 2 * (B : F) = (A : F)^2 - (a₂ : F)
          rw [ha₂]
          exact hB)
        have hres := congrArg (IsLocalRing.residue 𝒪[F]) heq
        simpa only [map_mul, map_sub, map_pow, map_ofNat, htA (x^2) ha₂] using hres
      set q := IsLocalRing.residue 𝒪[K] x
      have h2 : (2 : 𝓀[F]) ≠ 0 := h.two_ne_zero hn
      have hdiff : IsLocalRing.residue 𝒪[F] B - (IsLocalRing.residue 𝒪[F] A)^2 / 2 =
          -(Algebra.trace 𝓀[F] 𝓀[K] (q^2)) / 2 := by
        field_simp
        linear_combination hBbar
      unfold xi traceChar phi
      simp only [zero_sub, AddChar.compAddMonoidHom_apply,
        LinearMap.toAddMonoidHom_coe]
      rw [hdiff, htA x hA]
      congr 1
      have hsmul (a : 𝓀[F]) (r : 𝓀[K]) :
          Algebra.trace 𝓀[F] 𝓀[K] (algebraMap 𝓀[F] 𝓀[K] a * r) =
            a * Algebra.trace 𝓀[F] 𝓀[K] r := by
        simp [← Algebra.smul_def, map_smul, smul_eq_mul]
      rw [map_add, hsmul]
      have hrew : (n : 𝓀[K]) * (-(q^2 / 2)) =
          algebraMap 𝓀[F] 𝓀[K] (-(n : 𝓀[F]) * (2 : 𝓀[F])⁻¹) * q^2 := by
        simp only [map_mul, map_neg, map_natCast, map_inv₀, map_ofNat, div_eq_mul_inv]
        ring
      rw [hrew, hsmul]
      ring
    have hval₂ : (θ u₂ : ℂ) = xi lam n b 0 (IsLocalRing.residue 𝒪[K] y) := by
      have hz₄ : algebraMap F E Q * (t : E)^4 ∈ 𝔭[E] 3 := by
        rw [mem_primeZPow, AddValuation.map_mul, normalizedValuation_algebraMap,
          AddValuation.map_pow, h.normalizedValuation_t, nsmul_one]
        exact (by decide : (3 : WithTop ℤ) ≤ 4).trans
          (le_add_of_nonneg_left (nsmul_nonneg (zero_le_normalizedValuation_coe Q) _))
      have hη₂ := hη.map_one_add 0 D _ ((𝔭[E] 3).add_mem hz₄ hz₂)
        (Units.map (Algebra.norm E) u₂) (by
          change Algebra.norm E (u₂ : L) = _
          rw [hu₂]
          simpa [T, add_assoc] using hn₂)
      change (θ u₂ : ℂ) = _ at hη₂
      rw [hη₂]
      simp only [xi, traceChar, phi, map_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, sub_zero, zero_add, AddChar.compAddMonoidHom_apply,
        LinearMap.toAddMonoidHom_coe, htA y hD]
      rw [← map_natCast (algebraMap 𝓀[F] 𝓀[K]) n, ← Algebra.smul_def, map_smul, smul_eq_mul]
    rw [show LocalConstants.normPullback L η = θ from rfl, huProd, Units.val_mul, hval₁, hval₂,
      ← xi_mul (h.two_ne_zero hn)]
    simp

/-- The conductor and leading element of the depth-two character over its original field. -/
theorem IsXib.conductorExponent_base (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n)
    {b : 𝓀[F]} {η : Eˣ →* ℂˣ} (hη : IsXib (residueChar ψ hψ) n b t η) :
    conductorExponent η = 3 ∧ IsLeadingElement (traceLift E ψ) η (leadElt t 2 : E) := by
  have hsm : IsSmooth η := ⟨3, fun _ hu ↦ hη.map_unitFiltration_three hu⟩
  have ha : conductorExponent η ≤ 3 :=
    (conductorExponent_le_iff hsm).2 fun _ hu ↦ hη.map_unitFiltration_three hu
  have hpow : 𝓋[E] ((t : E) ^ 2) = (2 : WithTop ℤ) := by
    rw [AddValuation.map_pow, h.normalizedValuation_t, nsmul_one]
    rfl
  have hc : conductorExponent η = 3 := by
    by_contra hc
    have ha₂ : conductorExponent η ≤ 2 := by omega
    have hlam := residueChar_ne_one ψ hψ
    apply hlam
    ext r
    have hn₀ : (n : 𝓀[F]) ≠ 0 := by
      rw [Ne, ringChar.spec]
      intro hd
      have := Nat.le_of_dvd (by omega : 0 < n) hd
      have := h.lt_ringChar
      omega
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (r / (n : 𝓀[F]))
    obtain ⟨u, hu, hu₂⟩ := exists_unit_one_add_of (Λ := E) (by decide : 0 < 2)
      (x := algebraMap F E (y : F) * (t : E) ^ 2) (by
        rw [AddValuation.map_mul, normalizedValuation_algebraMap, hpow]
        exact le_add_of_nonneg_left (nsmul_nonneg (zero_le_normalizedValuation_coe y) _))
    have hval := hη.map_one_add 0 y 0 (AddSubgroup.zero_mem _) u (by simpa using hu)
    rw [(conductorExponent_le_iff hsm).1 ha₂ u hu₂] at hval
    have hmul : (n : 𝓀[F]) * (r / (n : 𝓀[F])) = r := by
      field_simp
    simpa [phi, hy, hmul] using hval.symm
  refine ⟨hc, fun u hu ↦ ?_⟩
  rw [hc] at hu
  have hu₂ : u ∈ 𝒰[E] 2 := hu
  obtain ⟨a, ha⟩ := exists_eq_mul_integer (b := (u : E) - 1) (pow_ne_zero 2 t.ne_zero) (by
    rw [hpow]
    exact (mem_unitFiltration_of_pos two_pos).1 hu₂)
  obtain ⟨y, d, hd⟩ := h.exists_digit a
  let z := (t : E) ^ 3 * (d : E)
  have hval : (u : E) - 1 = algebraMap F E y * (t : E)^2 + z := by
    rw [ha, hd]
    dsimp [z]
    ring
  have hEq : (η u : ℂ) = residueChar ψ hψ ((n : 𝓀[F]) * IsLocalRing.residue 𝒪[F] y) := by
    simpa [phi] using hη.map_one_add 0 y z (by
      dsimp [z]
      rw [mem_primeZPow, AddValuation.map_mul, AddValuation.map_pow, h.normalizedValuation_t,
        nsmul_one]
      exact le_add_of_nonneg_right (zero_le_normalizedValuation_coe d)) u
      (by simp; linear_combination hval)
  rw [hEq, hval, mul_add, AddChar.map_add_eq_mul]
  have h₁ : (leadElt t 2 : E) * (algebraMap F E y * (t : E)^2) = algebraMap F E y := by
    rw [leadElt_coe, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 t.ne_zero), mul_one]
  have h₂ : (leadElt t 2 : E) * z = (t : E) * d := by
    dsimp [z]
    rw [leadElt_coe, pow_succ _ 2, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 t.ne_zero), one_mul]
  have hzψ : traceLift E ψ ((t : E) * d) = 1 := (h.hasLevel_traceLift hψ).1 _ (by
    rw [mem_primeZPow, AddValuation.map_mul, h.normalizedValuation_t]
    exact le_add_of_nonneg_right (zero_le_normalizedValuation_coe d))
  rw [h₁, h₂, hzψ, mul_one]
  rw [← map_natCast (IsLocalRing.residue 𝒪[F]), ← map_mul, residueChar_residue]
  unfold traceLift
  rw [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, Algebra.trace_algebraMap,
    finrank_eq_of_pow_eq_uniformizer h.normalizedValuation_eq_one h.pow_eq h.adjoin_eq_top]
  simp

/-- **Lemma 4.1(iii)**: `a((ξ_b)_L) = 3`, and `t^{-2}` is a leading element of `(ξ_b)_L`, for `K/F`
unramified and `L = EK`. For `K = F` this is the statement for `ξ_b` itself. -/
theorem IsXib.conductorExponent_normPullback (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n)
    (hodd : Odd n) (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {b : 𝓀[F]} {η : Eˣ →* ℂˣ} (hη : IsXib (residueChar ψ hψ) n b t η) :
    conductorExponent (LocalConstants.normPullback L η) = 3 ∧
      IsLeadingElement (traceLift L ψ) (LocalConstants.normPullback L η)
        (algebraMap E L (leadElt t 2 : E)) := by
  have hKt : IsTame F K := by
    rw [IsTame, hK]
    exact fun hd ↦ CharP.ringChar_ne_one (Nat.dvd_one.1 hd)
  have hEL : IsTame E L := ((isTame_iff_of_tower F E L).1
    (IsTame.of_sup_eq_top h.isTame hKt hL)).2
  obtain ⟨ha, hl⟩ := hη.conductorExponent_base h hn
  have hd : depth η = 2 := by simp [depth, ha]
  have hsm : IsSmooth η := isSmooth_of_conductorExponent_pos (by omega)
  have hlift := hEL.depth_normPullback hsm
  rw [h.ramificationIdx_baseChange hK hL, one_mul, hd] at hlift
  refine ⟨by unfold depth at hlift; omega, ?_⟩
  have hlead := hEL.isLeadingElement_normPullback (show 1 ≤ depth η by omega) hl
  rwa [traceLift_traceLift] at hlead

/-! ### Proposition 4.2(ii) -/

/-- The first digit identifies the quotient by the second principal units with the residue field. -/
private noncomputable def IsKummerSetup.unitQuotEquiv (h : IsKummerSetup n ϖ t) :
    (𝒰[E] 1 ⧸ (𝒰[E] 2).subgroupOf (𝒰[E] 1)) ≃ 𝓀[F] := by
  let f : 𝒰[E] 1 →* Multiplicative 𝓀[F] :=
    MonoidHom.mk' (fun u ↦ Multiplicative.ofAdd (h.unitQuot u)) h.unitQuot_mul
  have hk : (𝒰[E] 2).subgroupOf (𝒰[E] 1) = f.ker := by
    ext u
    change u.val ∈ 𝒰[E] 2 ↔ h.unitQuot u = 0
    refine ⟨h.unitQuot_eq_zero u, fun hu ↦ ?_⟩
    obtain ⟨c, hc⟩ := h.exists_sub_one_eq u.property
    rw [IsKummerSetup.unitQuot, quotRes_eq hc] at hu
    have hr : IsLocalRing.residue 𝒪[E] c = 0 := (RingEquiv.ofBijective _
      h.bijective_residueMap).symm.injective (by simpa using hu)
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation] at hr
    apply (mem_unitFiltration_of_pos two_pos).2
    rw [hc, AddValuation.map_mul, h.normalizedValuation_t]
    exact add_le_add_right hr 1
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (Multiplicative.toAdd a)
    obtain ⟨u, hu, hu₁⟩ := h.exists_unit_one_add x
    exact ⟨⟨u, hu₁⟩, (h.unitQuot_of_eq x ⟨u, hu₁⟩ hu).trans hx⟩
  exact ((QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hs)).toEquiv

private theorem IsKummerSetup.unitQuotEquiv_mk (h : IsKummerSetup n ϖ t) (u : 𝒰[E] 1) :
    h.unitQuotEquiv (QuotientGroup.mk u) = h.unitQuot u := by
  rfl

/-- The formula in the proof of **Proposition 4.2(ii)**: for `K/F` unramified and `L = EK`,
`ε_L((ξ_b)_L) = q_L^{-1/2} ∑_{x ∈ k_K} λ_K(nx²/2 - bx)`. -/
theorem IsXib.tateEpsilon_normPullback (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n)
    (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤) [Fintype 𝓀[K]]
    {b : 𝓀[F]} {η : Eˣ →* ℂˣ} (hη : IsXib (residueChar ψ hψ) n b t η) :
    tateEpsilon (LocalConstants.normPullback L η) (traceLift L ψ) =
      (((Nat.card 𝓀[L] : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) *
        quadSum 𝓀[K] (residueChar ψ hψ) n b := by
  classical
  have hKt : IsTame F K := by
    rw [IsTame, hK]
    exact fun hd ↦ CharP.ringChar_ne_one (Nat.dvd_one.1 hd)
  have hψL : HasLevel (traceLift L ψ) 1 := by
    simpa using (IsTame.of_sup_eq_top h.isTame hKt hL).hasLevel_traceLift hψ
  let θ := LocalConstants.normPullback L η
  let T := Units.map (algebraMap E L : E →* L) t
  let C₀ := leadElt T 2
  have h' := h.baseChange hK hL
  have hT : 𝓋[L] (T : L) = 1 := h'.normalizedValuation_t
  have hC : 𝓋[L] (C₀ : L) = ((-2 : ℤ) : WithTop ℤ) := by
    exact h'.normalizedValuation_leadElt 2
  obtain ⟨ha, hlead⟩ := hη.conductorExponent_normPullback h hn hodd hK hL
  have hl : IsLeadingElement (traceLift L ψ) θ (C₀ : L) := by
    have heq : (C₀ : L) = algebraMap E L (leadElt t 2 : E) := by simp [C₀, T, leadElt_coe]
    rwa [heq]
  have ha' : conductorExponent θ = 3 := ha
  change tateEpsilon θ (traceLift L ψ) = _
  rw [tateEpsilon_eq_unitQuotientSum hψL (by omega) hl, ha']
  have hpow : ((3 : ℕ) : ℝ) / 2 - (((3 + 1 : ℕ) / 2 : ℕ) : ℝ) = -(1 / 2) := by norm_num
  rw [hpow]
  let f (u : Lˣ) := ((θ⁻¹ (C₀ * u) : ℂˣ) : ℂ) * traceLift L ψ (((C₀ * u : Lˣ) : L))
  have hf (u : Lˣ) (hu : u ∈ 𝒰[L] 1) (v : Lˣ) (hv : v ∈ 𝒰[L] 2) : f (u * v) = f u := by
    have hvθ := hl v (by simpa [ha'] using hv)
    have hδ : traceLift L ψ ((C₀ : L) * (((u : L) - 1) * ((v : L) - 1))) = 1 := by
      apply hψL.1
      rw [mem_primeZPow, AddValuation.map_mul, AddValuation.map_mul, hC]
      have hu₁ : (1 : WithTop ℤ) ≤ 𝓋[L] ((u : L) - 1) := (mem_unitFiltration_of_pos one_pos).1 hu
      have hv₂ : (2 : WithTop ℤ) ≤ 𝓋[L] ((v : L) - 1) := (mem_unitFiltration_of_pos two_pos).1 hv
      exact (show (1 : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) + (1 + 2) by decide).trans
        (add_le_add_right (add_le_add hu₁ hv₂) _)
    have harg : (C₀ : L) * ((u : L) * (v : L)) =
        (C₀ : L) * (u : L) + (C₀ : L) * ((v : L) - 1) +
          (C₀ : L) * (((u : L) - 1) * ((v : L) - 1)) := by ring
    dsimp [f]
    simp only [Units.val_mul, harg, AddChar.map_add_eq_mul, hδ, mul_one, ← hvθ,
      map_mul, mul_inv_rev, Units.val_inv_eq_inv_val]
    have hne : (θ v : ℂ) ≠ 0 := (θ v).ne_zero
    field_simp
  let Q := 𝒰[L] 1 ⧸ (𝒰[L] 2).subgroupOf (𝒰[L] 1)
  let e : Q ≃ 𝓀[K] := h'.unitQuotEquiv
  let : Fintype Q := Fintype.ofEquiv 𝓀[K] e.symm
  choose x hx using fun r : 𝓀[K] ↦ IsLocalRing.residue_surjective (R := 𝒪[K]) r
  choose u hu hu₁ using fun r ↦ h'.exists_unit_one_add (x r)
  have hrep (r : 𝓀[K]) : e (QuotientGroup.mk ⟨u r, hu₁ r⟩) = r := by
    rw [show e = h'.unitQuotEquiv from rfl, h'.unitQuotEquiv_mk,
      h'.unitQuot_of_eq (x r) ⟨u r, hu₁ r⟩ (hu r), hx]
  have hsum : unitQuotientSum L 1 2 f =
      ∑ r : 𝓀[K], f (u r) := by
    rw [unitQuotientSum, finsum_eq_sum_of_fintype]
    apply Fintype.sum_equiv e
    intro a
    have hea : a = QuotientGroup.mk (⟨u (e a), hu₁ (e a)⟩ : 𝒰[L] 1) :=
      e.injective (hrep (e a)).symm
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul ((𝒰[L] 2).subgroupOf (𝒰[L] 1))
      (⟨u (e a), hu₁ (e a)⟩ : 𝒰[L] 1)
    change f (a.out : 𝒰[L] 1).val = _
    calc
      _ = f ((QuotientGroup.mk (⟨u (e a), hu₁ (e a)⟩ : 𝒰[L] 1) : Q).out.val) :=
        congrArg (fun q : Q ↦ f q.out.val) hea
      _ = _ := by rw [hv]; exact hf _ (hu₁ (e a)) _ v.property
  change _ * unitQuotientSum L 1 2 f = _
  rw [hsum, quadSum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have hu' : (u r : L) = 1 + algebraMap K L (x r) * (T : L) := hu r
  have hz (j : ℤ) (hj : ¬ (n : ℤ) ∣ j) : Algebra.trace K L ((T : L)^j) = 0 :=
    trace_zpow_eq_zero_of_pow_eq_uniformizer h'.normalizedValuation_eq_one h'.pow_eq
      h'.adjoin_eq_top hj
  have hdvd (j : ℕ) (hj : 0 < j) (hjn : j < n) : ¬ (n : ℤ) ∣ -(j : ℤ) := by
    rw [dvd_neg]
    intro hd
    have hd' : n ∣ j := by exact_mod_cast hd
    exact (not_le_of_gt hjn) (Nat.le_of_dvd hj hd')
  have harg : (C₀ : L) * (u r : L) =
      (T : L)^(-2 : ℤ) + algebraMap K L (x r) * (T : L)^(-1 : ℤ) := by
    rw [leadElt_coe, hu']
    simp only [zpow_neg, zpow_ofNat]
    field_simp [T.ne_zero]
  have hψarg : traceLift L ψ ((C₀ : L) * (u r : L)) = 1 := by
    rw [← traceLift_traceLift (E := K), harg]
    change traceLift K ψ (Algebra.trace K L _) = 1
    have hz₂ : Algebra.trace K L ((T : L)^(-2 : ℤ)) = 0 :=
      hz _ (hdvd 2 (by decide) (by omega))
    have hz₁ : Algebra.trace K L ((T : L)^(-1 : ℤ)) = 0 :=
      hz _ (hdvd 1 (by decide) (by omega))
    rw [map_add, hz₂, ← Algebra.smul_def, map_smul, hz₁, smul_zero, add_zero,
      AddChar.map_zero_eq_one]
  obtain ⟨hθT, -, hθu⟩ := hη.normPullback h hn hodd hK hL
  have hθC : θ C₀ = 1 := by simp [C₀, leadElt, θ, T, hθT]
  have hθval : (θ (u r) : ℂ) = xi (residueChar ψ hψ) n b r 0 := by
    simpa [hx r] using hθu (x r) 0 0 (AddSubgroup.zero_mem _) (u r) (by simpa [T] using hu')
  dsimp [f]
  rw [hψarg, mul_one, map_mul, hθC, one_mul, Units.val_inv_eq_inv_val, hθval]
  unfold xi phi
  rw [← AddChar.map_neg_eq_inv]
  congr 1
  ring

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

/-- A two digit character is trivial on the multiplicative group of the base field. -/
theorem IsXib.apply_algebraMap (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n)
    {lam : AddChar 𝓀[F] ℂ} {b : 𝓀[F]} {η : Eˣ →* ℂˣ} (hη : IsXib lam n b t η) (x : Fˣ) :
    η (Units.map (algebraMap F E : F →* E) x) = 1 := by
  have hϖ0 : ϖ ≠ 0 := (𝓋[F]).ne_top_iff.mp (h.normalizedValuation_eq_one ▸ WithTop.coe_ne_top)
  have hc := card_residueField_eq_of_pow_eq_uniformizer h.normalizedValuation_eq_one h.pow_eq
    h.adjoin_eq_top
  have he := ramificationIdx_eq_of_pow_eq_uniformizer h.normalizedValuation_eq_one h.pow_eq
    h.adjoin_eq_top
  obtain ⟨θ, -, huniq⟩ := existsUnique_character_extension (K := F) (ϖ := Units.mk0 ϖ hϖ0)
    h.normalizedValuation_eq_one 1 1 1
  have h₁ : (1 : Fˣ →* ℂˣ) = θ := huniq 1 ⟨by simp, by simp, by simp⟩
  have h₂ : η.comp (Units.map (algebraMap F E : F →* E)) = θ := by
    refine huniq _ ⟨?_, fun ζ ↦ ?_, fun u ↦ ?_⟩
    · have ht : Units.map (algebraMap F E : F →* E) (Units.mk0 ϖ hϖ0) = t ^ n :=
        Units.ext (by simp [h.pow_eq])
      simp [ht, hη.map_t]
    · have hmem : (Units.map (algebraMap F E : F →* E) (ζ : Fˣ)) ^ (Nat.card 𝓀[E] - 1) = 1 := by
        rw [hc, ← map_pow, (mem_rootsOfUnity ..).1 ζ.property, map_one]
      exact hη.map_teichmuller ⟨_, (mem_rootsOfUnity ..).2 hmem⟩
    · change η (Units.map (algebraMap F E : F →* E) u.val) = 1
      apply hη.map_unitFiltration_three
      refine (mem_unitFiltration_of_pos (by decide : 0 < 3)).2 ?_
      have hu := (mem_unitFiltration_of_pos one_pos).1 u.property
      change (((3 : ℕ) : ℤ) : WithTop ℤ) ≤ 𝓋[E] (algebraMap F E (u.val : F) - 1)
      rw [← map_one (algebraMap F E), ← map_sub, normalizedValuation_algebraMap, he]
      exact (show (((3 : ℕ) : ℤ) : WithTop ℤ) ≤ n • (1 : WithTop ℤ) from
        by rw [nsmul_one]; exact_mod_cast hn).trans (nsmul_le_nsmul_right hu n)
  exact DFunLike.congr_fun (h₂.trans h₁.symm) x

/-- The ratio of opposite two digit characters is the depth-one character with parameter `2 * b`. -/
theorem IsXib.isMu_div (h : IsKummerSetup n ϖ t)
    {lam : AddChar 𝓀[F] ℂ} {b : 𝓀[F]} {η η' : Eˣ →* ℂˣ}
    (hη : IsXib lam n b t η) (hη' : IsXib lam n (-b) t η') :
    IsMu lam (2 * b) t (η * η'⁻¹) := by
  have hvalue (x y : 𝒪[F]) {z : E} (hz : z ∈ 𝔭[E] 3) (u : Eˣ)
      (hu : (u : E) = 1 + algebraMap F E x * t + algebraMap F E y * (t : E) ^ 2 + z) :
      ((η * η'⁻¹) u : ℂ) = lam (2 * b * IsLocalRing.residue 𝒪[F] x) := by
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      hη.map_one_add x y z hz u hu, hη'.map_one_add x y z hz u hu,
      ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
    congr 1
    unfold phi
    ring
  refine ⟨by simp [hη.map_t, hη'.map_t], fun ζ ↦ by simp [hη.map_teichmuller ζ,
    hη'.map_teichmuller ζ], fun u hu ↦ ?_, fun x u hu ↦ ?_⟩
  · have hv : 𝓋[E] ((t : E)^2) = (2 : WithTop ℤ) := by
      rw [AddValuation.map_pow, h.normalizedValuation_t, nsmul_one]
      rfl
    obtain ⟨c, hc⟩ := exists_eq_mul_integer (b := (u : E) - 1) (pow_ne_zero 2 t.ne_zero) (by
      rw [hv]
      exact (mem_unitFiltration_of_pos two_pos).1 hu)
    obtain ⟨y, d, hd⟩ := h.exists_digit c
    have hz : (t : E)^3 * (d : E) ∈ 𝔭[E] 3 := by
      rw [mem_primeZPow, AddValuation.map_mul, AddValuation.map_pow, h.normalizedValuation_t,
        nsmul_one]
      exact le_add_of_nonneg_right (zero_le_normalizedValuation_coe d)
    apply Units.ext
    simpa using hvalue 0 y hz u (by rw [hd] at hc; simp; linear_combination hc)
  · exact hvalue x 0 (AddSubgroup.zero_mem _) u (by simpa using hu)

/-! ### Proposition 4.3 -/

/-- The ramification indices and the minimal polynomial in the separating compositum. -/
private theorem IsSeparatingTwist.compositum_data {k : ℕ} (hk : 1 ≤ k)
    (h : IsKummerSetup (2 * k + 1) ϖ t)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {v w : 𝒪[F]ˣ} {ϖK : K} {χ : Kˣ →* ℂˣ} (hχ : IsSeparatingTwist ψ ϖ k v w ϖK χ) :
    IsTame F L ∧ ramificationIdx E L = k ∧ ramificationIdx K L = 2 * k + 1 ∧
      minpoly E (algebraMap K L ϖK) =
        X ^ k - C (algebraMap F E ((v : 𝒪[F]) : F) * (t : E) ^ (2 * k + 1)) ∧
      IntermediateField.adjoin E {algebraMap K L ϖK} = ⊤ := by
  have hv : 𝓋[F] (((v : 𝒪[F]) : F)) = 0 := integer_isUnit_iff.mp (v.isUnit)
  have hvϖ : 𝓋[F] (((v : 𝒪[F]) : F) * ϖ) = 1 := by
    rw [AddValuation.map_mul, hv, h.normalizedValuation_eq_one, zero_add]
  have hKF := ramificationIdx_eq_of_pow_eq_uniformizer hvϖ hχ.pow_eq hχ.adjoin_eq_top
  have hEF := ramificationIdx_eq_of_pow_eq_uniformizer h.normalizedValuation_eq_one h.pow_eq
    h.adjoin_eq_top
  have hgen : IntermediateField.adjoin E {algebraMap K L ϖK} = ⊤ :=
    adjoin_singleton_eq_top_of_sup ϖK hχ.adjoin_eq_top (sup_comm _ _ |>.trans hL)
  let p : E[X] := X ^ k - C (algebraMap F E ((v : 𝒪[F]) : F) * (t : E) ^ (2 * k + 1))
  have hp : p.Monic := monic_X_pow_sub_C _ (by omega)
  have hdvd : minpoly E (algebraMap K L ϖK) ∣ p := by
    apply minpoly.dvd
    simp only [p, map_sub, map_pow, aeval_X, aeval_C, map_mul, ← map_pow (algebraMap K L),
      hχ.pow_eq, ← IsScalarTower.algebraMap_apply F K L, h.pow_eq,
      ← IsScalarTower.algebraMap_apply F E L, sub_self]
  have hmin : (minpoly E (algebraMap K L ϖK)).natDegree = Module.finrank E L := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite E (algebraMap K L ϖK)),
      hgen, IntermediateField.finrank_top']
  have hpdeg : p.natDegree = k := natDegree_X_pow_sub_C _
  have hrank : Module.finrank E L ≤ k := by
    rw [← hmin, ← hpdeg]
    exact Polynomial.natDegree_le_of_dvd hdvd hp.ne_zero
  have heq : (2 * k + 1) * ramificationIdx E L = k * ramificationIdx K L := by
    rw [← hEF, ← hKF, ramificationIdx_mul_ramificationIdx, ramificationIdx_mul_ramificationIdx]
  have hco : k.Coprime (2 * k + 1) := by
    rw [add_comm, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right k
  have hke : k ∣ ramificationIdx E L := hco.dvd_of_dvd_mul_left (heq ▸ dvd_mul_right k _)
  have heL : ramificationIdx E L = k := le_antisymm
    (ramificationIdx_le_finrank.trans hrank) (Nat.le_of_dvd (ramificationIdx_pos E L) hke)
  have hkL : ramificationIdx K L = 2 * k + 1 := by
    rw [heL, mul_comm (2 * k + 1)] at heq
    exact (Nat.eq_of_mul_eq_mul_left hk heq).symm
  have hKt : IsTame F K := by
    rw [IsTame, hKF]
    intro hd
    have := Nat.le_of_dvd hk hd
    have := h.lt_ringChar
    omega
  refine ⟨IsTame.of_sup_eq_top h.isTame hKt hL, heL, hkL, ?_, hgen⟩
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (IsIntegral.of_finite _ _)) hp hdvd
  rw [hpdeg, hmin, ← heL]
  exact ramificationIdx_le_finrank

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
  obtain ⟨hFL, heL, hkL, hmin, hgen⟩ := hχ.compositum_data hk h hL
  have hEL := ((isTame_iff_of_tower F E L).1 hFL).2
  have hKL := ((isTame_iff_of_tower F K L).1 hFL).2
  have hψL : HasLevel (traceLift L ψ) 1 := by simpa using hFL.hasLevel_traceLift hψ
  have hν (b : 𝓀[F]) (ν : Eˣ →* ℂˣ) (hν : IsXib (residueChar ψ hψ) (2 * k + 1) b t ν) :
      conductorExponent (normPullback L ν) = 2 * k + 1 ∧
      IsLeadingElement (traceLift L ψ) (normPullback L ν) (algebraMap E L (leadElt t 2 : E)) := by
    obtain ⟨ha, hl⟩ := hν.conductorExponent_base h (by omega)
    have hd : depth ν = 2 := by simp [depth, ha]
    have hdep := hEL.depth_normPullback (θ := ν) (isSmooth_of_conductorExponent_pos (by omega))
    rw [heL, hd] at hdep
    have hl' := hEL.isLeadingElement_normPullback (show 1 ≤ depth ν by omega) hl
    rw [traceLift_traceLift] at hl'
    exact ⟨by unfold depth at hdep; omega, hl'⟩
  obtain ⟨ha, haLead⟩ := hν b η hη
  obtain ⟨ha', ha'Lead⟩ := hν (-b) η' hη'
  have hχa : conductorExponent χ = 2 := by
    have := hχ.depth_eq
    unfold depth at this
    omega
  have hdep := hKL.depth_normPullback (θ := χ) (isSmooth_of_conductorExponent_pos (by omega))
  rw [hkL, hχ.depth_eq, mul_one] at hdep
  have hχL : conductorExponent (normPullback L χ) = 2 * k + 1 + 1 := by
    unfold depth at hdep
    omega
  have hlχ := hKL.isLeadingElement_normPullback
    (by rw [hχ.depth_eq]) hχ.isLeadingElement
  rw [traceLift_traceLift] at hlχ
  have hc (ν : Eˣ →* ℂˣ) (haν : conductorExponent (normPullback L ν) = 2 * k + 1) :
      conductorExponent (normPullback L ν * normPullback L χ) = 2 * k + 1 + 1 := by
    rw [conductorExponent_mul_of_ne (isSmooth_of_conductorExponent_pos (by omega))
      (isSmooth_of_conductorExponent_pos (by omega)) (by omega), haν, hχL]
    omega
  refine ⟨hc η ha, hc η' ha', ?_⟩
  let c := algebraMap K L (algebraMap F K ((w : 𝒪[F]) : F) * ϖK⁻¹)
  let d := algebraMap E L (leadElt t 2 : E)
  have hcv := hlχ.normalizedValuation_eq hψL (by omega)
  have hdv := ha'Lead.normalizedValuation_eq hψL (by omega)
  change 𝓋[L] c = _ at hcv
  change 𝓋[L] d = _ at hdv
  have hlt : 𝓋[L] c < 𝓋[L] ((c + d) - c) := by
    rw [add_sub_cancel_left, hcv, hdv, hχL, ha', WithTop.coe_lt_coe]
    push_cast
    omega
  have hC0 : c + d ≠ 0 := by
    intro h0
    have hv := (𝓋[L]).map_eq_of_lt_sub hlt
    rw [h0, AddValuation.map_zero, hcv] at hv
    exact WithTop.top_ne_coe hv
  let C₀ := Units.mk0 (c + d) hC0
  have hl : IsLeadingElement (traceLift L ψ) (normPullback L η' * normPullback L χ) C₀ := by
    intro u hu
    rw [hc η' ha'] at hu
    have huχ : u ∈ 𝒰[L] ((conductorExponent (normPullback L χ) + 1) / 2) := by
      simpa [hχL] using hu
    have huη : u ∈ 𝒰[L] ((conductorExponent (normPullback L η') + 1) / 2) :=
      unitFiltration_antitone _ (by rw [ha']; omega) hu
    rw [MonoidHom.mul_apply, Units.val_mul, ha'Lead u huη, hlχ u huχ]
    change _ = traceLift L ψ ((c + d) * ((u : L) - 1))
    rw [add_comm c d, add_mul, AddChar.map_add_eq_mul]
  let μ := η * η'⁻¹
  let β := normPullback L μ
  have hμ : IsMu (residueChar ψ hψ) (2 * b) t μ := hη.isMu_div h hη'
  have hβtriv (u : Lˣ) (hu : u ∈ 𝒰[L] (k + 1)) : β u = 1 := by
    change μ (Units.map (Algebra.norm E) u) = 1
    apply hμ.map_unitFiltration_two
    have hmap := map_norm_unitFiltration_le E L (k + 1) (SetLike.mem_coe.mpr
      (Subgroup.mem_map.mpr ⟨u, hu, rfl⟩))
    rw [heL] at hmap
    apply unitFiltration_antitone _ _ hmap
    have hkq : (0 : ℚ) < k := by exact_mod_cast hk
    apply Nat.succ_le_of_lt
    apply Nat.lt_ceil.mpr
    rw [Nat.cast_one, lt_div_iff₀ hkq, one_mul]
    push_cast
    linarith
  have hβsm : IsSmooth β := ⟨k + 1, hβtriv⟩
  have hβa : conductorExponent β ≤ k + 1 := (conductorExponent_le_iff hβsm).2 hβtriv
  have hβhalf : conductorExponent β ≤
      conductorExponent (normPullback L η' * normPullback L χ) / 2 := by rw [hc η' ha']; omega
  have hrew : normPullback L η * normPullback L χ =
      (normPullback L η' * normPullback L χ) * β := by
    apply MonoidHom.ext
    intro u
    change η (Units.map (Algebra.norm E) u) * normPullback L χ u =
      η' (Units.map (Algebra.norm E) u) * normPullback L χ u *
        (η (Units.map (Algebra.norm E) u) * (η' (Units.map (Algebra.norm E) u))⁻¹)
    generalize η (Units.map (Algebra.norm E) u) = a
    generalize η' (Units.map (Algebra.norm E) u) = b'
    generalize normPullback L χ u = z
    calc a * z = a * z * (b' * b'⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = b' * z * (a * b'⁻¹) := by ac_rfl
  rw [hrew, tateEpsilon_mul_of_le_half hψL (by rw [hc η' ha']; omega) hl hβsm hβhalf,
    mul_div_cancel_right₀ _ (tateEpsilon_ne_zero
      (isSmooth_of_conductorExponent_pos (by rw [hc η' ha']; omega)) hψL)]
  let vF : Fˣ := Units.map (algebraMap 𝒪[F] F : 𝒪[F] →* F) v
  let wF : Fˣ := Units.map (algebraMap 𝒪[F] F : 𝒪[F] →* F) w
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    simpa [h0] using h.normalizedValuation_eq_one
  let ϖF := Units.mk0 ϖ hϖ0
  let a : 𝒪[F] := -((-1 : 𝒪[F]) ^ k * (v : 𝒪[F]) * ((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) ^ k)
  obtain ⟨u, hu, -⟩ := h.exists_unit_one_add a
  let uF := wF ^ k * (((-1 : Fˣ) ^ (k + 1)) * (vF * ϖF))⁻¹
  have hnorm : Units.map (Algebra.norm E) C₀ =
      Units.map (algebraMap F E : F →* E) uF * u := by
    apply Units.ext
    have hwF : algebraMap F E (wF : F) ≠ 0 := (_root_.map_ne_zero _).2 wF.ne_zero
    have hvF : algebraMap F E (vF : F) ≠ 0 := (_root_.map_ne_zero _).2 vF.ne_zero
    change Algebra.norm E (c + d) = _
    rw [show c = algebraMap E L (algebraMap F E (wF : F)) * (algebraMap K L ϖK)⁻¹ by
      dsimp [c, wF]; rw [map_mul, map_inv₀, ← IsScalarTower.algebraMap_apply F K L,
        ← IsScalarTower.algebraMap_apply F E L]; rfl,
      show d = algebraMap E L ((t : E)^2)⁻¹ by dsimp [d]; rw [leadElt_coe],
      norm_leadingElement hk hvF hwF t.ne_zero hmin hgen, Units.val_mul, hu]
    dsimp [uF, vF, wF, ϖF, a]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_neg,
      Units.val_one, Units.val_mk0, Units.coe_map, MonoidHom.coe_ofClass, map_mul, map_inv₀,
      map_pow, map_neg, map_one, ← h.pow_eq]
    have hwInv : algebraMap F E (((↑(w⁻¹) : 𝒪[F]) : F)) =
        (algebraMap F E (((w : 𝒪[F]) : F)))⁻¹ := by
      exact map_units_inv ((algebraMap F E).comp (algebraMap 𝒪[F] F)) w
    have coeInt (a : 𝒪[F]) : algebraMap 𝒪[F] F a = (a : F) := rfl
    simp only [coeInt, hwInv, inv_pow]
    ring
  have hμF : μ (Units.map (algebraMap F E : F →* E) uF) = 1 := by
    have hnn : 3 ≤ 2 * k + 1 := by omega
    simp [μ, hη.apply_algebraMap h hnn uF, hη'.apply_algebraMap h hnn uF]
  change ((μ (Units.map (Algebra.norm E) C₀))⁻¹ : ℂˣ).val = _
  rw [hnorm, map_mul, hμF, one_mul, Units.val_inv_eq_inv_val, hμ.map_one_add_mul a u hu,
    ← AddChar.map_neg_eq_inv]
  unfold sepQuotient
  congr 1
  have hwbar : IsLocalRing.residue 𝒪[F] (((w⁻¹ : 𝒪[F]ˣ) : 𝒪[F])) =
      (IsLocalRing.residue 𝒪[F] (w : 𝒪[F]))⁻¹ :=
    map_units_inv (IsLocalRing.residue 𝒪[F]) w
  simp only [a, map_neg, map_mul, map_pow, map_one, hwbar, inv_pow]
  ring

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
