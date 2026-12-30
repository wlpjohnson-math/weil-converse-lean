module

public import WeilConverse.DepthBounded.DepthTwoPairs

import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Topology.Algebra.Valued.NormedValued

/-! # Tame totally ramified extensions and depth-one characters

A tame totally ramified extension `K/F` of degree `k` is `F(ϖ_K)` with `ϖ_K ^ k = vϖ` for a unit
`v` of `F`, and a character of `K^×` of depth one has a leading element `wϖ_K⁻¹` for a unit `w` of
`F` (the remark after Proposition 4.3 of the depth-bounded paper).
-/

@[expose] public section

set_option autoImplicit false

open ValuativeRel LocalConstants Polynomial

namespace WeilConverse.DepthBounded

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Every element of `U_F^1` is an `n`-th power if `p ∤ n` (Hensel's lemma). -/
theorem exists_pow_eq_of_mem_unitFiltration_one {n : ℕ} (hn : ¬ ringChar 𝓀[F] ∣ n) (u : Fˣ)
    (hu : u ∈ 𝒰[F] 1) : ∃ s : F, 𝓋[F] s = 0 ∧ s ^ n = u := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero _)
  set a : 𝒪[F] := ⟨(u : F), zero_le_normalizedValuation_iff.1 (by rw [hu.1])⟩ with ha
  have hres : IsLocalRing.residue 𝒪[F] a = 1 := by
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪[F]), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation]
    exact hu.2
  have h1 : (Polynomial.X ^ n - Polynomial.C a : Polynomial 𝒪[F]).eval 1 ∈ 𝓂[F] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [hres]
  have h2 : IsUnit (Ideal.Quotient.mk 𝓂[F]
      ((Polynomial.X ^ n - Polynomial.C a : Polynomial 𝒪[F]).derivative.eval 1)) := by
    change IsUnit (IsLocalRing.residue 𝒪[F] _)
    rw [isUnit_iff_ne_zero]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one, map_natCast, Polynomial.eval_natCast]
    exact fun h ↦ hn ((ringChar.spec _ _).1 h)
  obtain ⟨s, hs, hs1⟩ := HenselianRing.is_henselian (I := 𝓂[F]) _
    (Polynomial.monic_X_pow_sub_C a hn0) 1 h1 h2
  have hs' : s ^ n = a := by simpa [sub_eq_zero] using hs
  refine ⟨s, ?_, by simpa [ha] using congr_arg Subtype.val hs'⟩
  rw [mem_maximalIdeal_iff_normalizedValuation, AddSubgroupClass.coe_sub,
    OneMemClass.coe_one] at hs1
  have hlt : 𝓋[F] (1 : F) < 𝓋[F] ((s : F) - 1) := by
    rw [AddValuation.map_one]
    exact lt_of_lt_of_le (by decide) hs1
  rw [(𝓋[F]).map_eq_of_lt_sub hlt, AddValuation.map_one]

/-- The valuation of the inverse of a unit is zero. -/
theorem normalizedValuation_inv_of_eq_zero' {b : F} (hb : 𝓋[F] b = 0) : 𝓋[F] b⁻¹ = 0 := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  have h := (𝓋[F]).map_mul b b⁻¹
  rw [mul_inv_cancel₀ hb0, AddValuation.map_one, hb, zero_add] at h
  exact h.symm

/-- If `a` and `b` are units congruent modulo `𝔭`, then `a / b ∈ U^1`. -/
theorem div_mem_unitFiltration_one {a b : F} (ha : 𝓋[F] a = 0) (hb : 𝓋[F] b = 0)
    (h : 1 ≤ 𝓋[F] (a - b)) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    Units.mk0 (a / b) (div_ne_zero ha0 hb0) ∈ 𝒰[F] 1 := by
  refine (mem_unitFiltration_of_pos (v := 𝓋[F]) (m := 1) Nat.one_pos).2 ?_
  rw [Units.val_mk0,
    show a / b - 1 = (a - b) * b⁻¹ by field_simp, AddValuation.map_mul,
    normalizedValuation_inv_of_eq_zero' hb, add_zero]
  exact_mod_cast h

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]

/-- If the residue fields agree, every unit of `K` is congruent modulo `𝔭_K` to a unit of `F`. -/
theorem exists_unit_sub_mem (hsurj : Function.Surjective (algebraMap 𝓀[F] 𝓀[K])) {x : K}
    (hx : 𝓋[K] x = 0) : ∃ u : 𝒪[F]ˣ, 1 ≤ 𝓋[K] (x - algebraMap F K ((u : 𝒪[F]) : F)) := by
  let x' : 𝒪[K] := ⟨x, zero_le_normalizedValuation_iff.1 hx.ge⟩
  obtain ⟨r, hr⟩ := hsurj (IsLocalRing.residue 𝒪[K] x')
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  have hxu : IsUnit x' := integer_isUnit_iff.2 hx
  have hau : IsUnit a := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit] at hxu ⊢
    intro h0
    rw [h0, map_zero] at hr
    exact hxu hr.symm
  refine ⟨hau.unit, ?_⟩
  have hres : IsLocalRing.residue 𝒪[K] (x' - algebraMap 𝒪[F] 𝒪[K] a) = 0 := by
    rw [map_sub, ← hr, sub_eq_zero]
    rfl
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation] at hres
  simpa using hres

/-- **Kummer form of a depth-one twist.** Let `K/F` be totally ramified of degree `k < p`, and
`χ` a character of `K^×` of depth one. Then `K = F(ϖ_K)` with `ϖ_K ^ k = vϖ`, and `wϖ_K⁻¹` is a
leading element of `χ`, for units `v, w` of `F`. -/
theorem exists_isSeparatingTwist_of_ramificationIdx_eq {ψ : AddChar F ℂ} (hψ : HasLevel ψ 1)
    {k : ℕ} (hk : 1 ≤ k) (hkp : k < ringChar 𝓀[F]) {ϖ : F} (hϖ : 𝓋[F] ϖ = 1)
    (hdeg : Module.finrank F K = k) (he : ramificationIdx F K = k) {χ : Kˣ →* ℂˣ}
    (hχ : depth χ = 1) : ∃ (v w : 𝒪[F]ˣ) (ϖK : K), IsSeparatingTwist ψ ϖ k v w ϖK χ := by
  have htame : IsTame F K := fun hd ↦ by
    rw [he] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hψK : HasLevel (traceLift K ψ) 1 := by simpa using htame.hasLevel_traceLift hψ
  have hpk : ¬ ringChar 𝓀[K] ∣ k := by
    rw [← (Algebra.ringChar_eq 𝓀[F] 𝓀[K])]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  -- the residue fields agree
  have hsurj : Function.Surjective (algebraMap 𝓀[F] 𝓀[K]) := by
    obtain ⟨f, hcard, hf⟩ := exists_card_residueField_eq_pow F K
    rw [he, hdeg] at hf
    have hf1 : f = 1 := by
      have : k * f = k * 1 := by rw [hf, mul_one]
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    rw [hf1, pow_one] at hcard
    exact ((algebraMap 𝓀[F] 𝓀[K]).injective.bijective_of_nat_card_le hcard.le).2
  -- a uniformizer `πK` with `πK ^ k = ϖ x`, `x` a unit
  obtain ⟨πK, hπK⟩ := exists_normalizedValuation_eq K 1
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    simp at hϖ
  have hϖK : 𝓋[K] (algebraMap F K ϖ) = (k : ℤ) := by
    rw [normalizedValuation_algebraMap, hϖ, he, nsmul_one]
    rfl
  have hϖK0 : algebraMap F K ϖ ≠ 0 := (_root_.map_ne_zero _).2 hϖ0
  set x : K := (πK : K) ^ k / algebraMap F K ϖ with hx_def
  have hx0 : x ≠ 0 := div_ne_zero (pow_ne_zero _ πK.ne_zero) hϖK0
  have hxv : 𝓋[K] x = 0 := by
    have h1 : 𝓋[K] (x * algebraMap F K ϖ) = 𝓋[K] ((πK : K) ^ k) := by
      rw [hx_def, div_mul_cancel₀ _ hϖK0]
    rw [AddValuation.map_mul, AddValuation.map_pow, hπK, hϖK] at h1
    obtain ⟨m, hm⟩ := exists_normalizedValuation_coe hx0
    rw [hm, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_inj, nsmul_one] at h1
    rw [hm, show m = 0 by omega]
    rfl
  obtain ⟨v, hv⟩ := exists_unit_sub_mem hsurj hxv
  set v' : K := algebraMap F K ((v : 𝒪[F]) : F) with hv'_def
  have hvF : 𝓋[F] ((v : 𝒪[F]) : F) = 0 := integer_isUnit_iff.1 v.isUnit
  have hv'v : 𝓋[K] v' = 0 := by
    rw [hv'_def, normalizedValuation_algebraMap, hvF, smul_zero]
  have hv'0 : v' ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hv'v
    exact WithTop.top_ne_zero hv'v
  -- `x / v ∈ U^1` has a `k`-th root `s`
  obtain ⟨s, hsv, hs⟩ := exists_pow_eq_of_mem_unitFiltration_one hpk _
    (div_mem_unitFiltration_one hxv hv'v hv hx0 hv'0)
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hsv
  set ϖK : K := πK / s with hϖK_def
  have hpow : ϖK ^ k = algebraMap F K (((v : 𝒪[F]) : F) * ϖ) := by
    rw [hϖK_def, div_pow, hs, Units.val_mk0, map_mul, ← hv'_def, hx_def]
    field_simp
  have hϖKv : 𝓋[K] ϖK = 1 := by
    have h1 : 𝓋[K] (ϖK * s) = 𝓋[K] (πK : K) := by rw [hϖK_def, div_mul_cancel₀ _ hs0]
    rwa [AddValuation.map_mul, hsv, add_zero, hπK] at h1
  have hϖK0 : ϖK ≠ 0 := div_ne_zero πK.ne_zero hs0
  -- `K = F(ϖ_K)`, from the Eisenstein polynomial `X ^ k - vϖ`
  have hvϖ : 𝓋[F] (((v : 𝒪[F]) : F) * ϖ) = 1 := by
    rw [AddValuation.map_mul, hvF, hϖ, zero_add]
  have hirr := irreducible_X_pow_sub_C_of_normalizedValuation_eq_one (by omega : k ≠ 0) hvϖ
  have hint : IsIntegral F ϖK := Algebra.IsIntegral.isIntegral _
  have hmin : X ^ k - C (((v : 𝒪[F]) : F) * ϖ) = minpoly F ϖK :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [hpow]) (monic_X_pow_sub_C _ (by omega))
  have hadj : IntermediateField.adjoin F {ϖK} = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    rw [IntermediateField.finrank_top', IntermediateField.adjoin.finrank hint, ← hmin,
      natDegree_X_pow_sub_C, hdeg]
  -- the leading element
  have hcond : conductorExponent χ = 2 := by
    unfold depth at hχ
    omega
  obtain ⟨c, hc⟩ := exists_isLeadingElement hψK (by omega : 2 ≤ conductorExponent χ)
  have hcv : 𝓋[K] (c : K) = ((1 : ℤ) - 2 : ℤ) := by
    rw [hc.normalizedValuation_eq hψK (by omega), hcond]
    rfl
  have hz0 : (c : K) * ϖK ≠ 0 := mul_ne_zero c.ne_zero hϖK0
  have hzv : 𝓋[K] ((c : K) * ϖK) = 0 := by
    rw [AddValuation.map_mul, hcv, hϖKv]
    rfl
  obtain ⟨w, hw⟩ := exists_unit_sub_mem hsurj hzv
  set w' : K := algebraMap F K ((w : 𝒪[F]) : F) with hw'_def
  have hw'v : 𝓋[K] w' = 0 := by
    rw [hw'_def, normalizedValuation_algebraMap, integer_isUnit_iff.1 w.isUnit, smul_zero]
  have hw'0 : w' ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hw'v
    exact WithTop.top_ne_zero hw'v
  have hsub : 1 ≤ 𝓋[K] (w' - (c : K) * ϖK) := by
    rw [AddValuation.map_sub_swap]
    exact hw
  have hmem := div_mem_unitFiltration_one hw'v hzv hsub hw'0 hz0
  have hlead : IsLeadingElement (traceLift K ψ) χ (w' * ϖK⁻¹) := by
    have h := (hc.isLeadingElement_iff hψK (by omega) (Units.mk0 (w' * ϖK⁻¹)
      (mul_ne_zero hw'0 (inv_ne_zero hϖK0)))).2 (by
        rw [hcond]
        convert hmem using 1
        ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        field_simp)
    simpa using h
  exact ⟨v, w, ϖK, hpow, hadj, hχ, hlead⟩

end WeilConverse.DepthBounded
