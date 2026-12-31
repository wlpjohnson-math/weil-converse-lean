module

public import WeilConverse.Shared.WeilGroup

/-! # Reciprocity, the conductor formula, and Weil local constants

These packages record the classical inputs used in the depth-bounded paper. Its statements
use the existing character-level local constants from `LocalConstants` through `tate`.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory ValuativeRel LocalConstants

namespace WeilConverse.Shared

universe u

variable {W : WeilGroupData.{u}} {F K : LocalField.{u}}

/-- The Hausdorff abelianization used in Tate, *Number theoretic background*, §1.1.
The commutator lies in inertia, which is closed and has its Krull topology in both the
Weil and Galois topologies. Its closure can therefore be taken in the induced topology. -/
abbrev WeilAbelianization (W : WeilGroupData.{u}) (F : LocalField.{u}) :=
  TopologicalAbelianization (W.group F)

/-- The quotient homomorphism to the Hausdorff abelianization of `W_F`, §2.2. -/
noncomputable def weilAbelianize (W : WeilGroupData.{u}) (F : LocalField.{u}) :
    W.group F →* WeilAbelianization W F :=
  QuotientGroup.mk' _

/-- Transfer `W_F → W_Kᵃᵇ`, used in Proposition 2.2(ii). This is Mathlib's transfer to the subgroup
which is the image of `W_K` under inclusion. -/
noncomputable def weilTransfer (W : WeilGroupData.{u}) (F K : LocalField.{u}) [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] :
    W.group F →* WeilAbelianization W K := by
  letI : (W.inclusion F K).range.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (W.inclusionIndex F K ▸ Module.finrank_pos.ne')
  exact MonoidHom.transfer ((weilAbelianize W K).comp
    (MonoidHom.ofInjective (W.inclusionInjective F K)).symm.toMonoidHom)

/-- Local reciprocity, as in John Tate, *Number theoretic background* (1979), (1.1),
conditions (W₂) and (W₃), (1.2.2) and (1.4.1),
and Jean-Pierre Serre, *Local Fields*, Ch. XV, §2, Theorem 2 and the following remark, together
with Hasse–Arf (Ch. IV, §3 and Ch. V, §7). See Proposition 2.2(i)–(iv) of the depth-bounded paper.
The parameter `geometric` records whether a uniformizer acts on the residue field of the
algebraic closure by inverse Frobenius, via `WeilGroupData.frobeniusAction`. Tate's map gives
`geometric = true`. Composing with inversion gives `geometric = false`. -/
structure Reciprocity (W : WeilGroupData.{u}) (geometric : Bool) where
  /-- The local reciprocity isomorphism `Fˣ ≃ W_Fᵃᵇ`. -/
  art : ∀ F : LocalField.{u}, Fˣ ≃* WeilAbelianization W F
  /-- A uniformizer has degree `-1` with Tate's normalization and `1` with its inverse
  (Tate, *Number theoretic background* (1979), (1.4.1)). -/
  uniformizer : ∀ (F : LocalField.{u}) (π : Fˣ) (g : W.group F),
    𝓋[F] (π : F) = 1 → weilAbelianize W F g = art F π →
    W.frobeniusDegree F g = Multiplicative.ofAdd (if geometric then -1 else 1)
  /-- Proposition 2.2(i): inclusion of Weil groups on abelianizations corresponds to norm. -/
  norm : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (g : W.group K),
    weilAbelianize W F (W.inclusion F K g) =
      art F (Units.map (Algebra.norm F : K →* F) ((art K).symm (weilAbelianize W K g)))
  /-- Proposition 2.2(ii): transfer corresponds to the inclusion of multiplicative groups. -/
  transfer : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (x : W.group F),
    weilTransfer W F K x =
      art K (Units.map (algebraMap F K) ((art F).symm (weilAbelianize W F x)))
  /-- Proposition 2.2(iii): transporting an embedded finite extension by conjugation transports its reciprocity
  map by the induced field isomorphism. -/
  conjugation : ∀ (F K K' : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] [Algebra F K'] [FiniteDimensional F K']
    [Algebra.IsSeparable F K'] (g : K ≃ₐ[F] K') (s : W.group F),
    (∀ (x : K) (y : AlgebraicClosure F),
      W.closureEmbedding F K y = algebraMap K (AlgebraicClosure K) x →
      W.closureEmbedding F K' ((show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from s.val) y) =
        algebraMap K' (AlgebraicClosure K') (g x)) →
    ∀ (h : W.group K) (h' : W.group K'), W.inclusion F K' h' = s * W.inclusion F K h * s⁻¹ →
      (art K').symm (weilAbelianize W K' h') =
        Units.map (g : K →* K') ((art K).symm (weilAbelianize W K h))
  /-- Proposition 2.2(iv): reciprocity sends `U_F^m` to the abelianized image of `G_F^m`. -/
  unitImage : ∀ (F : LocalField.{u}) (m : ℕ),
    (𝒰[F] m).map (art F).toMonoidHom = (W.upper F m).map (weilAbelianize W F)
  /-- The inverse reciprocity map on inertia is continuous for the unit filtration of `Fˣ`
  by Tate, *Number theoretic background* (1979), (1.1) (the topological isomorphisms `r_E`)
  and (1.4.1) (the inertia topology).
  Inversion preserves these open unit subgroups, so the assertion holds with either convention. -/
  unitPreimageOpen : ∀ (F : LocalField.{u}) (m : ℕ),
    IsOpen {x : W.upper F 0 | (art F).symm (weilAbelianize W F x) ∈ 𝒰[F] m}
  /-- Proposition 2.2(iv): in the abelianization, the upper filtration jumps only at integer indices. -/
  upperImage : ∀ (F : LocalField.{u}) (v : ℝ), 0 ≤ v →
    (W.upper F v).map (weilAbelianize W F) =
      (W.upper F (⌈v⌉₊ : ℕ)).map (weilAbelianize W F)

variable {geometric : Bool}

/-- The representation of `W_F` on one complex line attached to a character of `Fˣ` by reciprocity,
as in §2.2. The complex line is lifted to the carrier universe of the representation category. -/
noncomputable def characterRep (C : Reciprocity W geometric) (χ : Fˣ →* ℂˣ) : WeilRep W F :=
  Rep.of ((algebraMap ℂ (Module.End ℂ (ULift.{u} ℂ))).toMonoidHom.comp
    ((Units.coeHom ℂ).comp (χ.comp ((C.art F).symm.toMonoidHom.comp (weilAbelianize W F)))))

/-- The residue degree `[k_K : k_F]` of the extension, §2.1. -/
noncomputable def residueDegree (F K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K] : ℕ :=
  Module.finrank 𝓀[F] 𝓀[K]

/-- The exponent of the different ideal in the DVR `𝒪_K`, §2.1, computed as the length of its
quotient. -/
noncomputable def differentExponent (F K : LocalField.{u}) [Algebra F K]
    [ValuativeExtension F K] : ℕ :=
  (Module.length 𝒪[K] (𝒪[K] ⧸ differentIdeal 𝒪[F] 𝒪[K])).toNat

section Different

variable [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]

/-- The integers of `K` are the elements integral over `𝒪[F]`. -/
theorem isIntegral_iff_zero_le (x : K) : IsIntegral 𝒪[F] x ↔ 0 ≤ 𝓋[K] x := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := 𝒪[K]))
    rw [← hy]
    exact zero_le_normalizedValuation_coe y
  · intro hx
    obtain ⟨f, P, bk, b, B, hP, hb, hB, hf⟩ := exists_adaptedBasis_valuation (K := F) (L := K)
    have he : 0 < ramificationIdx F K := ramificationIdx_pos F K
    let S : Subalgebra 𝒪[F] K :=
      { carrier := {y | 0 ≤ 𝓋[K] y}
        mul_mem' := fun {a c} ha hc ↦ by
          change 0 ≤ 𝓋[K] (a * c)
          rw [AddValuation.map_mul]
          exact add_nonneg ha hc
        add_mem' := fun ha hc ↦ (𝓋[K]).map_le_add ha hc
        algebraMap_mem' := fun r ↦ by
          change 0 ≤ 𝓋[K] (algebraMap F K (r : F))
          rw [normalizedValuation_algebraMap]
          exact nsmul_nonneg (zero_le_normalizedValuation_coe r) _ }
    have hfg : (Subalgebra.toSubmodule S).FG := by
      have : Subalgebra.toSubmodule S = Submodule.span 𝒪[F] (Set.range B) := by
        apply le_antisymm
        · intro y hy
          have h := (hf (B.repr y) 0).1 (by rw [B.sum_repr]; exact hy)
          have hc (ij) : 0 ≤ 𝓋[F] (B.repr y ij) := by
            by_contra hlt
            rw [not_le] at hlt
            have h0 : B.repr y ij ≠ 0 := by
              intro h0
              rw [h0, AddValuation.map_zero] at hlt
              exact not_top_lt hlt
            obtain ⟨n, hn⟩ := exists_normalizedValuation_coe h0
            have h' := h ij
            rw [hn, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul] at h'
            rw [hn, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hlt
            have : (ij.2 : ℤ) < ramificationIdx F K := by exact_mod_cast ij.2.isLt
            nlinarith
          rw [← B.sum_repr y]
          refine Submodule.sum_mem _ fun ij _ ↦ ?_
          have hmem : (B.repr y ij) ∈ 𝒪[F] := (zero_le_normalizedValuation_iff).1 (hc ij)
          have : B.repr y ij • B ij = (⟨_, hmem⟩ : 𝒪[F]) • B ij := rfl
          rw [this]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨ij, rfl⟩
          change 0 ≤ 𝓋[K] (B ij)
          rw [hB, AddValuation.map_mul, AddValuation.map_pow, hP]
          exact add_nonneg (zero_le_normalizedValuation_coe _) (nsmul_nonneg (by decide) _)
      rw [this]
      exact Submodule.fg_span (Set.finite_range _)
    exact IsIntegral.of_mem_of_fg S hfg x hx

/-- `𝒪[K]` is the integral closure of `𝒪[F]` in `K`. -/
private theorem isIntegralClosure_integer : IsIntegralClosure 𝒪[K] 𝒪[F] K where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_iff_zero_le, zero_le_normalizedValuation_iff]
    exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩

/-- In a tame extension, `Tr(𝔭_K^{-d}) ⊆ 𝒪_F` iff `d < e`. -/
private theorem trace_primeZPow_le_iff (h : IsTame F K) (d : ℕ) :
    (∀ x ∈ 𝔭[K] (-(d : ℤ)), Algebra.trace F K x ∈ 𝔭[F] 0) ↔ d < ramificationIdx F K := by
  have he : (0 : ℚ) < ramificationIdx F K := by exact_mod_cast ramificationIdx_pos F K
  have hmap := h.map_trace_primeZPow (-(d : ℤ))
  have key : (∀ x ∈ 𝔭[K] (-(d : ℤ)), Algebra.trace F K x ∈ 𝔭[F] 0) ↔
      0 ≤ ⌈((-(d : ℤ) : ℤ) : ℚ) / ramificationIdx F K⌉ := by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := exists_normalizedValuation_eq F ⌈((-(d : ℤ) : ℤ) : ℚ) / ramificationIdx F K⌉
      have hmem : (y : F) ∈ 𝔭[F] ⌈((-(d : ℤ) : ℤ) : ℚ) / ramificationIdx F K⌉ := by
        rw [mem_primeZPow, hy]
      rw [← hmap] at hmem
      obtain ⟨x, hx', hxy⟩ := AddSubgroup.mem_map.1 hmem
      have := hx x hx'
      simp only [LinearMap.toAddMonoidHom_coe] at hxy
      rw [hxy, mem_primeZPow, hy] at this
      exact_mod_cast this
    · intro hc x hx
      have : Algebra.trace F K x ∈ 𝔭[F] ⌈((-(d : ℤ) : ℤ) : ℚ) / ramificationIdx F K⌉ := by
        rw [← hmap]
        exact AddSubgroup.mem_map_of_mem _ hx
      rw [mem_primeZPow] at this ⊢
      exact le_trans (by exact_mod_cast hc) this
  rw [key, show ∀ c : ℤ, 0 ≤ c ↔ -1 < c from fun c ↦ by omega, Int.lt_ceil]
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have : ((ramificationIdx F K : ℕ) : ℚ) ≤ d := by exact_mod_cast hge
    rw [lt_div_iff₀ he] at hlt
    push_cast at hlt
    linarith
  · intro hlt
    rw [lt_div_iff₀ he]
    have : (d : ℚ) < ramificationIdx F K := by exact_mod_cast hlt
    push_cast
    linarith

end Different

/-- For a finite separable tame extension `K/F`, the different exponent is `e(K/F) - 1`.
See Jean-Pierre Serre, *Local Fields*, Ch. III, §6, Proposition 13, as used in the proof of
Lemma 2.1 of the depth-bounded paper. -/
theorem differentExponent_eq_ramificationIdx_sub_one [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (h : IsTame F K) :
    differentExponent F K = ramificationIdx F K - 1 := by
  have : IsDedekindDomain 𝒪[K] := IsPrincipalIdealRing.isDedekindDomain _
  have : IsDedekindDomain 𝒪[F] := IsPrincipalIdealRing.isDedekindDomain _
  have : IsIntegrallyClosed 𝒪[F] := inferInstance
  have : Module.IsTorsionFree 𝒪[F] 𝒪[K] := by
    refine Module.isTorsionFree_iff_algebraMap_injective.2 fun a b hab ↦ Subtype.ext ?_
    exact (algebraMap F K).injective (congrArg Subtype.val hab)
  have : IsIntegralClosure 𝒪[K] 𝒪[F] K := isIntegralClosure_integer
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer_integer K
  have hϖ0 : (ϖ : K) ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hϖ
    exact absurd hϖ (by decide)
  have key (d : ℕ) : differentIdeal 𝒪[F] 𝒪[K] ≤ 𝓂[K] ^ d ↔ d < ramificationIdx F K := by
    have hI : 𝓂[K] ^ d ≠ ⊥ := by
      rw [maximalIdeal_eq_span hϖ, Ideal.span_singleton_pow, Ne, Ideal.span_singleton_eq_bot]
      exact pow_ne_zero _ fun h0 ↦ hϖ0 (by rw [h0]; rfl)
    have hmem (x : K) : x ∈ ((𝓂[K] ^ d : Ideal 𝒪[K]) : FractionalIdeal (nonZeroDivisors 𝒪[K]) K)⁻¹ ↔
        x ∈ 𝔭[K] (-(d : ℤ)) := by
      rw [maximalIdeal_eq_span hϖ, Ideal.span_singleton_pow,
        FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv,
        FractionalIdeal.mem_spanSingleton, mem_primeZPow]
      have hv : 𝓋[K] ((ϖ : K) ^ d) = ((d : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_pow, hϖ, nsmul_one]
        rfl
      constructor
      · rintro ⟨z, rfl⟩
        change _ ≤ 𝓋[K] ((z : K) * ((ϖ : K) ^ d)⁻¹)
        rw [AddValuation.map_mul, AddValuation.map_inv, hv]
        exact le_trans (le_of_eq (by simp))
          (le_add_of_nonneg_left (zero_le_normalizedValuation_coe z))
      · intro hx
        by_cases hx0 : x = 0
        · exact ⟨0, by rw [hx0, zero_smul]⟩
        obtain ⟨n, hn⟩ := exists_normalizedValuation_coe hx0
        rw [hn] at hx
        have hz : 0 ≤ 𝓋[K] (x * (ϖ : K) ^ d) := by
          rw [AddValuation.map_mul, hn, hv, ← WithTop.coe_add, ← WithTop.coe_zero,
            WithTop.coe_le_coe]
          have : -(d : ℤ) ≤ n := by exact_mod_cast hx
          omega
        refine ⟨⟨_, zero_le_normalizedValuation_iff.1 hz⟩, ?_⟩
        change x * (ϖ : K) ^ d * ((ϖ : K) ^ d)⁻¹ = x
        rw [mul_inv_cancel_right₀ (pow_ne_zero _ hϖ0)]
    rw [differentialIdeal_le_iff (K := F) (L := K) hI, ← trace_primeZPow_le_iff h d,
      Submodule.map_le_iff_le_comap]
    constructor
    · intro hle x hx
      obtain ⟨y, hy⟩ := Submodule.mem_one.1 (Submodule.mem_comap.1 (hle ((hmem x).2 hx)))
      rw [mem_primeZPow]
      have hy' : (y : F) = Algebra.trace F K x := hy
      rw [← hy']
      exact zero_le_normalizedValuation_coe y
    · intro htr x hx
      have hx' := htr x ((hmem x).1 hx)
      rw [mem_primeZPow] at hx'
      exact Submodule.mem_one.2 ⟨⟨_, zero_le_normalizedValuation_iff.1 hx'⟩, rfl⟩
  have he := ramificationIdx_pos F K
  let φ := IsDiscreteValuationRing.idealOrderIsoENat 𝒪[K]
  have hφ (d : ℕ) : φ (𝓂[K] ^ d) = OrderDual.toDual (d : ℕ∞) := by
    rw [← IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe, OrderIso.apply_symm_apply]
    rfl
  have hle (d : ℕ) : (d : ℕ∞) ≤ OrderDual.ofDual (φ (differentIdeal 𝒪[F] 𝒪[K])) ↔
      d < ramificationIdx F K := by
    rw [← key d, ← φ.le_iff_le, hφ]
    rfl
  have hk : OrderDual.ofDual (φ (differentIdeal 𝒪[F] 𝒪[K])) =
      ((ramificationIdx F K - 1 : ℕ) : ℕ∞) := by
    apply le_antisymm
    · have h1 := mt (hle (ramificationIdx F K)).1 (lt_irrefl _)
      rw [not_le] at h1
      generalize OrderDual.ofDual (φ (differentIdeal 𝒪[F] 𝒪[K])) = k at h1 ⊢
      induction k using ENat.recTopCoe with
      | top => exact absurd h1 (not_lt.2 le_top)
      | coe m =>
        have : m < ramificationIdx F K := by exact_mod_cast h1
        exact_mod_cast (by omega : m ≤ ramificationIdx F K - 1)
    · exact (hle _).2 (by omega)
  have hI : differentIdeal 𝒪[F] 𝒪[K] = 𝓂[K] ^ (ramificationIdx F K - 1) := by
    rw [← φ.symm_apply_apply (differentIdeal 𝒪[F] 𝒪[K]), ← OrderDual.toDual_ofDual (φ _), hk]
    exact IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe _ _
  rw [differentExponent, hI, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  rfl

/-- The Artin conductor induction formula in Jean-Pierre Serre, *Local Fields*, Ch. VI, §2,
corollary to Proposition 4, and equation (2.2) of the depth-bounded paper. The conductor
itself is defined by `artinConductor`. -/
structure ArtinConductor (W : WeilGroupData.{u}) (C : Reciprocity W geometric) : Prop where
  /-- The induction formula (2.2) applies to all finite separable extensions. -/
  inductionFormula : ∀ (F K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (ρ : WeilRep W K), IsWeilRep ρ →
    artinConductor (induce W F K ρ) =
      residueDegree F K * (artinConductor ρ + differentExponent F K * repDim ρ)

open MeasureTheory in
private theorem integrableOn_upperCodim (ρ : WeilRep W F) (hρ : IsWeilRep ρ) :
    IntegrableOn (fun v ↦ (repDim ρ : ℝ) -
      Module.finrank ℂ (Representation.invariants (ρ.ρ.comp (W.upper F v).subtype)))
        (Set.Ioi 0) := by
  have := hρ.1
  let codim := fun v ↦ (repDim ρ : ℝ) -
    Module.finrank ℂ (Representation.invariants (ρ.ρ.comp (W.upper F v).subtype))
  obtain ⟨r, hr, hker⟩ := W.upperCofinal F _ hρ.2 (by simp)
  have hanti : AntitoneOn codim (Set.Icc 0 r) := by
    intro v hv w _ hvw
    have hle : Representation.invariants (ρ.ρ.comp (W.upper F v).subtype) ≤
        Representation.invariants (ρ.ρ.comp (W.upper F w).subtype) := by
      intro x hx g
      exact hx ⟨g, W.upperAntitone F hv.1 hvw g.property⟩
    dsimp [codim]
    exact sub_le_sub_left (by exact_mod_cast Submodule.finrank_mono hle) _
  have hzero : Set.EqOn (fun _ ↦ (0 : ℝ)) codim (Set.Ioi r) := by
    intro v hv
    have htop : Representation.invariants (ρ.ρ.comp (W.upper F v).subtype) = ⊤ := by
      refine eq_top_iff.mpr fun x _ g ↦ ?_
      let g₀ : W.upper F 0 := ⟨g, W.upperAntitone F le_rfl (hr.trans hv.le) g.property⟩
      have hg := MonoidHom.mem_ker.mp (hker v hv g₀ g.property)
      exact LinearMap.congr_fun hg x
    change 0 = (repDim ρ : ℝ) -
      Module.finrank ℂ (Representation.invariants (ρ.ρ.comp (W.upper F v).subtype))
    rw [htop, finrank_top]
    exact (sub_self _).symm
  change IntegrableOn codim (Set.Ioi 0)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hr, integrableOn_union]
  exact ⟨(hanti.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
    integrableOn_zero.congr_fun hzero measurableSet_Ioi⟩

open MeasureTheory in
/-- The conductor is additive in direct sums, as in §2.2 of the depth-bounded paper.
Invariant subspaces split over the sum, and the integrands are monotone and eventually zero
by the upper filtration and openness of the inertia kernels. -/
theorem ArtinConductor.additivity (ρ σ : WeilRep W F) (hρ : IsWeilRep ρ) (hσ : IsWeilRep σ) :
    artinConductor (repSum ρ σ) = artinConductor ρ + artinConductor σ := by
  have := hρ.1
  have := hσ.1
  have hdim : repDim (repSum ρ σ) = repDim ρ + repDim σ :=
    Module.finrank_prod
  have hinv (v : ℝ) :
      Module.finrank ℂ (Representation.invariants ((repSum ρ σ).ρ.comp (W.upper F v).subtype)) =
        Module.finrank ℂ (Representation.invariants (ρ.ρ.comp (W.upper F v).subtype)) +
          Module.finrank ℂ (Representation.invariants (σ.ρ.comp (W.upper F v).subtype)) := by
    let ρv : Representation ℂ (W.upper F v) ρ.V := ρ.ρ.comp (W.upper F v).subtype
    let σv : Representation ℂ (W.upper F v) σ.V := σ.ρ.comp (W.upper F v).subtype
    change Module.finrank ℂ (ρv.prod σv).invariants =
      Module.finrank ℂ ρv.invariants + Module.finrank ℂ σv.invariants
    have heq : (ρv.prod σv).invariants = ρv.invariants.prod σv.invariants := by
      ext x
      change (∀ g, (ρv g x.1, σv g x.2) = x) ↔
        (∀ g, ρv g x.1 = x.1) ∧ (∀ g, σv g x.2 = x.2)
      simp only [Prod.ext_iff, forall_and]
    rw [heq, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  have hcodim (v : ℝ) :
      (repDim (repSum ρ σ) : ℝ) -
          Module.finrank ℂ (Representation.invariants ((repSum ρ σ).ρ.comp (W.upper F v).subtype)) =
        ((repDim ρ : ℝ) - Module.finrank ℂ (Representation.invariants
          (ρ.ρ.comp (W.upper F v).subtype))) +
          ((repDim σ : ℝ) - Module.finrank ℂ (Representation.invariants
            (σ.ρ.comp (W.upper F v).subtype))) := by
    rw [hdim, hinv, Nat.cast_add, Nat.cast_add]
    ring
  simp only [artinConductor, hcodim]
  rw [integral_add (integrableOn_upperCodim ρ hρ) (integrableOn_upperCodim σ hσ)]
  abel

open MeasureTheory in
/-- The conductor of a smooth character is its unit-filtration conductor, by Proposition 2.2(iv)
and the upper-numbering formula in the depth-bounded paper. -/
theorem ArtinConductor.character (C : Reciprocity W geometric) (χ : Fˣ →* ℂˣ)
    (hχ : IsSmooth χ) :
    artinConductor (characterRep C χ) = conductorExponent χ := by
  let ρ := characterRep C χ
  let χab := χ.comp (C.art F).symm.toMonoidHom
  let codim := fun v ↦ (repDim ρ : ℝ) -
    Module.finrank ℂ (Representation.invariants (ρ.ρ.comp (W.upper F v).subtype))
  have hdim : repDim ρ = 1 := by
    change Module.finrank ℂ (ULift.{u} ℂ) = 1
    rw [finrank_ulift, Module.finrank_self]
  have haction (g : W.group F) (x : ρ.V) :
      (ρ.ρ g x).down = (χab (weilAbelianize W F g) : ℂ) * x.down := rfl
  have htrivial (v : ℝ) (hv : 0 ≤ v) :
      (∀ g ∈ W.upper F v, χab (weilAbelianize W F g) = 1) ↔
        conductorExponent χ ≤ ⌈v⌉₊ := by
    calc
      _ ↔ ∀ y ∈ (W.upper F v).map (weilAbelianize W F), χab y = 1 := by
        constructor
        · intro h y hy
          obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hy
          exact h g hg
        · intro h g hg
          exact h _ (Subgroup.mem_map_of_mem _ hg)
      _ ↔ ∀ x ∈ 𝒰[F] ⌈v⌉₊, χ x = 1 := by
        rw [C.upperImage F v hv, ← C.unitImage F ⌈v⌉₊]
        constructor
        · intro h x hx
          simpa [χab] using h _ (Subgroup.mem_map_of_mem (C.art F).toMonoidHom hx)
        · intro h y hy
          obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
          simpa [χab] using h x hx
      _ ↔ _ := (conductorExponent_le_iff hχ).symm
  have hcodim (v : ℝ) (hv : 0 ≤ v) :
      codim v = if conductorExponent χ ≤ ⌈v⌉₊ then 0 else 1 := by
    let S := Representation.invariants (ρ.ρ.comp (W.upper F v).subtype)
    by_cases h : conductorExponent χ ≤ ⌈v⌉₊
    · have hS : S = ⊤ := by
        refine eq_top_iff.mpr fun x _ g ↦ ULift.down_injective ?_
        change (ρ.ρ g x).down = x.down
        rw [haction, (htrivial v hv).2 h g g.property, Units.val_one, one_mul]
      change (repDim ρ : ℝ) - Module.finrank ℂ S = _
      rw [hS, finrank_top, ite_eq_left h]
      exact sub_self _
    · have hn := mt (htrivial v hv).1 h
      push Not at hn
      obtain ⟨g, hg, hne⟩ := hn
      have hS : S = ⊥ := by
        refine (Submodule.eq_bot_iff S).2 fun x hx ↦ ULift.down_injective ?_
        have hfix : ρ.ρ g x = x := hx ⟨g, hg⟩
        have heq := congrArg ULift.down hfix
        rw [haction] at heq
        have hscalar : (χab (weilAbelianize W F g) : ℂ) ≠ 1 :=
          fun hc ↦ hne (Units.ext (hc.trans Units.val_one.symm))
        change x.down = 0
        exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, heq, sub_self])).resolve_left
          (sub_ne_zero.mpr hscalar)
      change (repDim ρ : ℝ) - Module.finrank ℂ S = _
      rw [hS, finrank_bot]
      simp [hdim, h]
  change codim 0 + (∫ v in Set.Ioi 0, codim v) = _
  cases ha : conductorExponent χ with
  | zero =>
      have hz (v : ℝ) (hv : 0 ≤ v) : codim v = 0 := by
        simp [hcodim v hv, ha]
      have hinter : (∫ v in Set.Ioi 0, codim v) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ hz v (le_of_lt hv)
      rw [hz 0 le_rfl, hinter]
      simp
  | succ n =>
      have h₀ : codim 0 = 1 := by
        simp [hcodim 0 le_rfl, ha]
      have hstep : Set.EqOn codim ((Set.Ioc 0 (n : ℝ)).indicator (fun _ ↦ (1 : ℝ)))
          (Set.Ioi 0) := by
        intro v hv
        change 0 < v at hv
        simp only [hcodim v hv.le, ha, Nat.succ_le_iff, Nat.lt_ceil]
        by_cases hvn : v ≤ (n : ℝ)
        · simp [Set.indicator_of_mem (show v ∈ Set.Ioc 0 (n : ℝ) from ⟨hv, hvn⟩),
            not_lt.mpr hvn]
        · simp [lt_of_not_ge hvn]
      have hinter : (∫ v in Set.Ioi 0, codim v) = n := by
        rw [setIntegral_congr_fun measurableSet_Ioi hstep,
          integral_indicator_const 1 measurableSet_Ioc, measureReal_def,
          Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, Real.volume_Ioc]
        simp
      rw [h₀, hinter, Nat.cast_succ, add_comm]

/-- The normalized absolute value of a nonzero element, used in Proposition 2.6(iv). -/
noncomputable def normAbs (β : Fˣ) : ℝ :=
  (Nat.card 𝓀[F] : ℝ) ^ (-(𝓋[F] (β : F)).untopD 0)

/-- Local constants of Weil representations. Sources are Pierre Deligne, *Les constantes des
équations fonctionnelles des fonctions L* (1973), Théorème 4.1 and §§5.4–5.6, and John Tate,
*Number theoretic background* (1979), (3.2.6.1)–(3.2.6.2), (3.4.4)–(3.4.6) and (3.4.8).
See §2.3 of the depth-bounded paper. Inductivity is stated in degree zero, by writing the virtual
representation as a difference of two representations of equal dimension.
The normalization on characters is the
existing Tate constant, including its unramified value. All identities apply to Weil
representations and nontrivial continuous additive characters. -/
structure DeligneLanglands (W : WeilGroupData.{u}) (C : Reciprocity W geometric) where
  /-- `ε(ρ,s,ψ)` is nonzero. Fields below specify its values on the paper's domain. -/
  epsilon : ∀ {F : LocalField.{u}}, WeilRep W F → ℂ → AddChar F ℂ → ℂˣ
  /-- Multiplicativity in a short exact sequence (Pierre Deligne, *Les constantes des équations
  fonctionnelles des fonctions L* (1973), Théorème 4.1(1) and (5.2)). For arithmetic reciprocity,
  applying Deligne's geometric factors to dual representations gives the same multiplicativity,
  since duality reverses a short exact sequence and the factors commute. -/
  exactSequence : ∀ {F : LocalField.{u}} (S : ShortComplex (WeilRep W F)), S.ShortExact →
    IsWeilRep S.X₁ → IsWeilRep S.X₂ → IsWeilRep S.X₃ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 →
      epsilon S.X₂ s ψ = epsilon S.X₁ s ψ * epsilon S.X₃ s ψ
  /-- Proposition 2.6(ii): the rank-one central value is Tate's local constant. -/
  tate : ∀ {F : LocalField.{u}} (χ : Fˣ →* ℂˣ) (ψ : AddChar F ℂ) (l : ℤ),
    IsSmooth χ → HasLevel ψ l → (epsilon (characterRep C χ) (1 / 2) ψ : ℂ) = tateEpsilon χ ψ
  /-- Proposition 2.6(iii): dependence on `s` for a level-one additive character. -/
  parameter : ∀ {F : LocalField.{u}} (ρ : WeilRep W F), IsWeilRep ρ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), HasLevel ψ 1 →
      (epsilon ρ s ψ : ℂ) = epsilon ρ (1 / 2) ψ *
        (Nat.card 𝓀[F] : ℂ) ^ ((↑(artinConductor ρ) - repDim ρ) * (1 / 2 - s))
  /-- Proposition 2.6(iv): dependence on the additive character. -/
  additiveShift : ∀ {F : LocalField.{u}} (ρ : WeilRep W F), IsWeilRep ρ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 → ∀ (β : Fˣ) (g : W.group F),
      weilAbelianize W F g = C.art F β →
      (epsilon ρ s (ψ.mulShift (β : F)) : ℂ) =
        (repDet ρ g : ℂ) * (normAbs β : ℂ) ^ ((repDim ρ : ℂ) * (s - 1 / 2)) * epsilon ρ s ψ
  /-- Inductivity in degree zero, the input to Proposition 2.6(v). -/
  inductionDegreeZero : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (ρ σ : WeilRep W K), IsWeilRep ρ → IsWeilRep σ →
      repDim ρ = repDim σ → ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 →
        epsilon (induce W F K ρ) s ψ / epsilon (induce W F K σ) s ψ =
          epsilon ρ s (traceLift K ψ) / epsilon σ s (traceLift K ψ)

/-- A representation isomorphic to a Weil representation is a Weil representation. -/
theorem isWeilRep_of_iso {ρ σ : WeilRep W F} (e : ρ ≅ σ) (hρ : IsWeilRep ρ) :
    IsWeilRep σ := by
  have := hρ.1
  let equiv := Representation.equivOfIso e
  refine ⟨FiniteDimensional.of_surjective equiv.toLinearMap equiv.toLinearEquiv.surjective, ?_⟩
  suffices hker : (σ.ρ.comp (W.upper F 0).subtype).ker =
      (ρ.ρ.comp (W.upper F 0).subtype).ker by
    rw [hker]
    exact hρ.2
  ext g
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.subtype_apply]
  constructor
  · intro hg
    ext x
    apply equiv.toLinearEquiv.injective
    simpa [hg, equiv] using Rep.hom_comm_apply e.hom (g : W.group F) x
  · intro hg
    ext y
    obtain ⟨x, rfl⟩ := equiv.toLinearEquiv.surjective y
    simpa [hg, equiv] using (Rep.hom_comm_apply e.hom (g : W.group F) x).symm

open scoped ZeroObject in
/-- Local constants are invariant under isomorphism, by multiplicativity for the all-zero
sequence and for the short exact sequence of an isomorphism with zero cokernel.
See Deligne, *Les constantes des équations fonctionnelles des fonctions L* (1973), Théorème 4.1. -/
theorem DeligneLanglands.iso {C : Reciprocity W geometric} (D : DeligneLanglands W C)
    {ρ σ : WeilRep W F} (hρ : IsWeilRep ρ) (hiso : Nonempty (ρ ≅ σ))
    (s : ℂ) (ψ : AddChar F ℂ) (hψ : Continuous ψ) (hψ₁ : ψ ≠ 1) :
    D.epsilon ρ s ψ = D.epsilon σ s ψ := by
  obtain ⟨e⟩ := hiso
  let Z : WeilRep W F := 0
  have hz : Limits.IsZero Z := Limits.isZero_zero _
  have : Subsingleton Z.V := (Rep.isZero_iff Z).mp hz
  have hZ : IsWeilRep Z := by
    refine ⟨inferInstance, ?_⟩
    have hker : (Z.ρ.comp (W.upper F 0).subtype).ker = ⊤ := by
      ext g
      simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
      ext x
      exact Subsingleton.elim _ _
    rw [hker, Subgroup.coe_top]
    exact isOpen_univ
  let zeroComplex := ShortComplex.mk (0 : Z ⟶ Z) (0 : Z ⟶ Z) (by simp)
  have hzero := D.exactSequence zeroComplex
    (ShortComplex.Splitting.ofIsZero zeroComplex hz hz hz).shortExact hZ hZ hZ s ψ hψ hψ₁
  change D.epsilon Z s ψ = D.epsilon Z s ψ * D.epsilon Z s ψ at hzero
  have hεZ := mul_eq_left.mp hzero.symm
  let isoComplex := ShortComplex.mk e.hom (0 : σ ⟶ Z) (by simp)
  have hε := D.exactSequence isoComplex
    (ShortComplex.Splitting.ofIsIsoOfIsZero isoComplex e.isIso_hom hz).shortExact
    hρ (isWeilRep_of_iso e hρ) hZ s ψ hψ hψ₁
  change D.epsilon σ s ψ = D.epsilon ρ s ψ * D.epsilon Z s ψ at hε
  simpa only [hεZ, mul_one] using hε.symm

/-- Additivity of local constants, Proposition 2.6(i) of the depth-bounded paper, is
multiplicativity for the split short exact sequence of a direct sum. -/
theorem DeligneLanglands.additivity {C : Reciprocity W geometric} (D : DeligneLanglands W C)
    (ρ σ : WeilRep W F) (hρ : IsWeilRep ρ) (hσ : IsWeilRep σ)
    (s : ℂ) (ψ : AddChar F ℂ) (hψ : Continuous ψ) (hψ₁ : ψ ≠ 1) :
    D.epsilon (repSum ρ σ) s ψ = D.epsilon ρ s ψ * D.epsilon σ s ψ := by
  have := hρ.1
  have := hσ.1
  have hsum : IsWeilRep (repSum ρ σ) := by
    refine ⟨show FiniteDimensional ℂ (ρ.V × σ.V) from inferInstance, ?_⟩
    suffices hker : (((repSum ρ σ).ρ.comp (W.upper F 0).subtype).ker : Set (W.upper F 0)) =
        ((ρ.ρ.comp (W.upper F 0).subtype).ker : Set (W.upper F 0)) ∩
        ((σ.ρ.comp (W.upper F 0).subtype).ker : Set (W.upper F 0)) by
      rw [hker]
      exact hρ.2.inter hσ.2
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, MonoidHom.mem_ker, MonoidHom.comp_apply,
      Subgroup.subtype_apply]
    change (ρ.ρ g.val).prodMap (σ.ρ g.val) = 1 ↔ ρ.ρ g.val = 1 ∧ σ.ρ g.val = 1
    constructor
    · intro hg
      refine ⟨?_, ?_⟩
      · ext x
        exact congrArg Prod.fst (LinearMap.congr_fun hg (x, (0 : σ.V)))
      · ext y
        exact congrArg Prod.snd (LinearMap.congr_fun hg ((0 : ρ.V), y))
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂, LinearMap.prodMap_one]
  let b := Rep.binaryBicone ρ σ
  let S := ShortComplex.mk b.inl b.snd b.inl_snd
  have split : S.Splitting :=
    { r := b.fst
      s := b.inr
      f_r := b.inl_fst
      s_g := b.inr_snd
      id := Limits.IsBilimit.binary_total (Rep.binaryBiconeIsBilimit ρ σ) }
  exact D.exactSequence S split.shortExact hρ hsum hσ s ψ hψ hψ₁

end WeilConverse.Shared
