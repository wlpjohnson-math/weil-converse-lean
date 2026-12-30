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

/-- Transfer `W_F → W_Kᵃᵇ`, used in §2.2 (C2). This is Mathlib's transfer to the subgroup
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
with Hasse–Arf (Ch. IV, §3 and Ch. V, §7). See §2.2 (C1)–(C4) of the depth-bounded paper.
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
  /-- (C1): inclusion of Weil groups on abelianizations corresponds to norm. -/
  norm : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (g : W.group K),
    weilAbelianize W F (W.inclusion F K g) =
      art F (Units.map (Algebra.norm F : K →* F) ((art K).symm (weilAbelianize W K g)))
  /-- (C2): transfer corresponds to the inclusion of multiplicative groups. -/
  transfer : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (x : W.group F),
    weilTransfer W F K x =
      art K (Units.map (algebraMap F K) ((art F).symm (weilAbelianize W F x)))
  /-- (C3): transporting an embedded finite extension by conjugation transports its reciprocity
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
  /-- (C4): reciprocity sends `U_F^m` to the abelianized image of `G_F^m`. -/
  unitImage : ∀ (F : LocalField.{u}) (m : ℕ),
    (𝒰[F] m).map (art F).toMonoidHom = (W.upper F m).map (weilAbelianize W F)
  /-- The inverse reciprocity map on inertia is continuous for the unit filtration of `Fˣ`
  by Tate, *Number theoretic background* (1979), (1.1) (the topological isomorphisms `r_E`)
  and (1.4.1) (the inertia topology).
  Inversion preserves these open unit subgroups, so the assertion holds with either convention. -/
  unitPreimageOpen : ∀ (F : LocalField.{u}) (m : ℕ),
    IsOpen {x : W.upper F 0 | (art F).symm (weilAbelianize W F x) ∈ 𝒰[F] m}
  /-- (C4): in the abelianization, the upper filtration jumps only at integer indices. -/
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

/-- For a finite separable tame extension `K/F`, the different exponent is `e(K/F) - 1`.
See Jean-Pierre Serre, *Local Fields*, Ch. III, §6, Proposition 13, as used in the proof of
Lemma 2.1 of the depth-bounded paper. -/
theorem differentExponent_eq_ramificationIdx_sub_one [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (h : IsTame F K) :
    differentExponent F K = ramificationIdx F K - 1 := by
  sorry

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
/-- The conductor of a smooth character is its unit-filtration conductor, by §2.2 (C4)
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

/-- The normalized absolute value of a nonzero element, used in (ε4). -/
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
  /-- (ε2): the rank-one central value is Tate's local constant. -/
  tate : ∀ {F : LocalField.{u}} (χ : Fˣ →* ℂˣ) (ψ : AddChar F ℂ) (l : ℤ),
    IsSmooth χ → HasLevel ψ l → (epsilon (characterRep C χ) (1 / 2) ψ : ℂ) = tateEpsilon χ ψ
  /-- (ε3): dependence on `s` for a level-one additive character. -/
  parameter : ∀ {F : LocalField.{u}} (ρ : WeilRep W F), IsWeilRep ρ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), HasLevel ψ 1 →
      (epsilon ρ s ψ : ℂ) = epsilon ρ (1 / 2) ψ *
        (Nat.card 𝓀[F] : ℂ) ^ ((↑(artinConductor ρ) - repDim ρ) * (1 / 2 - s))
  /-- (ε4): dependence on the additive character. -/
  additiveShift : ∀ {F : LocalField.{u}} (ρ : WeilRep W F), IsWeilRep ρ →
    ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 → ∀ (β : Fˣ) (g : W.group F),
      weilAbelianize W F g = C.art F β →
      (epsilon ρ s (ψ.mulShift (β : F)) : ℂ) =
        (repDet ρ g : ℂ) * (normAbs β : ℂ) ^ ((repDim ρ : ℂ) * (s - 1 / 2)) * epsilon ρ s ψ
  /-- Inductivity in degree zero, the input to (ε5). -/
  inductionDegreeZero : ∀ (F K : LocalField.{u}) [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (ρ σ : WeilRep W K), IsWeilRep ρ → IsWeilRep σ →
      repDim ρ = repDim σ → ∀ (s : ℂ) (ψ : AddChar F ℂ), Continuous ψ → ψ ≠ 1 →
        epsilon (induce W F K ρ) s ψ / epsilon (induce W F K σ) s ψ =
          epsilon ρ s (traceLift K ψ) / epsilon σ s (traceLift K ψ)

private theorem isWeilRep_of_iso {ρ σ : WeilRep W F} (e : ρ ≅ σ) (hρ : IsWeilRep ρ) :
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

/-- Additivity of local constants, §2.3 (ε1) of the depth-bounded paper, is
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
