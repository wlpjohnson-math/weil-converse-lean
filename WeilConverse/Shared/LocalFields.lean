module

public import LocalConstants.Local.Kummer
public import LocalConstants.Local.TateConstant

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Local-field interfaces and additive characters -/

@[expose] public section

set_option autoImplicit false

open ValuativeRel LocalConstants

namespace WeilConverse.Shared

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The fractional ideals `𝔭_F^m` are neighbourhoods of `0`. -/
private theorem primeZPow_mem_nhds_zero' (m : ℤ) : (𝔭[F] m : Set F) ∈ nhds (0 : F) := by
  obtain ⟨z, hz⟩ := exists_normalizedValuation_eq F m
  have hz0 : valuation F (z : F) ≠ 0 := by simp
  refine (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.2 ⟨_, hz0, fun x hx ↦ ?_⟩
  change (m : WithTop ℤ) ≤ 𝓋[F] x
  rw [← hz, normalizedValuation_le_iff]
  exact le_of_lt hx

private theorem isClosed_primeZPow (m : ℤ) : IsClosed (𝔭[F] m : Set F) :=
  AddSubgroup.isClosed_of_isOpen _
    (AddSubgroup.isOpen_of_mem_nhds _ (primeZPow_mem_nhds_zero' m))

private theorem isCompact_primeZPow (m : ℤ) : IsCompact (𝔭[F] m : Set F) := by
  obtain ⟨z, hz⟩ := exists_normalizedValuation_eq F m
  convert IsNonarchimedeanLocalField.isCompact_closedBall F (valuation F (z : F)) using 1
  ext x
  change (m : WithTop ℤ) ≤ 𝓋[F] x ↔ valuation F x ≤ valuation F z
  rw [← hz, normalizedValuation_le_iff]

/-- `[𝔭_F^m : 𝔭_F^n] = q_F^(n - m)` for `m ≤ n`. -/
private theorem relIndex_primeZPow' {m n : ℤ} (hmn : m ≤ n) :
    (𝔭[F] n).relIndex (𝔭[F] m) = Nat.card 𝓀[F] ^ (n - m).toNat := by
  have hstep (m : ℤ) : (𝔭[F] (m + 1)).relIndex (𝔭[F] m) = Nat.card 𝓀[F] := by
    obtain ⟨ϖ, hϖ⟩ := exists_normalizedValuation_eq F m
    have hdiv (x : F) (k : ℤ) : (k : WithTop ℤ) ≤ 𝓋[F] (x / ϖ) ↔
        ((m + k : ℤ) : WithTop ℤ) ≤ 𝓋[F] x := by
      conv_rhs => rw [← div_mul_cancel₀ x ϖ.ne_zero, AddValuation.map_mul, hϖ, add_comm m,
        WithTop.coe_add]
      rw [WithTop.add_le_add_iff_right WithTop.coe_ne_top]
    have hint (x : 𝔭[F] m) : (x : F) / ϖ ∈ 𝒪[F] := by
      rw [← zero_le_normalizedValuation_iff, ← WithTop.coe_zero, hdiv, add_zero]
      exact x.property
    let f : 𝔭[F] m →+ 𝓀[F] := AddMonoidHom.mk' (fun x ↦ IsLocalRing.residue 𝒪[F] ⟨_, hint x⟩)
      fun a b ↦ by
        rw [← map_add]
        congr 1
        exact Subtype.ext (add_div _ _ _)
    have hker : f.ker = (𝔭[F] (m + 1)).addSubgroupOf (𝔭[F] m) := by
      ext x
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
      change IsLocalRing.residue 𝒪[F] ⟨_, hint x⟩ = 0 ↔ _
      rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation,
        ← WithTop.coe_one]
      exact hdiv _ 1
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
      have hmem : (ϖ : F) * z ∈ 𝔭[F] m := by
        rw [mem_primeZPow, AddValuation.map_mul, hϖ]
        exact le_add_of_nonneg_right (zero_le_normalizedValuation_coe z)
      refine ⟨⟨_, hmem⟩, ?_⟩
      change IsLocalRing.residue 𝒪[F] ⟨_, hint _⟩ = _
      congr 1
      exact Subtype.ext (mul_div_cancel_left₀ _ ϖ.ne_zero)
    rw [AddSubgroup.relIndex, ← hker, AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨(n - m).toNat, by omega⟩
  rw [show (m + k - m).toNat = k by omega]
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      ← AddSubgroup.relIndex_mul_relIndex _ _ _
        (primeZPow_antitone (by omega : m + (k : ℤ) ≤ m + k + 1))
        (primeZPow_antitone (by omega : m ≤ m + (k : ℤ))), ih, hstep, pow_succ']

/-- If `ψ` has level `ℓ` and `ψ'` has level `ℓ'`, then for every `k ≤ ℓ'` some
`c ∈ 𝔭_F^(ℓ - ℓ')` satisfies `ψ(c x) = ψ'(x)` on `𝔭_F^k`. Both sides are characters of groups of
order `q^(ℓ' - k)`, and `c ↦ ψ(c ·)` is injective modulo `𝔭_F^(ℓ - k)`. -/
private theorem exists_mul_eq_of_le {ψ ψ' : AddChar F ℂ} {l l' : ℤ} (hl : HasLevel ψ l)
    (hl' : HasLevel ψ' l') {k : ℤ} (hk : k ≤ l') :
    ∃ c ∈ 𝔭[F] (l - l'), ∀ x ∈ 𝔭[F] k, ψ (c * x) = ψ' x := by
  set N := (𝔭[F] l').addSubgroupOf (𝔭[F] k) with hN
  have hcardG : Nat.card (𝔭[F] k ⧸ N) = Nat.card 𝓀[F] ^ (l' - k).toNat :=
    relIndex_primeZPow' hk
  have : Finite (𝔭[F] k ⧸ N) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcardG]
    exact pow_ne_zero _ (Nat.card_pos (α := 𝓀[F])).ne'
  set C := (𝔭[F] (l - k)).addSubgroupOf (𝔭[F] (l - l')) with hC
  have hcardC : Nat.card (𝔭[F] (l - l') ⧸ C) = Nat.card 𝓀[F] ^ (l' - k).toNat := by
    change (𝔭[F] (l - k)).relIndex (𝔭[F] (l - l')) = _
    rw [relIndex_primeZPow' (by omega)]
    congr 1
    omega
  have htrivc (c : 𝔭[F] (l - l')) (x : F) (hx : x ∈ 𝔭[F] l') : ψ (c * x) = 1 :=
    (hl.forall_apply_mul_eq_one_iff (c : F) l').2 c.property x hx
  let ψc (c : 𝔭[F] (l - l')) : AddChar (𝔭[F] k ⧸ N) ℂ :=
    AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift N
      (AddChar.toAddMonoidHomEquiv
        ((ψ.mulShift c).compAddMonoidHom (𝔭[F] k).subtype))
      fun x hx ↦ by
        change Additive.ofMul (ψ (c * x)) = 0
        rw [htrivc c x hx, ofMul_one])
  have hker (c c' : 𝔭[F] (l - l')) : ψc c = ψc c' ↔ -c + c' ∈ C := by
    rw [hC, AddSubgroup.mem_addSubgroupOf, ← hl.forall_apply_mul_eq_one_iff]
    have key (x : F) : ψ (c' * x) = ψ (c * x) * ψ (((-c + c' : 𝔭[F] (l - l')) : F) * x) := by
      rw [← AddChar.map_add_eq_mul, AddSubgroup.coe_add, AddSubgroup.coe_neg]
      congr 1
      ring
    have hne (x : F) : ψ (c * x) ≠ 0 := (ψ.val_isUnit _).ne_zero
    constructor
    · intro H x hx
      have := DFunLike.congr_fun H (QuotientAddGroup.mk ⟨x, hx⟩)
      change ψ (c * x) = ψ (c' * x) at this
      rw [key] at this
      exact (mul_eq_left₀ (hne x)).1 this.symm
    · intro H
      refine DFunLike.ext _ _ fun y ↦ ?_
      induction y using QuotientAddGroup.induction_on with
      | H x =>
        change ψ (c * x) = ψ (c' * x)
        rw [key, H x x.property, mul_one]
  let Φ : 𝔭[F] (l - l') ⧸ C → AddChar (𝔭[F] k ⧸ N) ℂ :=
    Quotient.lift ψc fun c c' hcc ↦ (hker c c').2 (QuotientAddGroup.leftRel_apply.1 hcc)
  have hΦ : Function.Injective Φ := by
    rintro ⟨c⟩ ⟨c'⟩ H
    exact QuotientAddGroup.eq.2 ((hker c c').1 H)
  have : Finite (𝔭[F] (l - l') ⧸ C) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcardC]
    exact pow_ne_zero _ (Nat.card_pos (α := 𝓀[F])).ne'
  have : Fintype (𝔭[F] k ⧸ N) := Fintype.ofFinite _
  have : Fintype (𝔭[F] (l - l') ⧸ C) := Fintype.ofFinite _
  have hbij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hΦ, ?_⟩
    rw [AddChar.card_eq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardC, hcardG]
  have hχ0 : ∀ x ∈ N,
      AddChar.toAddMonoidHomEquiv (ψ'.compAddMonoidHom (𝔭[F] k).subtype) x = 0 := fun x hx ↦ by
    change Additive.ofMul (ψ' x) = 0
    rw [hl'.1 x hx, ofMul_one]
  obtain ⟨y, hy⟩ := hbij.2 (AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift N _ hχ0))
  obtain ⟨c, rfl⟩ := Quotient.exists_rep y
  refine ⟨c, c.property, fun x hx ↦ ?_⟩
  have := DFunLike.congr_fun hy (QuotientAddGroup.mk ⟨x, hx⟩)
  exact this

/-- Additive self-duality of a local field. For a fixed nontrivial continuous additive character
`ψ`, every nontrivial continuous additive character `ψ'` is `x ↦ ψ (β * x)` for a unique
`β : Fˣ`. See Dinakar Ramakrishnan and Robert J. Valenza, *Fourier Analysis on Number Fields*,
Proposition 7-1, and the proof of Proposition 2.12 of the depth-bounded paper. -/
theorem existsUnique_eq_mulShift_of_continuous {ψ ψ' : AddChar F ℂ}
    (hψc : Continuous ψ) (hψ : ψ ≠ 1) (hψ'c : Continuous ψ') (hψ' : ψ' ≠ 1) :
    ∃! β : Fˣ, ψ' = ψ.mulShift (β : F) := by
  have huniq (β β' : F) (h : ψ.mulShift β = ψ.mulShift β') : β = β' := by
    by_contra hne
    have hd : β - β' ≠ 0 := sub_ne_zero.2 hne
    refine hψ (DFunLike.ext _ _ fun y ↦ ?_)
    have h1 := DFunLike.congr_fun h (y / (β - β'))
    simp only [AddChar.mulShift_apply] at h1
    have h2 : ψ (β * (y / (β - β'))) = ψ (β' * (y / (β - β'))) * ψ y := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      field_simp
      ring
    rw [one_apply]
    exact (mul_eq_left₀ (ψ.val_isUnit _).ne_zero).1 (h2.symm.trans h1)
  obtain ⟨l, hl⟩ := exists_hasLevel_iff.2 ⟨hψc, hψ⟩
  obtain ⟨l', hl'⟩ := exists_hasLevel_iff.2 ⟨hψ'c, hψ'⟩
  let t : ℕ → Set F := fun N ↦
    {c | c ∈ 𝔭[F] (l - l') ∧ ∀ x ∈ 𝔭[F] (min (-(N : ℤ)) l'), ψ (c * x) = ψ' x}
  have ht_anti (N : ℕ) : t (N + 1) ⊆ t N := fun c hc ↦
    ⟨hc.1, fun x hx ↦ hc.2 x (primeZPow_antitone (by omega) hx)⟩
  have ht_ne (N : ℕ) : (t N).Nonempty := by
    obtain ⟨c, hc, h⟩ := exists_mul_eq_of_le hl hl' (min_le_right (-(N : ℤ)) l')
    exact ⟨c, hc, h⟩
  have ht_closed (N : ℕ) : IsClosed (t N) := by
    have : t N = (𝔭[F] (l - l') : Set F) ∩
        ⋂ x ∈ (𝔭[F] (min (-(N : ℤ)) l') : Set F), {c | ψ (c * x) = ψ' x} := by
      ext c
      simp [t]
    rw [this]
    exact (isClosed_primeZPow _).inter (isClosed_biInter fun x _ ↦
      isClosed_eq (hψc.comp (continuous_id.mul continuous_const)) continuous_const)
  have ht0 : IsCompact (t 0) :=
    (isCompact_primeZPow (l - l')).of_isClosed_subset (ht_closed 0) fun c hc ↦ hc.1
  obtain ⟨β, hβ⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t ht_anti ht_ne ht0 ht_closed
  have hβeq : ψ' = ψ.mulShift β := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [AddChar.mulShift_apply]
    by_cases hx : x = 0
    · rw [hx, mul_zero, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
    obtain ⟨v, hv⟩ := exists_normalizedValuation_coe hx
    have hmem : x ∈ 𝔭[F] (min (-(((-v).toNat : ℕ) : ℤ)) l') := by
      rw [mem_primeZPow, hv, WithTop.coe_le_coe]
      omega
    exact ((Set.mem_iInter.1 hβ _).2 x hmem).symm
  have hβ0 : β ≠ 0 := by
    rintro rfl
    refine hψ' (hβeq.trans (DFunLike.ext _ _ fun x ↦ ?_))
    rw [AddChar.mulShift_apply, zero_mul, AddChar.map_zero_eq_one, one_apply]
  exact ⟨Units.mk0 β hβ0, hβeq, fun γ hγ ↦ Units.ext (huniq _ _ (hγ.symm.trans hβeq))⟩

end WeilConverse.Shared
