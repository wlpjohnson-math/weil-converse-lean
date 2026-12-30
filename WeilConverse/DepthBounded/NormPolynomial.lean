module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.Vieta
public import WeilConverse.DepthBounded.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The norm polynomial (paper, Lemma 3.3)

Let `K/F` be finite separable of degree `k < n`, let `b ∈ K` have valuation `> -M`, and let
`P(X) = ∏_ι (X + ι(b))` over the `F`-embeddings `ι` of `K`. For `E/F` totally ramified of degree
`n` and `c ∈ E` with `v_E(c) = -(nM - 1)`, the paper shows `P(c) ∈ c^k U_E^{n-k}`.

The local fields are replaced by abstract data:

* `vF` and `vE` are additive valuations of `F` and `E` with values in `ℤ ∪ {∞}`, and
  `v_E = n v_F` on `F`;
* `w` is an additive valuation of an algebraically closed field `Ω ⊇ F`, with values in
  `ℚ ∪ {∞}`, extending `v_F`; it plays the role of the extension of `v_F` to `F̄`;
* the hypothesis `v_F(b) > -M` is `w (ι b) > -M` for every embedding `ι`. Over a local field all
  `ι b` have the same valuation `v_F(b)`.
-/

@[expose] public section

open Polynomial

namespace WeilConverse.DepthBounded

open IntermediateField Module

variable {F E K : Type*} (Ω : Type*) [Field F] [Field E] [Field K] [Field Ω]
  [Algebra F E] [Algebra F K] [Algebra F Ω]

variable (F) in
/-- The norm polynomial `P(X) = ∏_ι (X + ι(b))`, the product over the `F`-embeddings
`ι : K → Ω`. -/
noncomputable def normPoly [FiniteDimensional F K] (b : K) : Ω[X] :=
  ∏ ι : K →ₐ[F] Ω, (X + C (ι b))

/-- If `pb` is a power basis of a separable extension `L/F`, the product of the `X - σ pb.gen` over
the `F`-embeddings `σ` of `L` is the minimal polynomial of `pb.gen`. -/
private theorem prod_X_sub_C_powerBasis_gen {L : Type*} [Field L] [Algebra F L] [IsAlgClosed Ω]
    (pb : PowerBasis F L) (hs : IsSeparable F pb.gen) [Fintype (L →ₐ[F] Ω)] :
    ∏ σ : L →ₐ[F] Ω, (X - C (σ pb.gen)) = (minpoly F pb.gen).map (algebraMap F Ω) := by
  classical
  rw [(IsAlgClosed.splits ((minpoly F pb.gen).map (algebraMap F Ω))).eq_prod_roots_of_monic
    ((minpoly.monic pb.isIntegral_gen).map _)]
  rw [Fintype.prod_equiv pb.liftEquiv' (fun σ : L →ₐ[F] Ω => X - C (σ pb.gen))
    (fun x => X - C (x : Ω)) ?_]
  · rw [Finset.prod_mem_multiset _ _ (fun x => X - C x) (fun _ => rfl),
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr]
    exact nodup_roots (.map hs)
  · intro σ
    simp only [PowerBasis.liftEquiv'_apply_coe]

/-- The product of the `X - σ x` over the `F`-embeddings `σ` of `K` is a power of the minimal
polynomial of `x`. -/
private theorem prod_X_sub_C_algHom_eq [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [IsAlgClosed Ω] (x : K) :
    ∏ σ : K →ₐ[F] Ω, (X - C (σ x)) =
      ((minpoly F x) ^ finrank F⟮x⟯ K).map (algebraMap F Ω) := by
  have hx := Algebra.IsSeparable.isIntegral F x
  have h1 := Algebra.isSeparable_tower_bot_of_isSeparable F F⟮x⟯ K
  have h2 : Algebra.IsSeparable F⟮x⟯ K := Algebra.isSeparable_tower_top_of_isSeparable F F⟮x⟯ K
  let pb := adjoin.powerBasis hx
  let : Fintype (F⟮x⟯ →ₐ[F] Ω) := PowerBasis.AlgHom.fintype pb
  have hg : algebraMap F⟮x⟯ K pb.gen = x := by simp [pb]
  have hm : minpoly F pb.gen = minpoly F x :=
    (minpoly.algebraMap_eq (algebraMap F⟮x⟯ K).injective pb.gen).symm.trans
      (congrArg (minpoly F) hg)
  rw [Polynomial.map_pow, ← hm,
    ← prod_X_sub_C_powerBasis_gen Ω pb (Algebra.IsSeparable.isSeparable F _),
    Fintype.prod_equiv algHomEquivSigma (fun σ : K →ₐ[F] Ω => _) fun σ => X - C (σ.1 pb.gen),
    ← Finset.univ_sigma_univ, Finset.prod_sigma, ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun σ _ => ?_
    let : Algebra F⟮x⟯ Ω := σ.toRingHom.toAlgebra
    simp_rw [Finset.prod_const]
    congr
    exact AlgHom.card F⟮x⟯ K Ω
  · intro σ
    nth_rw 1 [← hg]
    simp only [algHomEquivSigma, Equiv.coe_fn_mk, AlgHom.domRestrict, AlgHom.comp_apply,
      IsScalarTower.coe_toAlgHom']

/-- Lemma 3.3, first assertion: `P ∈ F[X]`. -/
theorem normPoly_mem_lifts [FiniteDimensional F K] [Algebra.IsSeparable F K] [IsAlgClosed Ω]
    (b : K) : normPoly F Ω b ∈ lifts (algebraMap F Ω) := by
  refine ⟨(minpoly F (-b)) ^ finrank F⟮-b⟯ K, ?_⟩
  rw [coe_mapRingHom, ← prod_X_sub_C_algHom_eq Ω (-b)]
  simp [normPoly]

variable {Ω}

/-- Proof of Lemma 3.3: if all elements of `s` have valuation `> -M`, then their `j`-th elementary
symmetric function has valuation `> -jM`, for `j ≥ 1`. (It may be `0`, of valuation `∞`.) -/
theorem lt_addValuation_esymm (w : AddValuation Ω (WithTop ℚ)) (M : ℕ) (s : Multiset Ω)
    (hs : ∀ x ∈ s, ((-M : ℚ) : WithTop ℚ) < w x) {j : ℕ} (hj : 1 ≤ j) :
    ((-(j * M) : ℚ) : WithTop ℚ) < w (s.esymm j) := by
  -- a nonempty product of such elements has valuation `> -t.card * M`
  have hprod : ∀ t : Multiset Ω, (∀ x ∈ t, ((-M : ℚ) : WithTop ℚ) < w x) →
      ((-(t.card * M) : ℚ) : WithTop ℚ) ≤ w t.prod ∧
        (t ≠ 0 → ((-(t.card * M) : ℚ) : WithTop ℚ) < w t.prod) := by
    intro t
    induction t using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      intro ht
      have h1 := ht a (by simp)
      have h2 := (ih fun y hy => ht y (by simp [hy])).1
      have h3 : ((-((a ::ₘ t).card * M) : ℚ) : WithTop ℚ) < w (a ::ₘ t).prod := by
        have e : ((-((a ::ₘ t).card * M) : ℚ) : WithTop ℚ) =
            ((-M : ℚ) : WithTop ℚ) + ((-(t.card * M) : ℚ) : WithTop ℚ) := by
          rw [← WithTop.coe_add, Multiset.card_cons]
          congr 1
          push_cast
          ring
        rw [e, Multiset.prod_cons, w.map_mul]
        exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top h1 h2
      exact ⟨h3.le, fun _ => h3⟩
  have hsum : ∀ t : Multiset Ω, (∀ y ∈ t, ((-(j * M) : ℚ) : WithTop ℚ) < w y) →
      ((-(j * M) : ℚ) : WithTop ℚ) < w t.sum := by
    intro t
    induction t using Multiset.induction with
    | empty => intro _; rw [Multiset.sum_zero, w.map_zero]; exact WithTop.coe_lt_top _
    | cons a t ih =>
      intro ht
      rw [Multiset.sum_cons]
      exact w.map_lt_add (ht a (by simp)) (ih fun y hy => ht y (by simp [hy]))
  refine hsum _ fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨hle, rfl⟩ := Multiset.mem_powersetCard.1 ht
  refine (hprod t fun x hx => hs x (Multiset.mem_of_le hle hx)).2 ?_
  rintro rfl
  simp at hj

/-- An element of finite valuation is nonzero. -/
private theorem ne_zero_of_addValuation_eq {v : AddValuation E (WithTop ℤ)} {c : E} {z : ℤ}
    (hc : v c = (z : WithTop ℤ)) : c ≠ 0 := by
  rintro rfl
  rw [v.map_zero] at hc
  exact WithTop.top_ne_coe hc

/-- Proof of Lemma 3.3, the displayed estimate: if `A ∈ F` has `v_F(A) > -jM`, then
`v_E(A c^{-j}) ≥ n - j`, where `v_E(c) = -(nM - 1)`. -/
theorem le_addValuation_mul_zpow {n M : ℕ} (vF : AddValuation F (WithTop ℤ))
    (vE : AddValuation E (WithTop ℤ)) (hE : ∀ x : F, vE (algebraMap F E x) = n • vF x)
    {c : E} (hc : vE c = ((-(n * M - 1) : ℤ) : WithTop ℤ)) {j : ℕ} {A : F}
    (hA : ((-(j * M) : ℤ) : WithTop ℤ) < vF A) :
    ((n - j : ℤ) : WithTop ℤ) ≤ vE (algebraMap F E A * c ^ (-(j : ℤ))) := by
  have hc0 : c ≠ 0 := ne_zero_of_addValuation_eq hc
  by_cases hA0 : A = 0
  · simp [hA0]
  have hy0 : algebraMap F E A * c ^ (-(j : ℤ)) ≠ 0 :=
    mul_ne_zero (by simpa using hA0) (zpow_ne_zero _ hc0)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (vF.ne_top_iff.2 hA0)
  obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 (vE.ne_top_iff.2 hy0)
  have hcj : vE (c ^ j) = ((j * -(n * M - 1) : ℤ) : WithTop ℤ) := by
    rw [vE.map_pow, hc, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hmul : vE (algebraMap F E A * c ^ (-(j : ℤ))) + vE (c ^ j) = n • vF A := by
    rw [← vE.map_mul, ← hE, zpow_neg, zpow_natCast, inv_mul_cancel_right₀ (pow_ne_zero _ hc0)]
  rw [← hy, hcj, ← ha, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_inj,
    nsmul_eq_mul] at hmul
  rw [← ha, WithTop.coe_lt_coe] at hA
  rw [← hy, WithTop.coe_le_coe]
  have : (n : ℤ) * (1 - j * M) ≤ n * a :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  linear_combination this - hmul

/-- Lemma 3.3 in terms of coefficients: if `A_j ∈ F` has `v_F(A_j) > -jM` for `1 ≤ j ≤ k` and
`k < n`, then `1 + ∑_{j=1}^k A_j c^{-j} ∈ U_E^{n-k}`. -/
theorem one_add_sum_mem_unitFiltration {n M k : ℕ} (vF : AddValuation F (WithTop ℤ))
    (vE : AddValuation E (WithTop ℤ)) (hE : ∀ x : F, vE (algebraMap F E x) = n • vF x)
    {c : E} (hc : vE c = ((-(n * M - 1) : ℤ) : WithTop ℤ)) (hkn : k < n) (A : ℕ → F)
    (hA : ∀ j ∈ Finset.Icc 1 k, ((-(j * M) : ℤ) : WithTop ℤ) < vF (A j)) :
    ∃ u ∈ unitFiltration vE (n - k),
      (u : E) = 1 + ∑ j ∈ Finset.Icc 1 k, algebraMap F E (A j) * c ^ (-(j : ℤ)) := by
  set S := ∑ j ∈ Finset.Icc 1 k, algebraMap F E (A j) * c ^ (-(j : ℤ))
  have h : (((n - k : ℕ) : ℤ) : WithTop ℤ) ≤ vE S := by
    refine vE.map_le_sum fun j hj =>
      le_trans ?_ (le_addValuation_mul_zpow vF vE hE hc (hA j hj))
    have := (Finset.mem_Icc.1 hj).2
    exact WithTop.coe_le_coe.2 (by omega)
  have h0 : 1 + S ≠ 0 := by
    intro h0
    rw [eq_neg_of_add_eq_zero_right h0, vE.map_neg, vE.map_one, ← WithTop.coe_zero,
      WithTop.coe_le_coe] at h
    omega
  exact ⟨Units.mk0 _ h0, (mem_unitFiltration_of_pos (by omega)).2 (by simpa using h), rfl⟩

/-- A monic polynomial of degree `k` with the coefficient bounds of Lemma 3.3 evaluates
at `c` to `c^k` times a principal unit. -/
theorem aeval_mem_of_coeff_bounds {n M k : ℕ} (vF : AddValuation F (WithTop ℤ))
    (vE : AddValuation E (WithTop ℤ)) (hE : ∀ x : F, vE (algebraMap F E x) = n • vF x)
    (hkn : k < n) {c : E} (hc : vE c = ((-(n * M - 1) : ℤ) : WithTop ℤ))
    {P : F[X]} (hdeg : P.natDegree = k) (hlead : P.coeff k = 1)
    (hA : ∀ j ∈ Finset.Icc 1 k, ((-(j * M) : ℤ) : WithTop ℤ) < vF (P.coeff (k - j))) :
    ∃ u ∈ unitFiltration vE (n - k), aeval c P = c ^ k * (u : E) := by
  obtain ⟨u, hu, hu'⟩ :=
    one_add_sum_mem_unitFiltration vF vE hE hc hkn (fun j => P.coeff (k - j)) hA
  refine ⟨u, hu, ?_⟩
  have hc0 : c ≠ 0 := ne_zero_of_addValuation_eq hc
  -- it remains to see that `P(c) = c ^ k * (1 + ∑ j, A_j c ^ (-j))`
  have hIcc : ∀ f : ℕ → E, ∑ j ∈ Finset.Icc 1 k, f j = ∑ j ∈ Finset.range k, f (j + 1) := by
    intro f
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 k 1]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [hu', aeval_eq_sum_range, hdeg, ← Finset.sum_range_reflect, Finset.sum_range_succ',
    mul_add, mul_one, add_comm]
  congr 1
  · simp [hlead]
  · rw [Finset.mul_sum, hIcc]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have hpow : c ^ k = c ^ (k - (j + 1)) * c ^ (j + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : j + 1 ≤ k)]
    rw [show k + 1 - 1 - (j + 1) = k - (j + 1) by omega, Algebra.smul_def, zpow_neg,
      zpow_natCast, hpow]
    field_simp

/-- **Lemma 3.3** (the norm polynomial), for abstract valuations. Let `K/F` be finite separable of
degree `k < n` and `b ∈ K` with all conjugates of valuation `> -M` (`b = 0` is allowed). If
`P ∈ F[X]` is the norm polynomial `∏_ι (X + ι(b))` and `v_E(c) = -(nM - 1)`, then
`P(c) ∈ c^k U_E^{n-k}`. -/
theorem aeval_normPoly_mem [FiniteDimensional F K] [Algebra.IsSeparable F K] [IsAlgClosed Ω]
    {n M k : ℕ} (vF : AddValuation F (WithTop ℤ)) (vE : AddValuation E (WithTop ℤ))
    (w : AddValuation Ω (WithTop ℚ))
    (hE : ∀ x : F, vE (algebraMap F E x) = n • vF x)
    (hΩ : ∀ x : F, w (algebraMap F Ω x) = (vF x).map (Int.cast : ℤ → ℚ))
    (hk : Module.finrank F K = k) (hkn : k < n)
    {b : K} (hb : ∀ ι : K →ₐ[F] Ω, ((-M : ℚ) : WithTop ℚ) < w (ι b))
    {c : E} (hc : vE c = ((-(n * M - 1) : ℤ) : WithTop ℤ))
    {P : F[X]} (hP : P.map (algebraMap F Ω) = normPoly F Ω b) :
    ∃ u ∈ unitFiltration vE (n - k), aeval c P = c ^ k * (u : E) := by
  classical
  -- the multiset of conjugates of `b`
  let s : Multiset Ω := (Finset.univ : Finset (K →ₐ[F] Ω)).val.map fun ι => ι b
  have hs : s.card = k := by
    simp only [s, Multiset.card_map, Finset.card_val, Finset.card_univ]
    rw [← hk]
    exact AlgHom.card F K Ω
  have hP' : P.map (algebraMap F Ω) = (s.map fun r => X + C r).prod := by
    rw [hP]
    simp only [s, Multiset.map_map]
    rfl
  -- the coefficients of `P` are the elementary symmetric functions of the conjugates
  have hco : ∀ j ≤ k, algebraMap F Ω (P.coeff (k - j)) = s.esymm j := by
    intro j hj
    rw [← coeff_map, hP', Multiset.prod_X_add_C_coeff s (by omega)]
    congr 1
    omega
  have hdeg : P.natDegree = k := by
    rw [← natDegree_map (algebraMap F Ω), hP', natDegree_multiset_prod_of_monic]
    · simp [Multiset.map_map, hs]
    · intro q hq
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
      exact monic_X_add_C r
  have hlead : P.coeff k = 1 := by
    apply (algebraMap F Ω).injective
    simpa [Multiset.esymm] using hco 0 (Nat.zero_le _)
  have hA : ∀ j ∈ Finset.Icc 1 k, ((-(j * M) : ℤ) : WithTop ℤ) < vF (P.coeff (k - j)) := by
    intro j hj
    have hj := Finset.mem_Icc.1 hj
    have h := lt_addValuation_esymm w M s (by simpa [s] using hb) hj.1
    rw [← hco j hj.2, hΩ] at h
    revert h
    cases vF (P.coeff (k - j)) with
    | top => exact fun _ => WithTop.coe_lt_top _
    | coe a =>
      intro h
      rw [WithTop.map_coe, WithTop.coe_lt_coe] at h
      exact WithTop.coe_lt_coe.2 (by exact_mod_cast h)
  exact aeval_mem_of_coeff_bounds vF vE hE hkn hc hdeg hlead hA

end WeilConverse.DepthBounded
