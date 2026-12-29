module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.Vieta
public import WeilConverse.DepthBounded.Basic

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

variable {F E K : Type*} (Ω : Type*) [Field F] [Field E] [Field K] [Field Ω]
  [Algebra F E] [Algebra F K] [Algebra F Ω]

variable (F) in
/-- The norm polynomial `P(X) = ∏_ι (X + ι(b))`, the product over the `F`-embeddings
`ι : K → Ω`. -/
noncomputable def normPoly [FiniteDimensional F K] (b : K) : Ω[X] :=
  ∏ ι : K →ₐ[F] Ω, (X + C (ι b))

/-- Lemma 3.3, first assertion: `P ∈ F[X]`. -/
theorem normPoly_mem_lifts [FiniteDimensional F K] [Algebra.IsSeparable F K] [IsAlgClosed Ω]
    (b : K) : normPoly F Ω b ∈ lifts (algebraMap F Ω) := by
  sorry

variable {Ω}

/-- Proof of Lemma 3.3: if all elements of `s` have valuation `> -M`, then their `j`-th elementary
symmetric function has valuation `> -jM`, for `j ≥ 1`. (It may be `0`, of valuation `∞`.) -/
theorem lt_addValuation_esymm (w : AddValuation Ω (WithTop ℚ)) (M : ℕ) (s : Multiset Ω)
    (hs : ∀ x ∈ s, ((-M : ℚ) : WithTop ℚ) < w x) {j : ℕ} (hj : 1 ≤ j) :
    ((-(j * M) : ℚ) : WithTop ℚ) < w (s.esymm j) := by
  sorry

/-- Proof of Lemma 3.3, the displayed estimate: if `A ∈ F` has `v_F(A) > -jM`, then
`v_E(A c^{-j}) ≥ n - j`, where `v_E(c) = -(nM - 1)`. -/
theorem le_addValuation_mul_zpow {n M : ℕ} (vF : AddValuation F (WithTop ℤ))
    (vE : AddValuation E (WithTop ℤ)) (hE : ∀ x : F, vE (algebraMap F E x) = n • vF x)
    {c : E} (hc : vE c = ((-(n * M - 1) : ℤ) : WithTop ℤ)) {j : ℕ} {A : F}
    (hA : ((-(j * M) : ℤ) : WithTop ℤ) < vF A) :
    ((n - j : ℤ) : WithTop ℤ) ≤ vE (algebraMap F E A * c ^ (-(j : ℤ))) := by
  sorry

/-- Lemma 3.3 in terms of coefficients: if `A_j ∈ F` has `v_F(A_j) > -jM` for `1 ≤ j ≤ k` and
`k < n`, then `1 + ∑_{j=1}^k A_j c^{-j} ∈ U_E^{n-k}`. -/
theorem one_add_sum_mem_unitFiltration {n M k : ℕ} (vF : AddValuation F (WithTop ℤ))
    (vE : AddValuation E (WithTop ℤ)) (hE : ∀ x : F, vE (algebraMap F E x) = n • vF x)
    {c : E} (hc : vE c = ((-(n * M - 1) : ℤ) : WithTop ℤ)) (hkn : k < n) (A : ℕ → F)
    (hA : ∀ j ∈ Finset.Icc 1 k, ((-(j * M) : ℤ) : WithTop ℤ) < vF (A j)) :
    ∃ u ∈ unitFiltration vE (n - k),
      (u : E) = 1 + ∑ j ∈ Finset.Icc 1 k, algebraMap F E (A j) * c ^ (-(j : ℤ)) := by
  sorry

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
  sorry

end WeilConverse.DepthBounded
