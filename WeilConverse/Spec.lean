module

public import WeilConverse.DepthBounded.Basic
public import WeilConverse.DepthBounded.NormPolynomial
public import WeilConverse.DepthBounded.QuadraticCharacter
public import WeilConverse.DepthBounded.SeparatingTwist
public import WeilConverse.DepthBounded.DepthArithmetic
public import WeilConverse.DepthBounded.Construction
public import WeilConverse.DepthBounded.CharacterForms
public import WeilConverse.DepthBounded.DepthTwoPairs

/-!
# Specification

The approved definitions and statements, frozen for audit.

* Each `spec_<name>` restates an approved statement in full and is proved by direct reference
  to the project theorem `<name>`.
* Each definition used in a statement, including each assumption package, is pinned by a
  `#guard_msgs in #print` of its current form.
* Each theorem has a `#print axioms` guard expecting exactly the standard axioms it uses,
  among `propext`, `Classical.choice` and `Quot.sound`; the guards of a stage are enabled at that
  stage's proof gate.

This file changes only at gates: new spec theorems and definition guards at a statement gate,
uncommented axiom guards at a proof gate.

Stages so far:

* Depth-bounded paper, finite core (DB2): proof gate. The statements are proved.
* Depth-bounded paper, character forms (DB3): statement gate. The statements await their proofs,
  and their axiom guards are commented out. The definitions of `LocalConstants` that they use
  (`tateEpsilon`, `conductorExponent`, `depth`, `IsLeadingElement`, `normPullback`, …) are pinned
  in the `Spec.lean` of that library.
-/

set_option linter.style.longLine false

public section

open WeilConverse.DepthBounded Polynomial IntermediateField

/-! ## Definitions (DB2) -/

/--
info: @[expose] def WeilConverse.DepthBounded.unitFiltration.{u_1} : {E : Type u_1} →
  [inst : Field E] → AddValuation E (WithTop ℤ) → ℕ → Subgroup Eˣ :=
fun {E} [Field E] v m ↦ { carrier := {u | v ↑u = 0 ∧ ↑↑m ≤ v (↑u - 1)}, mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
-/
#guard_msgs in
#print unitFiltration

/--
info: @[expose] def WeilConverse.DepthBounded.normPoly.{u_1, u_3, u_4} : (F : Type u_1) →
  {K : Type u_3} →
    (Ω : Type u_4) →
      [inst : Field F] →
        [inst_1 : Field K] →
          [inst_2 : Field Ω] → [inst_3 : Algebra F K] → [Algebra F Ω] → [FiniteDimensional F K] → K → Ω[X] :=
fun F {K} Ω [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω] [FiniteDimensional F K] b ↦ ∏ ι, (X + C (ι b))
-/
#guard_msgs in
#print normPoly

/--
info: @[expose] def WeilConverse.DepthBounded.phi.{u_1} : {k : Type u_1} → [Field k] → ℕ → k → k → k → k :=
fun {k} [Field k] n b x y ↦ b * x + ↑n * (y - x ^ 2 / 2)
-/
#guard_msgs in
#print phi

/--
info: @[expose] def WeilConverse.DepthBounded.traceChar.{u_1, u_2} : {kF : Type u_1} →
  (kK : Type u_2) → [inst : Field kF] → [inst_1 : Field kK] → [Algebra kF kK] → AddChar kF ℂ → AddChar kK ℂ :=
fun {kF} kK [Field kF] [Field kK] [Algebra kF kK] lam ↦ lam.compAddMonoidHom (Algebra.trace kF kK).toAddMonoidHom
-/
#guard_msgs in
#print traceChar

/--
info: @[expose] def WeilConverse.DepthBounded.xi.{u_1, u_2} : {kF : Type u_1} →
  {kK : Type u_2} → [inst : Field kF] → [inst_1 : Field kK] → [Algebra kF kK] → AddChar kF ℂ → ℕ → kF → kK → kK → ℂ :=
fun {kF} {kK} [Field kF] [Field kK] [Algebra kF kK] lam n b x y ↦ (traceChar kK lam) (phi n ((algebraMap kF kK) b) x y)
-/
#guard_msgs in
#print xi

/--
info: @[expose] def WeilConverse.DepthBounded.quadSum.{u_1, u_2} : {kF : Type u_1} →
  (kK : Type u_2) →
    [inst : Field kF] → [inst_1 : Field kK] → [Algebra kF kK] → [Fintype kK] → AddChar kF ℂ → ℕ → kF → ℂ :=
fun {kF} kK [Field kF] [Field kK] [Algebra kF kK] [Fintype kK] lam n b ↦
  ∑ x, (traceChar kK lam) (↑n * x ^ 2 / 2 - (algebraMap kF kK) b * x)
-/
#guard_msgs in
#print quadSum

/--
info: @[expose] def WeilConverse.DepthBounded.sepQuotient.{u_1} : {κ : Type u_1} →
  [inst : Field κ] → AddChar κ ℂ → ℕ → κ → κ → κ → ℂ :=
fun {κ} [Field κ] lam k b v w ↦ lam ((-1) ^ k * (2 * b) * v * (w ^ k)⁻¹)
-/
#guard_msgs in
#print sepQuotient

/-! ## Unit filtration (DB2)

These lemmas show that `unitFiltration` is the paper's `U_E^m`. -/

theorem spec_mem_unitFiltration_zero {E : Type*} [Field E] {v : AddValuation E (WithTop ℤ)}
    {u : Eˣ} : u ∈ unitFiltration v 0 ↔ v (u : E) = 0 :=
  mem_unitFiltration_zero

theorem spec_mem_unitFiltration_of_pos {E : Type*} [Field E] {v : AddValuation E (WithTop ℤ)}
    {m : ℕ} (hm : 0 < m) {u : Eˣ} :
    u ∈ unitFiltration v m ↔ ((m : ℤ) : WithTop ℤ) ≤ v ((u : E) - 1) :=
  mem_unitFiltration_of_pos hm

/-! ## Lemma 3.3 (DB2) -/

theorem spec_normPoly_mem_lifts {F K : Type*} (Ω : Type*) [Field F] [Field K] [Field Ω]
    [Algebra F K] [Algebra F Ω] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [IsAlgClosed Ω] (b : K) : normPoly F Ω b ∈ lifts (algebraMap F Ω) :=
  normPoly_mem_lifts Ω b

theorem spec_lt_addValuation_esymm {Ω : Type*} [Field Ω] (w : AddValuation Ω (WithTop ℚ)) (M : ℕ)
    (s : Multiset Ω) (hs : ∀ x ∈ s, ((-M : ℚ) : WithTop ℚ) < w x) {j : ℕ} (hj : 1 ≤ j) :
    ((-(j * M) : ℚ) : WithTop ℚ) < w (s.esymm j) :=
  lt_addValuation_esymm w M s hs hj

theorem spec_le_addValuation_mul_zpow {F E : Type*} [Field F] [Field E] [Algebra F E] {n M : ℕ}
    (vF : AddValuation F (WithTop ℤ)) (vE : AddValuation E (WithTop ℤ))
    (hE : ∀ x : F, vE (algebraMap F E x) = n • vF x)
    {c : E} (hc : vE c = ((-(n * M - 1) : ℤ) : WithTop ℤ)) {j : ℕ} {A : F}
    (hA : ((-(j * M) : ℤ) : WithTop ℤ) < vF A) :
    ((n - j : ℤ) : WithTop ℤ) ≤ vE (algebraMap F E A * c ^ (-(j : ℤ))) :=
  le_addValuation_mul_zpow vF vE hE hc hA

theorem spec_one_add_sum_mem_unitFiltration {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n M k : ℕ} (vF : AddValuation F (WithTop ℤ)) (vE : AddValuation E (WithTop ℤ))
    (hE : ∀ x : F, vE (algebraMap F E x) = n • vF x)
    {c : E} (hc : vE c = ((-(n * M - 1) : ℤ) : WithTop ℤ)) (hkn : k < n) (A : ℕ → F)
    (hA : ∀ j ∈ Finset.Icc 1 k, ((-(j * M) : ℤ) : WithTop ℤ) < vF (A j)) :
    ∃ u ∈ unitFiltration vE (n - k),
      (u : E) = 1 + ∑ j ∈ Finset.Icc 1 k, algebraMap F E (A j) * c ^ (-(j : ℤ)) :=
  one_add_sum_mem_unitFiltration vF vE hE hc hkn A hA

theorem spec_aeval_normPoly_mem {F E K Ω : Type*} [Field F] [Field E] [Field K] [Field Ω]
    [Algebra F E] [Algebra F K] [Algebra F Ω] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [IsAlgClosed Ω] {n M k : ℕ}
    (vF : AddValuation F (WithTop ℤ)) (vE : AddValuation E (WithTop ℤ))
    (w : AddValuation Ω (WithTop ℚ))
    (hE : ∀ x : F, vE (algebraMap F E x) = n • vF x)
    (hΩ : ∀ x : F, w (algebraMap F Ω x) = (vF x).map (Int.cast : ℤ → ℚ))
    (hk : Module.finrank F K = k) (hkn : k < n)
    {b : K} (hb : ∀ ι : K →ₐ[F] Ω, ((-M : ℚ) : WithTop ℚ) < w (ι b))
    {c : E} (hc : vE c = ((-(n * M - 1) : ℤ) : WithTop ℤ))
    {P : F[X]} (hP : P.map (algebraMap F Ω) = normPoly F Ω b) :
    ∃ u ∈ unitFiltration vE (n - k), aeval c P = c ^ k * (u : E) :=
  aeval_normPoly_mem vF vE w hE hΩ hk hkn hb hc hP

/-! ## Lemma 4.1(i) and Proposition 4.2(ii) (DB2) -/

theorem spec_pow_three_dvd_mul_sub {R : Type*} [CommRing R] (t x y x' y' : R) :
    t ^ 3 ∣ (1 + x * t + y * t ^ 2) * (1 + x' * t + y' * t ^ 2)
      - (1 + (x + x') * t + (y + y' + x * x') * t ^ 2) :=
  pow_three_dvd_mul_sub t x y x' y'

theorem spec_phi_add {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ) (b x y x' y' : k) :
    phi n b (x + x') (y + y' + x * x') = phi n b x y + phi n b x' y' :=
  phi_add h2 n b x y x' y'

theorem spec_xi_mul {kF kK : Type*} [Field kF] [Field kK] [Algebra kF kK] (h2 : (2 : kF) ≠ 0)
    (lam : AddChar kF ℂ) (n : ℕ) (b : kF) (x y x' y' : kK) :
    xi lam n b (x + x') (y + y' + x * x') = xi lam n b x y * xi lam n b x' y' :=
  xi_mul h2 lam n b x y x' y'

theorem spec_xi_zero_zero {kF kK : Type*} [Field kF] [Field kK] [Algebra kF kK]
    (lam : AddChar kF ℂ) (n : ℕ) (b : kF) : xi lam n b (0 : kK) 0 = 1 :=
  xi_zero_zero lam n b

theorem spec_quadSum_neg {kF kK : Type*} [Field kF] [Field kK] [Algebra kF kK] [Fintype kK]
    (lam : AddChar kF ℂ) (n : ℕ) (b : kF) : quadSum kK lam n (-b) = quadSum kK lam n b :=
  quadSum_neg lam n b

/-! ## Proposition 4.3 (DB2) -/

theorem spec_prod_one_add_mul_aroots {E : Type*} [Field E] (Ω : Type*) [Field Ω] [Algebra E Ω]
    [IsAlgClosed Ω] {k : ℕ} (hk : 0 < k) (a c : E) :
    (((X ^ k - C a : E[X]).aroots Ω).map fun x => 1 + algebraMap E Ω c * x).prod =
      algebraMap E Ω (1 - (-c) ^ k * a) :=
  prod_one_add_mul_aroots Ω hk a c

theorem spec_norm_eq_neg_one_pow_mul {E L : Type*} [Field E] [Field L] [Algebra E L] {k : ℕ}
    (hk : 0 < k) {a : E} {ϖK : L} (hmin : minpoly E ϖK = X ^ k - C a) (hgen : E⟮ϖK⟯ = ⊤) :
    Algebra.norm E ϖK = (-1) ^ (k + 1) * a :=
  norm_eq_neg_one_pow_mul hk hmin hgen

theorem spec_norm_one_add_mul {E L : Type*} [Field E] [Field L] [Algebra E L] {k : ℕ}
    (hk : 0 < k) {a : E} {ϖK : L} (hmin : minpoly E ϖK = X ^ k - C a) (hgen : E⟮ϖK⟯ = ⊤)
    (c : E) : Algebra.norm E (1 + algebraMap E L c * ϖK) = 1 - (-c) ^ k * a :=
  norm_one_add_mul hk hmin hgen c

theorem spec_norm_leadingElement {E L : Type*} [Field E] [Field L] [Algebra E L] {k : ℕ}
    (hk : 0 < k) {v w t : E} (hv : v ≠ 0) (hw : w ≠ 0) (ht : t ≠ 0) {ϖK : L}
    (hmin : minpoly E ϖK = X ^ k - C (v * t ^ (2 * k + 1))) (hgen : E⟮ϖK⟯ = ⊤) :
    Algebra.norm E (algebraMap E L w * ϖK⁻¹ + algebraMap E L (t ^ 2)⁻¹) =
      w ^ k * ((-1) ^ (k + 1) * (v * t ^ (2 * k + 1)))⁻¹ *
        (1 - (-1) ^ k * v * (w ^ k)⁻¹ * t) :=
  norm_leadingElement hk hv hw ht hmin hgen

theorem spec_exists_sepQuotient_ne_one {κ : Type*} [Field κ] (h2 : (2 : κ) ≠ 0)
    {lam : AddChar κ ℂ} (hlam : lam ≠ 1) (k : ℕ) {b : κ} (hb : b ≠ 0) {w : κ} (hw : w ≠ 0) :
    ∃ v : κ, v ≠ 0 ∧ sepQuotient lam k b v w ≠ 1 :=
  exists_sepQuotient_ne_one h2 hlam k hb hw

theorem spec_sepQuotient_ne_one_of_prime_card {κ : Type*} [Field κ] (hκ : (Nat.card κ).Prime)
    (h2 : (2 : κ) ≠ 0) {lam : AddChar κ ℂ} (hlam : lam ≠ 1) (k : ℕ) {b : κ} (hb : b ≠ 0)
    {v w : κ} (hv : v ≠ 0) (hw : w ≠ 0) : sepQuotient lam k b v w ≠ 1 :=
  sepQuotient_ne_one_of_prime_card hκ h2 hlam k hb hv hw

/-! ## Arithmetic of Corollary B, Theorem C(ii), Corollaries 4.4 and 5.1 (DB2) -/

theorem spec_half_le_sub_two {n : ℕ} (hn : 3 ≤ n) : n / 2 ≤ n - 2 :=
  half_le_sub_two hn

theorem spec_mul_one_sub_inv_lt_one {n : ℕ} (hn : 3 ≤ n) {C : ℝ} (hC : C < n / (n - 1)) :
    C * (1 - 1 / n) < 1 :=
  mul_one_sub_inv_lt_one hn hC

theorem spec_mul_two_div_lt_one_div {n k : ℕ} (hn : 3 ≤ n) {C : ℝ} (hC : C < n / (n - 1))
    (hk : 1 ≤ k) (hkn : k ≤ (n - 1) / 2) : C * (2 / n) < 1 / k :=
  mul_two_div_lt_one_div hn hC hk hkn

theorem spec_exists_mul_sub_half_lt {C : ℝ} (hC : C < 1) :
    ∃ M : ℕ, 2 ≤ M ∧ C * (M - 1 / 2) < M - 1 ∧
      ∀ d : ℤ, (d : ℝ) ≤ C * (M - 1 / 2) → d ≤ M - 2 :=
  exists_mul_sub_half_lt hC

theorem spec_two_div_sub_one_le_one_div {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ (n - 1) / 2) : (2 : ℝ) / (n - 1) ≤ 1 / k :=
  two_div_sub_one_le_one_div hn hk hkn

theorem spec_two_div_sub_one_lt_one_div {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hkn : k < (n - 1) / 2) : (2 : ℝ) / (n - 1) < 1 / k :=
  two_div_sub_one_lt_one_div hn hk hkn

theorem spec_one_div_half_eq {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (1 : ℝ) / ((n - 1) / 2 : ℕ) = 2 / (n - 1) ∧
      (2 : ℝ) / (n - 1) = n / (n - 1) * (2 / n) :=
  one_div_half_eq hn hodd

theorem spec_mul_sub_inv_lt_iff {n M : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ M) (C : ℝ) :
    C * (M - 1 / n) < M ↔ C < n * M / (n * M - 1) :=
  mul_sub_inv_lt_iff hn hM C

theorem spec_mul_two_div_lt_iff {n : ℕ} (hn : 3 ≤ n) (C : ℝ) :
    C * (2 / n) < 2 / (n - 1) ↔ C < n / (n - 1) :=
  mul_two_div_lt_iff hn C

theorem spec_mul_div_mul_sub_one_le {n M : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ M) :
    (n * M : ℝ) / (n * M - 1) ≤ n / (n - 1) :=
  mul_div_mul_sub_one_le hn hM

theorem spec_le_mul_sub_inv_and_ceil_eq {n M : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ M) :
    (M : ℝ) ≤ n / (n - 1) * (M - 1 / n) ∧ ⌈(M : ℝ) - 1 / n⌉ = M :=
  le_mul_sub_inv_and_ceil_eq hn hM

theorem spec_two_div_sub_one_le_one_and_ceil_eq {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) / (n - 1) ≤ 1 ∧ ⌈(2 : ℝ) / n⌉ = 1 :=
  two_div_sub_one_le_one_and_ceil_eq hn

/-! ## Axiom guards (DB2) -/

/-- info: 'WeilConverse.DepthBounded.mem_unitFiltration_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_unitFiltration_zero

/-- info: 'WeilConverse.DepthBounded.mem_unitFiltration_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_unitFiltration_of_pos

/-- info: 'WeilConverse.DepthBounded.normPoly_mem_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normPoly_mem_lifts

/-- info: 'WeilConverse.DepthBounded.lt_addValuation_esymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lt_addValuation_esymm

/-- info: 'WeilConverse.DepthBounded.le_addValuation_mul_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_addValuation_mul_zpow

/-- info: 'WeilConverse.DepthBounded.one_add_sum_mem_unitFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_add_sum_mem_unitFiltration

/-- info: 'WeilConverse.DepthBounded.aeval_normPoly_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aeval_normPoly_mem

/-- info: 'WeilConverse.DepthBounded.pow_three_dvd_mul_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pow_three_dvd_mul_sub

/-- info: 'WeilConverse.DepthBounded.phi_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms phi_add

/-- info: 'WeilConverse.DepthBounded.xi_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xi_mul

/-- info: 'WeilConverse.DepthBounded.xi_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xi_zero_zero

/-- info: 'WeilConverse.DepthBounded.quadSum_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quadSum_neg

/-- info: 'WeilConverse.DepthBounded.prod_one_add_mul_aroots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_one_add_mul_aroots

/-- info: 'WeilConverse.DepthBounded.norm_eq_neg_one_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_eq_neg_one_pow_mul

/-- info: 'WeilConverse.DepthBounded.norm_one_add_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_one_add_mul

/-- info: 'WeilConverse.DepthBounded.norm_leadingElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_leadingElement

/-- info: 'WeilConverse.DepthBounded.exists_sepQuotient_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_sepQuotient_ne_one

/-- info: 'WeilConverse.DepthBounded.sepQuotient_ne_one_of_prime_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sepQuotient_ne_one_of_prime_card

/-- info: 'WeilConverse.DepthBounded.half_le_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms half_le_sub_two

/-- info: 'WeilConverse.DepthBounded.mul_one_sub_inv_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_one_sub_inv_lt_one

/-- info: 'WeilConverse.DepthBounded.mul_two_div_lt_one_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_two_div_lt_one_div

/-- info: 'WeilConverse.DepthBounded.exists_mul_sub_half_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_mul_sub_half_lt

/-- info: 'WeilConverse.DepthBounded.two_div_sub_one_le_one_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_div_sub_one_le_one_div

/-- info: 'WeilConverse.DepthBounded.two_div_sub_one_lt_one_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_div_sub_one_lt_one_div

/-- info: 'WeilConverse.DepthBounded.one_div_half_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_div_half_eq

/-- info: 'WeilConverse.DepthBounded.mul_sub_inv_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_sub_inv_lt_iff

/-- info: 'WeilConverse.DepthBounded.mul_two_div_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_two_div_lt_iff

/-- info: 'WeilConverse.DepthBounded.mul_div_mul_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_div_mul_sub_one_le

/-- info: 'WeilConverse.DepthBounded.le_mul_sub_inv_and_ceil_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_mul_sub_inv_and_ceil_eq

/--
info: 'WeilConverse.DepthBounded.two_div_sub_one_le_one_and_ceil_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_div_sub_one_le_one_and_ceil_eq

section DB3

open ValuativeRel
open scoped LocalConstants
open LocalConstants (traceLift HasLevel IsSmooth IsLeadingElement IsTame conductorExponent depth
  normPullback ramificationIdx tateEpsilon)

/-! ## Definitions (DB3) -/

/--
info: @[expose] def WeilConverse.DepthBounded.residueChar.{u_1} : {F : Type u_1} →
  [inst : Field F] →
    [inst_1 : ValuativeRel F] →
      [inst_2 : TopologicalSpace F] →
        [inst_3 : IsNonarchimedeanLocalField F] → (ψ : AddChar F ℂ) → HasLevel ψ 1 → AddChar 𝓀[F] ℂ :=
fun {F} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] ψ hψ ↦
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift (Submodule.toAddSubgroup 𝓂[F])
      (AddChar.toAddMonoidHomEquiv (ψ.compAddMonoidHom 𝒪[F].subtype.toAddMonoidHom)) ⋯)
-/
#guard_msgs in
#print residueChar

/--
info: structure WeilConverse.DepthBounded.IsKummerSetup.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] (n : ℕ) (ϖ : F) (t : Eˣ) : Prop
number of parameters: 11
fields:
  WeilConverse.DepthBounded.IsKummerSetup.two_le : 2 ≤ n
  WeilConverse.DepthBounded.IsKummerSetup.lt_ringChar : n < ringChar 𝓀[F]
  WeilConverse.DepthBounded.IsKummerSetup.exists_isPrimitiveRoot : ∃ ζ, IsPrimitiveRoot ζ n
  WeilConverse.DepthBounded.IsKummerSetup.normalizedValuation_eq_one : 𝓋[F] ϖ = 1
  WeilConverse.DepthBounded.IsKummerSetup.pow_eq : ↑t ^ n = (algebraMap F E) ϖ
  WeilConverse.DepthBounded.IsKummerSetup.adjoin_eq_top : F⟮↑t⟯ = ⊤
constructor:
  WeilConverse.DepthBounded.IsKummerSetup.mk.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] {n : ℕ} {ϖ : F} {t : Eˣ}
    (two_le : 2 ≤ n) (lt_ringChar : n < ringChar 𝓀[F]) (exists_isPrimitiveRoot : ∃ ζ, IsPrimitiveRoot ζ n)
    (normalizedValuation_eq_one : 𝓋[F] ϖ = 1) (pow_eq : ↑t ^ n = (algebraMap F E) ϖ) (adjoin_eq_top : F⟮↑t⟯ = ⊤) :
    IsKummerSetup n ϖ t
-/
#guard_msgs in
#print IsKummerSetup

/--
info: @[expose] def WeilConverse.DepthBounded.galConj.{u_1, u_2} : {F : Type u_1} →
  {E : Type u_2} → [inst : Field F] → [inst_1 : Field E] → [inst_2 : Algebra F E] → Gal(E/F) → (Eˣ →* ℂˣ) → Eˣ →* ℂˣ :=
fun {F} {E} [Field F] [Field E] [Algebra F E] g θ ↦ θ.comp (Units.map ↑g)
-/
#guard_msgs in
#print galConj

/--
info: @[expose] def WeilConverse.DepthBounded.leadElt.{u_2} : {E : Type u_2} → [inst : Field E] → Eˣ → ℕ → Eˣ :=
fun {E} [Field E] t W ↦ t ^ (-↑W)
-/
#guard_msgs in
#print leadElt

/--
info: structure WeilConverse.DepthBounded.IsXi.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [Field E] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] (ψ : AddChar F ℂ) (t : Eˣ) (W : ℕ) (ξ : Eˣ →* ℂˣ) :
  Prop
number of parameters: 12
fields:
  WeilConverse.DepthBounded.IsXi.conductorExponent_eq : conductorExponent ξ = W + 1
  WeilConverse.DepthBounded.IsXi.isLeadingElement : IsLeadingElement (traceLift E ψ) ξ ↑(leadElt t W)
  WeilConverse.DepthBounded.IsXi.map_t : ξ t = 1
constructor:
  WeilConverse.DepthBounded.IsXi.mk.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] {ψ : AddChar F ℂ} {t : Eˣ} {W : ℕ} {ξ : Eˣ →* ℂˣ}
    (conductorExponent_eq : conductorExponent ξ = W + 1)
    (isLeadingElement : IsLeadingElement (traceLift E ψ) ξ ↑(leadElt t W)) (map_t : ξ t = 1) : IsXi ψ t W ξ
-/
#guard_msgs in
#print IsXi

/--
info: structure WeilConverse.DepthBounded.IsMu.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] (lam : AddChar 𝓀[F] ℂ) (a₀ : 𝓀[F]) (t : Eˣ) (μ : Eˣ →* ℂˣ) : Prop
number of parameters: 15
fields:
  WeilConverse.DepthBounded.IsMu.map_t : μ t = 1
  WeilConverse.DepthBounded.IsMu.map_teichmuller : ∀ (ζ : ↥(rootsOfUnity (Nat.card 𝓀[E] - 1) E)), μ ↑ζ = 1
  WeilConverse.DepthBounded.IsMu.map_unitFiltration_two : ∀ u ∈ LocalConstants.unitFiltration 𝓋[E] 2, μ u = 1
  WeilConverse.DepthBounded.IsMu.map_one_add_mul : ∀ (x : ↥𝒪[F]) (u : Eˣ),
      ↑u = 1 + (algebraMap F E) ↑x * ↑t → ↑(μ u) = lam (a₀ * (IsLocalRing.residue ↥𝒪[F]) x)
constructor:
  WeilConverse.DepthBounded.IsMu.mk.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] {lam : AddChar 𝓀[F] ℂ} {a₀ : 𝓀[F]} {t : Eˣ} {μ : Eˣ →* ℂˣ}
    (map_t : μ t = 1) (map_teichmuller : ∀ (ζ : ↥(rootsOfUnity (Nat.card 𝓀[E] - 1) E)), μ ↑ζ = 1)
    (map_unitFiltration_two : ∀ u ∈ LocalConstants.unitFiltration 𝓋[E] 2, μ u = 1)
    (map_one_add_mul :
      ∀ (x : ↥𝒪[F]) (u : Eˣ), ↑u = 1 + (algebraMap F E) ↑x * ↑t → ↑(μ u) = lam (a₀ * (IsLocalRing.residue ↥𝒪[F]) x)) :
    IsMu lam a₀ t μ
-/
#guard_msgs in
#print IsMu

/--
info: structure WeilConverse.DepthBounded.IsConstruction.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] (ψ : AddChar F ℂ) (hψ : HasLevel ψ 1) (n M : ℕ) (ϖ : F) (t : Eˣ)
  (a₀ : 𝓀[F]) (ξ μ : Eˣ →* ℂˣ) : Prop
number of parameters: 20
fields:
  WeilConverse.DepthBounded.IsConstruction.isKummerSetup : IsKummerSetup n ϖ t
  WeilConverse.DepthBounded.IsConstruction.three_le : 3 ≤ n * M - 1
  WeilConverse.DepthBounded.IsConstruction.isXi : IsXi ψ t (n * M - 1) ξ
  WeilConverse.DepthBounded.IsConstruction.residueChar_ne_one : (residueChar ψ hψ) a₀ ≠ 1
  WeilConverse.DepthBounded.IsConstruction.isMu : IsMu (residueChar ψ hψ) a₀ t μ
constructor:
  WeilConverse.DepthBounded.IsConstruction.mk.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] {ψ : AddChar F ℂ} {hψ : HasLevel ψ 1} {n M : ℕ} {ϖ : F} {t : Eˣ}
    {a₀ : 𝓀[F]} {ξ μ : Eˣ →* ℂˣ} (isKummerSetup : IsKummerSetup n ϖ t) (three_le : 3 ≤ n * M - 1)
    (isXi : IsXi ψ t (n * M - 1) ξ) (residueChar_ne_one : (residueChar ψ hψ) a₀ ≠ 1)
    (isMu : IsMu (residueChar ψ hψ) a₀ t μ) : IsConstruction ψ hψ n M ϖ t a₀ ξ μ
-/
#guard_msgs in
#print IsConstruction

/--
info: @[expose] def WeilConverse.DepthBounded.interField.{u_1, u_2, u_3, u_4} : (F : Type u_1) →
  (E : Type u_2) →
    (K : Type u_3) →
      (L : Type u_4) →
        [inst : Field F] →
          [inst_1 : Field E] →
            [inst_2 : Field K] →
              [inst_3 : Field L] →
                [inst_4 : Algebra F E] →
                  [inst_5 : Algebra F K] →
                    [inst_6 : Algebra F L] →
                      [inst_7 : Algebra E L] →
                        [IsScalarTower F E L] →
                          [inst_9 : Algebra K L] → [IsScalarTower F K L] → IntermediateField F E :=
fun F E K L [Field F] [Field E] [Field K] [Field L] [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] [Algebra K L] [IsScalarTower F K L] ↦
  comap (IsScalarTower.toAlgHom F E L) (IsScalarTower.toAlgHom F K L).fieldRange
-/
#guard_msgs in
#print interField

/--
info: @[expose] def WeilConverse.DepthBounded.IsMackeyTransversal.{u_1, u_2, u_3, u_4} : (F : Type u_1) →
  (E : Type u_2) →
    (K : Type u_3) →
      (L : Type u_4) →
        [inst : Field F] →
          [inst_1 : Field E] →
            [inst_2 : Field K] →
              [inst_3 : Field L] →
                [inst_4 : Algebra F E] →
                  [inst_5 : Algebra F K] →
                    [inst_6 : Algebra F L] →
                      [inst_7 : Algebra E L] →
                        [IsScalarTower F E L] →
                          [inst_9 : Algebra K L] → [IsScalarTower F K L] → Finset Gal(E/F) → Prop :=
fun F E K L [Field F] [Field E] [Field K] [Field L] [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] [Algebra K L] [IsScalarTower F K L] Γ ↦
  Subgroup.IsComplement ↑Γ ↑(interField F E K L).fixingSubgroup
-/
#guard_msgs in
#print IsMackeyTransversal

/--
info: @[expose] def WeilConverse.DepthBounded.twistChar.{u_1, u_2, u_3, u_4} : {F : Type u_1} →
  {E : Type u_2} →
    {K : Type u_3} →
      (L : Type u_4) →
        [inst : Field F] →
          [inst_1 : Field E] →
            [inst_2 : Field K] →
              [inst_3 : Field L] →
                [inst_4 : Algebra F E] →
                  [Algebra E L] → [Algebra K L] → Gal(E/F) → (Eˣ →* ℂˣ) → (Kˣ →* ℂˣ) → Lˣ →* ℂˣ :=
fun {F} {E} {K} L [Field F] [Field E] [Field K] [Field L] [Algebra F E] [Algebra E L] [Algebra K L] g ξ χ ↦
  normPullback L (galConj g ξ) * normPullback L χ
-/
#guard_msgs in
#print twistChar

/--
info: @[expose] def WeilConverse.DepthBounded.IsLeadingElementOrZero.{u_1} : {K : Type u_1} →
  [inst : Field K] →
    [inst_1 : ValuativeRel K] →
      [inst_2 : TopologicalSpace K] → [IsNonarchimedeanLocalField K] → AddChar K ℂ → (Kˣ →* ℂˣ) → K → Prop :=
fun {K} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] ψK χ b ↦
  2 ≤ conductorExponent χ ∧ IsLeadingElement ψK χ b ∨ conductorExponent χ ≤ 1 ∧ b = 0
-/
#guard_msgs in
#print IsLeadingElementOrZero

/--
info: structure WeilConverse.DepthBounded.IsXib.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] (lam : AddChar 𝓀[F] ℂ) (n : ℕ) (b : 𝓀[F]) (t : Eˣ) (η : Eˣ →* ℂˣ) : Prop
number of parameters: 16
fields:
  WeilConverse.DepthBounded.IsXib.map_t : η t = 1
  WeilConverse.DepthBounded.IsXib.map_teichmuller : ∀ (ζ : ↥(rootsOfUnity (Nat.card 𝓀[E] - 1) E)), η ↑ζ = 1
  WeilConverse.DepthBounded.IsXib.map_one_add : ∀ (x y : ↥𝒪[F]),
      ∀ z ∈ LocalConstants.primeZPow 𝓋[E] 3,
        ∀ (u : Eˣ),
          ↑u = 1 + (algebraMap F E) ↑x * ↑t + (algebraMap F E) ↑y * ↑t ^ 2 + z →
            ↑(η u) = lam (phi n b ((IsLocalRing.residue ↥𝒪[F]) x) ((IsLocalRing.residue ↥𝒪[F]) y))
constructor:
  WeilConverse.DepthBounded.IsXib.mk.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] {lam : AddChar 𝓀[F] ℂ} {n : ℕ} {b : 𝓀[F]} {t : Eˣ} {η : Eˣ →* ℂˣ}
    (map_t : η t = 1) (map_teichmuller : ∀ (ζ : ↥(rootsOfUnity (Nat.card 𝓀[E] - 1) E)), η ↑ζ = 1)
    (map_one_add :
      ∀ (x y : ↥𝒪[F]),
        ∀ z ∈ LocalConstants.primeZPow 𝓋[E] 3,
          ∀ (u : Eˣ),
            ↑u = 1 + (algebraMap F E) ↑x * ↑t + (algebraMap F E) ↑y * ↑t ^ 2 + z →
              ↑(η u) = lam (phi n b ((IsLocalRing.residue ↥𝒪[F]) x) ((IsLocalRing.residue ↥𝒪[F]) y))) :
    IsXib lam n b t η
-/
#guard_msgs in
#print IsXib

/--
info: structure WeilConverse.DepthBounded.IsSeparatingTwist.{u_1, u_2} {F : Type u_1} {K : Type u_2} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra F K] (ψ : AddChar F ℂ) (ϖ : F) (k : ℕ) (v w : (↥𝒪[F])ˣ) (ϖK : K)
  (χ : Kˣ →* ℂˣ) : Prop
number of parameters: 18
fields:
  WeilConverse.DepthBounded.IsSeparatingTwist.pow_eq : ϖK ^ k = (algebraMap F K) (↑↑v * ϖ)
  WeilConverse.DepthBounded.IsSeparatingTwist.adjoin_eq_top : F⟮ϖK⟯ = ⊤
  WeilConverse.DepthBounded.IsSeparatingTwist.depth_eq : depth χ = 1
  WeilConverse.DepthBounded.IsSeparatingTwist.isLeadingElement : IsLeadingElement (traceLift K ψ) χ
      ((algebraMap F K) ↑↑w * ϖK⁻¹)
constructor:
  WeilConverse.DepthBounded.IsSeparatingTwist.mk.{u_1, u_2} {F : Type u_1} {K : Type u_2} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra F K] {ψ : AddChar F ℂ} {ϖ : F} {k : ℕ} {v w : (↥𝒪[F])ˣ} {ϖK : K}
    {χ : Kˣ →* ℂˣ} (pow_eq : ϖK ^ k = (algebraMap F K) (↑↑v * ϖ)) (adjoin_eq_top : F⟮ϖK⟯ = ⊤) (depth_eq : depth χ = 1)
    (isLeadingElement : IsLeadingElement (traceLift K ψ) χ ((algebraMap F K) ↑↑w * ϖK⁻¹)) :
    IsSeparatingTwist ψ ϖ k v w ϖK χ
-/
#guard_msgs in
#print IsSeparatingTwist

/-! ## Agreement of the unit filtrations (DB3) -/

theorem spec_unitFiltration_eq {E : Type*} [Field E] (v : AddValuation E (WithTop ℤ)) (m : ℕ) :
    unitFiltration v m = LocalConstants.unitFiltration v m :=
  unitFiltration_eq v m

/-! ## The residue character and Construction 3.1 (DB3) -/

theorem spec_residueChar_residue {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂ) (hψ : HasLevel ψ 1) (x : 𝒪[F]) :
    residueChar ψ hψ (IsLocalRing.residue 𝒪[F] x) = ψ x :=
  residueChar_residue ψ hψ x

theorem spec_residueChar_ne_one {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂ) (hψ : HasLevel ψ 1) :
    residueChar ψ hψ ≠ 1 :=
  residueChar_ne_one ψ hψ

theorem spec_exists_isKummerSetup.{u} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 2 ≤ n) (hp : n < ringChar 𝓀[F])
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ n) {ϖ : F} (hϖ : 𝓋[F] ϖ = 1) :
    ∃ (E : Type u) (_ : Field E) (_ : ValuativeRel E) (_ : TopologicalSpace E)
      (_ : IsNonarchimedeanLocalField E) (_ : Algebra F E) (_ : ValuativeExtension F E)
      (_ : FiniteDimensional F E) (t : Eˣ), IsKummerSetup n ϖ t :=
  exists_isKummerSetup hn hp hζ hϖ

section Construction

variable {F E : Type*}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E]

theorem spec_isKummerSetup_two (hp : ringChar 𝓀[F] ≠ 2) {ϖ : F} (hϖ : 𝓋[F] ϖ = 1) {t : Eˣ}
    (ht : (t : E) ^ 2 = algebraMap F E ϖ)
    (hE : IntermediateField.adjoin F {(t : E)} = ⊤) : IsKummerSetup 2 ϖ t :=
  isKummerSetup_two hp hϖ ht hE

variable [ValuativeExtension F E] [FiniteDimensional F E]
  {ψ : AddChar F ℂ} {hψ : HasLevel ψ 1} {n M : ℕ} {ϖ : F} {t : Eˣ} {a₀ : 𝓀[F]} {ξ μ : Eˣ →* ℂˣ}

theorem spec_existsUnique_isMu (h : IsKummerSetup n ϖ t) (lam : AddChar 𝓀[F] ℂ) (a₀ : 𝓀[F]) :
    ∃! μ : Eˣ →* ℂˣ, IsMu lam a₀ t μ :=
  existsUnique_isMu h lam a₀

theorem spec_exists_isConstruction (hψ : HasLevel ψ 1) (h : IsKummerSetup n ϖ t)
    (hW : 3 ≤ n * M - 1) :
    ∃ (a₀ : 𝓀[F]) (ξ μ : Eˣ →* ℂˣ), IsConstruction ψ hψ n M ϖ t a₀ ξ μ :=
  exists_isConstruction hψ h hW

theorem spec_IsConstruction_conductorExponent_mu (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    conductorExponent μ = 2 ∧
      ∃ u : Eˣ, (u : E) = 1 + t ∧ (μ u : ℂ) = residueChar ψ hψ a₀ ∧ μ u ≠ 1 :=
  h.conductorExponent_mu

/-! ## Lemma 3.2(i)–(iii), character forms (DB3) -/

theorem spec_IsConstruction_conductorExponent_mul (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    conductorExponent (ξ * μ) = n * M - 1 + 1 ∧
      IsLeadingElement (traceLift E ψ) (ξ * μ) (leadElt t (n * M - 1) : E) :=
  h.conductorExponent_mul

theorem spec_IsConstruction_galConj_ne (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    (∀ g : E ≃ₐ[F] E, g ≠ 1 → galConj g ξ ≠ ξ ∧ galConj g (ξ * μ) ≠ ξ * μ) ∧
      ∀ g : E ≃ₐ[F] E, ξ * μ ≠ galConj g ξ :=
  h.galConj_ne

theorem spec_IsConstruction_mul_apply_algebraMap (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ)
    (x : Fˣ) :
    (ξ * μ) (Units.map (algebraMap F E : F →* E) x) =
      ξ (Units.map (algebraMap F E : F →* E) x) :=
  h.mul_apply_algebraMap x

/-! ## Theorem A(iv) and Theorem C(i), character forms (DB3) -/

theorem spec_IsConstruction_tateEpsilon_div_of_depth_eq
    (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ)
    {χ : Fˣ →* ℂˣ} (hχ : depth χ = M) (hc : IsLeadingElement ψ χ (ϖ ^ (-(M : ℤ)))) :
    ∃ u : Eˣ, (u : E) = 1 + t ∧ μ u ≠ 1 ∧
      tateEpsilon (ξ * μ * normPullback E χ) (traceLift E ψ) /
        tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) = ((μ u)⁻¹ : ℂˣ) :=
  h.tateEpsilon_div_of_depth_eq hχ hc

theorem spec_IsConstruction_tateEpsilon_eq_of_depth_le
    (h : IsConstruction ψ hψ 2 M ϖ t a₀ ξ μ)
    {χ : Fˣ →* ℂˣ} (hχ : IsSmooth χ) (hd : depth χ ≤ M - 2) :
    conductorExponent (ξ * μ * normPullback E χ) = conductorExponent (ξ * normPullback E χ) ∧
      tateEpsilon (ξ * μ * normPullback E χ) (traceLift E ψ) =
        tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) :=
  h.tateEpsilon_eq_of_depth_le hχ hd

theorem spec_IsConstruction_tateEpsilon_div_of_depth_eq_sub_one
    (h : IsConstruction ψ hψ 2 M ϖ t a₀ ξ μ) {χ : Fˣ →* ℂˣ} (hχ : depth χ = M - 1)
    (hc : IsLeadingElement ψ χ (ϖ ^ (1 - (M : ℤ)))) :
    ∃ u : Eˣ, (u : E) = 1 + t ∧ μ u ≠ 1 ∧
      tateEpsilon (ξ * μ * normPullback E χ) (traceLift E ψ) /
        tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) = ((μ u)⁻¹ : ℂˣ) :=
  h.tateEpsilon_div_of_depth_eq_sub_one hχ hc

theorem spec_exists_pair_of_eq_two (hp : ringChar 𝓀[F] ≠ 2) (hψ : HasLevel ψ 1) (hM : 2 ≤ M)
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
          tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) :=
  exists_pair_of_eq_two hp hψ hM hϖ ht hE

end Construction

/-! ## Theorem A and Proposition 4.3(iii), statements over all extensions `K/F` (DB3) -/

theorem spec_exists_pair_of_three_le.{uF, uE, uK, uL} {F : Type uF} {E : Type uE}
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
          tateEpsilon (ξ * normPullback E χ) (traceLift E ψ) :=
  exists_pair_of_three_le hψ hn hM h

theorem spec_exists_forall_tateEpsilon_div_ne_one.{uF, uE, uK, uL} {F : Type uF} {E : Type uE}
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
          tateEpsilon (normPullback L η' * normPullback L χ) (traceLift L ψ) ≠ 1 :=
  exists_forall_tateEpsilon_div_ne_one hk h hb hη hη' w

section Compositum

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

/-! ## Proposition 3.4 and Theorem A(iii), character forms (DB3) -/

theorem spec_IsConstruction_tateEpsilon_twistChar (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ)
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
            tateEpsilon (twistChar L g ξ χ) (traceLift L ψ) :=
  h.tateEpsilon_twistChar hK hL hχ hd hb g

theorem spec_IsConstruction_prod_tateEpsilon_div (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ)
    (hK : IsTame F K) (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ)
    (hd : (depth χ : ℚ) / ramificationIdx F K < ((n * M - 1 : ℕ) : ℚ) / n)
    {b : K} (hb : IsLeadingElementOrZero (traceLift K ψ) χ b)
    {Γ : Finset (E ≃ₐ[F] E)} (hΓ : IsMackeyTransversal F E K L Γ)
    (Ω : Type*) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    {P : F[X]} (hP : P.map (algebraMap F Ω) = normPoly F Ω b) :
    ∃ C : Eˣ, (C : E) = aeval (leadElt t (n * M - 1) : E) P ∧
      ∏ g ∈ Γ, tateEpsilon (twistChar L g (ξ * μ) χ) (traceLift L ψ) /
        tateEpsilon (twistChar L g ξ χ) (traceLift L ψ) = ((μ C)⁻¹ : ℂˣ) :=
  h.prod_tateEpsilon_div hK hL hχ hd hb hΓ Ω hP

theorem spec_IsConstruction_prod_tateEpsilon_eq (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ)
    (hn : 3 ≤ n) (hK : IsTame F K) (hk : Module.finrank F K ≤ n - 2)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ) (hd : (depth χ : ℚ) / ramificationIdx F K < M)
    {Γ : Finset (E ≃ₐ[F] E)} (hΓ : IsMackeyTransversal F E K L Γ) :
    (∀ g ∈ Γ, conductorExponent (twistChar L g (ξ * μ) χ) =
      conductorExponent (twistChar L g ξ χ)) ∧
      ∏ g ∈ Γ, tateEpsilon (twistChar L g (ξ * μ) χ) (traceLift L ψ) =
        ∏ g ∈ Γ, tateEpsilon (twistChar L g ξ χ) (traceLift L ψ) :=
  h.prod_tateEpsilon_eq hn hK hk hL hχ hd hΓ

/-! ## Lemma 4.1 (DB3) -/

theorem spec_existsUnique_isXib (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n)
    (lam : AddChar 𝓀[F] ℂ) (b : 𝓀[F]) : ∃! η : Eˣ →* ℂˣ, IsXib lam n b t η :=
  existsUnique_isXib h hn hodd lam b

theorem spec_IsXib_normPullback (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n)
    (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {lam : AddChar 𝓀[F] ℂ} {b : 𝓀[F]} {η : Eˣ →* ℂˣ} (hη : IsXib lam n b t η) :
    normPullback L η (Units.map (algebraMap E L : E →* L) t) = 1 ∧
      (∀ ζ : rootsOfUnity (Nat.card 𝓀[L] - 1) L, normPullback L η (ζ : Lˣ) = 1) ∧
      ∀ (x y : 𝒪[K]), ∀ z ∈ 𝔭[L] 3, ∀ u : Lˣ,
        (u : L) = 1 + algebraMap K L x * algebraMap E L t +
          algebraMap K L y * algebraMap E L t ^ 2 + z →
          (normPullback L η u : ℂ) =
            xi lam n b (IsLocalRing.residue 𝒪[K] x) (IsLocalRing.residue 𝒪[K] y) :=
  hη.normPullback h hn hodd hK hL

theorem spec_IsXib_conductorExponent_normPullback (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n)
    (hodd : Odd n) (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {b : 𝓀[F]} {η : Eˣ →* ℂˣ} (hη : IsXib (residueChar ψ hψ) n b t η) :
    conductorExponent (normPullback L η) = 3 ∧
      IsLeadingElement (traceLift L ψ) (normPullback L η) (algebraMap E L (leadElt t 2 : E)) :=
  hη.conductorExponent_normPullback h hn hodd hK hL

/-! ## Proposition 4.2(ii), character form (DB3) -/

theorem spec_IsXib_tateEpsilon_normPullback (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n)
    (hodd : Odd n) (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤) [Fintype 𝓀[K]]
    {b : 𝓀[F]} {η : Eˣ →* ℂˣ} (hη : IsXib (residueChar ψ hψ) n b t η) :
    tateEpsilon (normPullback L η) (traceLift L ψ) =
      (((Nat.card 𝓀[L] : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) *
        quadSum 𝓀[K] (residueChar ψ hψ) n b :=
  hη.tateEpsilon_normPullback h hn hodd hK hL

theorem spec_tateEpsilon_xib_eq_xib_neg (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n)
    (hK : ramificationIdx F K = 1)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {b : 𝓀[F]} {η η' : Eˣ →* ℂˣ} (hη : IsXib (residueChar ψ hψ) n b t η)
    (hη' : IsXib (residueChar ψ hψ) n (-b) t η')
    {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ) (ha : conductorExponent χ ≤ 1) :
    conductorExponent (normPullback L η * normPullback L χ) = 3 ∧
      conductorExponent (normPullback L η' * normPullback L χ) = 3 ∧
      tateEpsilon (normPullback L η * normPullback L χ) (traceLift L ψ) =
        tateEpsilon (normPullback L η' * normPullback L χ) (traceLift L ψ) :=
  tateEpsilon_xib_eq_xib_neg h hn hodd hK hL hη hη' hχ ha

/-! ## Proposition 4.3(ii),(iii), character forms (DB3) -/

theorem spec_IsSeparatingTwist_tateEpsilon_div {k : ℕ} (hk : 1 ≤ k)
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
          (IsLocalRing.residue 𝒪[F] w) :=
  hχ.tateEpsilon_div hk h hL hη hη'

theorem spec_IsSeparatingTwist_tateEpsilon_div_ne_one_of_prime_card {k : ℕ} (hk : 1 ≤ k)
    (h : IsKummerSetup (2 * k + 1) ϖ t)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    (hF : (Nat.card 𝓀[F]).Prime) {b : 𝓀[F]} (hb : b ≠ 0) {η η' : Eˣ →* ℂˣ}
    (hη : IsXib (residueChar ψ hψ) (2 * k + 1) b t η)
    (hη' : IsXib (residueChar ψ hψ) (2 * k + 1) (-b) t η')
    {v w : 𝒪[F]ˣ} {ϖK : K} {χ : Kˣ →* ℂˣ} (hχ : IsSeparatingTwist ψ ϖ k v w ϖK χ) :
    tateEpsilon (normPullback L η * normPullback L χ) (traceLift L ψ) /
      tateEpsilon (normPullback L η' * normPullback L χ) (traceLift L ψ) ≠ 1 :=
  hχ.tateEpsilon_div_ne_one_of_prime_card hk h hL hF hb hη hη'

end Compositum

/-! ## Axiom guards (DB3), to be enabled at the proof gate -/

-- /-- info: 'WeilConverse.DepthBounded.unitFiltration_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms unitFiltration_eq

-- /-- info: 'WeilConverse.DepthBounded.residueChar_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms residueChar_residue

-- /-- info: 'WeilConverse.DepthBounded.residueChar_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms residueChar_ne_one

-- /-- info: 'WeilConverse.DepthBounded.exists_isKummerSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_isKummerSetup

-- /-- info: 'WeilConverse.DepthBounded.isKummerSetup_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms isKummerSetup_two

-- /-- info: 'WeilConverse.DepthBounded.existsUnique_isMu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms existsUnique_isMu

-- /-- info: 'WeilConverse.DepthBounded.exists_isConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_isConstruction

-- /-- info: 'WeilConverse.DepthBounded.IsConstruction.conductorExponent_mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsConstruction.conductorExponent_mu

-- /-- info: 'WeilConverse.DepthBounded.IsConstruction.conductorExponent_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsConstruction.conductorExponent_mul

-- /-- info: 'WeilConverse.DepthBounded.IsConstruction.galConj_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsConstruction.galConj_ne

-- /-- info: 'WeilConverse.DepthBounded.IsConstruction.mul_apply_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsConstruction.mul_apply_algebraMap

-- /-- info: 'WeilConverse.DepthBounded.IsConstruction.tateEpsilon_twistChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsConstruction.tateEpsilon_twistChar

-- /-- info: 'WeilConverse.DepthBounded.IsConstruction.prod_tateEpsilon_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsConstruction.prod_tateEpsilon_div

-- /-- info: 'WeilConverse.DepthBounded.IsConstruction.prod_tateEpsilon_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsConstruction.prod_tateEpsilon_eq

-- /-- info: 'WeilConverse.DepthBounded.IsConstruction.tateEpsilon_div_of_depth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsConstruction.tateEpsilon_div_of_depth_eq

-- /-- info: 'WeilConverse.DepthBounded.exists_pair_of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_pair_of_three_le

-- /-- info: 'WeilConverse.DepthBounded.IsConstruction.tateEpsilon_eq_of_depth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsConstruction.tateEpsilon_eq_of_depth_le

-- /-- info: 'WeilConverse.DepthBounded.IsConstruction.tateEpsilon_div_of_depth_eq_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsConstruction.tateEpsilon_div_of_depth_eq_sub_one

-- /-- info: 'WeilConverse.DepthBounded.exists_pair_of_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_pair_of_eq_two

-- /-- info: 'WeilConverse.DepthBounded.existsUnique_isXib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms existsUnique_isXib

-- /-- info: 'WeilConverse.DepthBounded.IsXib.normPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsXib.normPullback

-- /-- info: 'WeilConverse.DepthBounded.IsXib.conductorExponent_normPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsXib.conductorExponent_normPullback

-- /-- info: 'WeilConverse.DepthBounded.IsXib.tateEpsilon_normPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsXib.tateEpsilon_normPullback

-- /-- info: 'WeilConverse.DepthBounded.tateEpsilon_xib_eq_xib_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms tateEpsilon_xib_eq_xib_neg

-- /-- info: 'WeilConverse.DepthBounded.IsSeparatingTwist.tateEpsilon_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsSeparatingTwist.tateEpsilon_div

-- /-- info: 'WeilConverse.DepthBounded.exists_forall_tateEpsilon_div_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_forall_tateEpsilon_div_ne_one

-- /-- info: 'WeilConverse.DepthBounded.IsSeparatingTwist.tateEpsilon_div_ne_one_of_prime_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsSeparatingTwist.tateEpsilon_div_ne_one_of_prime_card

end DB3
