module

public import WeilConverse.DepthBounded.Basic
public import WeilConverse.DepthBounded.NormPolynomial
public import WeilConverse.DepthBounded.QuadraticCharacter
public import WeilConverse.DepthBounded.SeparatingTwist
public import WeilConverse.DepthBounded.DepthArithmetic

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

* Depth-bounded paper, finite core (DB2): statement gate. The proofs are open.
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

/-! ## Axiom guards (DB2; to be enabled at the DB2 proof gate)

Some of these theorems may use fewer axioms than listed; the lists are made exact when the guards
are enabled. -/

-- /-- info: 'WeilConverse.DepthBounded.mem_unitFiltration_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms mem_unitFiltration_zero

-- /-- info: 'WeilConverse.DepthBounded.mem_unitFiltration_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms mem_unitFiltration_of_pos

-- /-- info: 'WeilConverse.DepthBounded.normPoly_mem_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms normPoly_mem_lifts

-- /-- info: 'WeilConverse.DepthBounded.lt_addValuation_esymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms lt_addValuation_esymm

-- /-- info: 'WeilConverse.DepthBounded.le_addValuation_mul_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms le_addValuation_mul_zpow

-- /-- info: 'WeilConverse.DepthBounded.one_add_sum_mem_unitFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms one_add_sum_mem_unitFiltration

-- /-- info: 'WeilConverse.DepthBounded.aeval_normPoly_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms aeval_normPoly_mem

-- /-- info: 'WeilConverse.DepthBounded.pow_three_dvd_mul_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms pow_three_dvd_mul_sub

-- /-- info: 'WeilConverse.DepthBounded.phi_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms phi_add

-- /-- info: 'WeilConverse.DepthBounded.xi_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms xi_mul

-- /-- info: 'WeilConverse.DepthBounded.xi_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms xi_zero_zero

-- /-- info: 'WeilConverse.DepthBounded.quadSum_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms quadSum_neg

-- /-- info: 'WeilConverse.DepthBounded.prod_one_add_mul_aroots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms prod_one_add_mul_aroots

-- /-- info: 'WeilConverse.DepthBounded.norm_eq_neg_one_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms norm_eq_neg_one_pow_mul

-- /-- info: 'WeilConverse.DepthBounded.norm_one_add_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms norm_one_add_mul

-- /-- info: 'WeilConverse.DepthBounded.norm_leadingElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms norm_leadingElement

-- /-- info: 'WeilConverse.DepthBounded.exists_sepQuotient_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_sepQuotient_ne_one

-- /-- info: 'WeilConverse.DepthBounded.sepQuotient_ne_one_of_prime_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms sepQuotient_ne_one_of_prime_card

-- /-- info: 'WeilConverse.DepthBounded.half_le_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms half_le_sub_two

-- /-- info: 'WeilConverse.DepthBounded.mul_one_sub_inv_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms mul_one_sub_inv_lt_one

-- /-- info: 'WeilConverse.DepthBounded.mul_two_div_lt_one_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms mul_two_div_lt_one_div

-- /-- info: 'WeilConverse.DepthBounded.exists_mul_sub_half_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_mul_sub_half_lt

-- /-- info: 'WeilConverse.DepthBounded.two_div_sub_one_le_one_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms two_div_sub_one_le_one_div

-- /-- info: 'WeilConverse.DepthBounded.two_div_sub_one_lt_one_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms two_div_sub_one_lt_one_div

-- /-- info: 'WeilConverse.DepthBounded.one_div_half_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms one_div_half_eq

-- /-- info: 'WeilConverse.DepthBounded.mul_sub_inv_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms mul_sub_inv_lt_iff

-- /-- info: 'WeilConverse.DepthBounded.mul_two_div_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms mul_two_div_lt_iff

-- /-- info: 'WeilConverse.DepthBounded.mul_div_mul_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms mul_div_mul_sub_one_le

-- /-- info: 'WeilConverse.DepthBounded.le_mul_sub_inv_and_ceil_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms le_mul_sub_inv_and_ceil_eq

-- /-- info: 'WeilConverse.DepthBounded.two_div_sub_one_le_one_and_ceil_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms two_div_sub_one_le_one_and_ceil_eq
