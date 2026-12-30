module

public import WeilConverse.DepthBounded.Basic
public import WeilConverse.DepthBounded.NormPolynomial
public import WeilConverse.DepthBounded.QuadraticCharacter
public import WeilConverse.DepthBounded.SeparatingTwist
public import WeilConverse.DepthBounded.DepthArithmetic
public import WeilConverse.DepthBounded.Construction
public import WeilConverse.DepthBounded.CharacterForms
public import WeilConverse.DepthBounded.DepthTwoPairs
public import WeilConverse.DepthBounded.Representations

/-!
# Specification

The approved definitions and statements, frozen for audit.

* Each `spec_<name>` restates an approved statement in full and directly references the project
  theorem `<name>`.
* Each definition used in a statement, including each assumption package, is pinned by a
  `#guard_msgs in #print` of its current form.
* An active `#print axioms` guard checks exactly which standard axioms a theorem uses, among
  `propext`, `Classical.choice` and `Quot.sound`.

Contents so far:

* Depth-bounded paper, finite core: Formalized.
* Depth-bounded paper, character forms: Formalized. The `LocalConstants` specification pins
  the definitions used here (`tateEpsilon`, `conductorExponent`, `depth`, `IsLeadingElement`,
  `normPullback`, …).
* Depth-bounded paper, representation statements: Statement only, with axiom guards commented out.
-/

set_option linter.style.longLine false

public section

open WeilConverse.DepthBounded Polynomial IntermediateField

/-! ## Definitions -/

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

/-! ## Unit filtration

These lemmas show that `unitFiltration` is the paper's `U_E^m`. -/

theorem spec_mem_unitFiltration_zero {E : Type*} [Field E] {v : AddValuation E (WithTop ℤ)}
    {u : Eˣ} : u ∈ unitFiltration v 0 ↔ v (u : E) = 0 :=
  mem_unitFiltration_zero

theorem spec_mem_unitFiltration_of_pos {E : Type*} [Field E] {v : AddValuation E (WithTop ℤ)}
    {m : ℕ} (hm : 0 < m) {u : Eˣ} :
    u ∈ unitFiltration v m ↔ ((m : ℤ) : WithTop ℤ) ≤ v ((u : E) - 1) :=
  mem_unitFiltration_of_pos hm

/-! ## Lemma 3.3 -/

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

/-! ## Lemma 4.1(i) and Proposition 4.2(ii) -/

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

/-! ## Proposition 4.3 -/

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

/-! ## Arithmetic of Corollary B, Theorem C(ii), Corollaries 4.4 and 5.1 -/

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

/-! ## Axiom guards -/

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

/-! ## Definitions -/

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

/-! ## Agreement of the unit filtrations -/

theorem spec_unitFiltration_eq {E : Type*} [Field E] (v : AddValuation E (WithTop ℤ)) (m : ℕ) :
    unitFiltration v m = LocalConstants.unitFiltration v m :=
  unitFiltration_eq v m

/-! ## The residue character and Construction 3.1 -/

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

/-! ## Lemma 3.2(i)–(iii), character forms -/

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

/-! ## Theorem A(iv) and Theorem C(i), character forms -/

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

/-! ## Theorem A and Proposition 4.3(iii), statements over all extensions `K/F` -/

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

/-! ## Proposition 3.4 and Theorem A(iii), character forms -/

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

/-! ## Lemma 4.1 -/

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

/-! ## Proposition 4.2(ii), character form -/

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

/-! ## Proposition 4.3(ii),(iii), character forms -/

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

/-! ## Axiom guards -/

-- /-- info: 'WeilConverse.DepthBounded.unitFiltration_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms unitFiltration_eq

-- /-- info: 'WeilConverse.DepthBounded.residueChar_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms residueChar_residue

/-- info: 'WeilConverse.DepthBounded.residueChar_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residueChar_ne_one

/-- info: 'WeilConverse.DepthBounded.exists_isKummerSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_isKummerSetup

/-- info: 'WeilConverse.DepthBounded.isKummerSetup_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isKummerSetup_two

/-- info: 'WeilConverse.DepthBounded.existsUnique_isMu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_isMu

/-- info: 'WeilConverse.DepthBounded.exists_isConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_isConstruction

/--
info: 'WeilConverse.DepthBounded.IsConstruction.conductorExponent_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsConstruction.conductorExponent_mu

/--
info: 'WeilConverse.DepthBounded.IsConstruction.conductorExponent_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsConstruction.conductorExponent_mul

/-- info: 'WeilConverse.DepthBounded.IsConstruction.galConj_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsConstruction.galConj_ne

/--
info: 'WeilConverse.DepthBounded.IsConstruction.mul_apply_algebraMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsConstruction.mul_apply_algebraMap

/--
info: 'WeilConverse.DepthBounded.IsConstruction.tateEpsilon_twistChar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsConstruction.tateEpsilon_twistChar

/--
info: 'WeilConverse.DepthBounded.IsConstruction.prod_tateEpsilon_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsConstruction.prod_tateEpsilon_div

/--
info: 'WeilConverse.DepthBounded.IsConstruction.prod_tateEpsilon_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsConstruction.prod_tateEpsilon_eq

/--
info: 'WeilConverse.DepthBounded.IsConstruction.tateEpsilon_div_of_depth_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsConstruction.tateEpsilon_div_of_depth_eq

/-- info: 'WeilConverse.DepthBounded.exists_pair_of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_pair_of_three_le

/--
info: 'WeilConverse.DepthBounded.IsConstruction.tateEpsilon_eq_of_depth_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsConstruction.tateEpsilon_eq_of_depth_le

/--
info: 'WeilConverse.DepthBounded.IsConstruction.tateEpsilon_div_of_depth_eq_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsConstruction.tateEpsilon_div_of_depth_eq_sub_one

/-- info: 'WeilConverse.DepthBounded.exists_pair_of_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_pair_of_eq_two

/-- info: 'WeilConverse.DepthBounded.existsUnique_isXib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_isXib

/-- info: 'WeilConverse.DepthBounded.IsXib.normPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsXib.normPullback

/--
info: 'WeilConverse.DepthBounded.IsXib.conductorExponent_normPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsXib.conductorExponent_normPullback

/-- info: 'WeilConverse.DepthBounded.IsXib.tateEpsilon_normPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsXib.tateEpsilon_normPullback

/-- info: 'WeilConverse.DepthBounded.tateEpsilon_xib_eq_xib_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tateEpsilon_xib_eq_xib_neg

/-- info: 'WeilConverse.DepthBounded.IsSeparatingTwist.tateEpsilon_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsSeparatingTwist.tateEpsilon_div

/--
info: 'WeilConverse.DepthBounded.exists_forall_tateEpsilon_div_ne_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_forall_tateEpsilon_div_ne_one

/--
info: 'WeilConverse.DepthBounded.IsSeparatingTwist.tateEpsilon_div_ne_one_of_prime_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSeparatingTwist.tateEpsilon_div_ne_one_of_prime_card

end DB3

/-! ## Depth-bounded paper, representation statements -/

section DB1

open CategoryTheory LocalConstants ValuativeRel WeilConverse.Shared
open scoped LocalConstants WeilConverse.Shared

set_option autoImplicit false

/-! ### Definitions -/

/--
info: structure WeilConverse.Shared.LocalField.{u} : Type (u + 1)
number of parameters: 0
fields:
  WeilConverse.Shared.LocalField.carrier : Type u
  WeilConverse.Shared.LocalField.field : Field self.carrier
  WeilConverse.Shared.LocalField.valuativeRel : ValuativeRel self.carrier
  WeilConverse.Shared.LocalField.topology : TopologicalSpace self.carrier
  WeilConverse.Shared.LocalField.isLocalField : IsNonarchimedeanLocalField self.carrier
constructor:
  WeilConverse.Shared.LocalField.mk.{u} (carrier : Type u) [field : Field carrier] [valuativeRel : ValuativeRel carrier]
    [topology : TopologicalSpace carrier] [isLocalField : IsNonarchimedeanLocalField carrier] : LocalField
-/
#guard_msgs in
#print WeilConverse.Shared.LocalField

/--
info: structure WeilConverse.Shared.WeilGroupData.{u} : Type (u + 1)
number of parameters: 0
fields:
  WeilConverse.Shared.WeilGroupData.group : (F : LocalField) → Subgroup (Field.absoluteGaloisGroup F.carrier)
  WeilConverse.Shared.WeilGroupData.groupDense : ∀ (F : LocalField), Dense ↑(self.group F)
  WeilConverse.Shared.WeilGroupData.upper : (F : LocalField) → ℝ → Subgroup ↥(self.group F)
  WeilConverse.Shared.WeilGroupData.inertiaCompact : ∀ (F : LocalField), IsCompact ↑(self.upper F 0)
  WeilConverse.Shared.WeilGroupData.upperNormal : ∀ (F : LocalField) (v : ℝ), 0 ≤ v → (self.upper F v).Normal
  WeilConverse.Shared.WeilGroupData.upperAntitone : ∀ (F : LocalField) {v w : ℝ},
      0 ≤ v → v ≤ w → self.upper F w ≤ self.upper F v
  WeilConverse.Shared.WeilGroupData.upperCofinal : ∀ (F : LocalField) (U : Set ↥(self.upper F 0)),
      IsOpen U → 1 ∈ U → ∃ r, 0 ≤ r ∧ ∀ v > r, ∀ (x : ↥(self.upper F 0)), ↑x ∈ self.upper F v → x ∈ U
  WeilConverse.Shared.WeilGroupData.wildProP : ∀ (F : LocalField) (Q : Type u) [inst : Group Q] [Finite Q]
      [inst_2 : TopologicalSpace Q] [DiscreteTopology Q] (f : ↥(⨆ v, self.upper F ↑v).topologicalClosure →* Q),
      Continuous ⇑f → Function.Surjective ⇑f → IsPGroup (ringChar 𝓀[F.carrier]) Q
  WeilConverse.Shared.WeilGroupData.tameProcyclic : ∀ (F : LocalField) (Q : Type u) [inst : Group Q] [Finite Q]
      [inst_2 : TopologicalSpace Q] [DiscreteTopology Q] (f : ↥(self.upper F 0) →* Q),
      Continuous ⇑f →
        Function.Surjective ⇑f →
          (∀ v > 0, ∀ (x : ↥(self.upper F 0)), ↑x ∈ self.upper F v → f x = 1) →
            IsCyclic Q ∧ (Nat.card Q).Coprime (ringChar 𝓀[F.carrier])
  WeilConverse.Shared.WeilGroupData.frobeniusDegree : (F : LocalField) → ↥(self.group F) →* Multiplicative ℤ
  WeilConverse.Shared.WeilGroupData.closureValuativeRel : (F : LocalField) → ValuativeRel (AlgebraicClosure F.carrier)
  WeilConverse.Shared.WeilGroupData.closureValuativeExtension : ∀ (F : LocalField),
      ValuativeExtension F.carrier (AlgebraicClosure F.carrier)
  WeilConverse.Shared.WeilGroupData.frobeniusAction : ∀ (F : LocalField) (g : ↥(self.group F)),
      let d := Multiplicative.toAdd ((self.frobeniusDegree F) g);
      let q := Nat.card 𝓀[F.carrier];
      ∀ (x : ↥𝒪[AlgebraicClosure F.carrier]),
        ∃ y,
          ↑y =
              (have this := ↑g;
                this)
                ↑x ∧
            (IsLocalRing.residue ↥𝒪[AlgebraicClosure F.carrier]) y ^ q ^ (-d).toNat =
              (IsLocalRing.residue ↥𝒪[AlgebraicClosure F.carrier]) x ^ q ^ d.toNat
  WeilConverse.Shared.WeilGroupData.frobeniusSurjective : ∀ (F : LocalField),
      Function.Surjective ⇑(self.frobeniusDegree F)
  WeilConverse.Shared.WeilGroupData.frobeniusKernel : ∀ (F : LocalField), (self.frobeniusDegree F).ker = self.upper F 0
  WeilConverse.Shared.WeilGroupData.inclusion : (F K : LocalField) →
      [inst : Algebra F.carrier K.carrier] →
        [FiniteDimensional F.carrier K.carrier] →
          [Algebra.IsSeparable F.carrier K.carrier] → ↥(self.group K) →* ↥(self.group F)
  WeilConverse.Shared.WeilGroupData.closureEmbedding : (F K : LocalField) →
      [inst : Algebra F.carrier K.carrier] →
        [FiniteDimensional F.carrier K.carrier] →
          [Algebra.IsSeparable F.carrier K.carrier] →
            AlgebraicClosure F.carrier →ₐ[F.carrier] AlgebraicClosure K.carrier
  WeilConverse.Shared.WeilGroupData.inclusionCommutes : ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier]
      [inst_1 : FiniteDimensional F.carrier K.carrier] [inst_2 : Algebra.IsSeparable F.carrier K.carrier]
      (σ : ↥(self.group K)) (x : AlgebraicClosure F.carrier),
      (self.closureEmbedding F K)
          ((have this := ↑((self.inclusion F K) σ);
            this)
            x) =
        (have this := ↑σ;
          this)
          ((self.closureEmbedding F K) x)
  WeilConverse.Shared.WeilGroupData.inclusionTower : ∀ (F E L : LocalField) [inst : Algebra F.carrier E.carrier]
      [inst_1 : Algebra E.carrier L.carrier] [inst_2 : Algebra F.carrier L.carrier]
      [IsScalarTower F.carrier E.carrier L.carrier] [inst_4 : FiniteDimensional F.carrier E.carrier]
      [inst_5 : FiniteDimensional E.carrier L.carrier] [inst_6 : FiniteDimensional F.carrier L.carrier]
      [inst_7 : Algebra.IsSeparable F.carrier E.carrier] [inst_8 : Algebra.IsSeparable E.carrier L.carrier]
      [inst_9 : Algebra.IsSeparable F.carrier L.carrier],
      ∃ s, ∀ (σ : ↥(self.group L)), (self.inclusion F L) σ = s * (self.inclusion F E) ((self.inclusion E L) σ) * s⁻¹
  WeilConverse.Shared.WeilGroupData.inclusionInjective : ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier]
      [inst_1 : FiniteDimensional F.carrier K.carrier] [inst_2 : Algebra.IsSeparable F.carrier K.carrier],
      Function.Injective ⇑(self.inclusion F K)
  WeilConverse.Shared.WeilGroupData.inclusionIndex : ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier]
      [inst_1 : FiniteDimensional F.carrier K.carrier] [inst_2 : Algebra.IsSeparable F.carrier K.carrier],
      (self.inclusion F K).range.index = Module.finrank F.carrier K.carrier
  WeilConverse.Shared.WeilGroupData.inertiaIndex : ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier]
      [inst_1 : ValuativeExtension F.carrier K.carrier] [inst_2 : FiniteDimensional F.carrier K.carrier]
      [inst_3 : Algebra.IsSeparable F.carrier K.carrier],
      ((self.inclusion F K).range.subgroupOf (self.upper F 0)).index = ramificationIdx F.carrier K.carrier
  WeilConverse.Shared.WeilGroupData.inclusionOpen : ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier]
      [inst_1 : FiniteDimensional F.carrier K.carrier] [inst_2 : Algebra.IsSeparable F.carrier K.carrier],
      IsOpen (⇑(self.upper F 0).subtype ⁻¹' ↑(self.inclusion F K).range)
  WeilConverse.Shared.WeilGroupData.subgroupCorrespondence : ∀ (F : LocalField) (H : Subgroup ↥(self.group F)),
      H.FiniteIndex →
        IsOpen (⇑(self.upper F 0).subtype ⁻¹' ↑H) →
          ∃ K a,
            ∃ (f : Module.Finite F.carrier K.carrier) (s : Algebra.IsSeparable F.carrier K.carrier),
              (self.inclusion F K).range = H
  WeilConverse.Shared.WeilGroupData.upperTame : ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier]
      [inst_1 : ValuativeExtension F.carrier K.carrier] [inst_2 : FiniteDimensional F.carrier K.carrier]
      [inst_3 : Algebra.IsSeparable F.carrier K.carrier],
      IsTame F.carrier K.carrier →
        ∀ v > 0,
          Subgroup.map (self.inclusion F K) (self.upper K (↑(ramificationIdx F.carrier K.carrier) * v)) = self.upper F v
constructor:
  WeilConverse.Shared.WeilGroupData.mk.{u} (group : (F : LocalField) → Subgroup (Field.absoluteGaloisGroup F.carrier))
    (groupDense : ∀ (F : LocalField), Dense ↑(group F)) (upper : (F : LocalField) → ℝ → Subgroup ↥(group F))
    (inertiaCompact : ∀ (F : LocalField), IsCompact ↑(upper F 0))
    (upperNormal : ∀ (F : LocalField) (v : ℝ), 0 ≤ v → (upper F v).Normal)
    (upperAntitone : ∀ (F : LocalField) {v w : ℝ}, 0 ≤ v → v ≤ w → upper F w ≤ upper F v)
    (upperCofinal :
      ∀ (F : LocalField) (U : Set ↥(upper F 0)),
        IsOpen U → 1 ∈ U → ∃ r, 0 ≤ r ∧ ∀ v > r, ∀ (x : ↥(upper F 0)), ↑x ∈ upper F v → x ∈ U)
    (wildProP :
      ∀ (F : LocalField) (Q : Type u) [inst : Group Q] [Finite Q] [inst_2 : TopologicalSpace Q] [DiscreteTopology Q]
        (f : ↥(⨆ v, upper F ↑v).topologicalClosure →* Q),
        Continuous ⇑f → Function.Surjective ⇑f → IsPGroup (ringChar 𝓀[F.carrier]) Q)
    (tameProcyclic :
      ∀ (F : LocalField) (Q : Type u) [inst : Group Q] [Finite Q] [inst_2 : TopologicalSpace Q] [DiscreteTopology Q]
        (f : ↥(upper F 0) →* Q),
        Continuous ⇑f →
          Function.Surjective ⇑f →
            (∀ v > 0, ∀ (x : ↥(upper F 0)), ↑x ∈ upper F v → f x = 1) →
              IsCyclic Q ∧ (Nat.card Q).Coprime (ringChar 𝓀[F.carrier]))
    (frobeniusDegree : (F : LocalField) → ↥(group F) →* Multiplicative ℤ)
    (closureValuativeRel : (F : LocalField) → ValuativeRel (AlgebraicClosure F.carrier))
    (closureValuativeExtension : ∀ (F : LocalField), ValuativeExtension F.carrier (AlgebraicClosure F.carrier))
    (frobeniusAction :
      ∀ (F : LocalField) (g : ↥(group F)),
        let d := Multiplicative.toAdd ((frobeniusDegree F) g);
        let q := Nat.card 𝓀[F.carrier];
        ∀ (x : ↥𝒪[AlgebraicClosure F.carrier]),
          ∃ y,
            ↑y =
                (have this := ↑g;
                  this)
                  ↑x ∧
              (IsLocalRing.residue ↥𝒪[AlgebraicClosure F.carrier]) y ^ q ^ (-d).toNat =
                (IsLocalRing.residue ↥𝒪[AlgebraicClosure F.carrier]) x ^ q ^ d.toNat)
    (frobeniusSurjective : ∀ (F : LocalField), Function.Surjective ⇑(frobeniusDegree F))
    (frobeniusKernel : ∀ (F : LocalField), (frobeniusDegree F).ker = upper F 0)
    (inclusion :
      (F K : LocalField) →
        [inst : Algebra F.carrier K.carrier] →
          [FiniteDimensional F.carrier K.carrier] →
            [Algebra.IsSeparable F.carrier K.carrier] → ↥(group K) →* ↥(group F))
    (closureEmbedding :
      (F K : LocalField) →
        [inst : Algebra F.carrier K.carrier] →
          [FiniteDimensional F.carrier K.carrier] →
            [Algebra.IsSeparable F.carrier K.carrier] →
              AlgebraicClosure F.carrier →ₐ[F.carrier] AlgebraicClosure K.carrier)
    (inclusionCommutes :
      ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier] [inst_1 : FiniteDimensional F.carrier K.carrier]
        [inst_2 : Algebra.IsSeparable F.carrier K.carrier] (σ : ↥(group K)) (x : AlgebraicClosure F.carrier),
        (closureEmbedding F K)
            ((have this := ↑((inclusion F K) σ);
              this)
              x) =
          (have this := ↑σ;
            this)
            ((closureEmbedding F K) x))
    (inclusionTower :
      ∀ (F E L : LocalField) [inst : Algebra F.carrier E.carrier] [inst_1 : Algebra E.carrier L.carrier]
        [inst_2 : Algebra F.carrier L.carrier] [IsScalarTower F.carrier E.carrier L.carrier]
        [inst_4 : FiniteDimensional F.carrier E.carrier] [inst_5 : FiniteDimensional E.carrier L.carrier]
        [inst_6 : FiniteDimensional F.carrier L.carrier] [inst_7 : Algebra.IsSeparable F.carrier E.carrier]
        [inst_8 : Algebra.IsSeparable E.carrier L.carrier] [inst_9 : Algebra.IsSeparable F.carrier L.carrier],
        ∃ s, ∀ (σ : ↥(group L)), (inclusion F L) σ = s * (inclusion F E) ((inclusion E L) σ) * s⁻¹)
    (inclusionInjective :
      ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier] [inst_1 : FiniteDimensional F.carrier K.carrier]
        [inst_2 : Algebra.IsSeparable F.carrier K.carrier], Function.Injective ⇑(inclusion F K))
    (inclusionIndex :
      ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier] [inst_1 : FiniteDimensional F.carrier K.carrier]
        [inst_2 : Algebra.IsSeparable F.carrier K.carrier],
        (inclusion F K).range.index = Module.finrank F.carrier K.carrier)
    (inertiaIndex :
      ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier] [inst_1 : ValuativeExtension F.carrier K.carrier]
        [inst_2 : FiniteDimensional F.carrier K.carrier] [inst_3 : Algebra.IsSeparable F.carrier K.carrier],
        ((inclusion F K).range.subgroupOf (upper F 0)).index = ramificationIdx F.carrier K.carrier)
    (inclusionOpen :
      ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier] [inst_1 : FiniteDimensional F.carrier K.carrier]
        [inst_2 : Algebra.IsSeparable F.carrier K.carrier], IsOpen (⇑(upper F 0).subtype ⁻¹' ↑(inclusion F K).range))
    (subgroupCorrespondence :
      ∀ (F : LocalField) (H : Subgroup ↥(group F)),
        H.FiniteIndex →
          IsOpen (⇑(upper F 0).subtype ⁻¹' ↑H) →
            ∃ K a,
              ∃ (f : Module.Finite F.carrier K.carrier) (s : Algebra.IsSeparable F.carrier K.carrier),
                (inclusion F K).range = H)
    (upperTame :
      ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier] [inst_1 : ValuativeExtension F.carrier K.carrier]
        [inst_2 : FiniteDimensional F.carrier K.carrier] [inst_3 : Algebra.IsSeparable F.carrier K.carrier],
        IsTame F.carrier K.carrier →
          ∀ v > 0, Subgroup.map (inclusion F K) (upper K (↑(ramificationIdx F.carrier K.carrier) * v)) = upper F v) :
    WeilGroupData
-/
#guard_msgs in
#print WeilConverse.Shared.WeilGroupData

/--
info: @[reducible, expose] def WeilConverse.Shared.WeilRep.{u} : WeilGroupData → LocalField → Type (max (max 0 u) (u + 1)) :=
fun W F ↦ Rep.{u, 0, u} ℂ ↥(W.group F)
-/
#guard_msgs in
#print WeilConverse.Shared.WeilRep

/--
info: @[expose] def WeilConverse.Shared.IsWeilRep.{u} : {W : WeilGroupData} → {F : LocalField} → WeilRep W F → Prop :=
fun {W} {F} ρ ↦ FiniteDimensional ℂ ↑ρ ∧ IsOpen ↑(MonoidHom.comp ρ.ρ (W.upper F 0).subtype).ker
-/
#guard_msgs in
#print WeilConverse.Shared.IsWeilRep

/--
info: @[expose] def WeilConverse.Shared.IsIrreducible.{u} : {W : WeilGroupData} → {F : LocalField} → WeilRep W F → Prop :=
fun {W} {F} ρ ↦
  IsWeilRep ρ ∧ Nontrivial ↑ρ ∧ ∀ (U : Submodule (MonoidAlgebra ℂ ↥(W.group F)) ρ.ρ.asModule), U = ⊥ ∨ U = ⊤
-/
#guard_msgs in
#print WeilConverse.Shared.IsIrreducible

/--
info: @[expose] def WeilConverse.Shared.repDim.{u} : {W : WeilGroupData} → {F : LocalField} → WeilRep W F → ℕ :=
fun {W} {F} ρ ↦ Module.finrank ℂ ↑ρ
-/
#guard_msgs in
#print WeilConverse.Shared.repDim

/--
info: @[expose] def WeilConverse.Shared.repDet.{u} : {W : WeilGroupData} →
  {F : LocalField} → WeilRep W F → ↥(W.group F) →* ℂˣ :=
fun {W} {F} ρ ↦ (LinearMap.det.comp ρ.ρ).toHomUnits
-/
#guard_msgs in
#print WeilConverse.Shared.repDet

/--
info: @[expose] def WeilConverse.Shared.repDepth.{u} : {W : WeilGroupData} → {F : LocalField} → WeilRep W F → ℝ :=
fun {W} {F} ρ ↦ sInf {r | 0 ≤ r ∧ ∀ v > r, ∀ g ∈ W.upper F v, ρ.ρ g = 1}
-/
#guard_msgs in
#print WeilConverse.Shared.repDepth

/--
info: @[expose] def WeilConverse.Shared.artinConductor.{u} : {W : WeilGroupData} → {F : LocalField} → WeilRep W F → ℝ :=
fun {W} {F} ρ ↦
  ↑(repDim ρ) - ↑(Module.finrank ℂ ↥(Representation.invariants (MonoidHom.comp ρ.ρ (W.upper F 0).subtype))) +
    ∫ (v : ℝ) in Set.Ioi 0,
      ↑(repDim ρ) - ↑(Module.finrank ℂ ↥(Representation.invariants (MonoidHom.comp ρ.ρ (W.upper F v).subtype)))
-/
#guard_msgs in
#print WeilConverse.Shared.artinConductor

/--
info: @[expose] def WeilConverse.Shared.induce.{u} : (W : WeilGroupData) →
  (F K : LocalField) →
    [inst : Algebra F.carrier K.carrier] →
      [FiniteDimensional F.carrier K.carrier] → [Algebra.IsSeparable F.carrier K.carrier] → WeilRep W K → WeilRep W F :=
fun W F K [Algebra F.carrier K.carrier] [FiniteDimensional F.carrier K.carrier]
    [Algebra.IsSeparable F.carrier K.carrier] ρ ↦
  Rep.ind (W.inclusion F K) ρ
-/
#guard_msgs in
#print WeilConverse.Shared.induce

/--
info: @[expose] def WeilConverse.Shared.repTensor.{u} : {W : WeilGroupData} →
  {F : LocalField} → WeilRep W F → WeilRep W F → WeilRep W F :=
fun {W} {F} ρ σ ↦ Rep.of (ρ.ρ.tprod σ.ρ)
-/
#guard_msgs in
#print WeilConverse.Shared.repTensor

/--
info: @[expose] def WeilConverse.Shared.repSum.{u} : {W : WeilGroupData} →
  {F : LocalField} → WeilRep W F → WeilRep W F → WeilRep W F :=
fun {W} {F} ρ σ ↦ Rep.of (ρ.ρ.prod σ.ρ)
-/
#guard_msgs in
#print WeilConverse.Shared.repSum

/--
info: @[expose] def WeilConverse.Shared.repDirectSum.{u} : {W : WeilGroupData} →
  {F : LocalField} → {ι : Type u} → (ι → WeilRep W F) → WeilRep W F :=
fun {W} {F} {ι} ρ ↦ Rep.of (Representation.directSum fun i ↦ (ρ i).ρ)
-/
#guard_msgs in
#print WeilConverse.Shared.repDirectSum

/--
info: @[reducible, expose] def WeilConverse.Shared.WeilAbelianization.{u} : WeilGroupData → LocalField → Type u :=
fun W F ↦ TopologicalAbelianization ↥(W.group F)
-/
#guard_msgs in
#print WeilConverse.Shared.WeilAbelianization

/--
info: @[expose] def WeilConverse.Shared.weilAbelianize.{u} : (W : WeilGroupData) →
  (F : LocalField) → ↥(W.group F) →* WeilAbelianization W F :=
fun W F ↦ QuotientGroup.mk' (commutator ↥(W.group F)).topologicalClosure
-/
#guard_msgs in
#print WeilConverse.Shared.weilAbelianize

/--
info: @[expose] def WeilConverse.Shared.weilTransfer.{u} : (W : WeilGroupData) →
  (F K : LocalField) →
    [inst : Algebra F.carrier K.carrier] →
      [FiniteDimensional F.carrier K.carrier] →
        [Algebra.IsSeparable F.carrier K.carrier] → ↥(W.group F) →* WeilAbelianization W K :=
fun W F K [Algebra F.carrier K.carrier] [FiniteDimensional F.carrier K.carrier]
    [Algebra.IsSeparable F.carrier K.carrier] ↦
  ((weilAbelianize W K).comp (MonoidHom.ofInjective ⋯).symm.toMonoidHom).transfer
-/
#guard_msgs in
#print WeilConverse.Shared.weilTransfer

/--
info: structure WeilConverse.Shared.Reciprocity.{u} (W : WeilGroupData) (geometric : Bool) : Type (u + 1)
number of parameters: 2
fields:
  WeilConverse.Shared.Reciprocity.art : (F : LocalField) → F.carrierˣ ≃* WeilAbelianization W F
  WeilConverse.Shared.Reciprocity.uniformizer : ∀ (F : LocalField) (π : F.carrierˣ) (g : ↥(W.group F)),
      𝓋[F.carrier] ↑π = 1 →
        (weilAbelianize W F) g = (self.art F) π →
          (W.frobeniusDegree F) g = Multiplicative.ofAdd (if geometric = true then -1 else 1)
  WeilConverse.Shared.Reciprocity.norm : ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier]
      [inst_1 : FiniteDimensional F.carrier K.carrier] [inst_2 : Algebra.IsSeparable F.carrier K.carrier]
      (g : ↥(W.group K)),
      (weilAbelianize W F) ((W.inclusion F K) g) =
        (self.art F) ((Units.map (Algebra.norm F.carrier)) ((self.art K).symm ((weilAbelianize W K) g)))
  WeilConverse.Shared.Reciprocity.transfer : ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier]
      [inst_1 : FiniteDimensional F.carrier K.carrier] [inst_2 : Algebra.IsSeparable F.carrier K.carrier]
      (x : ↥(W.group F)),
      (weilTransfer W F K) x =
        (self.art K) ((Units.map ↑(algebraMap F.carrier K.carrier)) ((self.art F).symm ((weilAbelianize W F) x)))
  WeilConverse.Shared.Reciprocity.conjugation : ∀ (F K K' : LocalField) [inst : Algebra F.carrier K.carrier]
      [inst_1 : FiniteDimensional F.carrier K.carrier] [inst_2 : Algebra.IsSeparable F.carrier K.carrier]
      [inst_3 : Algebra F.carrier K'.carrier] [inst_4 : FiniteDimensional F.carrier K'.carrier]
      [inst_5 : Algebra.IsSeparable F.carrier K'.carrier] (g : K.carrier ≃ₐ[F.carrier] K'.carrier) (s : ↥(W.group F)),
      (∀ (x : K.carrier) (y : AlgebraicClosure F.carrier),
          (W.closureEmbedding F K) y = (algebraMap K.carrier (AlgebraicClosure K.carrier)) x →
            (W.closureEmbedding F K')
                ((have this := ↑s;
                  this)
                  y) =
              (algebraMap K'.carrier (AlgebraicClosure K'.carrier)) (g x)) →
        ∀ (h : ↥(W.group K)) (h' : ↥(W.group K')),
          (W.inclusion F K') h' = s * (W.inclusion F K) h * s⁻¹ →
            (self.art K').symm ((weilAbelianize W K') h') = (Units.map ↑g) ((self.art K).symm ((weilAbelianize W K) h))
  WeilConverse.Shared.Reciprocity.unitImage : ∀ (F : LocalField) (m : ℕ),
      Subgroup.map (self.art F).toMonoidHom (LocalConstants.unitFiltration 𝓋[F.carrier] m) =
        Subgroup.map (weilAbelianize W F) (W.upper F ↑m)
  WeilConverse.Shared.Reciprocity.unitPreimageOpen : ∀ (F : LocalField) (m : ℕ),
      IsOpen {x | (self.art F).symm ((weilAbelianize W F) ↑x) ∈ LocalConstants.unitFiltration 𝓋[F.carrier] m}
  WeilConverse.Shared.Reciprocity.upperImage : ∀ (F : LocalField) (v : ℝ),
      0 ≤ v → Subgroup.map (weilAbelianize W F) (W.upper F v) = Subgroup.map (weilAbelianize W F) (W.upper F ↑⌈v⌉₊)
constructor:
  WeilConverse.Shared.Reciprocity.mk.{u} {W : WeilGroupData} {geometric : Bool}
    (art : (F : LocalField) → F.carrierˣ ≃* WeilAbelianization W F)
    (uniformizer :
      ∀ (F : LocalField) (π : F.carrierˣ) (g : ↥(W.group F)),
        𝓋[F.carrier] ↑π = 1 →
          (weilAbelianize W F) g = (art F) π →
            (W.frobeniusDegree F) g = Multiplicative.ofAdd (if geometric = true then -1 else 1))
    (norm :
      ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier] [inst_1 : FiniteDimensional F.carrier K.carrier]
        [inst_2 : Algebra.IsSeparable F.carrier K.carrier] (g : ↥(W.group K)),
        (weilAbelianize W F) ((W.inclusion F K) g) =
          (art F) ((Units.map (Algebra.norm F.carrier)) ((art K).symm ((weilAbelianize W K) g))))
    (transfer :
      ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier] [inst_1 : FiniteDimensional F.carrier K.carrier]
        [inst_2 : Algebra.IsSeparable F.carrier K.carrier] (x : ↥(W.group F)),
        (weilTransfer W F K) x =
          (art K) ((Units.map ↑(algebraMap F.carrier K.carrier)) ((art F).symm ((weilAbelianize W F) x))))
    (conjugation :
      ∀ (F K K' : LocalField) [inst : Algebra F.carrier K.carrier] [inst_1 : FiniteDimensional F.carrier K.carrier]
        [inst_2 : Algebra.IsSeparable F.carrier K.carrier] [inst_3 : Algebra F.carrier K'.carrier]
        [inst_4 : FiniteDimensional F.carrier K'.carrier] [inst_5 : Algebra.IsSeparable F.carrier K'.carrier]
        (g : K.carrier ≃ₐ[F.carrier] K'.carrier) (s : ↥(W.group F)),
        (∀ (x : K.carrier) (y : AlgebraicClosure F.carrier),
            (W.closureEmbedding F K) y = (algebraMap K.carrier (AlgebraicClosure K.carrier)) x →
              (W.closureEmbedding F K')
                  ((have this := ↑s;
                    this)
                    y) =
                (algebraMap K'.carrier (AlgebraicClosure K'.carrier)) (g x)) →
          ∀ (h : ↥(W.group K)) (h' : ↥(W.group K')),
            (W.inclusion F K') h' = s * (W.inclusion F K) h * s⁻¹ →
              (art K').symm ((weilAbelianize W K') h') = (Units.map ↑g) ((art K).symm ((weilAbelianize W K) h)))
    (unitImage :
      ∀ (F : LocalField) (m : ℕ),
        Subgroup.map (art F).toMonoidHom (LocalConstants.unitFiltration 𝓋[F.carrier] m) =
          Subgroup.map (weilAbelianize W F) (W.upper F ↑m))
    (unitPreimageOpen :
      ∀ (F : LocalField) (m : ℕ),
        IsOpen {x | (art F).symm ((weilAbelianize W F) ↑x) ∈ LocalConstants.unitFiltration 𝓋[F.carrier] m})
    (upperImage :
      ∀ (F : LocalField) (v : ℝ),
        0 ≤ v → Subgroup.map (weilAbelianize W F) (W.upper F v) = Subgroup.map (weilAbelianize W F) (W.upper F ↑⌈v⌉₊)) :
    Reciprocity W geometric
-/
#guard_msgs in
#print WeilConverse.Shared.Reciprocity

/--
info: @[expose] def WeilConverse.Shared.characterRep.{u} : {W : WeilGroupData} →
  {F : LocalField} → {geometric : Bool} → Reciprocity W geometric → (F.carrierˣ →* ℂˣ) → WeilRep W F :=
fun {W} {F} {geometric} C χ ↦
  Rep.of
    ((↑(algebraMap ℂ (Module.End ℂ (ULift.{u, 0} ℂ)))).comp
      ((Units.coeHom ℂ).comp (χ.comp ((C.art F).symm.toMonoidHom.comp (weilAbelianize W F)))))
-/
#guard_msgs in
#print WeilConverse.Shared.characterRep

/--
info: @[expose] def WeilConverse.Shared.residueDegree.{u} : (F K : LocalField) →
  [inst : Algebra F.carrier K.carrier] → [ValuativeExtension F.carrier K.carrier] → ℕ :=
fun F K [Algebra F.carrier K.carrier] [ValuativeExtension F.carrier K.carrier] ↦
  Module.finrank 𝓀[F.carrier] 𝓀[K.carrier]
-/
#guard_msgs in
#print WeilConverse.Shared.residueDegree

/--
info: @[expose] def WeilConverse.Shared.differentExponent.{u} : (F K : LocalField) →
  [inst : Algebra F.carrier K.carrier] → [ValuativeExtension F.carrier K.carrier] → ℕ :=
fun F K [Algebra F.carrier K.carrier] [ValuativeExtension F.carrier K.carrier] ↦
  (Module.length (↥𝒪[K.carrier]) (↥𝒪[K.carrier] ⧸ differentIdeal ↥𝒪[F.carrier] ↥𝒪[K.carrier])).toNat
-/
#guard_msgs in
#print WeilConverse.Shared.differentExponent

/--
info: structure WeilConverse.Shared.ArtinConductor.{u} {geometric : Bool} (W : WeilGroupData) (C : Reciprocity W geometric) :
  Prop
number of parameters: 3
fields:
  WeilConverse.Shared.ArtinConductor.inductionFormula : ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier]
      [inst_1 : ValuativeExtension F.carrier K.carrier] [inst_2 : FiniteDimensional F.carrier K.carrier]
      [inst_3 : Algebra.IsSeparable F.carrier K.carrier] (ρ : WeilRep W K),
      IsWeilRep ρ →
        artinConductor (induce W F K ρ) =
          ↑(residueDegree F K) * (artinConductor ρ + ↑(differentExponent F K) * ↑(repDim ρ))
constructor:
  WeilConverse.Shared.ArtinConductor.mk.{u} {geometric : Bool} {W : WeilGroupData} {C : Reciprocity W geometric}
    (inductionFormula :
      ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier] [inst_1 : ValuativeExtension F.carrier K.carrier]
        [inst_2 : FiniteDimensional F.carrier K.carrier] [inst_3 : Algebra.IsSeparable F.carrier K.carrier]
        (ρ : WeilRep W K),
        IsWeilRep ρ →
          artinConductor (induce W F K ρ) =
            ↑(residueDegree F K) * (artinConductor ρ + ↑(differentExponent F K) * ↑(repDim ρ))) :
    ArtinConductor W C
-/
#guard_msgs in
#print WeilConverse.Shared.ArtinConductor

/--
info: @[expose] def WeilConverse.Shared.normAbs.{u} : {F : LocalField} → F.carrierˣ → ℝ :=
fun {F} β ↦ ↑(Nat.card 𝓀[F.carrier]) ^ (-WithTop.untopD 0 (𝓋[F.carrier] ↑β))
-/
#guard_msgs in
#print WeilConverse.Shared.normAbs

/--
info: structure WeilConverse.Shared.DeligneLanglands.{u} {geometric : Bool} (W : WeilGroupData)
  (C : Reciprocity W geometric) : Type (u + 1)
number of parameters: 3
fields:
  WeilConverse.Shared.DeligneLanglands.epsilon : {F : LocalField} → WeilRep W F → ℂ → AddChar F.carrier ℂ → ℂˣ
  WeilConverse.Shared.DeligneLanglands.exactSequence : ∀ {F : LocalField} (S : ShortComplex (WeilRep W F)),
      S.ShortExact →
        IsWeilRep S.X₁ →
          IsWeilRep S.X₂ →
            IsWeilRep S.X₃ →
              ∀ (s : ℂ) (ψ : AddChar F.carrier ℂ),
                Continuous ⇑ψ → ψ ≠ 1 → self.epsilon S.X₂ s ψ = self.epsilon S.X₁ s ψ * self.epsilon S.X₃ s ψ
  WeilConverse.Shared.DeligneLanglands.tate : ∀ {F : LocalField} (χ : F.carrierˣ →* ℂˣ) (ψ : AddChar F.carrier ℂ)
      (l : ℤ), IsSmooth χ → HasLevel ψ l → ↑(self.epsilon (characterRep C χ) (1 / 2) ψ) = tateEpsilon χ ψ
  WeilConverse.Shared.DeligneLanglands.parameter : ∀ {F : LocalField} (ρ : WeilRep W F),
      IsWeilRep ρ →
        ∀ (s : ℂ) (ψ : AddChar F.carrier ℂ),
          HasLevel ψ 1 →
            ↑(self.epsilon ρ s ψ) =
              ↑(self.epsilon ρ (1 / 2) ψ) *
                ↑(Nat.card 𝓀[F.carrier]) ^ ((↑(artinConductor ρ) - ↑(repDim ρ)) * (1 / 2 - s))
  WeilConverse.Shared.DeligneLanglands.additiveShift : ∀ {F : LocalField} (ρ : WeilRep W F),
      IsWeilRep ρ →
        ∀ (s : ℂ) (ψ : AddChar F.carrier ℂ),
          Continuous ⇑ψ →
            ψ ≠ 1 →
              ∀ (β : F.carrierˣ) (g : ↥(W.group F)),
                (weilAbelianize W F) g = (C.art F) β →
                  ↑(self.epsilon ρ s (ψ.mulShift ↑β)) =
                    ↑((repDet ρ) g) * ↑(normAbs β) ^ (↑(repDim ρ) * (s - 1 / 2)) * ↑(self.epsilon ρ s ψ)
  WeilConverse.Shared.DeligneLanglands.inductionDegreeZero : ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier]
      [inst_1 : FiniteDimensional F.carrier K.carrier] [inst_2 : Algebra.IsSeparable F.carrier K.carrier]
      (ρ σ : WeilRep W K),
      IsWeilRep ρ →
        IsWeilRep σ →
          repDim ρ = repDim σ →
            ∀ (s : ℂ) (ψ : AddChar F.carrier ℂ),
              Continuous ⇑ψ →
                ψ ≠ 1 →
                  self.epsilon (induce W F K ρ) s ψ / self.epsilon (induce W F K σ) s ψ =
                    self.epsilon ρ s (traceLift K.carrier ψ) / self.epsilon σ s (traceLift K.carrier ψ)
constructor:
  WeilConverse.Shared.DeligneLanglands.mk.{u} {geometric : Bool} {W : WeilGroupData} {C : Reciprocity W geometric}
    (epsilon : {F : LocalField} → WeilRep W F → ℂ → AddChar F.carrier ℂ → ℂˣ)
    (exactSequence :
      ∀ {F : LocalField} (S : ShortComplex (WeilRep W F)),
        S.ShortExact →
          IsWeilRep S.X₁ →
            IsWeilRep S.X₂ →
              IsWeilRep S.X₃ →
                ∀ (s : ℂ) (ψ : AddChar F.carrier ℂ),
                  Continuous ⇑ψ → ψ ≠ 1 → epsilon S.X₂ s ψ = epsilon S.X₁ s ψ * epsilon S.X₃ s ψ)
    (tate :
      ∀ {F : LocalField} (χ : F.carrierˣ →* ℂˣ) (ψ : AddChar F.carrier ℂ) (l : ℤ),
        IsSmooth χ → HasLevel ψ l → ↑(epsilon (characterRep C χ) (1 / 2) ψ) = tateEpsilon χ ψ)
    (parameter :
      ∀ {F : LocalField} (ρ : WeilRep W F),
        IsWeilRep ρ →
          ∀ (s : ℂ) (ψ : AddChar F.carrier ℂ),
            HasLevel ψ 1 →
              ↑(epsilon ρ s ψ) =
                ↑(epsilon ρ (1 / 2) ψ) * ↑(Nat.card 𝓀[F.carrier]) ^ ((↑(artinConductor ρ) - ↑(repDim ρ)) * (1 / 2 - s)))
    (additiveShift :
      ∀ {F : LocalField} (ρ : WeilRep W F),
        IsWeilRep ρ →
          ∀ (s : ℂ) (ψ : AddChar F.carrier ℂ),
            Continuous ⇑ψ →
              ψ ≠ 1 →
                ∀ (β : F.carrierˣ) (g : ↥(W.group F)),
                  (weilAbelianize W F) g = (C.art F) β →
                    ↑(epsilon ρ s (ψ.mulShift ↑β)) =
                      ↑((repDet ρ) g) * ↑(normAbs β) ^ (↑(repDim ρ) * (s - 1 / 2)) * ↑(epsilon ρ s ψ))
    (inductionDegreeZero :
      ∀ (F K : LocalField) [inst : Algebra F.carrier K.carrier] [inst_1 : FiniteDimensional F.carrier K.carrier]
        [inst_2 : Algebra.IsSeparable F.carrier K.carrier] (ρ σ : WeilRep W K),
        IsWeilRep ρ →
          IsWeilRep σ →
            repDim ρ = repDim σ →
              ∀ (s : ℂ) (ψ : AddChar F.carrier ℂ),
                Continuous ⇑ψ →
                  ψ ≠ 1 →
                    epsilon (induce W F K ρ) s ψ / epsilon (induce W F K σ) s ψ =
                      epsilon ρ s (traceLift K.carrier ψ) / epsilon σ s (traceLift K.carrier ψ)) :
    DeligneLanglands W C
-/
#guard_msgs in
#print WeilConverse.Shared.DeligneLanglands

/--
info: @[expose] def WeilConverse.Shared.TwistEquivalent.{u} : {W : WeilGroupData} →
  {F : LocalField} →
    {geometric : Bool} →
      {C : Reciprocity W geometric} →
        DeligneLanglands W C → AddChar F.carrier ℂ → WeilRep W F → WeilRep W F → Set (WeilRep W F) → Prop :=
fun {W} {F} {geometric} {C} D ψ ρ σ twists ↦ ∀ τ ∈ twists, ∀ (s : ℂ), D.epsilon (ρ ⊗ τ) s ψ = D.epsilon (σ ⊗ τ) s ψ
-/
#guard_msgs in
#print WeilConverse.Shared.TwistEquivalent

/--
info: @[expose] def WeilConverse.Shared.IsTwistMinimal.{u} : {W : WeilGroupData} →
  {F : LocalField} → {geometric : Bool} → Reciprocity W geometric → WeilRep W F → Prop :=
fun {W} {F} {geometric} C ρ ↦ ∀ (χ : F.carrierˣ →* ℂˣ), IsSmooth χ → repDepth ρ ≤ repDepth (ρ ⊗ characterRep C χ)
-/
#guard_msgs in
#print WeilConverse.Shared.IsTwistMinimal

/--
info: @[expose] def WeilConverse.Shared.DepthConverse.{u} : {W : WeilGroupData} →
  {geometric : Bool} →
    {C : Reciprocity W geometric} →
      ℕ → (F : LocalField) → DeligneLanglands W C → AddChar F.carrier ℂ → (ℝ → ℝ) → Prop :=
fun {W} {geometric} {C} n F D ψ bound ↦
  ∀ (ρ σ : WeilRep W F),
    WeilConverse.Shared.IsIrreducible ρ →
      WeilConverse.Shared.IsIrreducible σ →
        repDim ρ = n →
          repDim σ = n →
            repDet ρ = repDet σ →
              TwistEquivalent D ψ ρ σ
                  {τ | WeilConverse.Shared.IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧ repDepth τ ≤ bound (repDepth ρ)} →
                Nonempty (ρ ≅ σ)
-/
#guard_msgs in
#print WeilConverse.Shared.DepthConverse

/--
info: @[expose] def WeilConverse.Shared.LS.{u} : {W : WeilGroupData} →
  {geometric : Bool} →
    {C : Reciprocity W geometric} → ℕ → (F : LocalField) → DeligneLanglands W C → AddChar F.carrier ℂ → Prop :=
fun {W} {geometric} {C} n F D ψ ↦ DepthConverse n F D ψ id
-/
#guard_msgs in
#print WeilConverse.Shared.LS

/--
info: @[expose] def WeilConverse.DepthBounded.depthTwoMember.{u} : {W : WeilGroupData} →
  {F E : LocalField} →
    {geometric : Bool} →
      {ψ : AddChar F.carrier ℂ} →
        [inst : Algebra F.carrier E.carrier] →
          [ValuativeExtension F.carrier E.carrier] →
            [FiniteDimensional F.carrier E.carrier] →
              [Algebra.IsSeparable F.carrier E.carrier] →
                {n : ℕ} →
                  {ϖ : F.carrier} →
                    {t : E.carrierˣ} →
                      Reciprocity W geometric →
                        HasLevel ψ 1 → IsKummerSetup n ϖ t → 3 ≤ n → Odd n → 𝓀[F.carrier] → WeilRep W F :=
fun {W} {F E} {geometric} {ψ} [Algebra F.carrier E.carrier] [ValuativeExtension F.carrier E.carrier]
    [FiniteDimensional F.carrier E.carrier] [Algebra.IsSeparable F.carrier E.carrier] {n} {ϖ} {t} C hψ h hn hodd b ↦
  induce W F E (characterRep C ⋯.choose)
-/
#guard_msgs in
#print WeilConverse.DepthBounded.depthTwoMember

/-! ### Statements -/

universe u

variable {W : WeilGroupData.{u}} {F E K L : LocalField.{u}} {geometric : Bool}
  {C : Reciprocity W geometric} {ψ : AddChar F ℂ}

theorem spec_existsUnique_eq_mulShift_of_continuous {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ψ ψ' : AddChar F ℂ}
    (hψc : Continuous ψ) (hψ : ψ ≠ 1) (hψ'c : Continuous ψ') (hψ' : ψ' ≠ 1) :
    ∃! β : Fˣ, ψ' = ψ.mulShift (β : F) :=
  existsUnique_eq_mulShift_of_continuous hψc hψ hψ'c hψ'

theorem spec_differentExponent_eq_ramificationIdx_sub_one [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (h : IsTame F K) :
    differentExponent F K = ramificationIdx F K - 1 :=
  differentExponent_eq_ramificationIdx_sub_one h

theorem spec_artin_conductor_additivity (ρ σ : WeilRep W F) (hρ : IsWeilRep ρ) (hσ : IsWeilRep σ) :
    artinConductor (repSum ρ σ) = artinConductor ρ + artinConductor σ :=
  ArtinConductor.additivity ρ σ hρ hσ

theorem spec_artin_conductor_character (C : Reciprocity W geometric) (χ : Fˣ →* ℂˣ)
    (hχ : IsSmooth χ) :
    artinConductor (characterRep C χ) = conductorExponent χ :=
  ArtinConductor.character C χ hχ

theorem spec_deligne_langlands_iso (D : DeligneLanglands W C) {ρ σ : WeilRep W F}
    (hρ : IsWeilRep ρ) (hiso : Nonempty (ρ ≅ σ))
    (s : ℂ) (ψ : AddChar F ℂ) (hψ : Continuous ψ) (hψ₁ : ψ ≠ 1) :
    D.epsilon ρ s ψ = D.epsilon σ s ψ :=
  D.iso hρ hiso s ψ hψ hψ₁

theorem spec_deligne_langlands_additivity (D : DeligneLanglands W C)
    (ρ σ : WeilRep W F) (hρ : IsWeilRep ρ) (hσ : IsWeilRep σ)
    (s : ℂ) (ψ : AddChar F ℂ) (hψ : Continuous ψ) (hψ₁ : ψ ≠ 1) :
    D.epsilon (repSum ρ σ) s ψ = D.epsilon ρ s ψ * D.epsilon σ s ψ :=
  D.additivity ρ σ hρ hσ s ψ hψ hψ₁

theorem spec_ls_iff_of_additive_character (D : DeligneLanglands W C) {n : ℕ} (hn : 2 ≤ n)
    {ψ' : AddChar F ℂ} (hψ : Continuous ψ) (hψ₁ : ψ ≠ 1)
    (hψ' : Continuous ψ') (hψ'₁ : ψ' ≠ 1) : LS n F D ψ ↔ LS n F D ψ' :=
  ls_iff_of_additive_character D hn hψ hψ₁ hψ' hψ'₁

theorem spec_theorem_a (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1) {n M : ℕ} (hn : 3 ≤ n)
    (hp : n < ringChar 𝓀[F]) (hμ : ∃ ζ : F, IsPrimitiveRoot ζ n) (hM : 1 ≤ M) :
    ∃ R R' : WeilRep W F, IsIrreducible R ∧ IsIrreducible R' ∧ repDim R = n ∧ repDim R' = n ∧
      ¬Nonempty (R ≅ R') ∧ repDet R = repDet R' ∧
      repDepth R = (M : ℝ) - 1 / n ∧ repDepth R' = (M : ℝ) - 1 / n ∧
      IsTwistMinimal C R ∧ IsTwistMinimal C R' ∧
      TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n - 2 ∧ repDepth τ < M} ∧
      ∃ χ : Fˣ →* ℂˣ, IsSmooth χ ∧ depth χ = M ∧
        D.epsilon (R ⊗ characterRep C χ) (1 / 2) ψ ≠
          D.epsilon (R' ⊗ characterRep C χ) (1 / 2) ψ :=
  theorem_a D _A hψc hψ₁ hn hp hμ hM

theorem spec_corollary_b (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1) {n : ℕ} (hn : 3 ≤ n)
    (hp : n < ringChar 𝓀[F]) (hμ : ∃ ζ : F, IsPrimitiveRoot ζ n) {c : ℝ}
    (hc : c < (n : ℝ) / (n - 1)) :
    ∀ d : ℝ, (d = 1 - 1 / n ∨ Odd n ∧ d = 2 / n) →
      ∃ R R' : WeilRep W F, IsIrreducible R ∧ IsIrreducible R' ∧ repDim R = n ∧ repDim R' = n ∧
        ¬Nonempty (R ≅ R') ∧ repDet R = repDet R' ∧ repDepth R = d ∧
        TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
          repDepth τ ≤ c * repDepth R} :=
  corollary_b D _A hψc hψ₁ hn hp hμ hc

theorem spec_theorem_c (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1) (hp : Odd (ringChar 𝓀[F])) :
    (∀ M : ℕ, 2 ≤ M → ∃ R R' : WeilRep W F,
      IsIrreducible R ∧ IsIrreducible R' ∧ repDim R = 2 ∧ repDim R' = 2 ∧
      ¬Nonempty (R ≅ R') ∧ repDet R = repDet R' ∧
      repDepth R = (M : ℝ) - 1 / 2 ∧ repDepth R' = (M : ℝ) - 1 / 2 ∧
      (∀ χ : Fˣ →* ℂˣ, IsSmooth χ → (depth χ : ℝ) ≤ (M : ℝ) - 1 / 2 - 1 →
        ∀ s : ℂ, D.epsilon (R ⊗ characterRep C χ) s ψ = D.epsilon (R' ⊗ characterRep C χ) s ψ) ∧
      ∃ χ : Fˣ →* ℂˣ, IsSmooth χ ∧ depth χ = M - 1 ∧
        D.epsilon (R ⊗ characterRep C χ) (1 / 2) ψ ≠
          D.epsilon (R' ⊗ characterRep C χ) (1 / 2) ψ) ∧
    ∀ c : ℝ, c < 1 → ¬DepthConverse 2 F D ψ (fun d ↦ c * d) :=
  theorem_c D _A hψc hψ₁ hp

section Construction

variable [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  {hψ : HasLevel ψ 1} {n M : ℕ} {ϖ : F} {t : Eˣ} {a₀ : 𝓀[F]} {ξ μ : Eˣ →* ℂˣ}

theorem spec_lemma_3_2 (C : Reciprocity W geometric) (_A : ArtinConductor W C)
    (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) :
    let w := n * M - 1
    let R := induce W F E (characterRep C ξ)
    let R' := induce W F E (characterRep C (ξ * μ))
    conductorExponent (ξ * μ) = w + 1 ∧
      IsLeadingElement (traceLift E ψ) (ξ * μ) (leadElt t w : Eˣ) ∧
      IsIrreducible R ∧ IsIrreducible R' ∧ ¬Nonempty (R ≅ R') ∧ repDet R = repDet R' ∧
      artinConductor R = (w : ℝ) + n ∧ artinConductor R' = (w : ℝ) + n ∧
      repDepth R = (w : ℝ) / n ∧ repDepth R' = (w : ℝ) / n ∧
      repDepth R = (M : ℝ) - 1 / n ∧ repDepth R' = (M : ℝ) - 1 / n ∧
      ∀ χ : Fˣ →* ℂˣ, IsSmooth χ →
        repDepth (R ⊗ characterRep C χ) = max (repDepth R) (depth χ : ℝ) ∧
        repDepth (R' ⊗ characterRep C χ) = max (repDepth R') (depth χ : ℝ) :=
  lemma_3_2 C _A h

variable [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
  [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Algebra E L] [ValuativeExtension E L] [FiniteDimensional E L] [IsScalarTower F E L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsScalarTower F K L]

theorem spec_proposition_3_4 (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (h : IsConstruction ψ hψ n M ϖ t a₀ ξ μ) (hK : IsTame F K)
    (hL : (algebraMap E L).fieldRange ⊔ (algebraMap K L).fieldRange = ⊤)
    {χ : Kˣ →* ℂˣ} (hχ : IsSmooth χ)
    (hd : repDepth (induce W F K (characterRep C χ)) < ((n * M - 1 : ℕ) : ℝ) / n)
    {b : K} (hb : IsLeadingElementOrZero (traceLift K ψ) χ b)
    {Γ : Finset (E ≃ₐ[F] E)} (hΓ : IsMackeyTransversal F E K L Γ)
    {P : F[X]}
    (hP : P.map (algebraMap F (AlgebraicClosure F)) = normPoly F (AlgebraicClosure F) b) :
    let w := n * M - 1
    let R := induce W F E (characterRep C ξ)
    let R' := induce W F E (characterRep C (ξ * μ))
    let τ := induce W F K (characterRep C χ)
    let θ := fun g ↦ twistChar L g ξ χ
    let θ' := fun g ↦ twistChar L g (ξ * μ) χ
    (Nonempty (R ⊗ τ ≅ repDirectSum (fun g : Γ ↦ induce W F L (characterRep C (θ g)))) ∧
      Nonempty (R' ⊗ τ ≅ repDirectSum (fun g : Γ ↦ induce W F L (characterRep C (θ' g))))) ∧
    (∀ g ∈ Γ, conductorExponent (θ g) = ramificationIdx E L * w + 1 ∧
      conductorExponent (θ' g) = ramificationIdx E L * w + 1 ∧
      ∃ c : Lˣ, (c : L) = algebraMap E L (g.symm (leadElt t w : E)) + algebraMap K L b ∧
        IsLeadingElement (traceLift L ψ) (θ g) c ∧
        (D.epsilon (characterRep C (θ' g)) (1 / 2) (traceLift L ψ) : ℂ) =
          ((normPullback L (galConj g μ) c)⁻¹ : ℂˣ) *
            (D.epsilon (characterRep C (θ g)) (1 / 2) (traceLift L ψ) : ℂ)) ∧
    artinConductor (R ⊗ τ) = artinConductor (R' ⊗ τ) ∧
    ∃ c : Eˣ, (c : E) = aeval (leadElt t w : E) P ∧
      ∀ s : ℂ, (D.epsilon (R' ⊗ τ) s ψ / D.epsilon (R ⊗ τ) s ψ) = (μ c)⁻¹ :=
  proposition_3_4 D _A h hK hL hχ hd hb hΓ hP

end Construction

section DepthTwo

variable [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  {n : ℕ} {ϖ : F} {t : Eˣ} {b : 𝓀[F]}

theorem spec_proposition_4_2 (D : DeligneLanglands W C) (_A : ArtinConductor W C) (hψ : HasLevel ψ 1)
    (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (b : 𝓀[F]) :
    let R := depthTwoMember C hψ h hn hodd
    IsIrreducible (R b) ∧ repDim (R b) = n ∧ artinConductor (R b) = (n : ℝ) + 2 ∧
      repDepth (R b) = 2 / (n : ℝ) ∧ IsTwistMinimal C (R b) ∧
      (∀ b' : 𝓀[F], repDet (R b) = repDet (R b') ∧ (Nonempty (R b ≅ R b') ↔ b = b')) ∧
      TwistEquivalent D ψ (R b) (R (-b)) {τ | IsWeilRep τ ∧ repDepth τ = 0} :=
  proposition_4_2 D _A hψ h hn hodd b

theorem spec_proposition_4_3 (D : DeligneLanglands W C) (_A : ArtinConductor W C) (hψ : HasLevel ψ 1)
    {k : ℕ} (hk : 1 ≤ k) (h : IsKummerSetup (2 * k + 1) ϖ t) (hb : b ≠ 0) :
    let n := 2 * k + 1
    let R := depthTwoMember C hψ h (by omega) (by exact ⟨k, by omega⟩)
    (∀ (K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]
      [Algebra.IsSeparable F K] (v w : 𝒪[F]ˣ) (ϖK : K) (χ : Kˣ →* ℂˣ),
      IsSeparatingTwist ψ ϖ k v w ϖK χ →
      let τ := induce W F K (characterRep C χ)
      IsIrreducible τ ∧ repDim τ = k ∧ repDepth τ = 1 / (k : ℝ) ∧
        repDepth τ = 2 / ((n : ℝ) - 1) ∧
        repDepth τ = ((n : ℝ) / (n - 1)) * repDepth (R b) ∧
        artinConductor (R b ⊗ τ) = artinConductor (R (-b) ⊗ τ) ∧
        (D.epsilon (R b ⊗ τ) (1 / 2) ψ / D.epsilon (R (-b) ⊗ τ) (1 / 2) ψ : ℂ) =
          sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] (v : 𝒪[F]))
            (IsLocalRing.residue 𝒪[F] (w : 𝒪[F]))) ∧
    (∀ v w : 𝒪[F]ˣ, ∃ (K : LocalField.{u}) (a : Algebra F K)
      (ve : @ValuativeExtension F K _ _ _ _ a) (f : @Module.Finite F K _ _ a.toModule)
      (sep : @Algebra.IsSeparable F K _ _ a),
      letI : Algebra F K := a
      letI : ValuativeExtension F K := ve
      letI : FiniteDimensional F K := f
      letI : Algebra.IsSeparable F K := sep
      ∃ (ϖK : K) (χ : Kˣ →* ℂˣ), IsSeparatingTwist ψ ϖ k v w ϖK χ) ∧
    (∀ w : 𝒪[F]ˣ, ∃ v : 𝒪[F]ˣ,
      sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] (v : 𝒪[F]))
        (IsLocalRing.residue 𝒪[F] (w : 𝒪[F])) ≠ 1) ∧
    (Nat.card 𝓀[F] = ringChar 𝓀[F] → ∀ v w : 𝒪[F]ˣ,
      sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] (v : 𝒪[F]))
        (IsLocalRing.residue 𝒪[F] (w : 𝒪[F])) ≠ 1) :=
  proposition_4_3 D _A hψ hk h hb

theorem spec_corollary_4_4 (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (hψ : HasLevel ψ 1)
    (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (hb : b ≠ 0) :
    let k := (n - 1) / 2
    let R := depthTwoMember C hψ h hn hodd
    (∀ τ : WeilRep W F, IsIrreducible τ → repDim τ ≤ k →
      (∃ s : ℂ, D.epsilon (R b ⊗ τ) s ψ ≠ D.epsilon (R (-b) ⊗ τ) s ψ) →
      2 / ((n : ℝ) - 1) ≤ repDepth τ ∧ (repDepth τ = 2 / ((n : ℝ) - 1) → repDim τ = k)) ∧
    ∃ τ : WeilRep W F, IsIrreducible τ ∧ repDim τ = k ∧ repDepth τ = 2 / ((n : ℝ) - 1) ∧
      ∃ s : ℂ, D.epsilon (R b ⊗ τ) s ψ ≠ D.epsilon (R (-b) ⊗ τ) s ψ :=
  corollary_4_4 D _A hψ h hn hodd hb

theorem spec_theorem_d (D : DeligneLanglands W C) (_A : ArtinConductor W C) (hψ : HasLevel ψ 1)
    {k : ℕ} (hk : 1 ≤ k) (h : IsKummerSetup (2 * k + 1) ϖ t) (hb : b ≠ 0) :
    let n := 2 * k + 1
    let R := depthTwoMember C hψ h (by omega) (by exact ⟨k, by omega⟩)
    (∀ (K : LocalField.{u}) [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]
      [Algebra.IsSeparable F K], IsTame F K → Module.finrank F K = k → ramificationIdx F K = k →
      ∀ χ : Kˣ →* ℂˣ, IsSmooth χ → depth χ = 1 →
        let τ := induce W F K (characterRep C χ)
        IsIrreducible τ ∧ repDim τ = k ∧ repDepth τ = 2 / ((n : ℝ) - 1) ∧
        ∃ (v w : 𝒪[F]ˣ) (ϖK : K), IsSeparatingTwist ψ ϖ k v w ϖK χ ∧
          (D.epsilon (R b ⊗ τ) (1 / 2) ψ / D.epsilon (R (-b) ⊗ τ) (1 / 2) ψ : ℂ) =
            sepQuotient (residueChar ψ hψ) k b (IsLocalRing.residue 𝒪[F] (v : 𝒪[F]))
              (IsLocalRing.residue 𝒪[F] (w : 𝒪[F]))) ∧
    (∃ (K : LocalField.{u}) (a : Algebra F K) (ve : @ValuativeExtension F K _ _ _ _ a)
      (f : @Module.Finite F K _ _ a.toModule) (sep : @Algebra.IsSeparable F K _ _ a),
      letI : Algebra F K := a
      letI : ValuativeExtension F K := ve
      letI : FiniteDimensional F K := f
      letI : Algebra.IsSeparable F K := sep
      IsTame F K ∧ Module.finrank F K = k ∧ ramificationIdx F K = k ∧
        ∃ χ : Kˣ →* ℂˣ, IsSmooth χ ∧ depth χ = 1 ∧
          let τ := induce W F K (characterRep C χ)
          D.epsilon (R b ⊗ τ) (1 / 2) ψ ≠ D.epsilon (R (-b) ⊗ τ) (1 / 2) ψ) ∧
    ∀ τ : WeilRep W F, IsIrreducible τ → repDim τ ≤ k →
      (∃ s : ℂ, D.epsilon (R b ⊗ τ) s ψ ≠ D.epsilon (R (-b) ⊗ τ) s ψ) →
      2 / ((n : ℝ) - 1) ≤ repDepth τ ∧ (repDepth τ = 2 / ((n : ℝ) - 1) → repDim τ = k) :=
  theorem_d D _A hψ hk h hb

theorem spec_corollary_5_1_depth_two (D : DeligneLanglands W C) (_A : ArtinConductor W C)
    (hψ : HasLevel ψ 1)
    (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (hb : b ≠ 0) {c : ℝ} (hc : 0 < c) :
    let R := depthTwoMember C hψ h hn hodd
    (TwistEquivalent D ψ (R b) (R (-b)) {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ c * repDepth (R b)} ↔ c < (n : ℝ) / (n - 1)) ∧
    ¬TwistEquivalent D ψ (R b) (R (-b)) {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ ((n : ℝ) / (n - 1)) * repDepth (R b)} ∧
    ¬TwistEquivalent D ψ (R b) (R (-b)) {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ (⌈repDepth (R b)⌉ : ℝ)} :=
  corollary_5_1_depth_two D _A hψ h hn hodd hb hc

end DepthTwo

theorem spec_corollary_5_1_rank (D : DeligneLanglands W C) {n M : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ M)
    {R R' : WeilRep W F} (hd : repDepth R = (M : ℝ) - 1 / n)
    (hagree : TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n - 2 ∧ repDepth τ < M})
    (hsep : ∃ χ : Fˣ →* ℂˣ, IsSmooth χ ∧ depth χ = M ∧
      D.epsilon (R ⊗ characterRep C χ) (1 / 2) ψ ≠
        D.epsilon (R' ⊗ characterRep C χ) (1 / 2) ψ) {c : ℝ} (hc : 0 < c) :
    (TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ c * repDepth R} ↔ c < (n : ℝ) * M / ((n : ℝ) * M - 1)) ∧
    ¬TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ ((n : ℝ) / (n - 1)) * repDepth R} ∧
    ¬TwistEquivalent D ψ R R' {τ | IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧
      repDepth τ ≤ (⌈repDepth R⌉ : ℝ)} :=
  corollary_5_1_rank D hn hM hd hagree hsep hc

/-! ### Elaborated signatures

Each approved statement of the representation layer is pinned by `#check @<name>`, which prints
its elaborated signature, including every section variable Lean kept. -/

/--
info: @existsUnique_eq_mulShift_of_continuous : ∀ {F : Type u_1} [inst : Field F] [inst_1 : ValuativeRel F]
  [inst_2 : TopologicalSpace F] [IsNonarchimedeanLocalField F] {ψ ψ' : AddChar F ℂ},
  Continuous ⇑ψ → ψ ≠ 1 → Continuous ⇑ψ' → ψ' ≠ 1 → ∃! β, ψ' = ψ.mulShift ↑β
-/
#guard_msgs in
#check @WeilConverse.Shared.existsUnique_eq_mulShift_of_continuous

/--
info: @differentExponent_eq_ramificationIdx_sub_one : ∀ {F K : LocalField} [inst : Algebra F.carrier K.carrier]
  [inst_1 : ValuativeExtension F.carrier K.carrier] [FiniteDimensional F.carrier K.carrier]
  [Algebra.IsSeparable F.carrier K.carrier],
  IsTame F.carrier K.carrier → differentExponent F K = ramificationIdx F.carrier K.carrier - 1
-/
#guard_msgs in
#check @WeilConverse.Shared.differentExponent_eq_ramificationIdx_sub_one

/--
info: @ArtinConductor.additivity : ∀ {W : WeilGroupData} {F : LocalField} (ρ σ : WeilRep W F),
  IsWeilRep ρ → IsWeilRep σ → artinConductor (repSum ρ σ) = artinConductor ρ + artinConductor σ
-/
#guard_msgs in
#check @WeilConverse.Shared.ArtinConductor.additivity

/--
info: @ArtinConductor.character : ∀ {W : WeilGroupData} {F : LocalField} {geometric : Bool} (C : Reciprocity W geometric)
  (χ : F.carrierˣ →* ℂˣ), IsSmooth χ → artinConductor (characterRep C χ) = ↑(conductorExponent χ)
-/
#guard_msgs in
#check @WeilConverse.Shared.ArtinConductor.character

/--
info: @DeligneLanglands.iso : ∀ {W : WeilGroupData} {F : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  (D : DeligneLanglands W C) {ρ σ : WeilRep W F},
  IsWeilRep ρ →
    Nonempty (ρ ≅ σ) → ∀ (s : ℂ) (ψ : AddChar F.carrier ℂ), Continuous ⇑ψ → ψ ≠ 1 → D.epsilon ρ s ψ = D.epsilon σ s ψ
-/
#guard_msgs in
#check @WeilConverse.Shared.DeligneLanglands.iso

/--
info: @DeligneLanglands.additivity : ∀ {W : WeilGroupData} {F : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  (D : DeligneLanglands W C) (ρ σ : WeilRep W F),
  IsWeilRep ρ →
    IsWeilRep σ →
      ∀ (s : ℂ) (ψ : AddChar F.carrier ℂ),
        Continuous ⇑ψ → ψ ≠ 1 → D.epsilon (repSum ρ σ) s ψ = D.epsilon ρ s ψ * D.epsilon σ s ψ
-/
#guard_msgs in
#check @WeilConverse.Shared.DeligneLanglands.additivity

/--
info: @ls_iff_of_additive_character : ∀ {W : WeilGroupData} {F : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  {ψ : AddChar F.carrier ℂ} (D : DeligneLanglands W C) {n : ℕ},
  2 ≤ n → ∀ {ψ' : AddChar F.carrier ℂ}, Continuous ⇑ψ → ψ ≠ 1 → Continuous ⇑ψ' → ψ' ≠ 1 → (LS n F D ψ ↔ LS n F D ψ')
-/
#guard_msgs in
#check @WeilConverse.DepthBounded.ls_iff_of_additive_character

/--
info: @theorem_a : ∀ {W : WeilGroupData} {F : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  {ψ : AddChar F.carrier ℂ} (D : DeligneLanglands W C),
  ArtinConductor W C →
    Continuous ⇑ψ →
      ψ ≠ 1 →
        ∀ {n M : ℕ},
          3 ≤ n →
            n < ringChar 𝓀[F.carrier] →
              (∃ ζ, IsPrimitiveRoot ζ n) →
                1 ≤ M →
                  ∃ R R',
                    WeilConverse.Shared.IsIrreducible R ∧
                      WeilConverse.Shared.IsIrreducible R' ∧
                        repDim R = n ∧
                          repDim R' = n ∧
                            ¬Nonempty (R ≅ R') ∧
                              repDet R = repDet R' ∧
                                repDepth R = ↑M - 1 / ↑n ∧
                                  repDepth R' = ↑M - 1 / ↑n ∧
                                    IsTwistMinimal C R ∧
                                      IsTwistMinimal C R' ∧
                                        TwistEquivalent D ψ R R'
                                            {τ |
                                              WeilConverse.Shared.IsIrreducible τ ∧
                                                repDim τ ≤ n - 2 ∧ repDepth τ < ↑M} ∧
                                          ∃ χ,
                                            IsSmooth χ ∧
                                              depth χ = M ∧
                                                D.epsilon (R ⊗ characterRep C χ) (1 / 2) ψ ≠
                                                  D.epsilon (R' ⊗ characterRep C χ) (1 / 2) ψ
-/
#guard_msgs in
#check @WeilConverse.DepthBounded.theorem_a

/--
info: @corollary_b : ∀ {W : WeilGroupData} {F : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  {ψ : AddChar F.carrier ℂ} (D : DeligneLanglands W C),
  ArtinConductor W C →
    Continuous ⇑ψ →
      ψ ≠ 1 →
        ∀ {n : ℕ},
          3 ≤ n →
            n < ringChar 𝓀[F.carrier] →
              (∃ ζ, IsPrimitiveRoot ζ n) →
                ∀ {c : ℝ},
                  c < ↑n / (↑n - 1) →
                    ∀ (d : ℝ),
                      d = 1 - 1 / ↑n ∨ Odd n ∧ d = 2 / ↑n →
                        ∃ R R',
                          WeilConverse.Shared.IsIrreducible R ∧
                            WeilConverse.Shared.IsIrreducible R' ∧
                              repDim R = n ∧
                                repDim R' = n ∧
                                  ¬Nonempty (R ≅ R') ∧
                                    repDet R = repDet R' ∧
                                      repDepth R = d ∧
                                        TwistEquivalent D ψ R R'
                                          {τ |
                                            WeilConverse.Shared.IsIrreducible τ ∧
                                              repDim τ ≤ n / 2 ∧ repDepth τ ≤ c * repDepth R}
-/
#guard_msgs in
#check @WeilConverse.DepthBounded.corollary_b

/--
info: @theorem_c : ∀ {W : WeilGroupData} {F : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  {ψ : AddChar F.carrier ℂ} (D : DeligneLanglands W C),
  ArtinConductor W C →
    Continuous ⇑ψ →
      ψ ≠ 1 →
        Odd (ringChar 𝓀[F.carrier]) →
          (∀ (M : ℕ),
              2 ≤ M →
                ∃ R R',
                  WeilConverse.Shared.IsIrreducible R ∧
                    WeilConverse.Shared.IsIrreducible R' ∧
                      repDim R = 2 ∧
                        repDim R' = 2 ∧
                          ¬Nonempty (R ≅ R') ∧
                            repDet R = repDet R' ∧
                              repDepth R = ↑M - 1 / 2 ∧
                                repDepth R' = ↑M - 1 / 2 ∧
                                  (∀ (χ : F.carrierˣ →* ℂˣ),
                                      IsSmooth χ →
                                        ↑(depth χ) ≤ ↑M - 1 / 2 - 1 →
                                          ∀ (s : ℂ),
                                            D.epsilon (R ⊗ characterRep C χ) s ψ =
                                              D.epsilon (R' ⊗ characterRep C χ) s ψ) ∧
                                    ∃ χ,
                                      IsSmooth χ ∧
                                        depth χ = M - 1 ∧
                                          D.epsilon (R ⊗ characterRep C χ) (1 / 2) ψ ≠
                                            D.epsilon (R' ⊗ characterRep C χ) (1 / 2) ψ) ∧
            ∀ c < 1, ¬DepthConverse 2 F D ψ fun d ↦ c * d
-/
#guard_msgs in
#check @WeilConverse.DepthBounded.theorem_c

/--
info: @lemma_3_2 : ∀ {W : WeilGroupData} {F E : LocalField} {geometric : Bool} {ψ : AddChar F.carrier ℂ}
  [inst : Algebra F.carrier E.carrier] [ValuativeExtension F.carrier E.carrier]
  [inst_2 : FiniteDimensional F.carrier E.carrier] [inst_3 : Algebra.IsSeparable F.carrier E.carrier]
  {hψ : HasLevel ψ 1} {n M : ℕ} {ϖ : F.carrier} {t : E.carrierˣ} {a₀ : 𝓀[F.carrier]} {ξ μ : E.carrierˣ →* ℂˣ}
  (C : Reciprocity W geometric),
  ArtinConductor W C →
    IsConstruction ψ hψ n M ϖ t a₀ ξ μ →
      have w := n * M - 1;
      have R := induce W F E (characterRep C ξ);
      have R' := induce W F E (characterRep C (ξ * μ));
      conductorExponent (ξ * μ) = w + 1 ∧
        IsLeadingElement (traceLift E.carrier ψ) (ξ * μ) ↑(leadElt t w) ∧
          WeilConverse.Shared.IsIrreducible R ∧
            WeilConverse.Shared.IsIrreducible R' ∧
              ¬Nonempty (R ≅ R') ∧
                repDet R = repDet R' ∧
                  artinConductor R = ↑w + ↑n ∧
                    artinConductor R' = ↑w + ↑n ∧
                      repDepth R = ↑w / ↑n ∧
                        repDepth R' = ↑w / ↑n ∧
                          repDepth R = ↑M - 1 / ↑n ∧
                            repDepth R' = ↑M - 1 / ↑n ∧
                              ∀ (χ : F.carrierˣ →* ℂˣ),
                                IsSmooth χ →
                                  repDepth (R ⊗ characterRep C χ) = max (repDepth R) ↑(depth χ) ∧
                                    repDepth (R' ⊗ characterRep C χ) = max (repDepth R') ↑(depth χ)
-/
#guard_msgs in
#check @WeilConverse.DepthBounded.lemma_3_2

/--
info: @proposition_3_4 : ∀ {W : WeilGroupData} {F E K L : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  {ψ : AddChar F.carrier ℂ} [inst : Algebra F.carrier E.carrier] [ValuativeExtension F.carrier E.carrier]
  [inst_2 : FiniteDimensional F.carrier E.carrier] [inst_3 : Algebra.IsSeparable F.carrier E.carrier]
  {hψ : HasLevel ψ 1} {n M : ℕ} {ϖ : F.carrier} {t : E.carrierˣ} {a₀ : 𝓀[F.carrier]} {ξ μ : E.carrierˣ →* ℂˣ}
  [inst_4 : Algebra F.carrier K.carrier] [inst_5 : ValuativeExtension F.carrier K.carrier]
  [inst_6 : FiniteDimensional F.carrier K.carrier] [inst_7 : Algebra.IsSeparable F.carrier K.carrier]
  [inst_8 : Algebra F.carrier L.carrier] [inst_9 : FiniteDimensional F.carrier L.carrier]
  [inst_10 : Algebra.IsSeparable F.carrier L.carrier] [inst_11 : Algebra E.carrier L.carrier]
  [inst_12 : ValuativeExtension E.carrier L.carrier] [FiniteDimensional E.carrier L.carrier]
  [inst_14 : IsScalarTower F.carrier E.carrier L.carrier] [inst_15 : Algebra K.carrier L.carrier]
  [ValuativeExtension K.carrier L.carrier] [FiniteDimensional K.carrier L.carrier]
  [inst_18 : IsScalarTower F.carrier K.carrier L.carrier] (D : DeligneLanglands W C),
  ArtinConductor W C →
    IsConstruction ψ hψ n M ϖ t a₀ ξ μ →
      IsTame F.carrier K.carrier →
        (algebraMap E.carrier L.carrier).fieldRange ⊔ (algebraMap K.carrier L.carrier).fieldRange = ⊤ →
          ∀ {χ : K.carrierˣ →* ℂˣ},
            IsSmooth χ →
              repDepth (induce W F K (characterRep C χ)) < ↑(n * M - 1) / ↑n →
                ∀ {b : K.carrier},
                  IsLeadingElementOrZero (traceLift K.carrier ψ) χ b →
                    ∀ {Γ : Finset Gal(E.carrier/F.carrier)},
                      IsMackeyTransversal F.carrier E.carrier K.carrier L.carrier Γ →
                        ∀ {P : F.carrier[X]},
                          Polynomial.map (algebraMap F.carrier (AlgebraicClosure F.carrier)) P =
                              normPoly F.carrier (AlgebraicClosure F.carrier) b →
                            have w := n * M - 1;
                            have R := induce W F E (characterRep C ξ);
                            have R' := induce W F E (characterRep C (ξ * μ));
                            have τ := induce W F K (characterRep C χ);
                            have θ := fun g ↦ twistChar L.carrier g ξ χ;
                            have θ' := fun g ↦ twistChar L.carrier g (ξ * μ) χ;
                            (Nonempty (R ⊗ τ ≅ repDirectSum fun g ↦ induce W F L (characterRep C (θ ↑g))) ∧
                                Nonempty (R' ⊗ τ ≅ repDirectSum fun g ↦ induce W F L (characterRep C (θ' ↑g)))) ∧
                              (∀ g ∈ Γ,
                                  conductorExponent (θ g) = ramificationIdx E.carrier L.carrier * w + 1 ∧
                                    conductorExponent (θ' g) = ramificationIdx E.carrier L.carrier * w + 1 ∧
                                      ∃ c,
                                        ↑c =
                                            (algebraMap E.carrier L.carrier) (g.symm ↑(leadElt t w)) +
                                              (algebraMap K.carrier L.carrier) b ∧
                                          IsLeadingElement (traceLift L.carrier ψ) (θ g) ↑c ∧
                                            ↑(D.epsilon (characterRep C (θ' g)) (1 / 2) (traceLift L.carrier ψ)) =
                                              ↑((normPullback L.carrier (galConj g μ)) c)⁻¹ *
                                                ↑(D.epsilon (characterRep C (θ g)) (1 / 2) (traceLift L.carrier ψ))) ∧
                                artinConductor (R ⊗ τ) = artinConductor (R' ⊗ τ) ∧
                                  ∃ c,
                                    ↑c = (aeval ↑(leadElt t w)) P ∧
                                      ∀ (s : ℂ), D.epsilon (R' ⊗ τ) s ψ / D.epsilon (R ⊗ τ) s ψ = (μ c)⁻¹
-/
#guard_msgs in
set_option pp.deepTerms true in
#check @WeilConverse.DepthBounded.proposition_3_4

/--
info: @proposition_4_2 : ∀ {W : WeilGroupData} {F E : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  {ψ : AddChar F.carrier ℂ} [inst : Algebra F.carrier E.carrier] [inst_1 : ValuativeExtension F.carrier E.carrier]
  [inst_2 : FiniteDimensional F.carrier E.carrier] [inst_3 : Algebra.IsSeparable F.carrier E.carrier] {n : ℕ}
  {ϖ : F.carrier} {t : E.carrierˣ} (D : DeligneLanglands W C),
  ArtinConductor W C →
    ∀ (hψ : HasLevel ψ 1) (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n) (b : 𝓀[F.carrier]),
      have R := depthTwoMember C hψ h hn hodd;
      WeilConverse.Shared.IsIrreducible (R b) ∧
        repDim (R b) = n ∧
          artinConductor (R b) = ↑n + 2 ∧
            repDepth (R b) = 2 / ↑n ∧
              IsTwistMinimal C (R b) ∧
                (∀ (b' : 𝓀[F.carrier]), repDet (R b) = repDet (R b') ∧ (Nonempty (R b ≅ R b') ↔ b = b')) ∧
                  TwistEquivalent D ψ (R b) (R (-b)) {τ | IsWeilRep τ ∧ repDepth τ = 0}
-/
#guard_msgs in
#check @WeilConverse.DepthBounded.proposition_4_2

/--
info: @proposition_4_3 : ∀ {W : WeilGroupData} {F E : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  {ψ : AddChar F.carrier ℂ} [inst : Algebra F.carrier E.carrier] [inst_1 : ValuativeExtension F.carrier E.carrier]
  [inst_2 : FiniteDimensional F.carrier E.carrier] [inst_3 : Algebra.IsSeparable F.carrier E.carrier] {ϖ : F.carrier}
  {t : E.carrierˣ} {b : 𝓀[F.carrier]} (D : DeligneLanglands W C),
  ArtinConductor W C →
    ∀ (hψ : HasLevel ψ 1) {k : ℕ} (hk : 1 ≤ k) (h : IsKummerSetup (2 * k + 1) ϖ t),
      b ≠ 0 →
        have n := 2 * k + 1;
        have R := depthTwoMember C hψ h ⋯ ⋯;
        (∀ (K : LocalField) [inst : Algebra F.carrier K.carrier] [ValuativeExtension F.carrier K.carrier]
            [inst_5 : FiniteDimensional F.carrier K.carrier] [inst_6 : Algebra.IsSeparable F.carrier K.carrier]
            (v w : (↥𝒪[F.carrier])ˣ) (ϖK : K.carrier) (χ : K.carrierˣ →* ℂˣ),
            IsSeparatingTwist ψ ϖ k v w ϖK χ →
              have τ := induce W F K (characterRep C χ);
              WeilConverse.Shared.IsIrreducible τ ∧
                repDim τ = k ∧
                  repDepth τ = 1 / ↑k ∧
                    repDepth τ = 2 / (↑n - 1) ∧
                      repDepth τ = ↑n / (↑n - 1) * repDepth (R b) ∧
                        artinConductor (R b ⊗ τ) = artinConductor (R (-b) ⊗ τ) ∧
                          ↑(D.epsilon (R b ⊗ τ) (1 / 2) ψ) / ↑(D.epsilon (R (-b) ⊗ τ) (1 / 2) ψ) =
                            sepQuotient (residueChar ψ hψ) k b ((IsLocalRing.residue ↥𝒪[F.carrier]) ↑v)
                              ((IsLocalRing.residue ↥𝒪[F.carrier]) ↑w)) ∧
          (∀ (v w : (↥𝒪[F.carrier])ˣ),
              ∃ K a,
                ∃ (_ : ValuativeExtension F.carrier K.carrier) (_ : Module.Finite F.carrier K.carrier) (_ :
                  Algebra.IsSeparable F.carrier K.carrier), ∃ ϖK χ, IsSeparatingTwist ψ ϖ k v w ϖK χ) ∧
            (∀ (w : (↥𝒪[F.carrier])ˣ),
                ∃ v,
                  sepQuotient (residueChar ψ hψ) k b ((IsLocalRing.residue ↥𝒪[F.carrier]) ↑v)
                      ((IsLocalRing.residue ↥𝒪[F.carrier]) ↑w) ≠
                    1) ∧
              (Nat.card 𝓀[F.carrier] = ringChar 𝓀[F.carrier] →
                ∀ (v w : (↥𝒪[F.carrier])ˣ),
                  sepQuotient (residueChar ψ hψ) k b ((IsLocalRing.residue ↥𝒪[F.carrier]) ↑v)
                      ((IsLocalRing.residue ↥𝒪[F.carrier]) ↑w) ≠
                    1)
-/
#guard_msgs in
#check @WeilConverse.DepthBounded.proposition_4_3

/--
info: @corollary_4_4 : ∀ {W : WeilGroupData} {F E : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  {ψ : AddChar F.carrier ℂ} [inst : Algebra F.carrier E.carrier] [inst_1 : ValuativeExtension F.carrier E.carrier]
  [inst_2 : FiniteDimensional F.carrier E.carrier] [inst_3 : Algebra.IsSeparable F.carrier E.carrier] {n : ℕ}
  {ϖ : F.carrier} {t : E.carrierˣ} {b : 𝓀[F.carrier]} (D : DeligneLanglands W C),
  ArtinConductor W C →
    ∀ (hψ : HasLevel ψ 1) (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n),
      b ≠ 0 →
        have k := (n - 1) / 2;
        have R := depthTwoMember C hψ h hn hodd;
        (∀ (τ : WeilRep W F),
            WeilConverse.Shared.IsIrreducible τ →
              repDim τ ≤ k →
                (∃ s, D.epsilon (R b ⊗ τ) s ψ ≠ D.epsilon (R (-b) ⊗ τ) s ψ) →
                  2 / (↑n - 1) ≤ repDepth τ ∧ (repDepth τ = 2 / (↑n - 1) → repDim τ = k)) ∧
          ∃ τ,
            WeilConverse.Shared.IsIrreducible τ ∧
              repDim τ = k ∧ repDepth τ = 2 / (↑n - 1) ∧ ∃ s, D.epsilon (R b ⊗ τ) s ψ ≠ D.epsilon (R (-b) ⊗ τ) s ψ
-/
#guard_msgs in
#check @WeilConverse.DepthBounded.corollary_4_4

/--
info: @theorem_d : ∀ {W : WeilGroupData} {F E : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  {ψ : AddChar F.carrier ℂ} [inst : Algebra F.carrier E.carrier] [inst_1 : ValuativeExtension F.carrier E.carrier]
  [inst_2 : FiniteDimensional F.carrier E.carrier] [inst_3 : Algebra.IsSeparable F.carrier E.carrier] {ϖ : F.carrier}
  {t : E.carrierˣ} {b : 𝓀[F.carrier]} (D : DeligneLanglands W C),
  ArtinConductor W C →
    ∀ (hψ : HasLevel ψ 1) {k : ℕ} (hk : 1 ≤ k) (h : IsKummerSetup (2 * k + 1) ϖ t),
      b ≠ 0 →
        have n := 2 * k + 1;
        have R := depthTwoMember C hψ h ⋯ ⋯;
        (∀ (K : LocalField) [inst : Algebra F.carrier K.carrier] [inst_4 : ValuativeExtension F.carrier K.carrier]
            [inst_5 : FiniteDimensional F.carrier K.carrier] [inst_6 : Algebra.IsSeparable F.carrier K.carrier],
            IsTame F.carrier K.carrier →
              Module.finrank F.carrier K.carrier = k →
                ramificationIdx F.carrier K.carrier = k →
                  ∀ (χ : K.carrierˣ →* ℂˣ),
                    IsSmooth χ →
                      depth χ = 1 →
                        have τ := induce W F K (characterRep C χ);
                        WeilConverse.Shared.IsIrreducible τ ∧
                          repDim τ = k ∧
                            repDepth τ = 2 / (↑n - 1) ∧
                              ∃ v w ϖK,
                                IsSeparatingTwist ψ ϖ k v w ϖK χ ∧
                                  ↑(D.epsilon (R b ⊗ τ) (1 / 2) ψ) / ↑(D.epsilon (R (-b) ⊗ τ) (1 / 2) ψ) =
                                    sepQuotient (residueChar ψ hψ) k b ((IsLocalRing.residue ↥𝒪[F.carrier]) ↑v)
                                      ((IsLocalRing.residue ↥𝒪[F.carrier]) ↑w)) ∧
          (∃ K a,
              ∃ (ve : ValuativeExtension F.carrier K.carrier) (f : Module.Finite F.carrier K.carrier) (sep :
                Algebra.IsSeparable F.carrier K.carrier),
                IsTame F.carrier K.carrier ∧
                  Module.finrank F.carrier K.carrier = k ∧
                    ramificationIdx F.carrier K.carrier = k ∧
                      ∃ χ,
                        IsSmooth χ ∧
                          depth χ = 1 ∧
                            have τ := induce W F K (characterRep C χ);
                            D.epsilon (R b ⊗ τ) (1 / 2) ψ ≠ D.epsilon (R (-b) ⊗ τ) (1 / 2) ψ) ∧
            ∀ (τ : WeilRep W F),
              WeilConverse.Shared.IsIrreducible τ →
                repDim τ ≤ k →
                  (∃ s, D.epsilon (R b ⊗ τ) s ψ ≠ D.epsilon (R (-b) ⊗ τ) s ψ) →
                    2 / (↑n - 1) ≤ repDepth τ ∧ (repDepth τ = 2 / (↑n - 1) → repDim τ = k)
-/
#guard_msgs in
#check @WeilConverse.DepthBounded.theorem_d

/--
info: @corollary_5_1_depth_two : ∀ {W : WeilGroupData} {F E : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  {ψ : AddChar F.carrier ℂ} [inst : Algebra F.carrier E.carrier] [inst_1 : ValuativeExtension F.carrier E.carrier]
  [inst_2 : FiniteDimensional F.carrier E.carrier] [inst_3 : Algebra.IsSeparable F.carrier E.carrier] {n : ℕ}
  {ϖ : F.carrier} {t : E.carrierˣ} {b : 𝓀[F.carrier]} (D : DeligneLanglands W C),
  ArtinConductor W C →
    ∀ (hψ : HasLevel ψ 1) (h : IsKummerSetup n ϖ t) (hn : 3 ≤ n) (hodd : Odd n),
      b ≠ 0 →
        ∀ {c : ℝ},
          0 < c →
            have R := depthTwoMember C hψ h hn hodd;
            (TwistEquivalent D ψ (R b) (R (-b))
                  {τ | WeilConverse.Shared.IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧ repDepth τ ≤ c * repDepth (R b)} ↔
                c < ↑n / (↑n - 1)) ∧
              ¬TwistEquivalent D ψ (R b) (R (-b))
                    {τ |
                      WeilConverse.Shared.IsIrreducible τ ∧
                        repDim τ ≤ n / 2 ∧ repDepth τ ≤ ↑n / (↑n - 1) * repDepth (R b)} ∧
                ¬TwistEquivalent D ψ (R b) (R (-b))
                    {τ | WeilConverse.Shared.IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧ repDepth τ ≤ ↑⌈repDepth (R b)⌉}
-/
#guard_msgs in
#check @WeilConverse.DepthBounded.corollary_5_1_depth_two

/--
info: @corollary_5_1_rank : ∀ {W : WeilGroupData} {F : LocalField} {geometric : Bool} {C : Reciprocity W geometric}
  {ψ : AddChar F.carrier ℂ} (D : DeligneLanglands W C) {n M : ℕ},
  3 ≤ n →
    1 ≤ M →
      ∀ {R R' : WeilRep W F},
        repDepth R = ↑M - 1 / ↑n →
          TwistEquivalent D ψ R R' {τ | WeilConverse.Shared.IsIrreducible τ ∧ repDim τ ≤ n - 2 ∧ repDepth τ < ↑M} →
            (∃ χ,
                IsSmooth χ ∧
                  depth χ = M ∧
                    D.epsilon (R ⊗ characterRep C χ) (1 / 2) ψ ≠ D.epsilon (R' ⊗ characterRep C χ) (1 / 2) ψ) →
              ∀ {c : ℝ},
                0 < c →
                  (TwistEquivalent D ψ R R'
                        {τ | WeilConverse.Shared.IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧ repDepth τ ≤ c * repDepth R} ↔
                      c < ↑n * ↑M / (↑n * ↑M - 1)) ∧
                    ¬TwistEquivalent D ψ R R'
                          {τ |
                            WeilConverse.Shared.IsIrreducible τ ∧
                              repDim τ ≤ n / 2 ∧ repDepth τ ≤ ↑n / (↑n - 1) * repDepth R} ∧
                      ¬TwistEquivalent D ψ R R'
                          {τ | WeilConverse.Shared.IsIrreducible τ ∧ repDim τ ≤ n / 2 ∧ repDepth τ ≤ ↑⌈repDepth R⌉}
-/
#guard_msgs in
#check @WeilConverse.DepthBounded.corollary_5_1_rank

/-! ### Axiom guards for representation statements -/

/-- info: 'WeilConverse.Shared.existsUnique_eq_mulShift_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeilConverse.Shared.existsUnique_eq_mulShift_of_continuous

/--
info: 'WeilConverse.Shared.differentExponent_eq_ramificationIdx_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WeilConverse.Shared.differentExponent_eq_ramificationIdx_sub_one

/-- info: 'WeilConverse.Shared.ArtinConductor.additivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeilConverse.Shared.ArtinConductor.additivity

/-- info: 'WeilConverse.Shared.ArtinConductor.character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeilConverse.Shared.ArtinConductor.character

/-- info: 'WeilConverse.Shared.DeligneLanglands.iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeilConverse.Shared.DeligneLanglands.iso

/-- info: 'WeilConverse.Shared.DeligneLanglands.additivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeilConverse.Shared.DeligneLanglands.additivity

/-- info: 'WeilConverse.DepthBounded.ls_iff_of_additive_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeilConverse.DepthBounded.ls_iff_of_additive_character

-- /-- info: 'WeilConverse.DepthBounded.theorem_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms WeilConverse.DepthBounded.theorem_a

-- /-- info: 'WeilConverse.DepthBounded.corollary_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms WeilConverse.DepthBounded.corollary_b

-- /-- info: 'WeilConverse.DepthBounded.theorem_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms WeilConverse.DepthBounded.theorem_c

-- /-- info: 'WeilConverse.DepthBounded.lemma_3_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms WeilConverse.DepthBounded.lemma_3_2

-- /-- info: 'WeilConverse.DepthBounded.proposition_3_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms WeilConverse.DepthBounded.proposition_3_4

-- /-- info: 'WeilConverse.DepthBounded.proposition_4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms WeilConverse.DepthBounded.proposition_4_2

-- /-- info: 'WeilConverse.DepthBounded.proposition_4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms WeilConverse.DepthBounded.proposition_4_3

-- /-- info: 'WeilConverse.DepthBounded.corollary_4_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms WeilConverse.DepthBounded.corollary_4_4

-- /-- info: 'WeilConverse.DepthBounded.theorem_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms WeilConverse.DepthBounded.theorem_d

-- /-- info: 'WeilConverse.DepthBounded.corollary_5_1_depth_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms WeilConverse.DepthBounded.corollary_5_1_depth_two

/-- info: 'WeilConverse.DepthBounded.corollary_5_1_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeilConverse.DepthBounded.corollary_5_1_rank

end DB1
