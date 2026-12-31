module

public import Mathlib.RepresentationTheory.Induced
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Group
public import WeilConverse.Shared.RepTheory

/-! # Induced representations of Weil groups

Mathlib's induced representation `Rep.ind φ A` along an injective homomorphism `φ : G →* H` is the
module of coinvariants `(k[H] ⊗ A)_G`. This file describes it concretely:

* `Induction.equivFinsupp`: the induced module is the direct sum of copies of `A`, one for each
  right coset `φ(G) h`, along chosen representatives;
* `Induction.finrank_indV`: its dimension is the index times the dimension of `A`;
* `Induction.ind_eq_one_iff`: a normal subgroup inside the image acts trivially iff its preimage
  does;
* `Induction.ind_irreducible`, `Induction.exists_conj_of_equiv`: the Clifford–Mackey criteria for
  irreducibility of an induced character and for isomorphism of two induced characters, through a
  normal subgroup in the image.

For the Weil groups of the depth-bounded paper, §2.2, this gives the dimension of `induce`, the
depth of a representation induced from a tame extension (through `upperTame`), and irreducibility
and non-isomorphism criteria for representations induced from characters.
-/

@[expose] public section

set_option autoImplicit false

open scoped MonoidAlgebra

namespace WeilConverse.Shared.Induction

variable {k : Type*} [CommRing k] {G H : Type*} [Group G] [Group H] (φ : G →* H)

/-- The right cosets `φ(G) h` of the image. -/
abbrev RCos := Quotient (QuotientGroup.rightRel φ.range)

/-- The class of `h` in the right cosets. -/
abbrev rcos (h : H) : RCos φ := Quotient.mk'' h

/-- The chosen representative of a right coset. -/
noncomputable abbrev rep (q : RCos φ) : H := q.out

theorem rcos_rep (q : RCos φ) : rcos φ (rep φ q) = q := Quotient.out_eq' q

theorem mul_rep_inv_mem (h : H) : h * (rep φ (rcos φ h))⁻¹ ∈ φ.range :=
  QuotientGroup.rightRel_apply.1 (Quotient.mk_out' h)

variable {φ}

/-- The element `c(h) ∈ G` with `h = φ (c h) * rep ⟦h⟧`. -/
noncomputable def cocycle (hφ : Function.Injective φ) (h : H) : G :=
  (MonoidHom.ofInjective hφ).symm ⟨_, mul_rep_inv_mem φ h⟩

theorem map_cocycle (hφ : Function.Injective φ) (h : H) :
    φ (cocycle hφ h) = h * (rep φ (rcos φ h))⁻¹ := by
  rw [cocycle, ← MonoidHom.ofInjective_apply hφ, MulEquiv.apply_symm_apply]

theorem map_cocycle_mul_rep (hφ : Function.Injective φ) (h : H) :
    φ (cocycle hφ h) * rep φ (rcos φ h) = h := by
  rw [map_cocycle, inv_mul_cancel_right]

theorem rcos_map_mul (g : G) (h : H) : rcos φ (φ g * h) = rcos φ h := by
  refine Quotient.sound' (QuotientGroup.rightRel_apply.2 ?_)
  rw [mul_inv_rev, mul_inv_cancel_left]
  exact ⟨g⁻¹, map_inv φ g⟩

theorem cocycle_map_mul (hφ : Function.Injective φ) (g : G) (h : H) :
    cocycle hφ (φ g * h) = g * cocycle hφ h := by
  apply hφ
  rw [map_cocycle, map_mul, map_cocycle, rcos_map_mul, mul_assoc]

theorem cocycle_rep (hφ : Function.Injective φ) (q : RCos φ) : cocycle hφ (rep φ q) = 1 := by
  apply hφ
  rw [map_cocycle, rcos_rep, mul_inv_cancel, map_one]


section Decomposition

open Representation

variable (hφ : Function.Injective φ) {A : Type*} [AddCommGroup A] [Module k A]
  (ρ : Representation k G A)

theorem mk_eq_mk_rep (h : H) (a : A) :
    IndV.mk φ ρ h a = IndV.mk φ ρ (rep φ (rcos φ h)) (ρ (cocycle hφ h)⁻¹ a) := by
  change Coinvariants.mk _ (_ ⊗ₜ _) = Coinvariants.mk _ (_ ⊗ₜ _)
  symm
  rw [← Coinvariants.mk_self_apply _ (cocycle hφ h)]
  simp [map_cocycle_mul_rep, ← mul_apply_eq_comp, ← map_mul]

/-- The components of an induced vector along the chosen representatives. -/
noncomputable def toFinsupp : IndV φ ρ →ₗ[k] (RCos φ →₀ A) :=
  Coinvariants.lift _
    (TensorProduct.lift ((Finsupp.lift (A →ₗ[k] (RCos φ →₀ A)) k H
      (fun h ↦ Finsupp.lsingle (rcos φ h) ∘ₗ ρ (cocycle hφ h)⁻¹)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap))
    (fun g ↦ by
      ext h a
      simp [rcos_map_mul, cocycle_map_mul])

theorem toFinsupp_mk (h : H) (a : A) :
    toFinsupp hφ ρ (IndV.mk φ ρ h a) = Finsupp.single (rcos φ h) (ρ (cocycle hφ h)⁻¹ a) := by
  simp [toFinsupp]

/-- The induced vector with given components. -/
noncomputable def ofFinsupp : (RCos φ →₀ A) →ₗ[k] IndV φ ρ :=
  Finsupp.lsum k (fun q ↦ IndV.mk φ ρ (rep φ q))

theorem ofFinsupp_single (q : RCos φ) (a : A) :
    ofFinsupp ρ (Finsupp.single q a) = IndV.mk φ ρ (rep φ q) a := by
  simp [ofFinsupp]

/-- An induced module is the direct sum of copies of the module, one for each right coset. -/
noncomputable def equivFinsupp : IndV φ ρ ≃ₗ[k] (RCos φ →₀ A) :=
  LinearEquiv.ofLinearMap (toFinsupp hφ ρ) (ofFinsupp ρ)
    (Finsupp.lhom_ext fun q a ↦ by
      change toFinsupp hφ ρ (ofFinsupp ρ (Finsupp.single q a)) = Finsupp.single q a
      rw [ofFinsupp_single, toFinsupp_mk, rcos_rep, cocycle_rep, inv_one, map_one]
      rfl)
    (IndV.hom_ext _ _ fun h ↦ LinearMap.ext fun a ↦ by
      change ofFinsupp ρ (toFinsupp hφ ρ (IndV.mk φ ρ h a)) = IndV.mk φ ρ h a
      rw [toFinsupp_mk, ofFinsupp_single, ← mk_eq_mk_rep])

theorem toFinsupp_ofFinsupp (f : RCos φ →₀ A) : toFinsupp hφ ρ (ofFinsupp ρ f) = f :=
  (equivFinsupp hφ ρ).apply_symm_apply f

theorem ofFinsupp_toFinsupp (x : IndV φ ρ) : ofFinsupp ρ (toFinsupp hφ ρ x) = x :=
  (equivFinsupp hφ ρ).symm_apply_apply x

/-- The defining relation of the induced module. -/
theorem mk_map_mul (g : G) (h : H) (a : A) :
    IndV.mk φ ρ (φ g * h) a = IndV.mk φ ρ h (ρ g⁻¹ a) := by
  change Coinvariants.mk _ (_ ⊗ₜ _) = Coinvariants.mk _ (_ ⊗ₜ _)
  symm
  rw [← Coinvariants.mk_self_apply _ g]
  simp [← mul_apply_eq_comp, ← map_mul]

include hφ in
theorem mk_injective (h : H) : Function.Injective (IndV.mk φ ρ h) := by
  intro a b hab
  have h1 := congrArg (toFinsupp hφ ρ) hab
  rw [toFinsupp_mk, toFinsupp_mk] at h1
  have h2 := congrArg (ρ (cocycle hφ h)) (Finsupp.single_injective _ h1)
  simpa [← mul_apply_eq_comp, ← map_mul] using h2

/-- An element `n` with `h n h⁻¹ = φ g` acts on `⟦h ⊗ a⟧` through `g`. -/
theorem ind_mk_of_conj (n h : H) (g : G) (hg : φ g = h * n * h⁻¹) (a : A) :
    ind φ ρ n (IndV.mk φ ρ h a) = IndV.mk φ ρ h (ρ g a) := by
  rw [ind_mk]
  have : h * n⁻¹ = φ g⁻¹ * h := by rw [map_inv, hg]; group
  rw [this, mk_map_mul, inv_inv]

include hφ in
/-- A normal subgroup inside the image acts trivially on the induced representation iff its
preimage acts trivially. -/
theorem ind_eq_one_iff {N : Subgroup H} [N.Normal] (hN : N ≤ φ.range) :
    (∀ n ∈ N, ind φ ρ n = 1) ↔ ∀ g, φ g ∈ N → ρ g = 1 := by
  constructor
  · intro h g hg
    refine LinearMap.ext fun a ↦ ?_
    have h1 := LinearMap.congr_fun (h _ hg) (IndV.mk φ ρ 1 a)
    rw [ind_mk_of_conj ρ (φ g) 1 g (by group)] at h1
    exact mk_injective hφ ρ 1 h1
  · intro h n hn
    refine IndV.hom_ext _ _ fun h₂ ↦ LinearMap.ext fun a ↦ ?_
    obtain ⟨g, hg⟩ := hN (‹N.Normal›.conj_mem n hn h₂)
    change ind φ ρ n (IndV.mk φ ρ h₂ a) = IndV.mk φ ρ h₂ a
    rw [ind_mk_of_conj ρ n h₂ g hg, h g (hg ▸ ‹N.Normal›.conj_mem n hn h₂)]
    rfl

/-- The components of `n • x`, for `n` whose conjugates lie in the image. -/
theorem toFinsupp_ind_apply (n : H) (hn : ∀ h : H, h * n * h⁻¹ ∈ φ.range) (q : RCos φ) (g : G)
    (hg : φ g = rep φ q * n * (rep φ q)⁻¹) (x : IndV φ ρ) :
    toFinsupp hφ ρ (ind φ ρ n x) q = ρ g (toFinsupp hφ ρ x q) := by
  rw [← ofFinsupp_toFinsupp hφ ρ x]
  generalize toFinsupp hφ ρ x = f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, add_apply, h₁, h₂]
  | single r a =>
    obtain ⟨g', hg'⟩ := hn (rep φ r)
    rw [ofFinsupp_single, ind_mk_of_conj ρ n _ g' hg', toFinsupp_mk, toFinsupp_mk,
      rcos_rep, cocycle_rep, inv_one, map_one, one_apply_eq_self, one_apply_eq_self]
    by_cases hr : r = q
    · subst hr
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same, hφ (hg'.trans hg.symm)]
    · simp [hr]

include hφ in
/-- An element acts trivially if each of its conjugates by the representatives is the image of an
element acting trivially. -/
theorem ind_eq_one_of_forall_rep (n : H)
    (hn : ∀ q, ∃ g : G, φ g = rep φ q * n * (rep φ q)⁻¹ ∧ ρ g = 1) : ind φ ρ n = 1 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [← ofFinsupp_toFinsupp hφ ρ x]
  induction toFinsupp hφ ρ x using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | single q a =>
    obtain ⟨g, hg, hg1⟩ := hn q
    rw [ofFinsupp_single, ind_mk_of_conj ρ n _ g hg, hg1, one_apply_eq_self]
    rfl

end Decomposition

section Dimension

open Representation

variable (hφ : Function.Injective φ) {A : Type*} [AddCommGroup A] [Module k A]
  (ρ : Representation k G A)

theorem card_rcos : Nat.card (RCos φ) = φ.range.index := by
  rw [Subgroup.index_eq_card]
  exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)

instance [φ.range.FiniteIndex] : Finite (RCos φ) :=
  Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel φ.range).symm

include hφ in
theorem finite_indV [φ.range.FiniteIndex] [Module.Finite k A] : Module.Finite k (IndV φ ρ) :=
  Module.Finite.equiv (equivFinsupp hφ ρ).symm

include hφ in
theorem finrank_indV {K : Type*} [Field K] {A : Type*} [AddCommGroup A] [Module K A]
    [Module.Finite K A] (ρ : Representation K G A) [φ.range.FiniteIndex] :
    Module.finrank K (IndV φ ρ) = φ.range.index * Module.finrank K A := by
  have := Fintype.ofFinite (RCos φ)
  rw [(equivFinsupp hφ ρ).finrank_eq, (Finsupp.linearEquivFunOnFinite K A (RCos φ)).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_eq_nat_card, card_rcos]

end Dimension

section Clifford

open Representation

variable {K : Type*} [Field K] (hφ : Function.Injective φ) {A : Type*} [AddCommGroup A]
  [Module K A] (ρ : Representation K G A) (χ : G → K)

theorem rcos_eq_of_mul_inv_mem {q q' : RCos φ} (h : rep φ q * (rep φ q')⁻¹ ∈ φ.range) :
    q' = q := by
  rw [← rcos_rep φ q, ← rcos_rep φ q']
  exact Quotient.sound' (QuotientGroup.rightRel_apply.2 h)

include hφ in
/-- In an invariant subspace, the component lines of a vector lie in the subspace when a normal
subgroup in the image separates the conjugates of the character. -/
theorem mk_rep_mem_of_mem (hχ : ∀ g a, ρ g a = χ g • a) {N : Subgroup H} [N.Normal]
    (hN : N ≤ φ.range)
    (hsep : ∀ s ∉ φ.range, ∃ m ∈ N, ∃ g g' : G, φ g = m ∧ φ g' = s * m * s⁻¹ ∧ χ g ≠ χ g')
    (U : Submodule K (IndV φ ρ)) (hU : ∀ h, ∀ x ∈ U, ind φ ρ h x ∈ U) :
    ∀ f : RCos φ →₀ A, ofFinsupp ρ f ∈ U → ∀ q, IndV.mk φ ρ (rep φ q) (f q) ∈ U := by
  intro f
  induction hc : f.support.card using Nat.strong_induction_on generalizing f with
  | _ c ih =>
  intro hf q
  by_cases hq : f q = 0
  · rw [hq, map_zero]
    exact U.zero_mem
  by_cases hs : f.support ⊆ {q}
  · have hfq : f = Finsupp.single q (f q) := by
      ext r
      by_cases hr : r = q
      · subst hr
        simp
      · have h0 : f r = 0 :=
          Finsupp.notMem_support_iff.1 fun h ↦ hr (Finset.mem_singleton.1 (hs h))
        classical
        simp [h0, Ne.symm hr]
    rw [hfq, ofFinsupp_single] at hf
    exact hf
  obtain ⟨q', hq', hq'q⟩ : ∃ q' ∈ f.support, q' ≠ q := by
    by_contra h
    push Not at h
    exact hs fun r hr ↦ Finset.mem_singleton.2 (h r hr)
  have hs' : rep φ q * (rep φ q')⁻¹ ∉ φ.range := fun hmem ↦
    hq'q (rcos_eq_of_mul_inv_mem hmem)
  obtain ⟨m, hm, g, g', hg, hg', hne⟩ := hsep _ hs'
  set n := (rep φ q')⁻¹ * m * rep φ q' with hn_def
  have hnN : n ∈ N := by simpa using ‹N.Normal›.conj_mem m hm (rep φ q')⁻¹
  have hconj : ∀ h : H, h * n * h⁻¹ ∈ φ.range := fun h ↦ hN (‹N.Normal›.conj_mem n hnN h)
  set y := ind φ ρ n (ofFinsupp ρ f) - χ g • ofFinsupp ρ f with hy_def
  have hy : y ∈ U := U.sub_mem (hU n _ hf) (U.smul_mem _ hf)
  set f' := toFinsupp hφ ρ y with hf'_def
  have hval : ∀ r gr, φ gr = rep φ r * n * (rep φ r)⁻¹ → f' r = (χ gr - χ g) • f r := by
    intro r gr hgr
    rw [hf'_def, hy_def, map_sub, map_smul, sub_apply, smul_apply,
      toFinsupp_ind_apply hφ ρ n hconj r gr hgr, toFinsupp_ofFinsupp, hχ, sub_smul]
  have hg_q' : φ g = rep φ q' * n * (rep φ q')⁻¹ := by rw [hg, hn_def]; group
  have hg'_q : φ g' = rep φ q * n * (rep φ q)⁻¹ := by
    rw [hg', hn_def]
    group
  have hsupp : f'.support ⊂ f.support := by
    refine Finset.ssubset_iff_of_subset (fun r hr ↦ ?_) |>.2 ⟨q', hq', ?_⟩
    · obtain ⟨gr, hgr⟩ := hconj (rep φ r)
      rw [Finsupp.mem_support_iff] at hr ⊢
      intro h0
      rw [hval r gr hgr, h0, smul_zero] at hr
      exact hr rfl
    · rw [Finsupp.mem_support_iff, hval q' g hg_q', sub_self, zero_smul, not_not]
  have hmem := ih _ (hc ▸ Finset.card_lt_card hsupp) f' rfl
    (by rw [hf'_def, ofFinsupp_toFinsupp]; exact hy) q
  rw [hval q g' hg'_q, map_smul] at hmem
  have hc0 : χ g' - χ g ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  simpa [smul_smul, inv_mul_cancel₀ hc0] using U.smul_mem (χ g' - χ g)⁻¹ hmem

include hφ in
/-- **Clifford–Mackey irreducibility criterion** for an induced character: if a normal subgroup
inside the image separates the character from its conjugates by every element outside the
image, the induced representation has no proper nonzero invariant subspace. -/
theorem ind_irreducible (hχ : ∀ g a, ρ g a = χ g • a)
    (hA : ∀ a b : A, b ≠ 0 → ∃ c : K, a = c • b) {N : Subgroup H} [N.Normal]
    (hN : N ≤ φ.range)
    (hsep : ∀ s ∉ φ.range, ∃ m ∈ N, ∃ g g' : G, φ g = m ∧ φ g' = s * m * s⁻¹ ∧ χ g ≠ χ g')
    (U : Submodule K (IndV φ ρ)) (hU : ∀ h, ∀ x ∈ U, ind φ ρ h x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  refine Or.inr (eq_top_iff.2 fun z _ ↦ ?_)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hf0 : toFinsupp hφ ρ x ≠ 0 := fun h ↦ hx0 (by
    rw [← ofFinsupp_toFinsupp hφ ρ x, h, map_zero])
  obtain ⟨q, hq⟩ := Finsupp.ne_iff.1 hf0
  have h1 := mk_rep_mem_of_mem hφ ρ χ hχ hN hsep U hU _
    (by rw [ofFinsupp_toFinsupp hφ]; exact hx) q
  rw [← ofFinsupp_toFinsupp hφ ρ z]
  induction toFinsupp hφ ρ z using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact U.zero_mem
  | add f₁ f₂ h₁ h₂ => rw [map_add]; exact U.add_mem h₁ h₂
  | single r a =>
    rw [ofFinsupp_single]
    obtain ⟨c, rfl⟩ := hA a _ hq
    rw [map_smul]
    refine U.smul_mem c ?_
    have := hU ((rep φ r)⁻¹ * rep φ q) _ h1
    rwa [ind_mk, mul_inv_rev, inv_inv, mul_inv_cancel_left] at this

include hφ in
/-- Two characters whose inductions are isomorphic are conjugate on every normal subgroup in the
image: an eigenline of the second induction is a component line of the first. -/
theorem exists_conj_of_equiv (hχ : ∀ g a, ρ g a = χ g • a) {A' : Type*} [AddCommGroup A']
    [Module K A'] [Nontrivial A'] (ρ' : Representation K G A') (χ' : G → K)
    (hχ' : ∀ g a, ρ' g a = χ' g • a) {N : Subgroup H} [N.Normal] (hN : N ≤ φ.range)
    (e : IndV φ ρ' ≃ₗ[K] IndV φ ρ) (he : ∀ h x, e (ind φ ρ' h x) = ind φ ρ h (e x)) :
    ∃ s : H, ∀ g g' : G, φ g ∈ N → φ g' = s * φ g * s⁻¹ → χ' g = χ g' := by
  obtain ⟨b, hb⟩ := exists_ne (0 : A')
  set w := e (IndV.mk φ ρ' 1 b)
  have hw0 : w ≠ 0 := by
    rw [Ne, LinearEquiv.map_eq_zero_iff, ← map_zero (IndV.mk φ ρ' 1)]
    exact fun h ↦ hb (mk_injective hφ ρ' 1 h)
  have hf0 : toFinsupp hφ ρ w ≠ 0 := fun h ↦ hw0 (by
    rw [← ofFinsupp_toFinsupp hφ ρ w, h, map_zero])
  obtain ⟨q, hq⟩ := Finsupp.ne_iff.1 hf0
  refine ⟨rep φ q, fun g g' hg hg' ↦ ?_⟩
  have hconj : ∀ h : H, h * φ g * h⁻¹ ∈ φ.range :=
    fun h ↦ hN (‹N.Normal›.conj_mem _ hg h)
  have hev : ind φ ρ (φ g) w = χ' g • w := by
    rw [← he, ind_mk_of_conj ρ' (φ g) 1 g (by group), hχ', map_smul, map_smul]
  have h1 := congrArg (fun x ↦ toFinsupp hφ ρ x q) hev
  rw [toFinsupp_ind_apply hφ ρ (φ g) hconj q g' hg', hχ, map_smul, smul_apply] at h1
  exact (smul_left_injective K hq h1).symm

end Clifford

section Determinant

open Representation

/-- The determinant of a monomial endomorphism. -/
theorem det_eq_sign_mul_prod {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι K V) (f : V →ₗ[K] V) (π : Equiv.Perm ι) (c : ι → K)
    (hf : ∀ i, f (b i) = c i • b (π i)) :
    LinearMap.det f = ((Equiv.Perm.sign π : ℤ) : K) * ∏ i, c i := by
  rw [← LinearMap.det_toMatrix b, Matrix.det_apply', Finset.sum_eq_single π]
  · congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply, hf, map_smul, b.repr_self, smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ π i := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext h)
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [LinearMap.toMatrix_apply, hf, map_smul, b.repr_self, smul_apply,
      Finsupp.single_eq_of_ne hi, smul_zero]
  · simp

variable (hφ : Function.Injective φ)

/-- Right multiplication by `g⁻¹` permutes the right cosets. -/
noncomputable def rcosPerm (g : H) : Equiv.Perm (RCos φ) where
  toFun q := rcos φ (rep φ q * g⁻¹)
  invFun q := rcos φ (rep φ q * g)
  left_inv q := by
    obtain ⟨c, hc⟩ := mul_rep_inv_mem φ (rep φ q * g⁻¹)
    have : rep φ (rcos φ (rep φ q * g⁻¹)) * g = φ c⁻¹ * rep φ q := by
      rw [map_inv, hc]
      group
    simp only
    rw [this, rcos_map_mul, rcos_rep]
  right_inv q := by
    obtain ⟨c, hc⟩ := mul_rep_inv_mem φ (rep φ q * g)
    have : rep φ (rcos φ (rep φ q * g)) * g⁻¹ = φ c⁻¹ * rep φ q := by
      rw [map_inv, hc]
      group
    simp only
    rw [this, rcos_map_mul, rcos_rep]

variable {K : Type*} [Field K] {A : Type*} [AddCommGroup A] [Module K A]
  (ρ : Representation K G A)

/-- The basis `⟦rep q ⊗ a₀⟧` of an induced line. -/
noncomputable def indBasis (eA : K ≃ₗ[K] A) : Module.Basis (RCos φ) K (IndV φ ρ) :=
  (Finsupp.basisSingleOne).map ((Finsupp.mapRange.linearEquiv eA).trans (equivFinsupp hφ ρ).symm)

theorem indBasis_apply (eA : K ≃ₗ[K] A) (q : RCos φ) :
    indBasis hφ ρ eA q = IndV.mk φ ρ (rep φ q) (eA 1) := by
  simp only [indBasis, Module.Basis.map_apply, Finsupp.coe_basisSingleOne, LinearEquiv.trans_apply,
    Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
  exact ofFinsupp_single ρ q (eA 1)

/-- The determinant of an induced character is a sign times a product of character values along
the representatives. -/
theorem det_ind_eq [Fintype (RCos φ)] [DecidableEq (RCos φ)] (eA : K ≃ₗ[K] A) (χ : G → K)
    (hχ : ∀ g a, ρ g a = χ g • a) (g : H) :
    LinearMap.det (ind φ ρ g) = ((Equiv.Perm.sign (rcosPerm (φ := φ) g) : ℤ) : K) *
      ∏ q, χ (cocycle hφ (rep φ q * g⁻¹))⁻¹ := by
  refine det_eq_sign_mul_prod (indBasis hφ ρ eA) _ _ _ fun q ↦ ?_
  rw [indBasis_apply, indBasis_apply, ind_mk, mk_eq_mk_rep hφ, hχ, map_smul]
  rfl

/-- The transfer to the image of `φ`, computed along the right-coset representatives. -/
theorem transfer_eq_prod {A : Type*} [CommGroup A] (ψ : G →* A) [φ.range.FiniteIndex]
    [Fintype (RCos φ)] (g : H) :
    MonoidHom.transfer (ψ.comp (MonoidHom.ofInjective hφ).symm.toMonoidHom) g =
      ∏ q : RCos φ, (ψ (cocycle hφ (rep φ q * g⁻¹)))⁻¹ := by
  classical
  set e := QuotientGroup.quotientRightRelEquivQuotientLeftRel φ.range with he_def
  have he : ∀ x : H, e (rcos φ x) = ((x⁻¹ : H) : H ⧸ φ.range) := fun x ↦ rfl
  let f : H ⧸ φ.range → H := fun p ↦ (rep φ (e.symm p))⁻¹
  have hf : ∀ p, (f p : H ⧸ φ.range) = p := by
    intro p
    rw [← he, rcos_rep, Equiv.apply_symm_apply]
  let T : φ.range.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  rw [MonoidHom.transfer_def _ T g, Subgroup.leftTransversals.diff]
  dsimp only
  let e' : H ⧸ φ.range ≃ RCos φ := (MulAction.toPerm g⁻¹).trans e.symm
  let _ := φ.range.fintypeQuotientOfFiniteIndex
  refine Fintype.prod_equiv e' _ _ fun q ↦ ?_
  have h1 : ((T.2.leftQuotientEquiv q : H)) = f q :=
    Subgroup.IsComplement.leftQuotientEquiv_apply hf q
  have h2 : (((g • T).2.leftQuotientEquiv q : H)) = g * f (g⁻¹ • q) := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul,
      Subgroup.IsComplement.leftQuotientEquiv_apply hf]
    rfl
  have hr : rcos φ (rep φ (e' q) * g⁻¹) = e.symm q := by
    apply e.injective
    rw [he, Equiv.apply_symm_apply, mul_inv_rev, inv_inv]
    have h3 : e (e' q) = g⁻¹ • q := Equiv.apply_symm_apply _ _
    rw [← rcos_rep φ (e' q), he] at h3
    change g • (((rep φ (e' q))⁻¹ : H) : H ⧸ φ.range) = q
    rw [h3, smul_inv_smul]
  change ψ ((MonoidHom.ofInjective hφ).symm ⟨_, _⟩) = _
  rw [← map_inv ψ]
  congr 1
  rw [MulEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [MonoidHom.ofInjective_apply]
  dsimp only
  rw [h1, h2, map_inv, map_cocycle, hr]
  simp only [f, e', Equiv.trans_apply, MulAction.toPerm_apply]
  group

end Determinant

section Twist

open Representation

variable {A : Type*} [AddCommGroup A] [Module k A]

/-- The map `⟦h ⊗ a⟧ ↦ ⟦h ⊗ λ(h) a⟧` from the module induced from `ρ` to the module induced from
the twist `ρ' = (λ ∘ φ) ρ`. -/
noncomputable def twistMap (ρ ρ' : Representation k G A) (lam : H →* kˣ)
    (hρ : ∀ g, ρ' g = (lam (φ g) : k) • ρ g) : IndV φ ρ →ₗ[k] IndV φ ρ' :=
  Coinvariants.lift _
    (TensorProduct.lift ((Finsupp.lift (A →ₗ[k] IndV φ ρ') k H
      (fun h ↦ (lam h : k) • IndV.mk φ ρ' h)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap))
    (fun g ↦ by
      ext h a
      simp
      change ((lam (φ g) : k) * lam h) • IndV.mk φ ρ' (φ g * h) (ρ g a) =
        (lam h : k) • IndV.mk φ ρ' h a
      have e1 : ρ g⁻¹ (ρ g a) = a := by simp [← mul_apply_eq_comp, ← map_mul]
      have e2 : (lam (φ g⁻¹) : k) = ((lam (φ g))⁻¹ : kˣ) := by rw [map_inv, map_inv]
      rw [mk_map_mul (φ := φ) ρ' g h, hρ g⁻¹, LinearMap.smul_apply, e1, map_smul, smul_smul, e2,
        mul_comm, ← mul_assoc, Units.inv_mul, one_mul])

variable {ρ ρ' : Representation k G A} {lam : H →* kˣ} (hρ : ∀ g, ρ' g = (lam (φ g) : k) • ρ g)

theorem twistMap_mk (h : H) (a : A) :
    twistMap ρ ρ' lam hρ (IndV.mk φ ρ h a) = (lam h : k) • IndV.mk φ ρ' h a := by
  simp [twistMap]

include hρ in
theorem twist_symm (g : G) : ρ g = (lam⁻¹ (φ g) : k) • ρ' g := by
  rw [hρ, smul_smul, MonoidHom.inv_apply, Units.inv_mul, one_smul]

/-- Twisting by `λ ∘ φ` before inducing is the same as twisting by `λ` after inducing. -/
noncomputable def twistEquiv : IndV φ ρ ≃ₗ[k] IndV φ ρ' :=
  LinearEquiv.ofLinearMap (twistMap ρ ρ' lam hρ) (twistMap ρ' ρ lam⁻¹ (twist_symm hρ))
    (IndV.hom_ext _ _ fun h ↦ LinearMap.ext fun a ↦ by
      change twistMap ρ ρ' lam hρ (twistMap ρ' ρ lam⁻¹ (twist_symm hρ) (IndV.mk φ ρ' h a)) = IndV.mk φ ρ' h a
      rw [twistMap_mk, map_smul, twistMap_mk, smul_smul, MonoidHom.inv_apply, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul])
    (IndV.hom_ext _ _ fun h ↦ LinearMap.ext fun a ↦ by
      change twistMap ρ' ρ lam⁻¹ (twist_symm hρ) (twistMap ρ ρ' lam hρ (IndV.mk φ ρ h a)) = IndV.mk φ ρ h a
      rw [twistMap_mk, map_smul, twistMap_mk, smul_smul, MonoidHom.inv_apply, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_smul])

theorem twistEquiv_apply (v : IndV φ ρ) : twistEquiv hρ v = twistMap ρ ρ' lam hρ v := rfl

theorem twistMap_ind (x : H) (v : IndV φ ρ) :
    twistMap ρ ρ' lam hρ (ind φ ρ x v) = (((lam x)⁻¹ : kˣ) : k) • ind φ ρ' x (twistMap ρ ρ' lam hρ v) := by
  suffices H : twistMap ρ ρ' lam hρ ∘ₗ ind φ ρ x =
      (((lam x)⁻¹ : kˣ) : k) • (ind φ ρ' x ∘ₗ twistMap ρ ρ' lam hρ) from
    LinearMap.congr_fun H v
  refine IndV.hom_ext _ _ fun h ↦ LinearMap.ext fun a ↦ ?_
  change twistMap ρ ρ' lam hρ (ind φ ρ x (IndV.mk φ ρ h a)) =
    (((lam x)⁻¹ : kˣ) : k) • ind φ ρ' x (twistMap ρ ρ' lam hρ (IndV.mk φ ρ h a))
  rw [ind_mk, twistMap_mk, twistMap_mk, map_smul, ind_mk, smul_smul, map_mul, map_inv,
    mul_comm (((lam x)⁻¹ : kˣ) : k), ← Units.val_mul]

theorem twistMap_smul_ind (x : H) (c : k) (v : IndV φ ρ) :
    twistMap ρ ρ' lam hρ (((lam x : k) * c) • ind φ ρ x v) =
      ind φ ρ' x (twistMap ρ ρ' lam hρ (c • v)) := by
  rw [map_smul, map_smul, twistMap_ind, map_smul, smul_smul]
  congr 1
  rw [mul_comm (lam x : k), mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

end Twist

section AsModule

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Irreducibility for submodules of the monoid-algebra module follows from irreducibility for
invariant subspaces. -/
theorem asModule_eq_bot_or_eq_top (σ : Representation K G V)
    (h : ∀ U : Submodule K V, (∀ g, ∀ x ∈ U, σ g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (U : Submodule (MonoidAlgebra K G) σ.asModule) : U = ⊥ ∨ U = ⊤ := by
  rcases h (U.restrictScalars K) (fun g x hx ↦ by
      have := U.smul_mem (MonoidAlgebra.single g (1 : K))
        (show σ.asModuleEquiv.symm x ∈ U from hx)
      rw [Representation.single_smul, one_smul, LinearEquiv.apply_symm_apply] at this
      exact this) with h | h
  · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff K _ _).1 h)
  · exact Or.inr ((Submodule.restrictScalars_eq_top_iff K _ _).1 h)

end AsModule

end WeilConverse.Shared.Induction

namespace WeilConverse.Shared

open CategoryTheory Induction LocalConstants ValuativeRel
open scoped Pointwise

universe u

variable {W : WeilGroupData.{u}} {F K : LocalField.{u}}
  [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]

instance WeilGroupData.inclusion_range_finiteIndex :
    (W.inclusion F K).range.FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr (W.inclusionIndex F K ▸ Module.finrank_pos.ne')

/-- The induced module is finite-dimensional. -/
theorem finiteDimensional_induce (ρ : WeilRep W K) [FiniteDimensional ℂ ρ.V] :
    FiniteDimensional ℂ (induce W F K ρ).V :=
  finite_indV (W.inclusionInjective F K) ρ.ρ

/-- `dim Ind_K^F ρ = [K:F] dim ρ`. -/
theorem repDim_induce (ρ : WeilRep W K) [FiniteDimensional ℂ ρ.V] :
    repDim (induce W F K ρ) = Module.finrank F K * repDim ρ := by
  rw [repDim, ← W.inclusionIndex F K]
  exact finrank_indV (W.inclusionInjective F K) ρ.ρ

/-- A normal subgroup of `W_F` inside `W_K` acts trivially on `Ind_K^F ρ` iff it acts trivially
on `ρ`. -/
theorem induce_eq_one_iff (ρ : WeilRep W K) {N : Subgroup (W.group F)} [N.Normal]
    (hN : N ≤ (W.inclusion F K).range) :
    (∀ n ∈ N, (induce W F K ρ).ρ n = 1) ↔ ∀ g, W.inclusion F K g ∈ N → ρ.ρ g = 1 :=
  ind_eq_one_iff (W.inclusionInjective F K) ρ.ρ hN

/-- For a tame extension and `v > 0`, `Ind_K^F ρ` is trivial on `G_F^v` iff `ρ` is trivial on
`G_K^{e v}`, by `upperTame`. -/
theorem induce_upper_eq_one_iff [ValuativeExtension F K] (hK : IsTame F K) (ρ : WeilRep W K)
    {v : ℝ} (hv : 0 < v) :
    (∀ g ∈ W.upper F v, (induce W F K ρ).ρ g = 1) ↔
      ∀ g ∈ W.upper K ((ramificationIdx F K : ℝ) * v), ρ.ρ g = 1 := by
  have hmap := W.upperTame F K hK v hv
  have : (W.upper F v).Normal := W.upperNormal F v hv.le
  rw [induce_eq_one_iff ρ (hmap ▸ Subgroup.map_le_range _ _)]
  refine forall_congr' fun g ↦ ?_
  rw [← hmap, Subgroup.mem_map_iff_mem (W.inclusionInjective F K)]

/-- The depth of a representation induced from a tame extension is its depth divided by the
ramification index. -/
theorem repDepth_induce_of_isTame [ValuativeExtension F K] (hK : IsTame F K) (ρ : WeilRep W K) :
    repDepth (induce W F K ρ) = repDepth ρ / ramificationIdx F K := by
  have he : (0 : ℝ) < ramificationIdx F K := by exact_mod_cast ramificationIdx_pos F K
  have hS : {r | 0 ≤ r ∧ ∀ v > r, ∀ g ∈ W.upper F v, (induce W F K ρ).ρ g = 1} =
      (ramificationIdx F K : ℝ)⁻¹ • {r | 0 ≤ r ∧ ∀ v > r, ∀ g ∈ W.upper K v, ρ.ρ g = 1} := by
    ext r
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero he.ne'), inv_inv, smul_eq_mul]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, h⟩
      refine ⟨mul_nonneg he.le hr, fun v hv g hg ↦ ?_⟩
      have hv' : r < v / ramificationIdx F K := by rwa [lt_div_iff₀ he, mul_comm]
      refine (induce_upper_eq_one_iff hK ρ (lt_of_le_of_lt hr hv')).1 (h _ hv') g ?_
      rwa [mul_div_cancel₀ _ he.ne']
    · rintro ⟨hr, h⟩
      refine ⟨nonneg_of_mul_nonneg_right hr he, fun v hv ↦ ?_⟩
      have hv0 : 0 < v := lt_of_le_of_lt (nonneg_of_mul_nonneg_right hr he) hv
      exact (induce_upper_eq_one_iff hK ρ hv0).2 fun g hg ↦
        h _ (mul_lt_mul_of_pos_left hv he) g hg
  rw [repDepth, hS, Real.sInf_smul_of_nonneg (inv_nonneg.2 he.le), smul_eq_mul, repDepth,
    div_eq_inv_mul]

section Isomorphism

variable {F' : LocalField.{u}}

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- Twisting by isomorphic representations gives isomorphic representations. -/
theorem nonempty_tensor_iso (ρ : WeilRep W F') {τ τ' : WeilRep W F'} (e : τ ≅ τ') :
    Nonempty (ρ ⊗ τ ≅ ρ ⊗ τ') := by
  let f := (Representation.equivOfIso e).toLinearEquiv
  have hf (g : W.group F') (x : τ.V) : f (τ.ρ g x) = τ'.ρ g (f x) := Rep.hom_comm_apply e.hom g x
  refine ⟨Rep.mkIso (Representation.Equiv.mk (TensorProduct.congr (LinearEquiv.refl ℂ ρ.V) f)
    fun g ↦ TensorProduct.ext' fun v x ↦ ?_)⟩
  change TensorProduct.congr (LinearEquiv.refl ℂ ρ.V) f
      (TensorProduct.map (ρ.ρ g) (τ.ρ g) (v ⊗ₜ x)) =
    TensorProduct.map (ρ.ρ g) (τ'.ρ g) (TensorProduct.congr (LinearEquiv.refl ℂ ρ.V) f (v ⊗ₜ x))
  rw [TensorProduct.map_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
    TensorProduct.map_tmul, hf]
  rfl

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- The depth is an isomorphism invariant. -/
theorem repDepth_eq_of_iso {ρ σ : WeilRep W F'} (e : ρ ≅ σ) : repDepth ρ = repDepth σ := by
  let f := (Representation.equivOfIso e).toLinearEquiv
  have hf (g : W.group F') (x : ρ.V) : f (ρ.ρ g x) = σ.ρ g (f x) := Rep.hom_comm_apply e.hom g x
  have key (g : W.group F') : ρ.ρ g = 1 ↔ σ.ρ g = 1 := by
    constructor
    · intro h
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨x, rfl⟩ := f.surjective y
      rw [← hf, h]
      rfl
    · intro h
      refine LinearMap.ext fun x ↦ f.injective ?_
      rw [hf, h]
      rfl
  unfold repDepth
  simp_rw [key]

end Isomorphism

section Character

variable {geometric : Bool} (C : Reciprocity W geometric)

theorem characterRep_smul (θ : Kˣ →* ℂˣ) (g : W.group K) (a : (characterRep C θ).V) :
    (characterRep C θ).ρ g a = (θ ((C.art K).symm (weilAbelianize W K g)) : ℂ) • a :=
  ULift.down_injective (by rw [characterRep_apply]; rfl)

theorem characterRep_exists_smul_eq (θ : Kˣ →* ℂˣ) (a b : (characterRep C θ).V) (hb : b ≠ 0) :
    ∃ c : ℂ, a = c • b := by
  have hb' : (b : ULift.{u} ℂ).down ≠ 0 := fun h ↦ hb (ULift.down_injective h)
  refine ⟨(a : ULift.{u} ℂ).down / (b : ULift.{u} ℂ).down, ULift.down_injective ?_⟩
  change (a : ULift.{u} ℂ).down = (a : ULift.{u} ℂ).down / (b : ULift.{u} ℂ).down *
    (b : ULift.{u} ℂ).down
  rw [div_mul_cancel₀ _ hb']

theorem nontrivial_induce_characterRep (θ : Kˣ →* ℂˣ) :
    Nontrivial (induce W F K (characterRep C θ)).V := by
  refine nontrivial_of_ne (Representation.IndV.mk (W.inclusion F K) (characterRep C θ).ρ 1
    (ULift.up 1)) 0 fun h ↦ ?_
  have h2 := h.trans
    (map_zero (Representation.IndV.mk (W.inclusion F K) (characterRep C θ).ρ 1)).symm
  have h3 := mk_injective (W.inclusionInjective F K) (characterRep C θ).ρ 1 h2
  exact one_ne_zero (congrArg ULift.down h3)

/-- The sign of the permutation of `W_F / W_K` by right multiplication with `g⁻¹`. -/
noncomputable def indSign (g : W.group F) : ℤˣ :=
  letI := Fintype.ofFinite (RCos (W.inclusion F K))
  letI := Classical.decEq (RCos (W.inclusion F K))
  Equiv.Perm.sign (rcosPerm (φ := W.inclusion F K) g)

/-- **The determinant of an induced character** (transfer formula, Lemma 2.9 of the depth-bounded
paper): `det Ind_K^F θ (g) = ε(g) θ(g|_F)`, where `ε` does not depend on `θ` and `g|_F` is the
image of `g` in `Fˣ` under reciprocity. By Proposition 2.2(ii), transfer is the inclusion of multiplicative
groups. -/
theorem repDet_induce_characterRep_apply (θ : Kˣ →* ℂˣ) (g : W.group F) :
    (repDet (induce W F K (characterRep C θ)) g : ℂ) =
      ((indSign (K := K) g : ℤ) : ℂ) *
        θ (Units.map (algebraMap F K : F →* K) ((C.art F).symm (weilAbelianize W F g))) := by
  let _ := Fintype.ofFinite (RCos (W.inclusion F K))
  let _ := Classical.decEq (RCos (W.inclusion F K))
  change LinearMap.det (Representation.ind (W.inclusion F K) (characterRep C θ).ρ g) = _
  rw [det_ind_eq (W.inclusionInjective F K) _ ULift.moduleEquiv.symm _ (characterRep_smul C θ) g]
  congr 1
  have ht := transfer_eq_prod (W.inclusionInjective F K) (weilAbelianize W K) g
  have hC := C.transfer F K g
  rw [show weilTransfer W F K g = MonoidHom.transfer ((weilAbelianize W K).comp
    (MonoidHom.ofInjective (W.inclusionInjective F K)).symm.toMonoidHom) g from rfl, ht] at hC
  rw [← Units.coe_prod, ← map_prod, ← map_prod]
  simp_rw [map_inv]
  rw [hC, MulEquiv.symm_apply_apply]

/-- Representations induced from characters with the same restriction to `Fˣ` have the same
determinant. -/
theorem repDet_induce_characterRep_eq {θ θ' : Kˣ →* ℂˣ}
    (h : ∀ x : Fˣ, θ (Units.map (algebraMap F K : F →* K) x) =
      θ' (Units.map (algebraMap F K : F →* K) x)) :
    repDet (induce W F K (characterRep C θ)) = repDet (induce W F K (characterRep C θ')) := by
  ext g
  rw [repDet_induce_characterRep_apply, repDet_induce_characterRep_apply, h]

/-- **Mackey's criterion** for a representation induced from a character: it is irreducible if a
normal subgroup of `W_F` inside `W_K` separates the character from its conjugate by each element
of `W_F` outside `W_K`. -/
theorem isIrreducible_induce_characterRep {θ : Kˣ →* ℂˣ}
    (hW : IsWeilRep (induce W F K (characterRep C θ))) {N : Subgroup (W.group F)} [N.Normal]
    (hN : N ≤ (W.inclusion F K).range)
    (hsep : ∀ s ∉ (W.inclusion F K).range, ∃ m ∈ N, ∃ g g' : W.group K,
      W.inclusion F K g = m ∧ W.inclusion F K g' = s * m * s⁻¹ ∧
      θ ((C.art K).symm (weilAbelianize W K g)) ≠ θ ((C.art K).symm (weilAbelianize W K g'))) :
    IsIrreducible (induce W F K (characterRep C θ)) := by
  refine ⟨hW, nontrivial_induce_characterRep C θ, asModule_eq_bot_or_eq_top _ fun U hU ↦
    ind_irreducible (W.inclusionInjective F K) (characterRep C θ).ρ
      (fun g ↦ (θ ((C.art K).symm (weilAbelianize W K g)) : ℂ)) (characterRep_smul C θ)
      (characterRep_exists_smul_eq C θ) hN (fun s hs ↦ ?_) U hU⟩
  obtain ⟨m, hm, g, g', hg, hg', hne⟩ := hsep s hs
  exact ⟨m, hm, g, g', hg, hg', fun h ↦ hne (Units.ext h)⟩

/-- Two representations induced from characters are not isomorphic if a normal subgroup of `W_F`
inside `W_K` separates the second character from every conjugate of the first. -/
theorem not_iso_induce_characterRep {θ θ' : Kˣ →* ℂˣ} {N : Subgroup (W.group F)} [N.Normal]
    (hN : N ≤ (W.inclusion F K).range)
    (hsep : ∀ s : W.group F, ∃ m ∈ N, ∃ g g' : W.group K,
      W.inclusion F K g = m ∧ W.inclusion F K g' = s * m * s⁻¹ ∧
      θ' ((C.art K).symm (weilAbelianize W K g)) ≠ θ ((C.art K).symm (weilAbelianize W K g'))) :
    ¬Nonempty (induce W F K (characterRep C θ) ≅ induce W F K (characterRep C θ')) := by
  rintro ⟨e⟩
  have : Nontrivial (characterRep C θ').V := show Nontrivial (ULift.{u} ℂ) from inferInstance
  obtain ⟨s, hs⟩ := exists_conj_of_equiv (W.inclusionInjective F K) (characterRep C θ).ρ
    (fun g ↦ (θ ((C.art K).symm (weilAbelianize W K g)) : ℂ)) (characterRep_smul C θ)
    (characterRep C θ').ρ (fun g ↦ (θ' ((C.art K).symm (weilAbelianize W K g)) : ℂ))
    (characterRep_smul C θ') hN (Representation.equivOfIso e.symm).toLinearEquiv
    (fun h x ↦ Rep.hom_comm_apply e.symm.hom h x)
  obtain ⟨m, hm, g, g', hg, hg', hne⟩ := hsep s
  exact hne (Units.ext (hs g g' (hg ▸ hm) (hg ▸ hg')))

/-- **Projection formula** for characters: `Ind_K^F θ ⊗ χ ≅ Ind_K^F (θ · χ ∘ N_{K/F})`, by Proposition 2.2(i). -/
theorem induce_tensor_characterRep (θ : Kˣ →* ℂˣ) (χ : Fˣ →* ℂˣ) :
    Nonempty (induce W F K (characterRep C θ) ⊗ characterRep C χ ≅
      induce W F K (characterRep C (θ * χ.comp (Units.map (Algebra.norm F : K →* F))))) := by
  let lam : W.group F →* ℂˣ := χ.comp ((C.art F).symm.toMonoidHom.comp (weilAbelianize W F))
  have hlam (g : W.group F) : (characterRep C χ).ρ g = (lam g : ℂ) • LinearMap.id :=
    LinearMap.ext fun a ↦ characterRep_smul C χ g a
  have hρ : ∀ g, (characterRep C (θ * χ.comp (Units.map (Algebra.norm F : K →* F)))).ρ g =
      (lam (W.inclusion F K g) : ℂ) • (characterRep C θ).ρ g := by
    intro g
    refine LinearMap.ext fun a ↦ ULift.down_injective ?_
    change ((characterRep C (θ * χ.comp (Units.map (Algebra.norm F : K →* F)))).ρ g a).down =
      (lam (W.inclusion F K g) : ℂ) * ((characterRep C θ).ρ g a).down
    let a' : ULift.{u} ℂ := a
    change _ * a'.down = _ * ((θ ((C.art K).symm (weilAbelianize W K g)) : ℂ) * a'.down)
    simp only [lam, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, C.norm,
      MulEquiv.symm_apply_apply, MonoidHom.mul_apply]
    rw [Units.coeHom_apply, Units.val_mul]
    ring
  let T := twistEquiv (φ := W.inclusion F K) hρ
  let eχ : (characterRep C χ).V ≃ₗ[ℂ] ℂ := ULift.moduleEquiv
  let U : TensorProduct ℂ (induce W F K (characterRep C θ)).V (characterRep C χ).V ≃ₗ[ℂ]
      (induce W F K (characterRep C θ)).V :=
    (TensorProduct.congr (LinearEquiv.refl ℂ _) eχ).trans (TensorProduct.rid ℂ _)
  have hU (x : (induce W F K (characterRep C θ)).V) (y : (characterRep C χ).V) :
      U (x ⊗ₜ y) = eχ y • x := by
    simp [U]
  refine ⟨Rep.mkIso (Representation.Equiv.mk (U.trans T) fun g ↦ ?_)⟩
  refine TensorProduct.ext' fun v z ↦ ?_
  change T (U (TensorProduct.map ((induce W F K (characterRep C θ)).ρ g)
      ((characterRep C χ).ρ g) (v ⊗ₜ z))) = Representation.ind (W.inclusion F K) _ g (T (U (v ⊗ₜ z)))
  rw [hlam, TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.id_apply, hU, hU]
  exact twistMap_smul_ind hρ g (eχ z) v

/-- Epsilon factors of representations induced from characters, through Proposition 2.6(v) in degree zero. -/
theorem epsilon_induce_characterRep_div (D : DeligneLanglands W C) {θ θ' : Kˣ →* ℂˣ}
    (hθ : IsSmooth θ) (hθ' : IsSmooth θ') (s : ℂ) {ψ : AddChar F ℂ} (hψc : Continuous ψ)
    (hψ₁ : ψ ≠ 1) :
    D.epsilon (induce W F K (characterRep C θ)) s ψ /
        D.epsilon (induce W F K (characterRep C θ')) s ψ =
      D.epsilon (characterRep C θ) s (traceLift K ψ) /
        D.epsilon (characterRep C θ') s (traceLift K ψ) :=
  D.inductionDegreeZero F K _ _ (isWeilRep_characterRep hθ) (isWeilRep_characterRep hθ')
    (by rw [repDim_characterRep, repDim_characterRep]) s ψ hψc hψ₁

/-- Representations induced from two characters with the same conductor and the same Tate
constant for a level-one additive character have the same epsilon functions, by Proposition 2.6(ii), (iii), and
(v). -/
theorem epsilon_induce_characterRep_eq (D : DeligneLanglands W C) {θ θ' : Kˣ →* ℂˣ}
    (hθ : IsSmooth θ) (hθ' : IsSmooth θ') {ψ : AddChar F ℂ} (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1)
    (hψK : HasLevel (traceLift K ψ) 1) (hc : conductorExponent θ = conductorExponent θ')
    (ht : tateEpsilon θ (traceLift K ψ) = tateEpsilon θ' (traceLift K ψ)) (s : ℂ) :
    D.epsilon (induce W F K (characterRep C θ)) s ψ =
      D.epsilon (induce W F K (characterRep C θ')) s ψ := by
  rw [← div_eq_one, epsilon_induce_characterRep_div C D hθ hθ' s hψc hψ₁, div_eq_one]
  refine Units.ext ?_
  rw [D.parameter _ (isWeilRep_characterRep hθ) s _ hψK,
    D.parameter _ (isWeilRep_characterRep hθ') s _ hψK, D.tate θ _ 1 hθ hψK,
    D.tate θ' _ 1 hθ' hψK, ArtinConductor.character C θ hθ, ArtinConductor.character C θ' hθ',
    hc, ht, repDim_characterRep, repDim_characterRep]

/-- Conversely, equal central epsilon factors of the induced representations give equal Tate
constants. -/
theorem tateEpsilon_eq_of_epsilon_induce_eq (D : DeligneLanglands W C) {θ θ' : Kˣ →* ℂˣ}
    (hθ : IsSmooth θ) (hθ' : IsSmooth θ') {ψ : AddChar F ℂ} (hψc : Continuous ψ) (hψ₁ : ψ ≠ 1)
    {l : ℤ} (hψK : HasLevel (traceLift K ψ) l)
    (h : D.epsilon (induce W F K (characterRep C θ)) (1 / 2) ψ =
      D.epsilon (induce W F K (characterRep C θ')) (1 / 2) ψ) :
    tateEpsilon θ (traceLift K ψ) = tateEpsilon θ' (traceLift K ψ) := by
  have h1 := epsilon_induce_characterRep_div C D hθ hθ' (1 / 2) hψc hψ₁
  rw [h, div_self', eq_comm, div_eq_one] at h1
  rw [← D.tate θ _ l hθ hψK, ← D.tate θ' _ l hθ' hψK, h1]

end Character

section Depth

variable {F' : LocalField.{u}}

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
theorem repDepth_nonneg (ρ : WeilRep W F') : 0 ≤ repDepth ρ :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
theorem bddBelow_repDepth_set (ρ : WeilRep W F') :
    BddBelow {r : ℝ | 0 ≤ r ∧ ∀ v > r, ∀ g ∈ W.upper F' v, ρ.ρ g = 1} :=
  ⟨0, fun _ hr ↦ hr.1⟩

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- A Weil representation is trivial on `G^v` for large `v`, by `upperCofinal`. -/
theorem IsWeilRep.repDepth_set_nonempty {ρ : WeilRep W F'} (hρ : IsWeilRep ρ) :
    {r : ℝ | 0 ≤ r ∧ ∀ v > r, ∀ g ∈ W.upper F' v, ρ.ρ g = 1}.Nonempty := by
  obtain ⟨r, hr0, hr⟩ := W.upperCofinal F' _ hρ.2 (by simp)
  refine ⟨r, hr0, fun v hv g hg ↦ ?_⟩
  have hg0 : g ∈ W.upper F' 0 := W.upperAntitone F' le_rfl (hr0.trans hv.le) hg
  exact hr v hv ⟨g, hg0⟩ hg

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- A Weil representation is trivial on `G^v` for every `v` beyond its depth. -/
theorem IsWeilRep.upper_eq_one {ρ : WeilRep W F'} (hρ : IsWeilRep ρ) {v : ℝ}
    (hv : repDepth ρ < v) : ∀ g ∈ W.upper F' v, ρ.ρ g = 1 := by
  obtain ⟨r, ⟨-, hr⟩, hrv⟩ := exists_lt_of_csInf_lt hρ.repDepth_set_nonempty hv
  exact hr v hrv

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- Below its depth, a representation is nontrivial on some `G^v` with `v` larger. -/
theorem exists_ne_one_of_lt_repDepth (ρ : WeilRep W F') {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < repDepth ρ) : ∃ v > r, ∃ g ∈ W.upper F' v, ρ.ρ g ≠ 1 := by
  by_contra h
  push Not at h
  exact absurd (csInf_le (bddBelow_repDepth_set ρ) ⟨hr0, h⟩) (not_le.2 hr)

/-- `f ⊗ 1 = 1` forces `f = 1` when the second factor is nonzero. -/
theorem map_eq_one_iff_left {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] [Nontrivial V'] (f : V →ₗ[ℂ] V) :
    TensorProduct.map f (1 : V' →ₗ[ℂ] V') = 1 ↔ f = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact TensorProduct.map_id⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : V')
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  let Φ : TensorProduct ℂ V V' →ₗ[ℂ] V := (TensorProduct.rid ℂ V).toLinearMap ∘ₗ ℓ.lTensor V
  have hΦ (x : V) : Φ (x ⊗ₜ y) = x := by simp [Φ, hℓ]
  refine LinearMap.ext fun x ↦ ?_
  have := congrArg Φ (LinearMap.congr_fun h (x ⊗ₜ y))
  rwa [TensorProduct.map_tmul, one_apply_eq_self, hΦ, one_apply_eq_self, hΦ] at this

theorem map_eq_one_iff_right {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] [Nontrivial V] (f : V' →ₗ[ℂ] V') :
    TensorProduct.map (1 : V →ₗ[ℂ] V) f = 1 ↔ f = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact TensorProduct.map_id⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  let Φ : TensorProduct ℂ V V' →ₗ[ℂ] V' := (TensorProduct.lid ℂ V').toLinearMap ∘ₗ ℓ.rTensor V'
  have hΦ (x : V') : Φ (y ⊗ₜ x) = x := by simp [Φ, hℓ]
  refine LinearMap.ext fun x ↦ ?_
  have := congrArg Φ (LinearMap.congr_fun h (y ⊗ₜ x))
  rwa [TensorProduct.map_tmul, one_apply_eq_self, hΦ, one_apply_eq_self, hΦ] at this

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- The depth of a tensor product of two Weil representations of different depths is the larger
depth. -/
theorem repDepth_tensor_of_ne {ρ σ : WeilRep W F'} (hρ : IsWeilRep ρ) (hσ : IsWeilRep σ)
    [Nontrivial ρ.V] [Nontrivial σ.V] (h : repDepth ρ ≠ repDepth σ) :
    repDepth (ρ ⊗ σ) = max (repDepth ρ) (repDepth σ) := by
  have hmap (g : W.group F') : (ρ ⊗ σ).ρ g = TensorProduct.map (ρ.ρ g) (σ.ρ g) := rfl
  have hle : repDepth (ρ ⊗ σ) ≤ max (repDepth ρ) (repDepth σ) := by
    refine csInf_le (bddBelow_repDepth_set _) ⟨(repDepth_nonneg ρ).trans (le_max_left _ _),
      fun v hv g hg ↦ ?_⟩
    rw [hmap, hρ.upper_eq_one (lt_of_le_of_lt (le_max_left _ _) hv) g hg,
      hσ.upper_eq_one (lt_of_le_of_lt (le_max_right _ _) hv) g hg]
    exact TensorProduct.map_id
  refine le_antisymm hle (le_csInf (hρ.tensor hσ).repDepth_set_nonempty fun r ⟨hr0, hr⟩ ↦ ?_)
  by_contra hlt
  rw [not_le] at hlt
  rcases lt_or_gt_of_ne h with hlt' | hlt'
  · -- the depth of `σ` is the larger one
    rw [max_eq_right hlt'.le] at hlt
    obtain ⟨v, hv, g, hg, hne⟩ := exists_ne_one_of_lt_repDepth σ (le_max_of_le_left hr0)
      (max_lt hlt hlt')
    have h1 := hr v (lt_of_le_of_lt (le_max_left _ _) hv) g hg
    rw [hmap, hρ.upper_eq_one (lt_of_le_of_lt (le_max_right _ _) hv) g hg] at h1
    exact hne ((map_eq_one_iff_right (V := ρ.V) _).1 h1)
  · rw [max_eq_left hlt'.le] at hlt
    obtain ⟨v, hv, g, hg, hne⟩ := exists_ne_one_of_lt_repDepth ρ (le_max_of_le_left hr0)
      (max_lt hlt hlt')
    have h1 := hr v (lt_of_le_of_lt (le_max_left _ _) hv) g hg
    rw [hmap, hσ.upper_eq_one (lt_of_le_of_lt (le_max_right _ _) hv) g hg] at h1
    exact hne ((map_eq_one_iff_left (V' := σ.V) _).1 h1)

end Depth

section Inertia

variable {geometric : Bool} (C : Reciprocity W geometric)

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- Inertia is closed in the Weil group, being compact in a Hausdorff group. -/
theorem isClosed_upper_zero (F : LocalField.{u}) :
    IsClosed (W.upper F 0 : Set (W.group F)) := by
  have : T2Space (Field.absoluteGaloisGroup F) := krullTopology_t2
  exact (W.inertiaCompact F).isClosed

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- The closure of the commutator subgroup lies in inertia. -/
theorem topologicalClosure_commutator_le (F : LocalField.{u}) :
    (commutator (W.group F)).topologicalClosure ≤ W.upper F 0 := by
  refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_upper_zero F)
  rw [← W.frobeniusKernel F]
  exact Group.Abelianization.commutator_le_ker _

omit [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- An element of `W_F` lies in inertia iff its reciprocity image is a unit. -/
theorem mem_upper_zero_iff (g : W.group F) :
    g ∈ W.upper F 0 ↔ 𝓋[F] (((C.art F).symm (weilAbelianize W F g) : Fˣ) : F) = 0 := by
  have hU := C.unitImage F 0
  rw [Nat.cast_zero] at hU
  constructor
  · intro hg
    obtain ⟨u, hu, hug⟩ := Subgroup.mem_map.1 (hU ▸ Subgroup.mem_map_of_mem _ hg)
    rw [← hug]
    simpa using mem_unitFiltration_zero.1 hu
  · intro hg
    have hmem : (C.art F) ((C.art F).symm (weilAbelianize W F g)) ∈
        (W.upper F 0).map (weilAbelianize W F) :=
      hU ▸ Subgroup.mem_map_of_mem _ (mem_unitFiltration_zero.2 hg)
    rw [MulEquiv.apply_symm_apply] at hmem
    obtain ⟨i, hi, hig⟩ := Subgroup.mem_map.1 hmem
    have hc : i⁻¹ * g ∈ W.upper F 0 :=
      topologicalClosure_commutator_le F (QuotientGroup.eq.1 hig)
    simpa using (W.upper F 0).mul_mem hi hc

omit [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- The norm of an integer of `K` is an integer of `F`. -/
theorem zero_le_normalizedValuation_norm [ValuativeExtension F K] [FiniteDimensional F K] {y : K}
    (hy : 0 ≤ 𝓋[K] y) : 0 ≤ 𝓋[F] (Algebra.norm F y) := by
  have h1 : IsIntegral 𝒪[F] y := (isIntegral_iff_zero_le y).2 hy
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm F h1)
  rw [← hz]
  exact zero_le_normalizedValuation_coe z

omit [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- An element of positive valuation has a norm of positive valuation. -/
theorem normalizedValuation_norm_pos [ValuativeExtension F K] [FiniteDimensional F K] (x : Kˣ)
    (hx : 0 < 𝓋[K] (x : K)) : 0 < 𝓋[F] (Algebra.norm F (x : K)) := by
  obtain ⟨ϖ, hϖ⟩ := exists_normalizedValuation_eq F 1
  set e := ramificationIdx F K
  have he : 0 < e := ramificationIdx_pos F K
  obtain ⟨n, hn⟩ := exists_normalizedValuation_coe x.ne_zero
  rw [hn] at hx
  have hn1 : 1 ≤ n := by exact_mod_cast hx
  have hϖK : 𝓋[K] (algebraMap F K (ϖ : F)) = ((e : ℤ) : WithTop ℤ) := by
    rw [normalizedValuation_algebraMap, hϖ, ← WithTop.coe_nsmul, nsmul_one]
  set y : K := (x : K) ^ e / algebraMap F K (ϖ : F) with hy_def
  have hϖ0 : algebraMap F K (ϖ : F) ≠ 0 := by simp
  have hxy : (x : K) ^ e = y * algebraMap F K (ϖ : F) := by rw [hy_def, div_mul_cancel₀ _ hϖ0]
  have hy0 : y ≠ 0 := div_ne_zero (pow_ne_zero _ x.ne_zero) hϖ0
  obtain ⟨m, hm⟩ := exists_normalizedValuation_coe hy0
  have hval := congrArg 𝓋[K] hxy
  rw [AddValuation.map_pow, AddValuation.map_mul, hn, hm, hϖK, ← WithTop.coe_nsmul,
    ← WithTop.coe_add, WithTop.coe_inj] at hval
  have hm0 : 0 ≤ 𝓋[K] y := by
    rw [hm]
    have : (0 : ℤ) ≤ m := by
      rw [nsmul_eq_mul] at hval
      nlinarith
    exact_mod_cast this
  have hN := congrArg (Algebra.norm F) hxy
  rw [map_pow, map_mul, Algebra.norm_algebraMap] at hN
  have hvN := congrArg 𝓋[F] hN
  rw [AddValuation.map_pow, AddValuation.map_mul, AddValuation.map_pow, hϖ] at hvN
  have h1 := zero_le_normalizedValuation_norm (F := F) hm0
  obtain ⟨a, ha⟩ := exists_normalizedValuation_coe
    ((Algebra.norm_ne_zero_iff (R := F)).2 x.ne_zero)
  obtain ⟨b, hb⟩ := exists_normalizedValuation_coe ((Algebra.norm_ne_zero_iff (R := F)).2 hy0)
  rw [ha, hb, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add,
    WithTop.coe_inj, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hvN
  rw [hb] at h1
  have hb0 : 0 ≤ b := by exact_mod_cast h1
  have hd : 0 < Module.finrank F K := Module.finrank_pos
  rw [ha]
  have : 0 < a := by
    by_contra hle
    have : (e : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    have : (0 : ℤ) < Module.finrank F K := by exact_mod_cast hd
    omega
  exact_mod_cast this

omit [FiniteDimensional F K] [Algebra.IsSeparable F K] in
/-- An element of `K` is a unit of `𝒪_K` iff its norm is a unit of `𝒪_F`. -/
theorem normalizedValuation_norm_eq_zero_iff [ValuativeExtension F K] [FiniteDimensional F K]
    (x : Kˣ) : 𝓋[F] (Algebra.norm F (x : K)) = 0 ↔ 𝓋[K] (x : K) = 0 := by
  have hsum : 𝓋[F] (Algebra.norm F (x : K)) + 𝓋[F] (Algebra.norm F ((x⁻¹ : Kˣ) : K)) = 0 := by
    rw [← AddValuation.map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      map_one, AddValuation.map_one]
  have hsumK : 𝓋[K] (x : K) + 𝓋[K] ((x⁻¹ : Kˣ) : K) = 0 := by
    rw [← AddValuation.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      AddValuation.map_one]
  obtain ⟨n, hn⟩ := exists_normalizedValuation_coe x.ne_zero
  obtain ⟨n', hn'⟩ := exists_normalizedValuation_coe (x⁻¹).ne_zero
  rw [hn, hn', ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hsumK
  constructor
  · intro h
    rw [hn]
    rcases lt_trichotomy n 0 with hlt | heq | hgt
    · have hpos := normalizedValuation_norm_pos (F := F) x⁻¹ (by rw [hn']; exact_mod_cast (by omega))
      rw [h, zero_add] at hsum
      exact absurd hsum hpos.ne'
    · rw [heq]
      rfl
    · have hpos := normalizedValuation_norm_pos (F := F) x (by rw [hn]; exact_mod_cast hgt)
      exact absurd h hpos.ne'
  · intro h
    have hn0 : n = 0 := by rw [hn] at h; exact_mod_cast h
    have h0 : 0 ≤ 𝓋[K] ((x⁻¹ : Kˣ) : K) := by rw [hn']; exact_mod_cast (by omega : (0 : ℤ) ≤ n')
    have h1 := zero_le_normalizedValuation_norm (F := F) h0
    have h2 := zero_le_normalizedValuation_norm (F := F) h.ge
    obtain ⟨a, ha⟩ := exists_normalizedValuation_coe
      ((Algebra.norm_ne_zero_iff (R := F)).2 x.ne_zero)
    obtain ⟨b, hb⟩ := exists_normalizedValuation_coe
      ((Algebra.norm_ne_zero_iff (R := F)).2 (x⁻¹).ne_zero)
    rw [ha, hb, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hsum
    rw [ha] at h2 ⊢
    rw [hb] at h1
    have : (0 : ℤ) ≤ a := by exact_mod_cast h2
    have : (0 : ℤ) ≤ b := by exact_mod_cast h1
    exact_mod_cast (by omega : a = 0)

omit [FiniteDimensional F K] [Algebra.IsSeparable F K] in
include C in
/-- An element of `W_K` whose image lies in the inertia group of `F` lies in the inertia group of
`K`, by reciprocity (Proposition 2.2(i)) and the valuation of norms. -/
theorem mem_upper_zero_of_inclusion_mem [ValuativeExtension F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] {τ : W.group K} (h : W.inclusion F K τ ∈ W.upper F 0) :
    τ ∈ W.upper K 0 := by
  rw [mem_upper_zero_iff C] at h ⊢
  rw [C.norm F K τ, MulEquiv.symm_apply_apply, Units.coe_map] at h
  exact (normalizedValuation_norm_eq_zero_iff _).1 h

/-- The inclusion of Weil groups is continuous for the Krull topologies: it is Galois restriction
along the closure embedding. -/
theorem continuous_inclusion : Continuous (W.inclusion F K) := by
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure K) :=
    (W.closureEmbedding F K).toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((W.closureEmbedding F K).commutes x).symm
  have key (σ : W.group K) : ((W.inclusion F K σ : W.group F) : Field.absoluteGaloisGroup F) =
      Field.absoluteGaloisGroup.mapOfAlgebra F K (σ : Field.absoluteGaloisGroup K) := by
    refine AlgEquiv.ext fun x ↦ (W.closureEmbedding F K).injective ?_
    have h1 := W.inclusionCommutes F K σ x
    have h2 := ((σ : Field.absoluteGaloisGroup K).restrictScalarsHom F).restrictNormal_commutes
      (AlgebraicClosure F) x
    exact h1.trans h2.symm
  refine continuous_induced_rng.2 ?_
  have hfun : ((↑) ∘ W.inclusion F K : W.group K → Field.absoluteGaloisGroup F) =
      fun σ ↦ Field.absoluteGaloisGroup.mapOfAlgebra F K σ.val := funext key
  rw [hfun]
  exact (Field.absoluteGaloisGroup.mapOfAlgebra F K).continuous.comp continuous_subtypeVal

include C in
/-- A representation induced from a Weil representation is a Weil representation. The kernel on
inertia contains the intersection of the conjugates of an open set: inside the open image of `W_K`
in `I_F`, the complement of the image of the compact set `I_K ∖ ker ρ`. -/
theorem isWeilRep_induce [ValuativeExtension F K] {ρ : WeilRep W K} (hρ : IsWeilRep ρ) :
    IsWeilRep (induce W F K ρ) := by
  have := hρ.1
  have : T2Space (Field.absoluteGaloisGroup F) := krullTopology_t2
  refine ⟨finiteDimensional_induce ρ, ?_⟩
  set φ := W.inclusion F K with hφ_def
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.1 hρ.2
  set D : Set (W.group K) := (W.upper K 0 : Set (W.group K)) \ V
  have hDc : IsCompact D := (W.inertiaCompact K).diff hVo
  have hEc : IsClosed (φ '' D) := (hDc.image (continuous_inclusion (F := F))).isClosed
  set O : Set (W.upper F 0) := Subtype.val ⁻¹' ((φ.range : Set (W.group F)) ∩ (φ '' D)ᶜ)
  have hOo : IsOpen O :=
    (W.inclusionOpen F K).inter (hEc.isOpen_compl.preimage continuous_subtypeVal)
  have hO1 : (1 : W.upper F 0) ∈ O := by
    refine ⟨⟨1, map_one φ⟩, fun ⟨τ, hτD, hτ⟩ ↦ hτD.2 ?_⟩
    have hτ1 : τ = 1 := W.inclusionInjective F K (by rw [hτ, map_one]; rfl)
    have : (⟨τ, hτD.1⟩ : W.upper K 0) ∈ (ρ.ρ.comp (W.upper K 0).subtype).ker := by
      simp [hτ1]
    rw [← SetLike.mem_coe, ← hV, Set.mem_preimage] at this
    exact this
  have hOker (x : W.upper F 0) (hx : x ∈ O) : ∃ τ, φ τ = x ∧ ρ.ρ τ = 1 := by
    obtain ⟨⟨τ, hτ⟩, hE⟩ := hx
    have hτI : τ ∈ W.upper K 0 :=
      mem_upper_zero_of_inclusion_mem C (hτ ▸ x.property : φ τ ∈ W.upper F 0)
    have hτV : τ ∈ V := by
      by_contra hτV
      exact hE ⟨τ, ⟨hτI, hτV⟩, hτ⟩
    have : (⟨τ, hτI⟩ : W.upper K 0) ∈ (ρ.ρ.comp (W.upper K 0).subtype).ker := by
      rw [← SetLike.mem_coe, ← hV, Set.mem_preimage]
      exact hτV
    exact ⟨τ, hτ, this⟩
  have hnorm : (W.upper F 0).Normal := W.upperNormal F 0 le_rfl
  let c (s : W.group F) : W.upper F 0 → W.upper F 0 :=
    fun x ↦ ⟨s * x * s⁻¹, hnorm.conj_mem _ x.property s⟩
  have hc (s : W.group F) : Continuous (c s) :=
    continuous_induced_rng.2 ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
  have hc1 (s : W.group F) : c s 1 = 1 := Subtype.ext (by simp [c])
  have hmem : (⋂ q : RCos φ, c (rep φ q) ⁻¹' O) ∈ nhds (1 : W.upper F 0) :=
    Filter.iInter_mem.2 fun q ↦ (hc _).continuousAt.preimage_mem_nhds
      (by rw [hc1]; exact hOo.mem_nhds hO1)
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset hmem fun x hx ↦ ?_)
  rw [Set.mem_iInter] at hx
  change (induce W F K ρ).ρ x = 1
  refine ind_eq_one_of_forall_rep (W.inclusionInjective F K) ρ.ρ _ fun q ↦ ?_
  obtain ⟨τ, hτ, hτ1⟩ := hOker _ (hx q)
  exact ⟨τ, hτ, hτ1⟩

/-- **One-dimensional Weil representations are characters**: a one-dimensional Weil
representation is isomorphic to `characterRep` of a smooth character. -/
theorem exists_iso_characterRep {τ : WeilRep W F} (hτ : IsWeilRep τ) (h1 : repDim τ = 1) :
    ∃ χ : Fˣ →* ℂˣ, IsSmooth χ ∧ Nonempty (τ ≅ characterRep C χ) := by
  have := hτ.1
  let lam : W.group F →* ℂˣ := repDet τ
  have hdet (g : W.group F) : (lam g : ℂ) = LinearMap.det (τ.ρ g) := rfl
  have hscal (g : W.group F) : τ.ρ g = (lam g : ℂ) • LinearMap.id := by
    obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h1 (τ.ρ g)
    have : (lam g : ℂ) = c := by
      rw [hdet, hc, LinearMap.det_smul, LinearMap.det_id, mul_one]
      change c ^ repDim τ = c
      rw [h1, pow_one]
    rw [this]
    exact hc
  have hone (g : W.group F) : τ.ρ g = 1 ↔ lam g = 1 := by
    constructor
    · intro h
      exact Units.ext (by rw [hdet, h, map_one, Units.val_one])
    · intro h
      rw [hscal, h, Units.val_one, one_smul]
      rfl
  -- `λ` is trivial on the closure of the commutator subgroup
  have hker : (commutator (W.group F)).topologicalClosure ≤ lam.ker := by
    let O : Subgroup (W.upper F 0) := (τ.ρ.comp (W.upper F 0).subtype).ker
    have hOc : IsClosed (O : Set (W.upper F 0)) := O.isClosed_of_isOpen hτ.2
    let S : Subgroup (W.group F) := O.map (W.upper F 0).subtype
    have hSc : IsClosed (S : Set (W.group F)) := by
      rw [Subgroup.coe_map]
      exact (isClosed_upper_zero F).isClosedEmbedding_subtypeVal.isClosedMap _ hOc
    have hS : S ≤ lam.ker := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hone x).1 hx
    have hcomm : commutator (W.group F) ≤ S := by
      intro g hg
      have hg0 : g ∈ W.upper F 0 :=
        topologicalClosure_commutator_le F (Subgroup.le_topologicalClosure _ hg)
      refine ⟨⟨g, hg0⟩, ?_, rfl⟩
      exact (hone g).2 (Group.Abelianization.commutator_le_ker lam hg)
    exact le_trans (Subgroup.topologicalClosure_minimal _ hcomm hSc) hS
  let lbar : WeilAbelianization W F →* ℂˣ := QuotientGroup.lift _ lam hker
  let χ : Fˣ →* ℂˣ := lbar.comp (C.art F).toMonoidHom
  have hχ (g : W.group F) : χ ((C.art F).symm (weilAbelianize W F g)) = lam g := by
    change lbar ((C.art F) ((C.art F).symm (weilAbelianize W F g))) = lam g
    rw [MulEquiv.apply_symm_apply]
    rfl
  refine ⟨χ, ?_, ?_⟩
  · obtain ⟨r, hr0, hr⟩ := hτ.repDepth_set_nonempty
    refine ⟨⌈r⌉₊ + 1, fun u hu ↦ ?_⟩
    have hmem : C.art F u ∈ (W.upper F ((⌈r⌉₊ + 1 : ℕ) : ℝ)).map (weilAbelianize W F) := by
      rw [← C.unitImage]
      exact ⟨u, hu, rfl⟩
    obtain ⟨g, hg, hgu⟩ := hmem
    have hg1 : τ.ρ g = 1 := hr _ (by have := Nat.le_ceil r; push_cast; linarith) g hg
    rw [show u = (C.art F).symm (weilAbelianize W F g) by rw [hgu, MulEquiv.symm_apply_apply], hχ]
    exact (hone g).1 hg1
  · let b := Module.finBasisOfFinrankEq ℂ τ.V h1
    let e : τ.V ≃ₗ[ℂ] (characterRep C χ).V :=
      b.equivFun ≪≫ₗ LinearEquiv.funUnique (Fin 1) ℂ ℂ ≪≫ₗ ULift.moduleEquiv.symm
    refine ⟨Rep.mkIso (Representation.Equiv.mk e fun g ↦ LinearMap.ext fun w ↦ ?_)⟩
    change e (τ.ρ g w) = (characterRep C χ).ρ g (e w)
    rw [hscal, characterRep_smul, hχ, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

end Inertia

section GaloisConjugation

variable (W) (F) {E : LocalField.{u}} [Algebra F E] [FiniteDimensional F E] [IsGalois F E]

/-- The closure embedding of a finite Galois extension is an isomorphism of algebraic
closures. -/
theorem closureEmbedding_bijective :
    Function.Bijective (W.closureEmbedding F E) := by
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure E) :=
    (W.closureEmbedding F E).toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure E) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((W.closureEmbedding F E).commutes x).symm
  have : Algebra.IsIntegral F (AlgebraicClosure E) := Algebra.IsIntegral.trans E
  exact IsAlgClosed.ringHom_bijective_of_isIntegral (W.closureEmbedding F E).toRingHom
    fun y ↦ (Algebra.IsIntegral.isIntegral (R := F) y).tower_top

/-- The embedding `E → F̄` through the closure embedding. -/
noncomputable def fieldEmb : E →ₐ[F] AlgebraicClosure F :=
  (AlgEquiv.ofBijective (W.closureEmbedding F E)
    (closureEmbedding_bijective W F)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom F E (AlgebraicClosure E))

theorem closureEmbedding_fieldEmb (x : E) :
    W.closureEmbedding F E (fieldEmb W F x) = algebraMap E (AlgebraicClosure E) x := by
  have := (AlgEquiv.ofBijective (W.closureEmbedding F E)
    (closureEmbedding_bijective W F)).apply_symm_apply (algebraMap E (AlgebraicClosure E) x)
  exact this

/-- The action of `W_F` on `E`, through `fieldEmb`. -/
noncomputable def galRestrict : W.group F →* (E ≃ₐ[F] E) :=
  letI : Algebra E (AlgebraicClosure F) := (fieldEmb W F).toRingHom.toAlgebra
  haveI : IsScalarTower F E (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((fieldEmb W F).commutes x).symm
  (AlgEquiv.restrictNormalHom E).comp (W.group F).subtype

theorem fieldEmb_galRestrict (s : W.group F) (x : E) :
    fieldEmb W F (galRestrict W F s x) =
      (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from s.val) (fieldEmb W F x) := by
  let _ : Algebra E (AlgebraicClosure F) := (fieldEmb W F).toRingHom.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((fieldEmb W F).commutes x).symm
  exact AlgEquiv.restrictNormal_commutes (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F
    from s.val) E x

variable {W F}

/-- Conjugation by `s ∈ W_F` acts on `Eˣ` through reciprocity as `galRestrict s`, by Proposition 2.2(iii). -/
theorem art_conj {geometric : Bool} (C : Reciprocity W geometric) (s : W.group F)
    (h h' : W.group E) (hh : W.inclusion F E h' = s * W.inclusion F E h * s⁻¹) :
    (C.art E).symm (weilAbelianize W E h') =
      Units.map ((galRestrict W F (E := E) s : E ≃ₐ[F] E) : E →* E)
        ((C.art E).symm (weilAbelianize W E h)) := by
  refine C.conjugation F E E (galRestrict W F s) s (fun x y hy ↦ ?_) h h' hh
  have hy' : y = fieldEmb W F x :=
    (W.closureEmbedding F E).injective (hy.trans (closureEmbedding_fieldEmb W F x).symm)
  rw [hy', ← fieldEmb_galRestrict, closureEmbedding_fieldEmb]

theorem inclusion_range_le_ker : (W.inclusion F E).range ≤ (galRestrict W F (E := E)).ker := by
  rintro _ ⟨τ, rfl⟩
  rw [MonoidHom.mem_ker]
  refine AlgEquiv.ext fun x ↦ ?_
  have h1 : fieldEmb W F (E := E) (galRestrict W F (W.inclusion F E τ) x) =
      fieldEmb W F (E := E) x := by
    rw [fieldEmb_galRestrict]
    have h2 := W.inclusionCommutes F E τ (fieldEmb W F x)
    rw [closureEmbedding_fieldEmb] at h2
    have h3 := (show AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E from τ.val).commutes x
    apply (W.closureEmbedding F E).injective
    exact (h2.trans h3).trans (closureEmbedding_fieldEmb W F x).symm
  exact (fieldEmb W F (E := E)).injective h1

theorem galRestrict_surjective : Function.Surjective (galRestrict W F (E := E)) := by
  intro σ
  let _ : Algebra E (AlgebraicClosure F) := (fieldEmb W F (E := E)).toRingHom.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((fieldEmb W F (E := E)).commutes x).symm
  let g₀ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := σ.liftNormal (AlgebraicClosure F)
  let L : IntermediateField F (AlgebraicClosure F) := (fieldEmb W F (E := E)).fieldRange
  have : FiniteDimensional F L :=
    LinearEquiv.finiteDimensional
      (AlgEquiv.ofInjectiveField (fieldEmb W F (E := E))).toLinearEquiv
  let U : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    g₀ • (L.fixingSubgroup : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  have hU : IsOpen (show Set (Field.absoluteGaloisGroup F) from U) :=
    L.fixingSubgroup_isOpen.leftCoset g₀
  obtain ⟨s, hsW, hsU⟩ := (W.groupDense F).exists_mem_open hU
    ⟨g₀, mem_leftCoset_iff g₀ |>.2 (by simp)⟩
  refine ⟨⟨s, hsW⟩, AlgEquiv.ext fun x ↦ ?_⟩
  have h1 : fieldEmb W F (E := E) (galRestrict W F ⟨s, hsW⟩ x) = fieldEmb W F (σ x) := by
    rw [fieldEmb_galRestrict]
    obtain ⟨f, hf, rfl⟩ := hsU
    change g₀ (f (fieldEmb W F x)) = _
    have hfx : f (fieldEmb W F x) = fieldEmb W F x :=
      (IntermediateField.mem_fixingSubgroup_iff L f).1 hf _ ⟨x, rfl⟩
    rw [hfx]
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  exact (fieldEmb W F (E := E)).injective h1

/-- `W_E` is the kernel of the action of `W_F` on `E`. -/
theorem inclusion_range_eq_ker : (W.inclusion F E).range = (galRestrict W F (E := E)).ker := by
  have hle := inclusion_range_le_ker (W := W) (F := F) (E := E)
  have hidx : (galRestrict W F (E := E)).ker.index = (W.inclusion F E).range.index := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 galRestrict_surjective, Subgroup.card_top,
      W.inclusionIndex, IsGalois.card_aut_eq_finrank]
  have hrel := Subgroup.relIndex_mul_index hle
  rw [hidx] at hrel
  have hpos : (W.inclusion F E).range.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have h1 : (W.inclusion F E).range.relIndex (galRestrict W F (E := E)).ker = 1 := by
    have := hrel
    rwa [mul_eq_right₀ hpos] at this
  exact le_antisymm hle (Subgroup.relIndex_eq_one.1 h1)

instance inclusion_range_normal : (W.inclusion F E).range.Normal := by
  rw [inclusion_range_eq_ker]
  infer_instance

section Characters

variable {geometric : Bool} (C : Reciprocity W geometric)

theorem exists_art_eq (y : Eˣ) : ∃ g : W.group E, (C.art E).symm (weilAbelianize W E g) = y := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (C.art E y)
  refine ⟨g, ?_⟩
  change (C.art E).symm (QuotientGroup.mk' _ g) = y
  rw [hg, MulEquiv.symm_apply_apply]

/-- Mackey's criterion over a Galois extension: `Ind_E^F ξ` is irreducible when `ξ` differs from
each of its nontrivial Galois conjugates. -/
theorem isIrreducible_induce_of_comp_ne [ValuativeExtension F E] {ξ : Eˣ →* ℂˣ}
    (hξ : IsSmooth ξ) (hne : ∀ σ : E ≃ₐ[F] E, σ ≠ 1 → ξ.comp (Units.map (σ : E →* E)) ≠ ξ) :
    IsIrreducible (induce W F E (characterRep C ξ)) := by
  refine isIrreducible_induce_characterRep C (isWeilRep_induce C (isWeilRep_characterRep hξ))
    le_rfl fun s hs ↦ ?_
  have hσ : galRestrict W F (E := E) s ≠ 1 := fun h1 ↦
    hs (inclusion_range_eq_ker (W := W) (F := F) (E := E) ▸ (MonoidHom.mem_ker.2 h1))
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 (hne _ hσ)
  obtain ⟨g, hg⟩ := exists_art_eq C y
  obtain ⟨g', hg'⟩ := (inclusion_range_normal (W := W) (F := F) (E := E)).conj_mem _
    ⟨g, rfl⟩ s
  refine ⟨_, ⟨g, rfl⟩, g, g', rfl, hg', fun h ↦ hy ?_⟩
  rw [art_conj C s g g' hg', hg] at h
  exact h.symm

/-- `Ind_E^F ξ ≇ Ind_E^F ξ'` over a Galois extension when `ξ'` is not a Galois conjugate of `ξ`. -/
theorem not_iso_induce_of_ne_comp {ξ ξ' : Eˣ →* ℂˣ}
    (hne : ∀ σ : E ≃ₐ[F] E, ξ' ≠ ξ.comp (Units.map (σ : E →* E))) :
    ¬Nonempty (induce W F E (characterRep C ξ) ≅ induce W F E (characterRep C ξ')) := by
  refine not_iso_induce_characterRep C le_rfl fun s ↦ ?_
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 (hne (galRestrict W F (E := E) s))
  obtain ⟨g, hg⟩ := exists_art_eq C y
  obtain ⟨g', hg'⟩ := (inclusion_range_normal (W := W) (F := F) (E := E)).conj_mem _
    ⟨g, rfl⟩ s
  refine ⟨_, ⟨g, rfl⟩, g, g', rfl, hg', fun h ↦ hy ?_⟩
  rw [art_conj C s g g' hg', hg] at h
  exact h

end Characters

end GaloisConjugation

end WeilConverse.Shared
