module

public import WeilConverse.DepthBounded.NormPolynomial
public import WeilConverse.DepthBounded.Construction
import Mathlib.FieldTheory.Normal.Closure

/-! # Coefficient bounds for norm polynomials over local fields -/

@[expose] public section

open ValuativeRel LocalConstants Polynomial

namespace WeilConverse.DepthBounded

/-- The elementary symmetric function of degree `j` has valuation at least `j * m`
if all its arguments have valuation at least `m`. -/
private theorem le_addValuation_esymm {R : Type*} [CommRing R] (w : AddValuation R (WithTop ℤ))
    (m : ℤ) (s : Multiset R) (hs : ∀ x ∈ s, (m : WithTop ℤ) ≤ w x) (j : ℕ) :
    (((j : ℤ) * m : ℤ) : WithTop ℤ) ≤ w (s.esymm j) := by
  have hprod (t : Multiset R) (ht : ∀ x ∈ t, (m : WithTop ℤ) ≤ w x) :
      (((t.card : ℤ) * m : ℤ) : WithTop ℤ) ≤ w t.prod := by
    induction t using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.prod_cons, w.map_mul, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, WithTop.coe_add, add_comm _ (m : WithTop ℤ)]
      exact add_le_add (ht a (by simp)) (ih fun x hx ↦ ht x (by simp [hx]))
  have hsum (t : Multiset R)
      (ht : ∀ x ∈ t, (((j : ℤ) * m : ℤ) : WithTop ℤ) ≤ w x) :
      (((j : ℤ) * m : ℤ) : WithTop ℤ) ≤ w t.sum := by
    induction t using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.sum_cons]
      exact w.map_le_add (ht a (by simp)) (ih fun x hx ↦ ht x (by simp [hx]))
  refine hsum _ fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hle, rfl⟩ := Multiset.mem_powersetCard.1 ht
  exact hprod t fun y hy ↦ hs y (Multiset.mem_of_le hle hy)

variable {F K : Type*}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra F K] [ValuativeExtension F K] [FiniteDimensional F K]

/-- The ramification index of a finite extension is at most its degree. -/
theorem ramificationIdx_le_finrank :
    ramificationIdx F K ≤ Module.finrank F K := by
  obtain ⟨f, -, hf⟩ := exists_card_residueField_eq_pow F K
  exact Nat.le_of_dvd Module.finrank_pos ⟨f, hf.symm⟩

/-- The `j`-th coefficient from the top of the norm polynomial has valuation at least
`j * s / e(K/F)`, where `s ≤ v_K(b)`. -/
theorem le_normalizedValuation_coeff_normPoly [Algebra.IsSeparable F K] (Ω : Type*) [Field Ω]
    [Algebra F Ω] [IsAlgClosed Ω] [Normal F Ω] {b : K} {s : ℤ}
    (hb : (s : WithTop ℤ) ≤ 𝓋[K] b) {P : F[X]}
    (hP : P.map (algebraMap F Ω) = normPoly F Ω b) {j : ℕ} (hj : j ≤ Module.finrank F K) :
    (((j : ℤ) * s : ℤ) : WithTop ℤ) ≤
      ramificationIdx F K • 𝓋[F] (P.coeff (Module.finrank F K - j)) := by
  classical
  let ι₀ : K →ₐ[F] Ω := IsAlgClosed.lift
  let : Algebra K Ω := ι₀.toRingHom.toAlgebra
  let : IsScalarTower F K Ω := IsScalarTower.of_algebraMap_eq fun x ↦ (ι₀.commutes x).symm
  let N := IntermediateField.normalClosure F K Ω
  have : FiniteDimensional K N := FiniteDimensional.right F K N
  obtain ⟨_, _, _, _⟩ := exists_isNonarchimedeanLocalField K N
  have : ValuativeExtension F N := ⟨fun {a b} ↦ by
    rw [IsScalarTower.algebraMap_apply F K N a, IsScalarTower.algebraMap_apply F K N b,
      ValuativeExtension.vle_iff_vle, ValuativeExtension.vle_iff_vle]⟩
  let f := fun ι : K →ₐ[F] Ω ↦ (normalClosure.algHomEquiv F K Ω).symm ι b
  let roots := (Finset.univ : Finset (K →ₐ[F] Ω)).val.map f
  have hval (ι : K →ₐ[F] Ω) : 𝓋[N] (f ι) = ramificationIdx K N • 𝓋[K] b := by
    let τ : K →ₐ[F] N := (normalClosure.algHomEquiv F K Ω).symm ι
    let σ : N ≃ₐ[F] N :=
      AlgEquiv.ofBijective (τ.liftNormal N) (AlgHom.normal_bijective F N N _)
    have heq : σ (algebraMap K N b) = f ι := by
      change τ.liftNormal N (algebraMap K N b) = τ b
      simp
    rw [← heq, normalizedValuation_algEquiv, normalizedValuation_algebraMap]
  have hroots : ∀ x ∈ roots, (((ramificationIdx K N : ℤ) * s : ℤ) : WithTop ℤ) ≤ 𝓋[N] x := by
    intro x hx
    obtain ⟨ι, -, rfl⟩ := Multiset.mem_map.mp hx
    rw [hval, ← show ramificationIdx K N • s = (ramificationIdx K N : ℤ) * s from nsmul_eq_mul _ _,
      WithTop.coe_nsmul]
    exact nsmul_le_nsmul_right hb _
  have hcard : roots.card = Module.finrank F K := by
    simpa only [roots, Multiset.card_map, Finset.card_val, Finset.card_univ] using AlgHom.card F K Ω
  have hpN : P.map (algebraMap F N) = (roots.map fun x ↦ X + C x).prod := by
    apply Polynomial.map_injective (algebraMap N Ω) (algebraMap N Ω).injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hP, Polynomial.map_multiset_prod,
      Multiset.map_map, normPoly]
    simp only [roots, Multiset.map_map, Function.comp_apply, Polynomial.map_add, map_X, map_C]
    rfl
  have hcoeff : algebraMap F N (P.coeff (Module.finrank F K - j)) = roots.esymm j := by
    rw [← coeff_map, hpN, Multiset.prod_X_add_C_coeff roots (by omega : Module.finrank F K - j ≤
      roots.card), hcard, Nat.sub_sub_self hj]
  have hbound := le_addValuation_esymm (𝓋[N]) _ roots hroots j
  rw [← hcoeff, normalizedValuation_algebraMap, ← ramificationIdx_mul_ramificationIdx F K N,
    mul_comm (ramificationIdx F K), mul_smul] at hbound
  rw [show (j : ℤ) * ((ramificationIdx K N : ℤ) * s) =
    ramificationIdx K N • ((j : ℤ) * s) by rw [nsmul_eq_mul]; ring, WithTop.coe_nsmul] at hbound
  generalize hv : 𝓋[F] (P.coeff (Module.finrank F K - j)) = v at hbound ⊢
  cases v with
  | top =>
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (ramificationIdx_pos F K).ne'
    rw [he, succ_nsmul, WithTop.add_top]
    exact le_top
  | coe v =>
    simp only [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hbound ⊢
    exact le_of_mul_le_mul_left hbound (by exact_mod_cast ramificationIdx_pos K N)

end WeilConverse.DepthBounded
