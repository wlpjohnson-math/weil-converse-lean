module

public import Mathlib.RingTheory.Valuation.Basic

/-!
# The depth-bounded local converse problem, Galois side: unit filtration

The files of this folder follow the paper *The depth-bounded local converse problem: twists of
bounded depth and dimension up to `n - 2` do not suffice*. At this stage they contain

* its finite core: statements about abstract valuations, finite fields and arithmetic
  (`NormPolynomial`, `QuadraticCharacter`, `SeparatingTwist`, `DepthArithmetic`);
* the character forms of its results: identities between Tate's local constants of characters of
  tame extensions (`Construction`, `CharacterForms`, `DepthTwoPairs`).

No Weil group and no assumption package occurs.

This file defines the unit filtration `U_E^m` of a field with an integer-valued additive valuation
(paper, §2.1): `U_E^0 = 𝒪_E^×` and `U_E^m = 1 + 𝔭_E^m` for `m ≥ 1`.
-/

@[expose] public section

namespace WeilConverse.DepthBounded

variable {E : Type*} [Field E]

/-- The unit filtration `U_E^m` of a field `E` with additive valuation `v`: the units `u` with
`v u = 0` and `v (u - 1) ≥ m`. This is `𝒪_E^×` for `m = 0` (`mem_unitFiltration_zero`) and
`1 + 𝔭_E^m` for `m ≥ 1` (`mem_unitFiltration_of_pos`). -/
def unitFiltration (v : AddValuation E (WithTop ℤ)) (m : ℕ) : Subgroup Eˣ where
  carrier := {u | v (u : E) = 0 ∧ ((m : ℤ) : WithTop ℤ) ≤ v ((u : E) - 1)}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simp [ha, hb], ?_⟩
    have h : ((a * b : Eˣ) : E) - 1 = a * (b - 1) + (a - 1) := by push_cast; ring
    rw [h]
    exact v.map_le_add (by rwa [v.map_mul, ha, zero_add]) ha'
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    have hinv : v ((a⁻¹ : Eˣ) : E) = 0 := by
      have h : v ((a : E) * ((a⁻¹ : Eˣ) : E)) = 0 := by simp
      rwa [v.map_mul, ha, zero_add] at h
    refine ⟨hinv, ?_⟩
    have h : ((a⁻¹ : Eˣ) : E) - 1 = ((a⁻¹ : Eˣ) : E) * (1 - a) := by
      rw [mul_sub, mul_one, Units.inv_mul]
    rwa [h, v.map_mul, hinv, zero_add, v.map_sub_swap]

theorem mem_unitFiltration {v : AddValuation E (WithTop ℤ)} {m : ℕ} {u : Eˣ} :
    u ∈ unitFiltration v m ↔ v (u : E) = 0 ∧ ((m : ℤ) : WithTop ℤ) ≤ v ((u : E) - 1) :=
  Iff.rfl

/-- `U_E^0 = 𝒪_E^×`. -/
theorem mem_unitFiltration_zero {v : AddValuation E (WithTop ℤ)} {u : Eˣ} :
    u ∈ unitFiltration v 0 ↔ v (u : E) = 0 := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  exact v.map_le_sub (by simp [h]) (by simp)

/-- `U_E^m = 1 + 𝔭_E^m` for `m ≥ 1`. -/
theorem mem_unitFiltration_of_pos {v : AddValuation E (WithTop ℤ)} {m : ℕ} (hm : 0 < m)
    {u : Eˣ} : u ∈ unitFiltration v m ↔ ((m : ℤ) : WithTop ℤ) ≤ v ((u : E) - 1) := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 : v (1 : E) < v ((u : E) - 1) := by
    rw [v.map_one]
    exact lt_of_lt_of_le (by exact_mod_cast hm) h
  rw [v.map_eq_of_lt_sub h1, v.map_one]

end WeilConverse.DepthBounded
