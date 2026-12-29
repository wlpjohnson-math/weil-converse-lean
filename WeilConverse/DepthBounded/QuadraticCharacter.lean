module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The characters `ξ_{b,K}` and the quadratic sum (paper, Lemma 4.1(i) and Proposition 4.2(ii))

Let `kF ⊆ kK` be the residue fields of `F` and of an unramified extension `K/F`, and `λ` an
additive character of `kF`. The paper identifies `U_L^1/U_L^3`, `L = K(t)`, with the set of pairs
`(x, y) ∈ kK²` (the class of `1 + xt + yt²`), with product
`(x, y)(x', y') = (x + x', y + y' + xx')`, and defines
`ξ_{b,K}(1 + xt + yt² + z) = λ_K(bx + n(y - x²/2))` with `λ_K = λ ∘ Tr_{kK/kF}`.

This file states the finite part: the product rule, and that the formula is multiplicative for it.
The identification of `U_L^1/U_L^3` with `kK²` itself needs the local field `L` and is not stated
here.
-/

@[expose] public section

namespace WeilConverse.DepthBounded

/-- The product rule in the proof of Lemma 4.1(i):
`(1 + xt + yt²)(1 + x't + y't²) ≡ 1 + (x + x')t + (y + y' + xx')t²` modulo `t³`. -/
theorem pow_three_dvd_mul_sub {R : Type*} [CommRing R] (t x y x' y' : R) :
    t ^ 3 ∣ (1 + x * t + y * t ^ 2) * (1 + x' * t + y' * t ^ 2)
      - (1 + (x + x') * t + (y + y' + x * x') * t ^ 2) :=
  ⟨x * y' + y * x' + y * y' * t, by ring⟩

/-- The function `φ(x, y) = bx + n(y - x²/2)` of the proof of Lemma 4.1(i). -/
def phi {k : Type*} [Field k] (n : ℕ) (b x y : k) : k :=
  b * x + n * (y - x ^ 2 / 2)

/-- Proof of Lemma 4.1(i): `φ(x + x', y + y' + xx') = φ(x, y) + φ(x', y')` if `2` is invertible. -/
theorem phi_add {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (n : ℕ) (b x y x' y' : k) :
    phi n b (x + x') (y + y' + x * x') = phi n b x y + phi n b x' y' := by
  unfold phi
  field_simp
  ring

variable {kF kK : Type*} [Field kF] [Field kK] [Algebra kF kK]

variable (kK) in
/-- The additive character `λ_K = λ ∘ Tr_{kK/kF}` of `kK`. -/
noncomputable def traceChar (lam : AddChar kF ℂ) : AddChar kK ℂ :=
  lam.compAddMonoidHom (Algebra.trace kF kK).toAddMonoidHom

/-- The function `ξ_{b,K}` of §4, on pairs `(x, y) ∈ kK²`:
`ξ_{b,K}(1 + xt + yt² + z) = λ_K(bx + n(y - x²/2))`, for `b ∈ kF`. -/
noncomputable def xi (lam : AddChar kF ℂ) (n : ℕ) (b : kF) (x y : kK) : ℂ :=
  traceChar kK lam (phi n (algebraMap kF kK b) x y)

/-- **Lemma 4.1(i)**, finite part: `ξ_{b,K}` is multiplicative for the product
`(x, y)(x', y') = (x + x', y + y' + xx')` of `U_L^1/U_L^3`. -/
theorem xi_mul (h2 : (2 : kF) ≠ 0) (lam : AddChar kF ℂ) (n : ℕ) (b : kF) (x y x' y' : kK) :
    xi lam n b (x + x') (y + y' + x * x') = xi lam n b x y * xi lam n b x' y' := by
  have h : (2 : kK) ≠ 0 := by
    have := (map_ne_zero (algebraMap kF kK)).2 h2
    rwa [map_ofNat] at this
  unfold xi
  rw [phi_add h, AddChar.map_add_eq_mul]

/-- **Lemma 4.1(i)**, finite part: `ξ_{b,K}` is `1` at the class `(0, 0)` of `U_L^3`. -/
theorem xi_zero_zero (lam : AddChar kF ℂ) (n : ℕ) (b : kF) :
    xi lam n b (0 : kK) 0 = 1 := by
  simp [xi, phi]

variable (kK) in
/-- The quadratic sum `∑_{x ∈ kK} λ_K(nx²/2 - bx)` of the proof of Proposition 4.2(ii), without
the factor `q_L^{-1/2}`. -/
noncomputable def quadSum [Fintype kK] (lam : AddChar kF ℂ) (n : ℕ) (b : kF) : ℂ :=
  ∑ x : kK, traceChar kK lam (n * x ^ 2 / 2 - algebraMap kF kK b * x)

/-- Proof of **Proposition 4.2(ii)**: the quadratic sum is the same for `b` and `-b`. -/
theorem quadSum_neg [Fintype kK] (lam : AddChar kF ℂ) (n : ℕ) (b : kF) :
    quadSum kK lam n (-b) = quadSum kK lam n b :=
  Fintype.sum_equiv (Equiv.neg kK) _ _ fun x => by simp

end WeilConverse.DepthBounded
