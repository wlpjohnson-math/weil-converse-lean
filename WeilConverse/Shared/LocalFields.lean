module

public import LocalConstants.Local.Kummer
public import LocalConstants.Local.TateConstant

/-! # Local-field interfaces and additive characters -/

@[expose] public section

set_option autoImplicit false

namespace WeilConverse.Shared

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Additive self-duality of a local field. For a fixed nontrivial continuous additive character
`ψ`, every nontrivial continuous additive character `ψ'` is `x ↦ ψ (β * x)` for a unique
`β : Fˣ`. See Dinakar Ramakrishnan and Robert J. Valenza, *Fourier Analysis on Number Fields*,
Proposition 7-1, and the proof of Proposition 2.10 of the depth-bounded paper. -/
theorem existsUnique_eq_mulShift_of_continuous {ψ ψ' : AddChar F ℂ}
    (hψc : Continuous ψ) (hψ : ψ ≠ 1) (hψ'c : Continuous ψ') (hψ' : ψ' ≠ 1) :
    ∃! β : Fˣ, ψ' = ψ.mulShift (β : F) := by
  sorry

end WeilConverse.Shared
