module

public import WeilConverse.Shared.Clifford
public import WeilConverse.Shared.Mackey
public import WeilConverse.Shared.RepTheory
public import Mathlib.RepresentationTheory.Submodule

/-! # Tame probes (Lemma 2.5 of the depth-bounded paper)

An irreducible Weil representation `τ` on which wild inertia acts through a commutative group is
induced from a character of an open subgroup of index `dim τ`, by two applications of Clifford's
theorem (to wild inertia, then to inertia inside the stabilizer) and the Frobenius quotient
`W_F/I_F ≅ ℤ`. Wild inertia acts commutatively when `dim τ < p`, since its image is a finite
`p`-group, and trivially when `τ` has depth zero.

* `wildInertia`: the closure `P_F` of the union of the positive upper groups;
* `exists_iso_induce_of_commute`: the induction from a character of `K^×` for an extension `K/F`
  of degree `dim τ`, unramified if wild inertia acts trivially;
* `exists_tame_iso_induce` (Lemma 2.5(i)), `exists_unramified_iso_induce` (Lemma 2.5(ii)),
  `one_div_le_repDepth` (Lemma 2.5(iii) for `dim τ < p`).
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory LocalConstants ValuativeRel Module

namespace WeilConverse.Shared

universe u

variable {W : WeilGroupData.{u}} {F : LocalField.{u}}

section Topology

/-- A homomorphism with open kernel to a discrete group is continuous. -/
theorem continuous_of_isOpen_ker {G Q : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] (f : G →* Q)
    (h : IsOpen (f.ker : Set G)) : Continuous f := by
  refine continuous_discrete_rng.2 fun q ↦ ?_
  by_cases hq : ∃ x, f x = q
  · obtain ⟨x, rfl⟩ := hq
    have : f ⁻¹' {f x} = (fun y ↦ x⁻¹ * y) ⁻¹' (f.ker : Set G) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        map_mul, map_inv, inv_mul_eq_one]
      exact eq_comm
    rw [this]
    exact h.preimage (continuous_const.mul continuous_id)
  · push Not at hq
    have : f ⁻¹' {q} = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ hq y hy
    rw [this]
    exact isOpen_empty

end Topology

section Wild

/-- The wild inertia group `P_F`: the closure of the union of the upper groups `G_F^v`, `v > 0`. -/
noncomputable def wildInertia (W : WeilGroupData.{u}) (F : LocalField.{u}) :
    Subgroup (W.group F) :=
  (⨆ v : {v : ℝ // 0 < v}, W.upper F v).topologicalClosure

theorem upper_le_wildInertia {v : ℝ} (hv : 0 < v) : W.upper F v ≤ wildInertia W F :=
  le_trans (le_iSup (fun v : {v : ℝ // 0 < v} ↦ W.upper F v) ⟨v, hv⟩)
    (Subgroup.le_topologicalClosure _)

theorem wildInertia_le : wildInertia W F ≤ W.upper F 0 :=
  Subgroup.topologicalClosure_minimal _ (iSup_le fun v ↦ W.upperAntitone F le_rfl v.2.le)
    (isClosed_upper_zero F)

instance wildInertia_normal : (wildInertia W F).Normal := by
  have : ∀ v : {v : ℝ // 0 < v}, (W.upper F v).Normal := fun v ↦ W.upperNormal F v v.2.le
  exact Subgroup.is_normal_topologicalClosure _

end Wild

section Image

variable {τ : WeilRep W F}

/-- The kernel of a Weil representation on a subgroup of inertia is open. -/
theorem isOpen_ker_restrict (hτ : IsWeilRep τ) {S : Subgroup (W.group F)}
    (hS : S ≤ W.upper F 0) : IsOpen ((τ.ρ.toHomUnits.comp S.subtype).ker : Set S) := by
  have hc : Continuous fun x : S ↦ (⟨x, hS x.2⟩ : W.upper F 0) :=
    continuous_subtype_val.subtype_mk _
  convert hτ.2.preimage hc using 1
  ext x
  simp [Units.ext_iff]

/-- A Weil representation has finite image on every subgroup of inertia. -/
theorem finite_range_restrict (hτ : IsWeilRep τ) {S : Subgroup (W.group F)}
    (hS : S ≤ W.upper F 0) : Finite (τ.ρ.toHomUnits.comp S.subtype).range := by
  haveI : CompactSpace (W.upper F 0) := isCompact_iff_compactSpace.1 (W.inertiaCompact F)
  set f := τ.ρ.toHomUnits.comp (W.upper F 0).subtype
  haveI : Finite (W.upper F 0 ⧸ f.ker) :=
    Subgroup.quotient_finite_of_isOpen _ (isOpen_ker_restrict hτ le_rfl)
  haveI : Finite f.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hle : (τ.ρ.toHomUnits.comp S.subtype).range ≤ f.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, hS x.2⟩, rfl⟩
  exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

/-- The image of wild inertia is a finite `p`-group. -/
theorem isPGroup_range_wildInertia (hτ : IsWeilRep τ) :
    IsPGroup (ringChar 𝓀[F]) (τ.ρ.toHomUnits.comp (wildInertia W F).subtype).range := by
  set f := τ.ρ.toHomUnits.comp (wildInertia W F).subtype
  haveI := finite_range_restrict hτ (wildInertia_le (W := W) (F := F))
  letI : TopologicalSpace f.range := ⊥
  haveI : DiscreteTopology f.range := ⟨rfl⟩
  have hcont : Continuous f.rangeRestrict := by
    refine continuous_of_isOpen_ker _ ?_
    rw [MonoidHom.ker_rangeRestrict]
    exact isOpen_ker_restrict hτ wildInertia_le
  exact W.wildProP F f.range f.rangeRestrict hcont f.rangeRestrict_surjective

/-- Wild inertia acts through a commutative group if `dim τ < p`. -/
theorem wildInertia_commute (hτ : IsWeilRep τ) (hp : repDim τ < ringChar 𝓀[F]) {a b : W.group F}
    (ha : a ∈ wildInertia W F) (hb : b ∈ wildInertia W F) : τ.ρ a * τ.ρ b = τ.ρ b * τ.ρ a := by
  have := hτ.1
  haveI : Fact (ringChar 𝓀[F]).Prime := ⟨CharP.char_is_prime 𝓀[F] _⟩
  set f := τ.ρ.toHomUnits.comp (wildInertia W F).subtype
  haveI := finite_range_restrict hτ (wildInertia_le (W := W) (F := F))
  have h := Clifford.commute_of_isPGroup f.range (isPGroup_range_wildInertia hτ) hp
    ⟨f ⟨a, ha⟩, ⟨a, ha⟩, rfl⟩ ⟨f ⟨b, hb⟩, ⟨b, hb⟩, rfl⟩
  exact congrArg (fun x : f.range ↦ ((x : (Module.End ℂ τ.V)ˣ) : Module.End ℂ τ.V)) h

/-- A representation of depth zero is trivial on wild inertia. -/
theorem wildInertia_eq_one (hτ : IsWeilRep τ) (h0 : repDepth τ = 0) {a : W.group F}
    (ha : a ∈ wildInertia W F) : τ.ρ a = 1 := by
  let O : Subgroup (W.upper F 0) := (τ.ρ.comp (W.upper F 0).subtype).ker
  have hOc : IsClosed (O : Set (W.upper F 0)) := O.isClosed_of_isOpen hτ.2
  let S : Subgroup (W.group F) := O.map (W.upper F 0).subtype
  have hSc : IsClosed (S : Set (W.group F)) := by
    rw [Subgroup.coe_map]
    exact (isClosed_upper_zero F).isClosedEmbedding_subtypeVal.isClosedMap _ hOc
  have hle : (⨆ v : {v : ℝ // 0 < v}, W.upper F v) ≤ S := iSup_le fun v g hg ↦ by
    have hg0 : g ∈ W.upper F 0 := W.upperAntitone F le_rfl v.2.le hg
    exact ⟨⟨g, hg0⟩, hτ.upper_eq_one (by rw [h0]; exact v.2) g hg, rfl⟩
  obtain ⟨x, hx, rfl⟩ := Subgroup.topologicalClosure_minimal _ hle hSc ha
  exact hx

/-- Inertia acts through a cyclic group modulo wild inertia: inside any subgroup `H`, some
`y ∈ H ∩ I_F` generates `τ(H ∩ I_F)` modulo `τ(P_F)`. -/
theorem exists_tame_generator (hτ : IsWeilRep τ) (H : Subgroup (W.group F)) :
    ∃ y ∈ H ⊓ W.upper F 0, ∀ n ∈ H ⊓ W.upper F 0, ∃ a : ℤ, ∃ w ∈ wildInertia W F,
      τ.ρ n = τ.ρ (y ^ a) * τ.ρ w := by
  classical
  set fI := τ.ρ.toHomUnits.comp (W.upper F 0).subtype
  set fW := τ.ρ.toHomUnits.comp (wildInertia W F).subtype
  have hBA : fW.range ≤ fI.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, wildInertia_le x.2⟩, rfl⟩
  set B := fW.range.subgroupOf fI.range
  haveI hBn : B.Normal := by
    refine ⟨fun b hb a ↦ ?_⟩
    rw [Subgroup.mem_subgroupOf] at hb ⊢
    obtain ⟨⟨w, hw⟩, hwb⟩ := hb
    obtain ⟨⟨g, hg⟩, hga⟩ := a.2
    refine ⟨⟨g * w * g⁻¹, (wildInertia_normal (W := W) (F := F)).conj_mem w hw g⟩, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← hga, ← hwb]
    simp [fW, fI]
  haveI := finite_range_restrict hτ (le_refl (W.upper F 0))
  let Q := fI.range ⧸ B
  letI : TopologicalSpace Q := ⊥
  haveI : DiscreteTopology Q := ⟨rfl⟩
  let f2 : W.upper F 0 →* Q := (QuotientGroup.mk' B).comp fI.rangeRestrict
  have hcont : Continuous f2 := by
    refine continuous_of_isOpen_ker _ (Subgroup.isOpen_mono (fun x hx ↦ ?_)
      (isOpen_ker_restrict hτ le_rfl))
    rw [MonoidHom.mem_ker] at hx ⊢
    change QuotientGroup.mk (fI.rangeRestrict x) = 1
    rw [show fI.rangeRestrict x = 1 from Subtype.ext hx, QuotientGroup.mk_one]
  have hsurj : Function.Surjective f2 :=
    (QuotientGroup.mk'_surjective B).comp fI.rangeRestrict_surjective
  have hkill : ∀ v > 0, ∀ x : W.upper F 0, (x : W.group F) ∈ W.upper F v → f2 x = 1 := by
    intro v hv x hx
    change QuotientGroup.mk (fI.rangeRestrict x) = 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨⟨x, upper_le_wildInertia hv hx⟩, rfl⟩
  haveI : IsCyclic Q := (W.tameProcyclic F Q f2 hcont hsurj hkill).1
  let S : Subgroup (W.upper F 0) := H.subgroupOf (W.upper F 0)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S.map f2)
  obtain ⟨y, hyS, hyg⟩ := Subgroup.mem_map.1 g.2
  refine ⟨(y : W.group F), ⟨hyS, y.2⟩, fun n hn ↦ ?_⟩
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨f2 ⟨n, hn.2⟩, ⟨n, hn.2⟩, hn.1, rfl⟩)
  have h1 : f2 ((y ^ a)⁻¹ * ⟨n, hn.2⟩) = 1 := by
    rw [map_mul, map_inv, map_zpow, hyg]
    have := congrArg Subtype.val ha
    simp only [Subgroup.coe_zpow] at this
    rw [this, inv_mul_cancel]
  change QuotientGroup.mk (fI.rangeRestrict _) = 1 at h1
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
  obtain ⟨⟨w, hw⟩, hwe⟩ := h1
  refine ⟨a, w, hw, ?_⟩
  have h2 : τ.ρ.toHomUnits w = τ.ρ.toHomUnits (((y : W.group F) ^ a)⁻¹ * n) := by
    exact hwe.trans (by simp [fI])
  have hu : τ.ρ.toHomUnits n = τ.ρ.toHomUnits ((y : W.group F) ^ a) * τ.ρ.toHomUnits w := by
    rw [h2, ← map_mul, mul_inv_cancel_left]
  exact congrArg Units.val hu

end Image

end WeilConverse.Shared

namespace WeilConverse.Shared

universe u

variable {W : WeilGroupData.{u}} {F : LocalField.{u}}

section Monomial

variable {τ : WeilRep W F}

/-- Irreducibility of a Weil representation, for invariant subspaces. -/
theorem IsIrreducible.isIrr (hτ : IsIrreducible τ) : Clifford.IsIrr τ.ρ ⊤ := by
  obtain ⟨-, hnt, hirr⟩ := hτ
  refine ⟨top_ne_bot, fun _ _ _ ↦ Submodule.mem_top, fun U _ hU ↦ ?_⟩
  have hp : U ∈ Representation.invtSubmodule τ.ρ :=
    (Representation.mem_invtSubmodule τ.ρ).2 fun g ↦
      (Module.End.mem_invtSubmodule _).2 fun x hx ↦ hU g x hx
  rcases hirr (Representation.mapSubmodule τ.ρ ⟨U, hp⟩) with h | h
  · left
    have := congrArg Subtype.val ((Representation.mapSubmodule τ.ρ).injective
      (h.trans (OrderIso.map_bot _).symm))
    exact this
  · right
    have := congrArg Subtype.val ((Representation.mapSubmodule τ.ρ).injective
      (h.trans (OrderIso.map_top _).symm))
    exact this

/-- **Monomiality.** If wild inertia acts on the irreducible representation `τ` through a
commutative group, some line is stable under an open subgroup `H` of index `dim τ`; if wild
inertia acts trivially, `H` contains inertia. The proof applies Clifford's theorem to wild
inertia, then to inertia inside the stabilizer (whose action is commutative there, since
`I_F/P_F` is pro-cyclic), and uses `W_F/I_F ≅ ℤ` for the last step (proof of Lemma 2.5(i)). -/
theorem exists_line_of_commute (hτ : IsIrreducible τ)
    (hwild : ∀ a ∈ wildInertia W F, ∀ b ∈ wildInertia W F, τ.ρ a * τ.ρ b = τ.ρ b * τ.ρ a) :
    ∃ (H : Subgroup (W.group F)) (ℓ : Submodule ℂ τ.V), H.index = repDim τ ∧
      (∀ g, τ.ρ g = 1 → g ∈ H) ∧ finrank ℂ ℓ = 1 ∧ (∀ h ∈ H, ∀ v ∈ ℓ, τ.ρ h v ∈ ℓ) ∧
      ((∀ a ∈ wildInertia W F, τ.ρ a = 1) → W.upper F 0 ≤ H) := by
  have := hτ.1.1
  set ρ := τ.ρ with hρ
  have hirr := hτ.isIrr
  -- Clifford's theorem for wild inertia
  obtain ⟨α, -, hidx1, hirr1, hsc1⟩ := Clifford.clifford_step hirr (wildInertia W F)
    fun n hn m hm x _ ↦ by rw [← mul_apply_eq_comp, hwild n hn m hm, mul_apply_eq_comp]
  set X1 := (⊤ : Submodule ℂ τ.V) ⊓ Clifford.jointEig ρ α with hX1
  set H1 := Clifford.stab ρ X1 with hH1
  set ρ1 := ρ.comp H1.subtype with hρ1
  set N2 : Subgroup H1 := (W.upper F 0).subgroupOf H1 with hN2
  -- inertia acts on `X1` through a commutative group
  obtain ⟨y, ⟨hyH, -⟩, hy⟩ := exists_tame_generator hτ.1 H1
  have hyX (k : ℤ) (x : τ.V) (hx : x ∈ X1) : ρ (y ^ k) x ∈ X1 :=
    hirr1.stable ⟨y ^ k, H1.zpow_mem hyH k⟩ x hx
  have key (n : H1) (hn : n ∈ N2) : ∃ k : ℤ, ∃ c : ℂ, ∀ x ∈ X1, ρ1 n x = c • ρ (y ^ k) x := by
    obtain ⟨k, w, hw, hnw⟩ := hy n ⟨n.2, hn⟩
    refine ⟨k, α ⟨w, hw⟩, fun x hx ↦ ?_⟩
    change ρ n x = _
    rw [hnw, mul_apply_eq_comp, hsc1 ⟨w, hw⟩ x hx, map_smul]
  have hcomm2 : ∀ n ∈ N2, ∀ m ∈ N2, ∀ x ∈ X1, ρ1 n (ρ1 m x) = ρ1 m (ρ1 n x) := by
    intro n hn m hm x hx
    obtain ⟨k, c, hc⟩ := key n hn
    obtain ⟨l, d, hd⟩ := key m hm
    have hyy : ρ (y ^ k) (ρ (y ^ l) x) = ρ (y ^ l) (ρ (y ^ k) x) := by
      rw [← mul_apply_eq_comp, ← map_mul, ← zpow_add, add_comm, zpow_add, map_mul,
        mul_apply_eq_comp]
    rw [hd x hx, map_smul, hc _ (hyX l x hx), hc x hx, map_smul, hd _ (hyX k x hx), hyy,
      smul_smul, smul_smul, mul_comm]
  -- Clifford's theorem for inertia inside the stabilizer
  haveI : (W.upper F 0).Normal := W.upperNormal F 0 le_rfl
  obtain ⟨β, -, hidx2, hirr2, hsc2⟩ := Clifford.clifford_step hirr1 N2 hcomm2
  set X2 := X1 ⊓ Clifford.jointEig ρ1 β with hX2
  set H2' := Clifford.stab ρ1 X2 with hH2'
  set H2 := H2'.map H1.subtype with hH2
  -- the last step: `W_F / I_F ≅ ℤ`
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := H2.map (W.frobeniusDegree F))
  obtain ⟨Φw, hΦH2, hΦg⟩ := Subgroup.mem_map.1 g0.2
  obtain ⟨Φ1, hΦ1, rfl⟩ := Subgroup.mem_map.1 hΦH2
  have hΦ : ∀ z : H2', ∃ m : ℤ, ((⟨Φ1, hΦ1⟩ : H2') ^ m)⁻¹ * z ∈ N2.subgroupOf H2' := by
    intro z
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
      (hg0 ⟨W.frobeniusDegree F ((z : H1) : W.group F), ⟨_, ⟨(z : H1), z.2, rfl⟩, rfl⟩⟩)
    refine ⟨m, ?_⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, ← W.frobeniusKernel F,
      MonoidHom.mem_ker]
    have hm' := congrArg Subtype.val hm
    simp only [Subgroup.coe_zpow] at hm'
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, map_mul, map_inv, map_zpow]
    rw [← hm']
    change (W.frobeniusDegree F (H1.subtype Φ1) ^ m)⁻¹ * _ = 1
    rw [hΦg, inv_mul_cancel]
  have hline : finrank ℂ X2 = 1 := Clifford.finrank_eq_one_of_scalar hirr2 (N2.subgroupOf H2')
    (fun n hn ↦ ⟨β ⟨n, hn⟩, hsc2 ⟨n, hn⟩⟩) _ hΦ
  refine ⟨H2, X2, ?_, fun g hg ↦ ?_, hline, ?_, fun htriv g hg ↦ ?_⟩
  · rw [hH2, Subgroup.index_map_subtype]
    rw [hline, mul_one] at hidx2
    rw [finrank_top] at hidx1
    rw [hidx2, mul_comm, hidx1]
    rfl
  · have hg1 : g ∈ H1 := Clifford.mem_stab_of_eq_one X1 hg
    exact ⟨⟨g, hg1⟩, Clifford.mem_stab_of_eq_one (ρ := ρ1) X2 hg, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ v hv
    exact hirr2.stable ⟨z, hz⟩ v hv
  · have hα (n : wildInertia W F) : α n = 1 := by
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hirr1.ne_bot
      have h1 := hsc1 n x hx
      rw [htriv n n.2, one_apply_eq_self] at h1
      have h2 : (α n - 1) • x = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hx0)
    have hX1top : X1 = ⊤ := eq_top_iff.2 fun v _ ↦ Submodule.mem_inf.2
      ⟨Submodule.mem_top, Clifford.mem_jointEig.2 fun n ↦ by
        rw [htriv n n.2, hα, one_smul, one_apply_eq_self]⟩
    have hgH1 : g ∈ H1 := by
      rw [hH1, Clifford.mem_stab, hX1top, Submodule.map_top, LinearMap.range_eq_top]
      exact LinearMap.surjective_of_injective (Clifford.injective_apply ρ g)
    have hgN2 : (⟨g, hgH1⟩ : H1) ∈ N2 := hg
    exact ⟨⟨g, hgH1⟩, Clifford.mem_stab_of_smul (hsc2 ⟨_, hgN2⟩) hirr2.ne_bot, rfl⟩

end Monomial

end WeilConverse.Shared

namespace WeilConverse.Shared

universe u

variable {W : WeilGroupData.{u}} {F : LocalField.{u}}

section Embedding

open scoped Pointwise

/-- The automorphism of `F̄` underlying an element of `W_F`. -/
abbrev galAut (g : W.group F) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := g.val

theorem galAut_mul (a b : W.group F) (y : AlgebraicClosure F) :
    galAut (a * b) y = galAut a (galAut b y) := rfl

theorem galAut_inv_apply (a : W.group F) (y : AlgebraicClosure F) :
    galAut a⁻¹ (galAut a y) = y :=
  (galAut a).symm_apply_apply y

theorem galAut_apply_inv (a : W.group F) (y : AlgebraicClosure F) :
    galAut a (galAut a⁻¹ y) = y :=
  (galAut a).apply_symm_apply y

variable (W) {K : LocalField.{u}} [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]

/-- The closure embedding of a finite extension is an isomorphism of algebraic closures. -/
theorem closureEmbedding_bijective_of_finite : Function.Bijective (W.closureEmbedding F K) := by
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure K) :=
    (W.closureEmbedding F K).toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((W.closureEmbedding F K).commutes x).symm
  have : Algebra.IsIntegral F (AlgebraicClosure K) := Algebra.IsIntegral.trans K
  exact IsAlgClosed.ringHom_bijective_of_isIntegral (W.closureEmbedding F K).toRingHom
    fun y ↦ (Algebra.IsIntegral.isIntegral (R := F) y).tower_top

/-- The embedding `K → F̄` through the closure embedding. -/
noncomputable def closureEmb : K →ₐ[F] AlgebraicClosure F :=
  (AlgEquiv.ofBijective (W.closureEmbedding F K)
    (closureEmbedding_bijective_of_finite W)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom F K (AlgebraicClosure K))

theorem closureEmbedding_closureEmb (x : K) :
    W.closureEmbedding F K (closureEmb W x) = algebraMap K (AlgebraicClosure K) x :=
  (AlgEquiv.ofBijective (W.closureEmbedding F K)
    (closureEmbedding_bijective_of_finite W)).apply_symm_apply _

variable {W}

variable (W) in
/-- The elements of `W_F` fixing the image of an embedding `ι : K → F̄`. -/
def embStab (ι : K →ₐ[F] AlgebraicClosure F) : Subgroup (W.group F) where
  carrier := {g | ∀ x, galAut g (ι x) = ι x}
  mul_mem' {a b} ha hb x := by
    change galAut a (galAut b (ι x)) = ι x
    rw [hb x, ha x]
  one_mem' x := rfl
  inv_mem' {a} ha x := by
    have h := galAut_inv_apply a (ι x)
    rw [ha x] at h
    exact h

/-- `W_F` acts transitively on the `F`-embeddings of `K` in `F̄`, by density in `G_F`. -/
theorem exists_comp_eq (ι ι' : K →ₐ[F] AlgebraicClosure F) :
    ∃ s : W.group F, ∀ x, galAut s (ι x) = ι' x := by
  let _ : Algebra K (AlgebraicClosure F) := ι.toRingHom.toAlgebra
  have : IsScalarTower F K (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  let g₁ := ι'.liftNormal (AlgebraicClosure F)
  let g₀ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
    AlgEquiv.ofBijective g₁ (Algebra.IsAlgebraic.algHom_bijective g₁)
  have hg₀ (x : K) : g₀ (ι x) = ι' x := ι'.liftNormal_commutes (AlgebraicClosure F) x
  let L : IntermediateField F (AlgebraicClosure F) := ι.fieldRange
  have : FiniteDimensional F L :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι).toLinearEquiv
  let U : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    g₀ • (L.fixingSubgroup : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  have hU : IsOpen (show Set (Field.absoluteGaloisGroup F) from U) :=
    L.fixingSubgroup_isOpen.leftCoset g₀
  obtain ⟨s, hsW, hsU⟩ := (W.groupDense F).exists_mem_open hU
    ⟨g₀, mem_leftCoset_iff g₀ |>.2 (by simp)⟩
  refine ⟨⟨s, hsW⟩, fun x ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := hsU
  change g₀ (f (ι x)) = _
  have hfx : f (ι x) = ι x := (IntermediateField.mem_fixingSubgroup_iff L f).1 hf _ ⟨x, rfl⟩
  rw [hfx, hg₀]

/-- A subgroup of finite index inside a subgroup of the same index is equal to it. -/
theorem _root_.Subgroup.eq_of_le_of_index_eq {G : Type*} [Group G] {H S : Subgroup G}
    (hle : H ≤ S) (hidx : H.index = S.index) (h0 : H.index ≠ 0) : H = S := by
  have hrel := Subgroup.relIndex_mul_index hle
  rw [hidx] at hrel
  have h1 : H.relIndex S = 1 := by
    rw [hidx] at h0
    exact (mul_eq_right₀ h0).1 hrel
  exact le_antisymm hle (Subgroup.relIndex_eq_one.1 h1)

variable (W) in
/-- `W_K` is the stabilizer in `W_F` of the embedding of `K` through the closure embedding. -/
theorem range_inclusion_eq_embStab :
    (W.inclusion F K).range = embStab W (closureEmb W (F := F) (K := K)) := by
  classical
  have hle : (W.inclusion F K).range ≤ embStab W (closureEmb W (F := F) (K := K)) := by
    rintro _ ⟨τ, rfl⟩ x
    have h2 := W.inclusionCommutes F K τ (closureEmb W x)
    rw [closureEmbedding_closureEmb] at h2
    have h3 := (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from τ.val).commutes x
    apply (W.closureEmbedding F K).injective
    exact (h2.trans h3).trans (closureEmbedding_closureEmb W x).symm
  letI act : MulAction (W.group F) (K →ₐ[F] AlgebraicClosure F) :=
    { smul := fun g φ ↦ ((galAut g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
        AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp φ
      one_smul := fun φ ↦ AlgHom.ext fun x ↦ rfl
      mul_smul := fun g h φ ↦ AlgHom.ext fun x ↦ rfl }
  haveI : MulAction.IsPretransitive (W.group F) (K →ₐ[F] AlgebraicClosure F) :=
    ⟨fun ι ι' ↦ by
      obtain ⟨s, hs⟩ := exists_comp_eq (W := W) ι ι'
      exact ⟨s, AlgHom.ext hs⟩⟩
  have hstab : MulAction.stabilizer (W.group F) (closureEmb W (F := F) (K := K)) =
      embStab W (closureEmb W (F := F) (K := K)) := by
    ext g
    rw [MulAction.mem_stabilizer_iff]
    exact ⟨fun h x ↦ congrArg (fun φ : K →ₐ[F] AlgebraicClosure F ↦ φ x) h,
      fun h ↦ AlgHom.ext h⟩
  have hidx : (embStab W (closureEmb W (F := F) (K := K))).index = Module.finrank F K := by
    rw [← hstab, MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card,
      AlgHom.card]
  refine Subgroup.eq_of_le_of_index_eq hle (by rw [hidx, W.inclusionIndex]) ?_
  rw [W.inclusionIndex]
  exact Module.finrank_pos.ne'

/-- Two `F`-isomorphic extensions have Weil groups conjugate in `W_F`. -/
theorem exists_range_inclusion_conj {K' : LocalField.{u}} [Algebra F K'] [FiniteDimensional F K']
    [Algebra.IsSeparable F K'] (e : K ≃ₐ[F] K') :
    ∃ s : W.group F, ∀ g,
      g ∈ (W.inclusion F K').range ↔ s⁻¹ * g * s ∈ (W.inclusion F K).range := by
  obtain ⟨s, hs⟩ := exists_comp_eq (W := W) (closureEmb W (F := F) (K := K))
    ((closureEmb W (F := F) (K := K')).comp e.toAlgHom)
  refine ⟨s, fun g ↦ ?_⟩
  rw [range_inclusion_eq_embStab, range_inclusion_eq_embStab]
  change (∀ x, galAut g (closureEmb W x) = closureEmb W x) ↔
    ∀ x, galAut (s⁻¹ * g * s) (closureEmb W x) = closureEmb W x
  have hs' (x : K) : galAut s (closureEmb W x) = closureEmb W (e x) := hs x
  constructor
  · intro h x
    rw [galAut_mul, galAut_mul, hs', h, ← hs', galAut_inv_apply]
  · intro h x'
    obtain ⟨x, rfl⟩ := e.surjective x'
    have := congrArg (galAut s) (h x)
    rw [galAut_mul, galAut_mul, galAut_apply_inv, hs'] at this
    exact this

/-- An open subgroup of finite index of `W_F` is conjugate to the Weil group of a finite
extension carrying a compatible valuation (`subgroupCorrespondence` and
`exists_isNonarchimedeanLocalField`). -/
theorem exists_localField_range_conj (H : Subgroup (W.group F)) [H.FiniteIndex]
    (hH : IsOpen ((W.upper F 0).subtype ⁻¹' (H : Set (W.group F)))) :
    ∃ (K : LocalField.{u}) (_ : Algebra F K) (_ : ValuativeExtension F K)
      (_ : FiniteDimensional F K) (_ : Algebra.IsSeparable F K) (s : W.group F), ∀ g,
        g ∈ (W.inclusion F K).range ↔ s⁻¹ * g * s ∈ H := by
  obtain ⟨K₀, a, f, sep, hK₀⟩ := W.subgroupCorrespondence F H inferInstance hH
  letI := a
  haveI := f
  haveI := sep
  obtain ⟨vr, tp, hloc, hve⟩ := exists_isNonarchimedeanLocalField F K₀
  let K : LocalField.{u} := @LocalField.mk K₀.carrier K₀.field vr tp hloc
  letI aK : Algebra F K := a
  haveI fK : FiniteDimensional F K := f
  haveI sK : Algebra.IsSeparable F K := sep
  let e : K₀ ≃ₐ[F] K := AlgEquiv.refl
  obtain ⟨s, hs⟩ := exists_range_inclusion_conj (W := W) e
  exact ⟨K, aK, hve, fK, sK, s, fun g ↦ (hs g).trans (by rw [hK₀])⟩

end Embedding

end WeilConverse.Shared

namespace WeilConverse.Shared

universe u

variable {W : WeilGroupData.{u}} {F : LocalField.{u}}

section Induced

variable {geometric : Bool} (C : Reciprocity W geometric)

include C in
/-- The inclusion `W_K → W_F` maps inertia into inertia, by reciprocity (Proposition 2.2(i)). -/
theorem inclusion_mem_upper_zero {K : LocalField.{u}} [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] {g : W.group K} (h : g ∈ W.upper K 0) :
    W.inclusion F K g ∈ W.upper F 0 := by
  rw [mem_upper_zero_iff C] at h ⊢
  rw [C.norm F K g, MulEquiv.symm_apply_apply, Units.coe_map]
  exact (normalizedValuation_norm_eq_zero_iff _).2 h

/-- The ramification index of a finite extension is at most its degree. -/
theorem ramificationIdx_le_finrank_of_valuativeExtension {K : LocalField.{u}} [Algebra F K]
    [ValuativeExtension F K] [FiniteDimensional F K] :
    ramificationIdx F K ≤ Module.finrank F K := by
  obtain ⟨f, -, hf⟩ := exists_card_residueField_eq_pow F K
  exact Nat.le_of_dvd Module.finrank_pos ⟨f, hf.symm⟩

variable (W) in
/-- The representation of `W_K` on a subspace stable under `W_K`. -/
noncomputable def subRep {K : LocalField.{u}} [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (τ : WeilRep W F) (ℓ : Submodule ℂ τ.V)
    (hℓ : ∀ h : W.group K, ∀ v ∈ ℓ, τ.ρ (W.inclusion F K h) v ∈ ℓ) :
    Representation ℂ (W.group K) ℓ where
  toFun h := (τ.ρ (W.inclusion F K h)).restrict (hℓ h)
  map_one' := LinearMap.ext fun v ↦ Subtype.ext (by
    change τ.ρ (W.inclusion F K 1) v = v
    rw [map_one, map_one, one_apply_eq_self])
  map_mul' a b := LinearMap.ext fun v ↦ Subtype.ext (by
    change τ.ρ (W.inclusion F K (a * b)) v =
      τ.ρ (W.inclusion F K a) (τ.ρ (W.inclusion F K b) v)
    rw [map_mul, map_mul, mul_apply_eq_comp])

variable {τ : WeilRep W F}

/-- **Induction from a character.** If wild inertia acts on the irreducible Weil representation
`τ` through a commutative group, then `τ ≅ Ind_{K/F} χ` for an extension `K/F` of degree
`dim τ` and a smooth character `χ` of `K^×`; if wild inertia acts trivially, `K/F` is
unramified (proof of Lemma 2.5). -/
theorem exists_iso_induce_of_commute (hτ : IsIrreducible τ)
    (hwild : ∀ a ∈ wildInertia W F, ∀ b ∈ wildInertia W F, τ.ρ a * τ.ρ b = τ.ρ b * τ.ρ a) :
    ∃ (K : LocalField.{u}) (_ : Algebra F K) (_ : ValuativeExtension F K)
      (_ : FiniteDimensional F K) (_ : Algebra.IsSeparable F K) (χ : Kˣ →* ℂˣ),
      Module.finrank F K = repDim τ ∧ IsSmooth χ ∧
      Nonempty (τ ≅ induce W F K (characterRep C χ)) ∧
      ((∀ a ∈ wildInertia W F, τ.ρ a = 1) → ramificationIdx F K = 1) := by
  have hfd := hτ.1.1
  obtain ⟨H, ℓ, hidx, hker, hℓ1, hℓH, hunr⟩ := exists_line_of_commute hτ hwild
  have hk0 : repDim τ ≠ 0 := by
    have := hτ.2.1
    exact Module.finrank_pos.ne'
  haveI : H.FiniteIndex := ⟨by rw [hidx]; exact hk0⟩
  have hopen : IsOpen ((W.upper F 0).subtype ⁻¹' (H : Set (W.group F))) :=
    Subgroup.isOpen_mono (H₂ := H.comap (W.upper F 0).subtype) (fun x hx ↦ hker _ hx) hτ.1.2
  obtain ⟨K, _, _, _, _, s, hs⟩ := exists_localField_range_conj H hopen
  set ℓ' := ℓ.map (τ.ρ s) with hℓ'_def
  have hℓ' : ∀ h : W.group K, ∀ v ∈ ℓ', τ.ρ (W.inclusion F K h) v ∈ ℓ' := by
    rintro h _ ⟨v, hv, rfl⟩
    have hmem := (hs (W.inclusion F K h)).1 ⟨h, rfl⟩
    refine ⟨τ.ρ (s⁻¹ * W.inclusion F K h * s) v, hℓH _ hmem v hv, ?_⟩
    change (τ.ρ s * τ.ρ (s⁻¹ * W.inclusion F K h * s)) v = (τ.ρ (W.inclusion F K h) * τ.ρ s) v
    rw [← map_mul, ← map_mul, show s * (s⁻¹ * W.inclusion F K h * s) = W.inclusion F K h * s by
      group]
  let σ1 := subRep W τ ℓ' hℓ'
  let ρK : WeilRep W K := Rep.of σ1
  have hdim1 : repDim ρK = 1 := by
    change Module.finrank ℂ ℓ' = 1
    rw [← hℓ1]
    exact (Submodule.equivMapOfInjective _ (Clifford.injective_apply τ.ρ s) ℓ).finrank_eq.symm
  have hWK : IsWeilRep ρK := by
    refine ⟨inferInstanceAs (FiniteDimensional ℂ ℓ'), ?_⟩
    let j : W.upper K 0 → W.upper F 0 :=
      fun x ↦ ⟨W.inclusion F K x, inclusion_mem_upper_zero C x.2⟩
    have hj : Continuous j :=
      ((continuous_inclusion (W := W) (F := F) (K := K)).comp continuous_subtype_val).subtype_mk _
    have h1 : IsOpen (((τ.ρ.comp (W.inclusion F K)).comp (W.upper K 0).subtype).ker :
        Set (W.upper K 0)) := hτ.1.2.preimage hj
    refine Subgroup.isOpen_mono (fun x hx ↦ ?_) h1
    have hx' : τ.ρ (W.inclusion F K x) = 1 := hx
    rw [MonoidHom.mem_ker]
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    change τ.ρ (W.inclusion F K x) v = v
    rw [hx', one_apply_eq_self]
  obtain ⟨χ, hχ, ⟨eχ⟩⟩ := exists_iso_characterRep C hWK hdim1
  -- Frobenius reciprocity
  have hf : ∀ (g : W.group K) (a : ℓ'),
      ℓ'.subtype (σ1 g a) = τ.ρ (W.inclusion F K g) (ℓ'.subtype a) := fun _ _ ↦ rfl
  let L := Induction.indLift (W.inclusion F K) σ1 τ.ρ ℓ'.subtype hf
  have hLind (h : W.group F) (x : Representation.IndV (W.inclusion F K) σ1) :
      L (Representation.ind (W.inclusion F K) σ1 h x) = τ.ρ h (L x) :=
    Induction.indLift_ind _ _ _ _ _ h x
  have hsurj : Function.Surjective L := by
    refine LinearMap.range_eq_top.1 ?_
    rcases hτ.isIrr.irr (LinearMap.range L) le_top (fun g _ hx ↦ by
      obtain ⟨x, rfl⟩ := hx
      exact ⟨_, hLind g x⟩) with h | h
    · exfalso
      have hpos : 0 < Module.finrank ℂ ℓ' := by
        have : Module.finrank ℂ ℓ' = 1 := hdim1
        omega
      obtain ⟨x, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
      have hmem : L (Representation.IndV.mk _ σ1 1 x) ∈ LinearMap.range L := ⟨_, rfl⟩
      rw [h, Submodule.mem_bot] at hmem
      have hL : L (Representation.IndV.mk _ σ1 1 x) = (x : τ.V) := by
        change Induction.indLift (W.inclusion F K) σ1 τ.ρ ℓ'.subtype hf _ = _
        rw [Induction.indLift_mk, inv_one, map_one, one_apply_eq_self]
        rfl
      exact hx0 (Subtype.ext (hL.symm.trans hmem))
    · exact h
  have hrange : (W.inclusion F K).range = H.map (MulAut.conj s).toMonoidHom := by
    ext g
    rw [hs, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  have hdeg : Module.finrank F K = repDim τ := by
    rw [← W.inclusionIndex, hrange, Subgroup.index_map_of_bijective (MulAut.conj s).bijective,
      hidx]
  haveI := Induction.finite_indV (W.inclusionInjective F K) σ1
  have hfin : Module.finrank ℂ (Representation.IndV (W.inclusion F K) σ1) = Module.finrank ℂ τ.V := by
    rw [Induction.finrank_indV (W.inclusionInjective F K) σ1, W.inclusionIndex, hdeg]
    change repDim τ * repDim ρK = repDim τ
    rw [hdim1, mul_one]
  have hbij : Function.Bijective L :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hsurj, hsurj⟩
  let eRep : Representation.Equiv (Representation.ind (W.inclusion F K) σ1) τ.ρ :=
    Representation.Equiv.mk (LinearEquiv.ofBijective L hbij) fun h ↦ LinearMap.ext fun x ↦
      hLind h x
  have iso1 : induce W F K ρK ≅ τ := Rep.mkIso eRep
  have iso2 : induce W F K ρK ≅ induce W F K (characterRep C χ) :=
    (Rep.indFunctor ℂ (W.inclusion F K)).mapIso eχ
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, χ, hdeg, hχ,
    ⟨iso1.symm ≪≫ iso2⟩, fun htriv ↦ ?_⟩
  have hI : W.upper F 0 ≤ (W.inclusion F K).range := fun g hg ↦ by
    refine (hs g).2 (hunr htriv ?_)
    have := (W.upperNormal F 0 le_rfl).conj_mem g hg s⁻¹
    rwa [inv_inv] at this
  rw [← W.inertiaIndex F K, Subgroup.subgroupOf_eq_top.2 hI, Subgroup.index_top]

/-- **Tame probes** (Lemma 2.5(i)). An irreducible Weil representation `τ` of dimension
`k < p` is induced from a smooth character `χ` of `K^×`, for a tame extension `K/F` of
degree `k`. -/
theorem tame_probe {τ : WeilRep W F} (hτ : IsIrreducible τ) (hp : repDim τ < ringChar 𝓀[F]) :
    ∃ (K : LocalField.{u}) (_ : Algebra F K) (_ : ValuativeExtension F K)
      (_ : FiniteDimensional F K) (_ : Algebra.IsSeparable F K) (χ : Kˣ →* ℂˣ),
      Module.finrank F K = repDim τ ∧ IsTame F K ∧ IsSmooth χ ∧
      Nonempty (τ ≅ induce W F K (characterRep C χ)) := by
  obtain ⟨K, _, _, _, _, χ, hdeg, hχ, hiso, -⟩ := exists_iso_induce_of_commute C hτ
    fun a ha b hb ↦ wildInertia_commute hτ.1 hp ha hb
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, χ, hdeg, fun hdvd ↦ ?_,
    hχ, hiso⟩
  have h1 := Nat.le_of_dvd (ramificationIdx_pos F K) hdvd
  have h2 := ramificationIdx_le_finrank_of_valuativeExtension (F := F) (K := K)
  omega

/-- **Tame probes in depth zero** (Lemma 2.5(ii)). An irreducible Weil representation `τ` of
depth zero, of any dimension `k`, is induced from a smooth character `χ` of `K^×` with
`a(χ) ≤ 1`, for the unramified extension `K/F` of degree `k`. -/
theorem tame_probe_of_repDepth_eq_zero {τ : WeilRep W F} (hτ : IsIrreducible τ)
    (h0 : repDepth τ = 0) :
    ∃ (K : LocalField.{u}) (_ : Algebra F K) (_ : ValuativeExtension F K)
      (_ : FiniteDimensional F K) (_ : Algebra.IsSeparable F K) (χ : Kˣ →* ℂˣ),
      Module.finrank F K = repDim τ ∧ ramificationIdx F K = 1 ∧ IsSmooth χ ∧
      conductorExponent χ ≤ 1 ∧ Nonempty (τ ≅ induce W F K (characterRep C χ)) := by
  have htriv (a : W.group F) (ha : a ∈ wildInertia W F) : τ.ρ a = 1 :=
    wildInertia_eq_one hτ.1 h0 ha
  obtain ⟨K, _, _, _, _, χ, hdeg, hχ, ⟨e⟩, hunr⟩ := exists_iso_induce_of_commute C hτ
    fun a ha b hb ↦ by rw [htriv a ha, htriv b hb]
  have he := hunr htriv
  have htame : IsTame F K := fun hdvd ↦ by
    rw [he] at hdvd
    exact (CharP.char_is_prime 𝓀[F] _).one_lt.ne' (Nat.dvd_one.1 hdvd)
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, χ, hdeg, he, hχ, ?_, ⟨e⟩⟩
  rw [repDepth_eq_of_iso e, repDepth_induce_of_isTame htame, repDepth_characterRep hχ, he,
    Nat.cast_one, div_one] at h0
  have hd : depth χ = 0 := by exact_mod_cast h0
  unfold depth at hd
  omega

include C in
/-- **Depth bound** (Lemma 2.5(iii) for `dim τ < p`). An irreducible Weil representation `τ`
of dimension `k < p` and positive depth has depth at least `1/k`. -/
theorem one_div_le_repDepth {τ : WeilRep W F} (hτ : IsIrreducible τ)
    (hp : repDim τ < ringChar 𝓀[F]) (hpos : 0 < repDepth τ) :
    1 / (repDim τ : ℝ) ≤ repDepth τ := by
  obtain ⟨K, _, _, _, _, χ, hdeg, htame, hχ, ⟨e⟩⟩ := tame_probe C hτ hp
  rw [repDepth_eq_of_iso e, repDepth_induce_of_isTame htame, repDepth_characterRep hχ] at hpos ⊢
  have he0 : (0 : ℝ) < ramificationIdx F K := by exact_mod_cast ramificationIdx_pos F K
  have hek : (ramificationIdx F K : ℝ) ≤ repDim τ := by
    rw [← hdeg]
    exact_mod_cast ramificationIdx_le_finrank_of_valuativeExtension (F := F) (K := K)
  have hd : (1 : ℝ) ≤ depth χ := by
    have : (0 : ℝ) < depth χ := by
      by_contra hc
      have : (depth χ : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
      rw [this, zero_div] at hpos
      exact lt_irrefl _ hpos
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast this.ne')
  calc 1 / (repDim τ : ℝ) ≤ 1 / (ramificationIdx F K : ℝ) :=
        one_div_le_one_div_of_le he0 hek
    _ ≤ depth χ / ramificationIdx F K := div_le_div_of_nonneg_right hd he0.le

end Induced

end WeilConverse.Shared
