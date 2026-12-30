# Correspondence with the papers

This document compares the Lean formalization with the papers, result by result. For the landing
page, see the [README](../README.md); for `Spec.lean` and the trusted base, see
[Auditing.md](Auditing.md).

- [How to read this document](#how-to-read-this-document)
- [Summary tables](#summary-tables)
- [Assumption packages](#assumption-packages)
- [Result-by-result notes](#result-by-result-notes)
- [Results in Lean that are not results of the papers](#results-in-lean-that-are-not-results-of-the-papers)
- [Conventions](#conventions)
- [Terminology](#terminology)

## How to read this document

Each paper result is identified by its name, its LaTeX label and its number in a stated draft.
Status:

- **Formalized**: a Lean theorem is the paper's statement, after the translation described in
  [Conventions](#conventions).
- **Formalized, more general**: the Lean theorem assumes less or proves more, and implies the
  paper's statement; the status says how.
- **Formalized via a bridge**: the Lean theorem uses another normalization or formulation, and a named
  lemma connects it with the paper's statement.
- **Absorbed**: a step of a proof with no separate Lean statement; the theorems that take over its
  role are named.
- **Partial**: Lean proves part of the statement, or a weaker statement.
- **Assumed**: the statement is a field of an assumption package.
- **Statement only**: the Lean statement exists and its proof is still `sorry`.
- **Not formalized**: nothing in the repository states it; the reason is given.

Every definition and every result a reader takes away (main theorems, corollaries, results cited by
another paper, lemmas of independent interest) has its own Lean statement. Proofs need not follow
the paper: steps used only inside one proof may be restructured, and are then marked Absorbed.

## Summary tables

### Dimension two

To be completed.

### Dimension three

To be completed.

### Odd prime dimension

To be completed.

### Essentially tame

To be completed.

### Depth-bounded

Paper: *The depth-bounded local converse problem: twists of bounded depth and dimension up to
`n − 2` do not suffice* (`depth_bounded.tex`, December 2026, 17 pages). Numbers are those of that
draft. Lean names are in `WeilConverse.DepthBounded` unless a different namespace is indicated.

#### Representation statements

| Paper | Label | Status | Lean |
|---|---|---|---|
| §1.2, twist equivalence and `LSₙ(F)` | | Formalized | `WeilConverse.Shared.TwistEquivalent`, `WeilConverse.Shared.DepthConverse`, `WeilConverse.Shared.LS` |
| Theorem A(ii), definition of twist-minimality | `thmRank` | Formalized | `WeilConverse.Shared.IsTwistMinimal` |
| Theorem A | `thmRank` | Formalized relative to the packages | `theorem_a` for any nontrivial continuous `ψ` as in §1.2. The pair is that of `exists_pair_of_three_le`; (iii) is `epsilon_tensor_eq_of_tame_twists`: a twist is induced from a tame extension (`tame_probe`), the compositum is `WeilConverse.Shared.exists_compositum`, and Lemma 2.8 (`induce_tensor_induce_iso`) with `prod_epsilon_induce_eq_of_prod_tateEpsilon_eq` compares the local constants |
| Corollary B | `corMult` | Formalized relative to the packages | `corollary_b` for any nontrivial continuous `ψ` as in §1.2, derived from `theorem_a`, `proposition_4_2` and `corollary_4_4` |
| Theorem C(i)–(ii) | `thmSharp` | Formalized relative to the packages | `theorem_c` for any nontrivial continuous `ψ` as in §1.2. The pairs are those of `lemma_3_2` for `n = 2`; epsilon factors of twists are computed by the projection formula `induce_tensor_characterRep` and (ε5) (`epsilon_induce_characterRep_eq`); (ii) uses that one-dimensional Weil representations are characters (`exists_iso_characterRep`) |
| Theorem D | `thmSep` | Formalized relative to the packages | `theorem_d`, derived from `proposition_4_3` and from `corollary_4_4`, which uses `proposition_4_2`. For the first assertion, `exists_isSeparatingTwist_of_ramificationIdx_eq` writes a tame totally ramified `K` as `F(ϖ_K)` with `ϖ_K^k = vϖ` and the leading element of `χ` as `wϖ_K⁻¹` |
| Proposition 2.10, first assertion | `prop:llc` | Formalized relative to the packages | `ls_iff_of_additive_character` uses `DeligneLanglands.additiveShift` through `twistEquivalent_mulShift_iff` |
| Construction 3.1(c), the induced pair | `con:B` | Formalized | The `let`-bound `R` and `R'` in `lemma_3_2` use `WeilConverse.Shared.induce` applied to `WeilConverse.Shared.characterRep` of `ξ` and `ξ * μ` from `IsConstruction` |
| Lemma 3.2(i)–(v) | `lem:Bbasic` | Formalized relative to the packages | `lemma_3_2`; irreducibility and non-isomorphism by Mackey's criterion (`isIrreducible_induce_of_comp_ne`, `not_iso_induce_of_ne_comp`), the determinant by the transfer formula (`repDet_induce_characterRep_eq`), the depth by `repDepth_induce_of_isTame` and `repDepth_tensor_of_ne`, the conductor by `IsConstruction.artinConductor_induce` |
| Proposition 3.4(i)–(iii) | `prop:bookkeeping` | Formalized relative to the packages | `proposition_3_4`; (i) by `induce_tensor_induce_iso`, (ii) by `IsConstruction.tateEpsilon_twistChar` and (ε2), (iii) by `repDirectSum_facts`, `epsilon_induce_characterRep_div_eq` and `IsConstruction.prod_tateEpsilon_div` |
| §4, the family `R_b` | `ss:C` | Formalized | `depthTwoMember` |
| Proposition 4.2(i)–(ii) | `prop:Cbasic` | Formalized relative to the packages | `proposition_4_2`. (i): the conductor is `artinConductor_depthTwoMember`; irreducibility and `R_b ≅ R_{b'} ↔ b = b'` by Mackey's criterion with the conjugacy criterion `galConj_eq_one_of_leading_two` (the conjugate of `t^{-2}` is `ζ^{-2}t^{-2}`, and `ζ^2 ≠ 1` for odd `n`) and `IsXib.eq_of_isXib`; the determinant by `IsXib.apply_algebraMap`; twist-minimality because `2/n` is not an integer. (ii): for irreducible `τ`, `twistEquivalent_depthTwoMember_irreducible` writes `τ = Ind_{K/F} χ` with `K/F` unramified (`tame_probe_of_repDepth_eq_zero`) and compares the summands of Lemma 2.8 (`epsilon_tensor_eq_of_induce`) by `tateEpsilon_xib_eq_xib_neg`; all depth-zero `τ` by `WeilConverse.Shared.twistEquivalent_of_irreducible_depth_zero` |
| Proposition 4.3(i)–(iii) | `prop:sepC` | Formalized relative to the packages | `proposition_4_3` includes the existence of twisting data for every pair of units, formalized as `exists_isSeparatingTwist` (`K = F[X]/(X^k − vϖ)` with a character of depth one and leading element `wϖ_K⁻¹`); the two assertions of (iii) on the residue quotients are formalized as `sepQuotient_separates`. (i)–(ii) are `proposition_4_3_part_one_of_probes_lt`, on the compositum `L = E(ϖ_K)` of `compositum`. Irreducibility (`isIrreducible_induce_of_probes`) is proved differently from the paper: instead of semisimplicity, an invariant subspace of minimal dimension has depth `1/k`, since `G_F^{1/k}` fixes no nonzero vector (`exists_upper_apply_ne`), which contradicts Lemma 2.4(iii) below dimension `k` |
| Corollary 4.4 | `cor:sepC` | Formalized relative to the packages | `corollary_4_4`, derived from `one_div_le_repDepth`, `proposition_4_3` and `proposition_4_2` |
| Corollary 5.1(i), including the final consequences | `cor:sharpD` | Formalized relative to the packages | `corollary_5_1_rank`, for any pair with the depth, agreement and separation clauses of `theorem_a`; the separating twist is `characterRep` of a smooth character (`isIrreducible_characterRep`, `repDepth_characterRep`) |
| Corollary 5.1(ii), including the final consequences | `cor:sharpD` | Formalized relative to the packages | `corollary_5_1_depth_two`, derived from `proposition_4_2` and `corollary_4_4` |

#### Preliminaries

| Paper | Label | Status | Lean |
|---|---|---|---|
| Proof of Lemma 2.1, different exponent of a tame extension | `lem:tracenorm` | Formalized | `WeilConverse.Shared.differentExponent_eq_ramificationIdx_sub_one` |
| Lemma 2.1, trace of fractional ideals | `lem:tracenorm` | Formalized | `LocalConstants.IsTame.map_trace_primeZPow` |
| Lemma 2.1, norm bounds | `lem:tracenorm`, `eq:tracenorm` | Formalized, more general | `LocalConstants.exists_norm_one_add_eq`, `LocalConstants.map_norm_unitFiltration_le` also apply to finite wild extensions |
| Weil group and upper filtration (§2.2) | `ss:depth` | Assumed | `WeilConverse.Shared.WeilGroupData` |
| Frobenius and reciprocity normalization (§2.2; Tate, (1.4.1)) | `ss:depth` | Assumed | `WeilConverse.Shared.WeilGroupData.frobeniusAction` fixes the arithmetic degree on the residue field of the algebraic closure |
| Weil-group inclusions in finite separable towers (§2.2 and proof of Lemma 2.8) | `ss:depth`, `lem:mackey` | Assumed | `WeilConverse.Shared.WeilGroupData.inclusionTower` gives compatibility up to conjugation by an element of the base Weil group |
| Finite quotients of tame inertia (§2.2 and proof of Lemma 2.4(i)) | `ss:depth`, `lem:probes` | Assumed | `WeilConverse.Shared.WeilGroupData.tameProcyclic` gives cyclic quotients of order prime to the residue characteristic |
| Conductor and depth (§2.2) | `ss:depth` | Formalized | `WeilConverse.Shared.artinConductor` and `WeilConverse.Shared.repDepth` for representations, `LocalConstants.conductorExponent` and `LocalConstants.depth` for characters |
| Restriction by norm | `C:norm` | Assumed | `WeilConverse.Shared.Reciprocity.norm` |
| Transfer, conjugation and the upper filtration under reciprocity | `C:ver`, `C:conj`, `C:upper` | Assumed | `WeilConverse.Shared.Reciprocity.transfer`, `conjugation`, `unitImage` and `upperImage` |
| Artin conductor under induction | `eq:condind` | Assumed | `WeilConverse.Shared.ArtinConductor.inductionFormula` |
| Artin conductor under direct sums (§2.2) | `ss:depth` | Formalized relative to the packages | `WeilConverse.Shared.ArtinConductor.additivity` uses the decreasing and cofinal upper filtration of `WeilGroupData` |
| Artin conductor on characters (§2.2) | `ss:depth`, `C:upper` | Formalized relative to the packages | `WeilConverse.Shared.ArtinConductor.character` uses `Reciprocity.unitImage` and `Reciprocity.upperImage` |
| Lemma 2.2 (D3), tame upper-filtration restriction | `lem:depth`, `D:res` | Assumed | `WeilConverse.Shared.WeilGroupData.upperTame` |
| Lemma 2.2 (D3), equality of wild inertia and depth under tame restriction | `lem:depth`, `D:res` | Not formalized | Both follow from `WeilConverse.Shared.WeilGroupData.upperTame`. The repository has no Lean statement for either consequence |
| Lemma 2.2, depth formulas for conductors and for twists | `lem:depth`, `D:cond`, `D:twist` | Not formalized | The definitions and assumptions provide the inputs for these formulas. The repository has no Lean statement for either formula |
| Depth under induction from a tame extension | `lem:inddepth` | Formalized relative to the packages | `WeilConverse.Shared.repDepth_induce_of_isTame` (`d(Ind_K^F ρ) = d(ρ)/e(K/F)`), through `WeilGroupData.upperTame` |
| Tame probes | `lem:probes` | Partial | (i) is `WeilConverse.Shared.tame_probe` and (ii) is `WeilConverse.Shared.tame_probe_of_repDepth_eq_zero`, formalized relative to the packages; (iii) is `WeilConverse.Shared.one_div_le_repDepth` for `dim τ < p`. The proof applies Clifford's theorem (`Clifford.clifford_step`) to wild inertia and to inertia in the stabilizer, using `WeilGroupData.wildProP` and `WeilGroupData.tameProcyclic`, and identifies the open subgroup with a Weil group by `WeilGroupData.subgroupCorrespondence` (`exists_iso_induce_of_commute`) |
| Level and leading elements (§2.3) | `ss:eps` | Formalized | `LocalConstants.HasLevel`, `LocalConstants.IsLeadingElement`, `LocalConstants.exists_isLeadingElement`, `LocalConstants.IsLeadingElement.normalizedValuation_eq`, `LocalConstants.IsLeadingElement.isLeadingElement_iff`, `LocalConstants.exists_character_of_isLeadingElement` |
| Isomorphism invariance of epsilon factors (§2.3) | | Formalized relative to the packages | `WeilConverse.Shared.DeligneLanglands.iso` uses `exactSequence` and the fact that epsilon factors take values in `ℂˣ` |
| Additivity of epsilon factors | `E:add` | Formalized relative to the packages | `WeilConverse.Shared.DeligneLanglands.additivity` uses `exactSequence` for the split sequence of a direct sum; `repDirectSum_facts` gives finite direct sums, together with the Artin conductor |
| Reduction to irreducible twists (proof of Proposition 4.2(ii)) | `E:add` | Formalized relative to the packages | `WeilConverse.Shared.twistEquivalent_of_irreducible_depth_le` and its case `twistEquivalent_of_irreducible_depth_zero`: induction on the dimension through a subrepresentation and its quotient, by `exactSequence` applied to `R ⊗ (0 → U → τ → τ/U → 0)` (`tensorLeftComplex_shortExact`). Subquotients of `τ` are Weil representations of depth at most `d(τ)` (`IsWeilRep.of_eq_one`, `repDepth_le_of_eq_one`) |
| Induction of epsilon factors (ε5) | `E:ind` | Not formalized | The formula follows from the assumed field `WeilConverse.Shared.DeligneLanglands.inductionDegreeZero` |
| Tate's formula | `E:tate` | Assumed | `WeilConverse.Shared.DeligneLanglands.tate` refers to `LocalConstants.tateEpsilon`, computed by `LocalConstants.tateEpsilon_eq_tateGaussSum` |
| Dependence on the complex parameter | `E:s`, `eq:sdep` | Assumed | `WeilConverse.Shared.DeligneLanglands.parameter` uses the level-one formula, with tame trace lift preserving the level by `LocalConstants.IsTame.hasLevel_traceLift` |
| Change of additive character | `E:psi` | Assumed | `WeilConverse.Shared.DeligneLanglands.additiveShift`. `LocalConstants.tateEpsilon_mulShift` gives the rank-one central-point identity |
| Deligne's formula | `prop:deligne` | Formalized, more general | `LocalConstants.tateEpsilon_eq_unitQuotientSum`, `LocalConstants.conductorExponent_mul_of_le_half`, `LocalConstants.IsLeadingElement.mul_of_le_half`, `LocalConstants.tateEpsilon_mul_of_le_half` work at any additive level |
| Leading elements under tame norms | `lem:pullback` | Formalized, more general | `LocalConstants.IsTame.depth_normPullback`, `LocalConstants.IsTame.isLeadingElement_normPullback`, `LocalConstants.normPullback_apply_eq_one` require no tameness assumption on a lower extension |
| Determinants of induced characters | `lem:det` | Formalized relative to the packages | `WeilConverse.Shared.repDet_induce_characterRep_apply` (`det Ind θ = indSign · θ|_{F^×}`) and `repDet_induce_characterRep_eq`, through `Reciprocity.transfer` and `Induction.transfer_eq_prod` |
| Mackey decomposition | `lem:mackey` | Formalized relative to the packages, for `Gal(E/F)` commutative | `WeilConverse.DepthBounded.induce_tensor_induce_iso`: `Ind_{E/F} ξ ⊗ Ind_{K/F} χ ≅ ⨁_{g ∈ Γ} Ind_{L/F} (ξ^g_L χ_L)`, through `inclusionTower`, `Reciprocity.norm`, `Reciprocity.conjugation` and the criterion `Induction.exists_equiv_directSum`. The image of `W_K` in `Gal(E/F)` is `galRestrict_inclusion`. Mackey's irreducibility and isomorphism criteria for induced characters: `WeilConverse.Shared.isIrreducible_induce_characterRep`, `not_iso_induce_characterRep`, and for Galois extensions `isIrreducible_induce_of_comp_ne`, `not_iso_induce_of_ne_comp` |
| Induced Weil representations | `ss:depth` | Formalized relative to the packages | `WeilConverse.Shared.isWeilRep_induce` (open kernel on inertia, through `Reciprocity.norm`, `inclusionCommutes` and `inclusionOpen`), `repDim_induce` (`dim = [K:F] dim ρ`) |
| Lemma 2.9, vanishing of the lower-rank tensor-product L-factor | `lem:Lfactor` | Not formalized | Used only for the translation to the automorphic side |
| Proof of Proposition 2.10, additive self-duality | `prop:llc` | Formalized | `WeilConverse.Shared.existsUnique_eq_mulShift_of_continuous` records the unique rescaling |
| Proposition 2.10, second assertion | `prop:llc` | Not formalized | The local Langlands dictionary belongs to the translation repository |

The finite core uses abstract valuations, finite fields and arithmetic. The character forms use
characters of `E^×`, `K^×` and `L^×`, where `L = EK`. Lemma 3.3 is formalized for abstract
valuations. The representation statements above give the corresponding Weil-group claims.

#### Finite core

| Paper | Label | Status | Lean |
|---|---|---|---|
| Unit filtration `U_E^m` (§2.1) | `ss:fields` | Formalized | `unitFiltration` (with `mem_unitFiltration_zero` and `mem_unitFiltration_of_pos`) |
| Lemma 3.3, `P ∈ F[X]` | `lem:normpoly` | Formalized | `normPoly`, `normPoly_mem_lifts` |
| Lemma 3.3, `P(c) ∈ c^k U_E^{n−k}` | `lem:normpoly` | Formalized | `aeval_normPoly_mem` |
| Lemma 3.3, steps of the proof | `lem:normpoly` | Formalized | `lt_addValuation_esymm`, `le_addValuation_mul_zpow`, `one_add_sum_mem_unitFiltration` |
| Lemma 4.1(i), finite part | `lem:xib` | Partial | `phi`, `traceChar`, `xi`; `pow_three_dvd_mul_sub`, `phi_add`, `xi_mul`, `xi_zero_zero` |
| Proposition 4.2(ii), symmetry of the quadratic sum | `prop:Cbasic` | Partial | `quadSum`, `quadSum_neg` |
| Proposition 4.3(i), `1/k = 2/(n−1) = n/(n−1) · 2/n` | `prop:sepC` | Partial | `one_div_half_eq` |
| Proposition 4.3(ii), Vieta identity and norms | `prop:sepC` | Partial | `prod_one_add_mul_aroots`, `norm_eq_neg_one_pow_mul`, `norm_one_add_mul`, `norm_leadingElement` |
| Proposition 4.3(iii), for the value in (ii) | `prop:sepC` | Partial | `sepQuotient`, `exists_sepQuotient_ne_one`, `sepQuotient_ne_one_of_prime_card` |
| Corollary B, arithmetic | `corMult` | Partial | `half_le_sub_two`, `mul_one_sub_inv_lt_one`, `mul_two_div_lt_one_div` |
| Theorem C(ii), choice of `M` | `thmSharp` | Partial | `exists_mul_sub_half_lt` |
| Corollary 4.4, arithmetic | `cor:sepC` | Partial | `two_div_sub_one_le_one_div`, `two_div_sub_one_lt_one_div`, `one_div_half_eq` |
| Corollary 5.1, arithmetic | `cor:sharpD` | Partial | `mul_sub_inv_lt_iff`, `mul_two_div_lt_iff`, `mul_div_mul_sub_one_le`, `le_mul_sub_inv_and_ceil_eq`, `two_div_sub_one_le_one_and_ceil_eq` |

Conventions of these statements:

- Valuations are additive (`AddValuation`), with values in `WithTop ℤ` on `F` and `E`, and in
  `WithTop ℚ` on the algebraically closed field `Ω` that stands for `F̄`. The value of `0` is `⊤`.
- "`v_F(b) > −M`" is the hypothesis that every conjugate `ι b` has valuation `> −M` in `Ω`. Over a
  local field all conjugates have the valuation `v_F(b)`.
- `c` is any element with `v_E(c) = −(nM − 1)`; the paper's `c = t^{−W}` is one.
- `ξ_{b,K}` is a function of the pair `(x̄, ȳ)` of residue classes. That `U_L^1/U_L^3` is the set of
  these pairs is not stated.
- Depths are real numbers given by formulas; dimensions and `M` are natural numbers.

#### Character forms

| Paper | Label | Status | Lean |
|---|---|---|---|
| Unit filtration, agreement with `LocalConstants` (§2.1) | `ss:fields` | Formalized | `unitFiltration_eq` |
| Residue character `λ` (§2.3) | | Formalized | `residueChar`, `residueChar_residue`, `residueChar_ne_one` |
| Assumptions of §3, `E = F(t)`, `t^n = ϖ` | | Formalized | `IsKummerSetup`, `exists_isKummerSetup`, `isKummerSetup_two` |
| Construction 3.1(a) | `con:B` | Formalized | `leadElt`, `IsXi`, `exists_isConstruction` |
| Construction 3.1(b) | `con:B` | Formalized | `IsMu`, `IsConstruction`, `existsUnique_isMu`, `IsConstruction.conductorExponent_mu` |
| Lemma 3.2(i) | `lem:Bbasic` | Formalized | `IsConstruction.conductorExponent_mul` |
| Lemma 3.2(ii), as Mackey's criterion for the characters | `lem:Bbasic` | Formalized | `galConj`, `IsConstruction.galConj_ne` |
| Lemma 3.2(iii), as equality on `F^×` | `lem:Bbasic` | Formalized | `IsConstruction.mul_apply_algebraMap` |
| Kummer multiplicative decomposition | `eq:Edecomp` | Formalized via a bridge | `LocalConstants.existsUnique_eq_zpow_mul_rootsOfUnity_mul`, `LocalConstants.card_residueField_eq_of_pow_eq_uniformizer`, `LocalConstants.map_algebraMap_unitFiltration_le` |
| Transport of leading elements | `eq:leadconj` | Formalized | `traceLift_algEquiv`, `isLeadingElement_galConj` |
| Proposition 3.4(i), Mackey character data | `prop:bookkeeping` | Partial | `interField`, `IsMackeyTransversal`, `twistChar`, `IsLeadingElementOrZero` |
| Proposition 3.4(ii) | `prop:bookkeeping` | Formalized | `IsConstruction.tateEpsilon_twistChar` |
| Proposition 3.4(iii) | `prop:bookkeeping` | Formalized | `IsConstruction.prod_tateEpsilon_div` |
| Theorem A(iii), `(n, M) ≠ (3, 1)` | `thmRank` | Formalized | `IsConstruction.prod_tateEpsilon_eq` |
| Theorem A(iv), `(n, M) ≠ (3, 1)` | `thmRank` | Formalized | `IsConstruction.tateEpsilon_div_of_depth_eq` |
| Theorem A(i),(iii),(iv), existence form, all `n ≥ 3`, `M ≥ 1` | `thmRank` | Formalized | `exists_pair_of_three_le` |
| Theorem C(i), agreement up to depth `M − 2` | `thmSharp` | Formalized | `IsConstruction.tateEpsilon_eq_of_depth_le` |
| Theorem C(i), separation at depth `M − 1` | `thmSharp` | Formalized | `IsConstruction.tateEpsilon_div_of_depth_eq_sub_one` |
| Theorem C(i), existence form | `thmSharp` | Formalized | `exists_pair_of_eq_two` |
| Lemma 4.1(i), unramified base change | `lem:xib` | Formalized via a bridge | `IsKummerSetup.baseChange`, `IsKummerSetup.exists_digits`, `IsXib.normPullback`, `xi_mul`, `xi_zero_zero` |
| Lemma 4.1(i) for `K = F`, and the character `ξ_b` of `E^×` | `lem:xib` | Formalized | `IsXib`, `existsUnique_isXib` |
| Lemma 4.1(ii) | `lem:xib` | Formalized | `IsXib.normPullback` |
| Lemma 4.1(iii) | `lem:xib` | Formalized | `IsXib.conductorExponent_normPullback` |
| Proposition 4.2(i), character properties | `prop:Cbasic` | Formalized | `IsXib.conductorExponent_base`, `IsXib.apply_algebraMap`, `IsXib.eq_of_isXib`, and the conjugacy criterion for odd `n`, `galConj_eq_one_of_leading_two` (through `IsKummerSetup.eq_one_of_leadElt_two`) |
| Proposition 4.2(ii), formula in the proof | `prop:Cbasic` | Formalized | `IsXib.tateEpsilon_normPullback` |
| Proposition 4.2(ii) | `prop:Cbasic` | Formalized | `tateEpsilon_xib_eq_xib_neg` |
| Proposition 4.3, the twisting data | `prop:sepC` | Formalized | `IsSeparatingTwist` |
| Proposition 4.3(ii) | `prop:sepC` | Formalized | `IsSeparatingTwist.tateEpsilon_div` |
| Proposition 4.3(iii), first assertion | `prop:sepC` | Formalized | `exists_forall_tateEpsilon_div_ne_one` |
| Proposition 4.3(iii), second assertion | `prop:sepC` | Formalized | `IsSeparatingTwist.tateEpsilon_div_ne_one_of_prime_card` |
| Theorem D, separating depth for Weil representations | `thmSep` | Partial | `IsSeparatingTwist.tateEpsilon_div`, `exists_forall_tateEpsilon_div_ne_one` and the arithmetic for Corollary 4.4 give the character quotient, its nontriviality and the depth bounds |

Conventions of these statements:

- `ε_L(θ)` is `tateEpsilon θ (traceLift L ψ)` of `LocalConstants`: Tate's constant at `s = 1/2`,
  defined by its Gauss-sum formula, for `ψ_L = ψ ∘ Tr_{L/F}`. The character `ψ` has level one.
- By Lemma 2.8 and inductivity, `ε(1/2, R' ⊗ τ, ψ) / ε(1/2, R ⊗ τ, ψ)` with `τ = Ind_{K/F} χ` is
  `∏_{g ∈ Γ} ε_L(θ'_g) / ε_L(θ_g)`. This translation is part of Proposition 3.4. Equality for all `s`, in
  the paper, is replaced by equality at `s = 1/2` and equality of conductor exponents, which are
  equivalent to it by equation (2.3).
- The depth `d(τ)` is replaced by `d(χ)/e(K/F)`, a rational number (Lemma 2.3). For characters
  `depth θ = a(θ) − 1` in `ℕ`, which is `0` if `a(θ) = 0`.
- The compositum `L` is a local field with embeddings of `E` and `K` over `F` whose images generate
  it. `E ∩ K` is taken in `L`, and `Γ` is a finite set of representatives of the cosets
  `g Gal(E/E ∩ K)`. The statements hold for every such `L` and `Γ`; that `L` exists is not stated.
- The Teichmüller group of `E` is the group of `(q_E − 1)`-th roots of unity.
- `p > n` and `μ_n ⊂ F` are part of `IsKummerSetup`. For `n = 2` they reduce to `p ≠ 2`.
- `ξ` is any character with the properties in Construction 3.1(a), and `a₀` any element with
  `λ(a₀) ≠ 1`.

The representation statements use the following conventions.

- `HasLevel ψ 1` says that `ψ` is trivial on `𝔭_F` and nontrivial on `𝒪_F`. Proposition 2.10
  instead allows any nontrivial continuous additive character.
- Weil representations have finite complex dimension and open kernel on inertia. Epsilon factors
  are units in `ℂ`. `TwistEquivalent` compares the epsilon functions at every complex parameter.
- `Reciprocity W geometric` uses Hausdorff abelianization. A uniformizer acts on the residue field
  of the algebraic closure by inverse `q`-power Frobenius for geometric reciprocity and by
  `q`-power Frobenius for arithmetic reciprocity, of degree `-1` and `1`, respectively.
- On (F^×), depth is the truncated natural subtraction `a(χ) − 1`. On representations of
  `W_F` depth is the nonnegative infimum of the upper-ramification cutoffs.

## Assumption packages

All representation statements take `WeilGroupData` and `Reciprocity`. All except Lemma 3.2
take `DeligneLanglands`. All except Proposition 2.10 and Corollary 5.1(i) take `ArtinConductor`.

## Result-by-result notes

To be completed.

## Results in Lean that are not results of the papers

To be completed.

## Conventions

To be completed.

## Terminology

To be completed.
