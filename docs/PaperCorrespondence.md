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
draft. Lean names are in the namespace `WeilConverse.DepthBounded`.

Two layers are stated. The *finite core* (first table) consists of the steps of the results below
that concern abstract valuations, finite fields or arithmetic. The *character forms* (second table)
are the results as statements about characters of `E^×`, `K^×` and `L^×`, `L = EK`, without
representations of the Weil group. No row is a full formalization of the named result, except that
Lemma 3.3 is stated in full for abstract valuations.

#### Finite core

| Paper | Label | Status | Lean |
|---|---|---|---|
| Unit filtration `U_E^m` (§2.1) | `ss:fields` | Definition | `unitFiltration` (with `mem_unitFiltration_zero`, `mem_unitFiltration_of_pos`, proved) |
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
| Residue character `λ` (§2.3) | | definition; `residueChar_residue` proved, `residueChar_ne_one` statement only | `residueChar`, `residueChar_residue`, `residueChar_ne_one` |
| Assumptions of §3, `E = F(t)`, `t^n = ϖ` | | definition; existence and the case `n = 2` statement only | `IsKummerSetup`, `exists_isKummerSetup`, `isKummerSetup_two` |
| Construction 3.1(a) | `con:B` | definition; existence statement only | `leadElt`, `IsXi`, `exists_isConstruction` |
| Construction 3.1(b) | `con:B` | definition; assertions statement only | `IsMu`, `IsConstruction`, `existsUnique_isMu`, `IsConstruction.conductorExponent_mu` |
| Lemma 3.2(i) | `lem:Bbasic` | statement only | `IsConstruction.conductorExponent_mul` |
| Lemma 3.2(ii), as Mackey's criterion for the characters | `lem:Bbasic` | statement only | `galConj`, `IsConstruction.galConj_ne` |
| Lemma 3.2(iii), as equality on `F^×` | `lem:Bbasic` | statement only | `IsConstruction.mul_apply_algebraMap` |
| `Γ`, `E ∩ K` (Lemma 2.8) and `θ_g` (Proposition 3.4(i)) | `lem:mackey`, `prop:bookkeeping` | definition | `interField`, `IsMackeyTransversal`, `twistChar`, `IsLeadingElementOrZero` |
| Proposition 3.4(ii) | `prop:bookkeeping` | statement only | `IsConstruction.tateEpsilon_twistChar` |
| Proposition 3.4(iii) | `prop:bookkeeping` | statement only | `IsConstruction.prod_tateEpsilon_div` |
| Theorem A(iii), `(n, M) ≠ (3, 1)` | `thmRank` | statement only | `IsConstruction.prod_tateEpsilon_eq` |
| Theorem A(iv), `(n, M) ≠ (3, 1)` | `thmRank` | statement only | `IsConstruction.tateEpsilon_div_of_depth_eq` |
| Theorem A(i),(iii),(iv), existence form, all `n ≥ 3`, `M ≥ 1` | `thmRank` | statement only | `exists_pair_of_three_le` |
| Theorem C(i), agreement up to depth `M − 2` | `thmSharp` | statement only | `IsConstruction.tateEpsilon_eq_of_depth_le` |
| Theorem C(i), separation at depth `M − 1` | `thmSharp` | statement only | `IsConstruction.tateEpsilon_div_of_depth_eq_sub_one` |
| Theorem C(i), existence form | `thmSharp` | statement only | `exists_pair_of_eq_two` |
| Lemma 4.1(i) for `K = F`, and the character `ξ_b` of `E^×` | `lem:xib` | definition; existence and uniqueness statement only | `IsXib`, `existsUnique_isXib` |
| Lemma 4.1(ii) | `lem:xib` | statement only | `IsXib.normPullback` |
| Lemma 4.1(iii) | `lem:xib` | statement only | `IsXib.conductorExponent_normPullback` |
| Proposition 4.2(ii), formula in the proof | `prop:Cbasic` | statement only | `IsXib.tateEpsilon_normPullback` |
| Proposition 4.2(ii) | `prop:Cbasic` | statement only | `tateEpsilon_xib_eq_xib_neg` |
| Proposition 4.3, the twisting data | `prop:sepC` | definition | `IsSeparatingTwist` |
| Proposition 4.3(ii) | `prop:sepC` | statement only | `IsSeparatingTwist.tateEpsilon_div` |
| Proposition 4.3(iii), first assertion | `prop:sepC` | statement only | `exists_forall_tateEpsilon_div_ne_one` |
| Proposition 4.3(iii), second assertion | `prop:sepC` | statement only | `IsSeparatingTwist.tateEpsilon_div_ne_one_of_prime_card` |

Conventions of these statements:

- `ε_L(θ)` is `tateEpsilon θ (traceLift L ψ)` of `LocalConstants`: Tate's constant at `s = 1/2`,
  defined by its Gauss-sum formula, for `ψ_L = ψ ∘ Tr_{L/F}`. The character `ψ` has level one.
- By Lemma 2.8 and inductivity, `ε(1/2, R' ⊗ τ, ψ) / ε(1/2, R ⊗ τ, ψ)` with `τ = Ind_{K/F} χ` is
  `∏_{g ∈ Γ} ε_L(θ'_g) / ε_L(θ_g)`. This translation is not formalized. Equality for all `s`, in
  the paper, is replaced by equality at `s = 1/2` and equality of conductor exponents, which are
  equivalent to it by equation (2.3).
- The depth `d(τ)` is replaced by `d(χ)/e(K/F)`, a rational number (Lemma 2.4(i)). For characters
  `depth θ = a(θ) − 1` in `ℕ`, which is `0` if `a(θ) = 0`.
- The compositum `L` is a local field with embeddings of `E` and `K` over `F` whose images generate
  it. `E ∩ K` is taken in `L`, and `Γ` is a finite set of representatives of the cosets
  `g Gal(E/E ∩ K)`. The statements hold for every such `L` and `Γ`; that `L` exists is not stated.
- The Teichmüller group of `E` is the group of `(q_E − 1)`-th roots of unity.
- `p > n` and `μ_n ⊂ F` are part of `IsKummerSetup`. For `n = 2` they reduce to `p ≠ 2`.
- `ξ` is any character with the properties in Construction 3.1(a), and `a₀` any element with
  `λ(a₀) ≠ 1`.

Not stated: Theorem A(ii) and Lemma 3.2(v) (twist-minimality), Lemma 3.2(iv), Proposition 3.4(i),
Proposition 4.2(i), Proposition 4.3(i) apart from its arithmetic, Theorem C(ii) apart from the choice
of `M`, and everything about representations.

## Assumption packages

To be completed: which packages each result depends on.

## Result-by-result notes

To be completed.

## Results in Lean that are not results of the papers

To be completed.

## Conventions

To be completed.

## Terminology

To be completed.
