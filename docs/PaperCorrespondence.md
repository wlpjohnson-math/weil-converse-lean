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

- **Formalized**: a Lean theorem implies the paper's statement, after the translation described
  in [Conventions](#conventions).
- **Partial**: Lean proves part of the statement, or a weaker statement.
- **Statement only**: the Lean statement exists and its proof is still `sorry`.
- **Not formalized**: nothing in the repository states it.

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

Only the finite core is stated: the steps of the results below that concern abstract valuations,
finite fields or arithmetic. No row is a full formalization of the named result, except that
Lemma 3.3 is stated in full for abstract valuations.

| Paper | Label | Status | Lean |
|---|---|---|---|
| Unit filtration `U_E^m` (§2.1) | `ss:fields` | Definition | `unitFiltration` (with `mem_unitFiltration_zero`, `mem_unitFiltration_of_pos`, proved) |
| Lemma 3.3, `P ∈ F[X]` | `lem:normpoly` | Statement only | `normPoly`, `normPoly_mem_lifts` |
| Lemma 3.3, `P(c) ∈ c^k U_E^{n−k}` | `lem:normpoly` | Statement only | `aeval_normPoly_mem` |
| Lemma 3.3, steps of the proof | `lem:normpoly` | Statement only | `lt_addValuation_esymm`, `le_addValuation_mul_zpow`, `one_add_sum_mem_unitFiltration` |
| Lemma 4.1(i), finite part | `lem:xib` | Statement only | `phi`, `traceChar`, `xi`; `pow_three_dvd_mul_sub`, `phi_add`, `xi_mul`, `xi_zero_zero` |
| Proposition 4.2(ii), symmetry of the quadratic sum | `prop:Cbasic` | Statement only | `quadSum`, `quadSum_neg` |
| Proposition 4.3(i), `1/k = 2/(n−1) = n/(n−1) · 2/n` | `prop:sepC` | Statement only | `one_div_half_eq` |
| Proposition 4.3(ii), Vieta identity and norms | `prop:sepC` | Statement only | `prod_one_add_mul_aroots`, `norm_eq_neg_one_pow_mul`, `norm_one_add_mul`, `norm_leadingElement` |
| Proposition 4.3(iii), for the value in (ii) | `prop:sepC` | Statement only | `sepQuotient`, `exists_sepQuotient_ne_one`, `sepQuotient_ne_one_of_prime_card` |
| Corollary B, arithmetic | `corMult` | Statement only | `half_le_sub_two`, `mul_one_sub_inv_lt_one`, `mul_two_div_lt_one_div` |
| Theorem C(ii), choice of `M` | `thmSharp` | Statement only | `exists_mul_sub_half_lt` |
| Corollary 4.4, arithmetic | `cor:sepC` | Statement only | `two_div_sub_one_le_one_div`, `two_div_sub_one_lt_one_div`, `one_div_half_eq` |
| Corollary 5.1, arithmetic | `cor:sharpD` | Statement only | `mul_sub_inv_lt_iff`, `mul_two_div_lt_iff`, `mul_div_mul_sub_one_le`, `le_mul_sub_inv_and_ceil_eq`, `two_div_sub_one_le_one_and_ceil_eq` |

Conventions of these statements:

- Valuations are additive (`AddValuation`), with values in `WithTop ℤ` on `F` and `E`, and in
  `WithTop ℚ` on the algebraically closed field `Ω` that stands for `F̄`. The value of `0` is `⊤`.
- "`v_F(b) > −M`" is the hypothesis that every conjugate `ι b` has valuation `> −M` in `Ω`. Over a
  local field all conjugates have the valuation `v_F(b)`.
- `c` is any element with `v_E(c) = −(nM − 1)`; the paper's `c = t^{−W}` is one.
- `ξ_{b,K}` is a function of the pair `(x̄, ȳ)` of residue classes. That `U_L^1/U_L^3` is the set of
  these pairs is not stated.
- Depths are real numbers given by formulas; dimensions and `M` are natural numbers.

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
