# Auditing and reproducibility

This document explains how the formalization was produced, what a successful build certifies,
what must be trusted, and how to reproduce and verify the build. For how the Lean statements
relate to the papers, see [PaperCorrespondence.md](PaperCorrespondence.md); for the landing page,
see the [README](../README.md).

- [What a successful build certifies](#what-a-successful-build-certifies)
- [How this formalization was produced](#how-this-formalization-was-produced)
- [The role of Spec.lean](#the-role-of-speclean)
- [What's trusted](#whats-trusted)
- [Signed commits](#signed-commits)
- [Reproducibility](#reproducibility)
- [Palomar entries](#palomar-entries)

## What a successful build certifies

[`WeilConverse/Spec.lean`](../WeilConverse/Spec.lean) is imported by the root module
`WeilConverse.lean`, so a successful `lake build` also checks everything in it. It checks the
definition guards, that every statement typechecks, and, through the enabled axiom guards, that
the proved theorems use only `propext`, `Classical.choice` and `Quot.sound`. Theorems whose guards
are still commented out have open proofs; `docs/PaperCorrespondence.md` lists which.

To be completed: the statements, definition guards and axiom guards that a build checks.

A build does **not** certify:

- that the Lean statements say what the papers say (see
  [PaperCorrespondence.md](PaperCorrespondence.md));
- that the assumption packages are true: a theorem that takes a package as an argument is proved
  only relative to it;
- that Mathlib's definitions mean what a reader expects.

## How this formalization was produced

To be completed.

## The role of Spec.lean

`Spec.lean` is the audit surface: it lets a reader check the statements without reading any proof.
It changes only at gates.

### Spec theorems

To be completed.

### Definition guards

To be completed.

### Axiom guards

To be completed.

### Non-vacuity examples

To be completed.

### What Spec.lean does not cover

To be completed.

## What's trusted

- Lean's kernel.
- Mathlib's definitions of the standard notions in the statements (to be listed).
- The definitions pinned in `Spec.lean`, including those from the upstream repositories (to be
  listed).
- For each conditional theorem, the assumption packages it takes (to be listed).

## Signed commits

The author's public SSH signing key is in [`allowed_signers`](../allowed_signers). To verify
signatures without changing your git configuration:

```sh
git -c gpg.ssh.allowedSignersFile=allowed_signers log --show-signature
```

To be completed: which commits and tags are signed.

A signature shows who created a commit and that it has not changed since. It does not certify
mathematical correctness or that statements match the papers.

## Reproducibility

**Versions.** Lean `v4.37.1` (`lean-toolchain`), installed automatically by `elan`. Mathlib
`v4.37.1`, pinned in `lake-manifest.json` to commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
`LocalConstants` is a path dependency during development, so its version is not yet pinned; to
be completed when it becomes a git dependency (a full commit SHA in `lake-manifest.json`).

**Build.**

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

**Continuous integration.** [`.github/workflows/lean_action_ci.yml`](../.github/workflows/lean_action_ci.yml)
runs `leanprover/lean-action` on every push and pull request, and on manual dispatch. It will only
work once the upstream repositories are published as git dependencies.

**Further checks.**

- No `sorry`: `grep -rnw sorry WeilConverse/` should find no occurrence.
- No project axioms: `grep -rnw axiom WeilConverse/` should find no declaration.
- Axioms of any declaration: put `import WeilConverse` and `#print axioms <name>` in a file
  outside the source tree and run `lake env lean <file>`.

**Sanity tests** are in [`WeilConverse/Tests.lean`](../WeilConverse/Tests.lean).

## Palomar entries

Each entry is a separate repository,
[ls-rank-lean](https://github.com/wlpjohnson-math/ls-rank-lean) and
[ls-sharp-lean](https://github.com/wlpjohnson-math/ls-sharp-lean), submitted to the registry with the
Comparator configuration `comparator.json` at its root. Its `lakefile.lean` requires this library
from git at a fixed commit, and it has its own `lean-toolchain` (the same as this repository's) and
`lake-manifest.json`.

- `Challenge.lean` imports only Mathlib. It copies the definitions it needs, under a fresh
  namespace (`LSRank`, `LSSharp`), with `sorry` proofs of the statements. The Weil group, local
  reciprocity, the local constants and the conductor formula are the structures `WeilGroupData`,
  `Reciprocity`, `DeligneLanglands` and `ArtinConductor`, passed as explicit arguments of the
  theorems; nothing is declared with `axiom`.
- `<Namespace>/Surface.lean` is generated from the Challenge by `scripts/make_surface.py`: its
  definition part, verbatim (in `ls-sharp`, with the supporting lemma
  `mem_maximalIdeal_iff_normalizedValuation` proved from Mathlib). It imports only Mathlib, so its
  definitions elaborate to the same terms as the Challenge's, including the auxiliary `_proof_n`
  constants. (Copying the definitions next to the library, or under the library's names, does not
  give identical terms: instance paths and the sharing of auxiliary proofs depend on the module
  layout.)
- `Solution.lean` is generated by `scripts/make_solution.py`. It copies the Challenge statements
  verbatim, proves each definition equal to the library's by `rfl`, maps each structure field by
  field to the library's (`toLib`), and proves each statement from the library theorem.
- `comparator.json` names the compared theorems; `definition_names` is empty and the permitted
  axioms are `propext`, `Quot.sound` and `Classical.choice`.

`python3 scripts/make_surface.py --check` and `python3 scripts/make_solution.py --check` (in the
entry's repository) fail if a generated file is out of date. To check an entry locally:
`lake exe cache get && lake build && lake comparator` in the entry's repository (the sandbox of
`lake comparator` needs `bubblewrap`, on Linux).
