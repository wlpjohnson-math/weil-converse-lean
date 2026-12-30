# weil-converse-lean

A Lean 4 + Mathlib formalization of Galois-side local converse theorems: dimension two, dimension
three, odd prime dimension, the essentially tame case and the depth-bounded paper. The statements
are about representations of the Weil group and are free of the local Langlands correspondence.

## Status

Work in progress. For the depth-bounded paper: the finite core is proved; of the character forms, Construction 3.1, Lemma 3.2, Proposition 3.4(ii), Theorem A(iv) and Theorem C(i) are proved, and the rest are stated with proofs open. The other modules are placeholders.

## Layout

| Path | Contents |
|---|---|
| `WeilConverse/Shared/` | Shared library |
| `WeilConverse/DimTwo/` | Dimension two |
| `WeilConverse/DimThree/` | Dimension three |
| `WeilConverse/OddPrime/` | Odd prime dimension |
| `WeilConverse/EssentiallyTame/` | Essentially tame, with the residue-characteristic-two companion |
| `WeilConverse/DepthBounded/` | The depth-bounded paper |
| `WeilConverse/Spec.lean` | Frozen audit file |
| `WeilConverse/Tests.lean` | Sanity tests |
| `docs/PaperCorrespondence.md` | Correspondence with the papers |
| `docs/Auditing.md` | What a build certifies, trusted base, reproducibility |

## Dependency chain

This is the third of four repositories, each depending only on those before it:

1. local-constants-lean (`LocalConstants`)
2. gauss-sum-converse-lean (`GaussSumConverse`)
3. **weil-converse-lean** (`WeilConverse`), this repository; depends on `GaussSumConverse`, and
   through it on `LocalConstants`
4. weil-converse-gl-lean (`WeilConverseGL`)

This repository never imports the translation repository, so no Galois-side theorem can depend on
the local Langlands correspondence.

## Building

The project uses Lean `v4.37.1` (see `lean-toolchain`) and Mathlib `v4.37.1` (pinned in
`lake-manifest.json`). During development the upstream repositories are path dependencies, so
clone them as sibling directories, `../local-constants-lean` and `../gauss-sum-converse-lean`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

The CI workflow clones the upstream repositories next to this one before building.

## Conventions

- **Namespaces.** Every declaration lives under the root namespace `WeilConverse`.
- **Style.** Mathlib naming and style.
- **Assumption packages** are structures passed as arguments to the theorems that use them. They
  are never declared with `axiom`.
- **`Spec.lean`** is the frozen audit file: it restates the approved statements and guards the
  definitions and axioms they use. See [docs/Auditing.md](docs/Auditing.md).

## License

Released under the Apache 2.0 license; see [`LICENSE`](LICENSE).
