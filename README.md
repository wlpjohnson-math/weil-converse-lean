# weil-converse-lean

A Lean 4 + Mathlib formalization of Galois-side local converse theorems, at present those of the
depth-bounded paper, *Depth-bounded converse theorems fail up to rank `n − 2`*
([hexagon:2612.12944](https://hexagonmath.org/2612.12944)). The statements are about representations of the Weil group and are free of
the local Langlands correspondence.

## Status

The depth-bounded paper is formalized: there is no `sorry`, and every theorem of `Spec.lean` has
an axiom guard expecting only `propext`, `Classical.choice` and `Quot.sound`.

## Layout

| Path | Contents |
|---|---|
| `WeilConverse/Shared/` | Shared library |
| `WeilConverse/DepthBounded/` | The depth-bounded paper |
| `WeilConverse/Spec.lean` | Frozen audit file |
| `WeilConverse/Tests.lean` | Sanity tests |
| `docs/PaperCorrespondence.md` | Correspondence with the papers |
| `docs/Auditing.md` | What a build certifies, trusted base, reproducibility |
| `palomar/` | Entries for the Palomar registry, one Lean project per entry |

## Dependency chain

This repository depends on Mathlib and on one upstream repository:

1. local-constants-lean (`LocalConstants`): local fields, characters and Tate's local constants
2. **weil-converse-lean** (`WeilConverse`), this repository; depends on `LocalConstants`

No module uses the local Langlands correspondence.

## Building

The project uses Lean `v4.37.1` (see `lean-toolchain`) and Mathlib `v4.37.1` (pinned in
`lake-manifest.json`). During development the upstream repository is a path dependency, so
clone it as a sibling directory, `../local-constants-lean`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

The CI workflow clones the upstream repository next to this one before building.

## Conventions

- **Namespaces.** Every declaration lives under the root namespace `WeilConverse`.
- **Style.** Mathlib naming and style.
- **Assumption packages** are structures passed as arguments to the theorems that use them. They
  are never declared with `axiom`.
- **`Spec.lean`** is the frozen audit file: it restates the approved statements and guards the
  definitions and axioms they use. See [docs/Auditing.md](docs/Auditing.md).

## Palomar

The directory [`palomar/`](palomar) holds the entries for the
[Palomar](https://palomar-registry.org/) registry. Each entry is its own Lean project
(`palomar/<entry>/`, with `lakefile.lean`, `lake-manifest.json`, `comparator.json`,
`formalization.yaml`, `Challenge.lean` and `Solution.lean`) that requires this library by the path
`../..`:

- [`palomar/ls-rank/`](palomar/ls-rank): Theorem A and Corollary B;
- [`palomar/ls-sharp/`](palomar/ls-sharp): Theorems C and D, Corollary 5.1 and the independence of
  `LS n F` from the additive character (Proposition 2.12).

`Challenge.lean` imports only Mathlib and states the results with its own copies of the
definitions; the hypothesis packages are explicit arguments of the theorems. `Solution.lean` is
generated from it and proves each statement from this library. See
[Palomar entries](docs/Auditing.md#palomar-entries).

## License

Released under the Apache 2.0 license; see [`LICENSE`](LICENSE).
