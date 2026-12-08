# BMV foundation

The library under the book's Agda code. It starts from the primitives built
into the Agda compiler and proves everything else that the chapters need,
univalence included. It does not depend on any other Agda library.

- Built-ins used: `Agda.Primitive`, `Agda.Primitive.Cubical` and
  `Agda.Builtin.{Bool, Cubical.Glue, Cubical.HCompU, Cubical.Path, Cubical.Sub, FromNat,
  FromNeg, Nat, Sigma, Unit}`. No postulates; every module is checked with
  `--cubical --safe`.
- Start reading at `BMV/Core/Primitives.agda`, then `BMV/Foundations/Prelude.agda`.
- Contains what the chapters use and what those results depend on. If a new chapter needs more, add it here.
- Chapters reach it by relative path (`include: . ../../foundation` in each
  `veb.agda-lib`), so nothing has to be registered in `~/.agda`.
- Type-check everything with `bash check-agda.sh` from the repository root.

## Origin and licence

Most definitions and proofs were extracted from the
[agda/cubical](https://github.com/agda/cubical) library, v0.8 (commit
3291fc1d), keeping its names and module structure with `Cubical` replaced by
`BMV`. Some proofs were replaced, mainly to avoid its reflection tactics.
That library is MIT licensed; its notice is in [`LICENSE`](LICENSE).
