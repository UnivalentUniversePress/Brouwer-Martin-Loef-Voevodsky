# Brouwer, Martin-Löf, Voevodsky: Adventures in the Univalent Universe

*by Andor Penzes and Thorsten Altenkirch*

A book introducing Homotopy Type Theory in the style of *Gödel, Escher, Bach*. Its
chapters are ordered by h-level, from the contractible point (−2) up the infinite
tower of higher paths, and each one opens with a dialogue between Achilles and the
Tortoise.

Book page: <https://the-path-is-proof.com/>

## The book

The PDF (full colour, with the chapter art) is attached to each
[release](https://github.com/UnivalentUniversePress/Brouwer-Martin-Loef-Voevodsky/releases).
The newest one is always at:

<https://github.com/UnivalentUniversePress/Brouwer-Martin-Loef-Voevodsky/releases/latest/download/Brouwer-Martin-Loef-Voevodsky.pdf>

## Companion Agda code

Every theorem in the book is formalised in Cubical Agda, where univalence is a
theorem rather than an axiom. Each challenge in a chapter's dialogue has its own
file:

- `chapter<N>/Agda/Ch<N>/*.agda`: one file per challenge
- `chapter<N>/Agda/*.lagda.md`: the chapter's literate Agda narrative, which imports them all
- `foundation/BMV/`: the definitions the chapters build on, made from Agda's own
  primitives. No other library is needed.

All files use `{-# OPTIONS --cubical --safe #-}`: no postulates and no axioms.

To type-check everything (Agda 2.6.3):

```bash
bash check-agda.sh               # the foundation and every chapter
bash check-agda.sh chapter+6     # one chapter
```

The script runs Agda with an empty library list, so nothing installed in `~/.agda`
is used.

## Licence

The book is licensed under CC BY-NC-ND 4.0 (see [`LICENSE`](LICENSE)). Parts of
`foundation/` were extracted from the [agda/cubical](https://github.com/agda/cubical)
library and stay under its MIT licence (see [`foundation/LICENSE`](foundation/LICENSE)).
