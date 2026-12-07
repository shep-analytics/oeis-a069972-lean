# A Lean 4 proof of Arndt's generating function for OEIS A069972

This repository contains a machine-checked proof, in Lean 4 with Mathlib, of
Joerg Arndt's 2011 generating-function formula for
[OEIS A069972](https://oeis.org/A069972), the sum of those `d` for which both
`d` and `d+1` divide `2n`.

**This is an easy reindexing, not a research result.** The same
characterization and the unweighted generating function already appear,
not marked as conjectured, in the cross-reference
[A007862](https://oeis.org/A007862). The value of the formalization is that
the A069972 formula is still marked `(conjectured)` in the OEIS entry.

**The identity.** Let

```text
a(n) = Sum_{d | 2n, d+1 | 2n} d.
```

Then, for every `n ≥ 1`, `a(n)` is the coefficient of `x^n` in

```text
Sum_{k ≥ 1} k * x^(k(k+1)/2) / (1 - x^(k(k+1)/2)).
```

The Lean statement is `OEIS69972.main` in `Proof.lean`, using the definition
of `a` in `Statement.lean`. It is written coefficientwise: for every `N` and
every `n` with `1 ≤ n ≤ N`, the coefficient of `x^n` in the truncation of
the series to `k ≤ N` equals `a(n)`. That is exactly the full generating
function identity, because the term for `k` only involves exponents
`≥ k(k+1)/2`.

**The argument.** Write `T(k) = k(k+1)/2` for the `k`-th triangular number.
The geometric series `x^{T(k)}/(1-x^{T(k)})` contributes `k` to the
coefficient of `x^n` precisely when `T(k)` divides `n`. Because `k` and
`k+1` are coprime,

```text
T(k) | n  ⟺  k(k+1) | 2n  ⟺  (k | 2n and k+1 | 2n).
```

Summing those `k` is the definition of `a(n)`.

**What this does and does not claim.** Arndt recorded the formula as
conjectured on January 30, 2011, and OEIS still marks it that way. I have
not found a published paper proof of this exact weighted series. The
unweighted sequence A007862 already has:

- the comment that `a(n)` is the number of divisors `d` of `2n` such that
  `d+1` also divides `2n` (Michel Marcus, 2015), and the formula
  `a(n) = Sum_{d|2n, d+1|2n} 1`;
- the generating function `Sum_{k≥1} x^{T(k)}/(1-x^{T(k)})` (Jon Perry,
  July 3, 2004), not marked as conjectured.

The A069972 identity is the same argument with the extra weight `k`. This
formalization should be presented as a machine-checked closing of a stale
OEIS label, built from that known characterization, not as new mathematics.

A previous Lean statement of this problem, on Left to Solve
(`statements/oeis-a069972.lean`), defines the right-hand side as an
already-expanded triangular-divisor sum rather than as the literal series
above. A proof of that official statement was merged as
[PR #24845](https://github.com/lefttosolve2/open-math-agents/pull/24845)
and later labelled a proof of a mis-stated version. The contribution here is
a public, buildable project whose statement writes Arndt's series as it
appears in the OEIS entry.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (Lean 4), about 10 GB
of disk for Mathlib, and a network connection for the first Mathlib cache
download.

```bash
lake exe cache get && lake build
```

This version of Lake (`v4.36.0-rc1`) has no `-j` flag. To limit CPU on a
shared machine, run `nice -n 15 env LEAN_NUM_THREADS=2 lake build`. The first
`import` may take a minute; after that the proof itself compiles quickly. A
warning about adding `module` to the start of the file is harmless and can
be ignored.

This project is pinned to Lean `v4.36.0-rc1` (`lean-toolchain`) and to Mathlib
commit `625d8914199bc567cca9b91f90e8e5afafa5ae51` (the `v4.36.0-rc1` tag),
recorded in `lakefile.toml` and `lake-manifest.json`.

The kernel should accept the proof with no `sorry`, no `admit`, no
`native_decide`, and no axioms beyond the standard ones:

```text
'OEIS69972.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The build prints that axiom list (`#print axioms OEIS69972.main` in
`Proof.lean`). You can also run:

```bash
lake env lean Proof.lean
```

## Layout

- `Statement.lean` — the definition of `a(n)`.
- `Proof.lean` — the proof of `OEIS69972.main`. This is the formalization
  written by Claude Code, chosen as the primary file.
- `alternatives/codex/FULL_PROOF.lean` — a second formalization, which also
  compiles and proves the same identity (as `full_result`).
- `lefttosolve/statements-oeis-a069972.lean` — a proposed replacement for
  Left to Solve's official statement, using the definitions above.

## Credit

The generating function was conjectured by Joerg Arndt (2011). The
unweighted characterization and generating function already appear in
A007862 (Jon Perry, 2004; Michel Marcus, 2015). This Lean formalization is
by Alexander Sheppert with AI assistance (Claude Code, Codex),
machine-checked in Lean 4 + Mathlib. An Auditor review on December 6, 2026
confirmed that the statement is faithful to the OEIS formula.

## License

This project is licensed under the Apache License 2.0, the same license as
Mathlib. See `LICENSE`.
