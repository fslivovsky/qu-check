# qu-check

A checker for the QLRUP proofs written by the QBF solver
[miniQU](https://github.com/fslivovsky/miniQU) (`-proof=<file>`; the format is
described in [`doc/proof-format.md`](doc/proof-format.md)), implemented and
verified in Lean 4. Given a QCIR file and a proof, it establishes that the formula is true
(the proof derives the empty term) or false (the proof derives the empty
clause).

```lean
theorem Qlrup.check_true_sound  : check q feed fuel = some true  → q.True
theorem Qlrup.check_false_sound : check q feed fuel = some false → ¬ q.True
```

Here `q : Qcir` is the formula (`parseQcir «contents of the file»`), `q.True`
is its truth as a quantified Boolean formula over a circuit, and `feed` is
*any* source of proof steps. The proofs of the two theorems depend only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Setup

Requires [`elan`](https://github.com/leanprover/elan); `lake` fetches the
toolchain pinned in `lean-toolchain` and the dependencies on the first build.

```bash
git clone https://github.com/fslivovsky/qu-check.git
cd qu-check
lake build
```

The project has no dependencies besides Lean core. The QBF semantics and the
soundness of universal reduction are in `QbfLean/` (see below).

## Usage

There are two ways of checking a proof.

**As a program.** The executable runs the verified checking functions on the
steps of the proof as they are read from the file:

```bash
.lake/build/bin/qlrup-check [--stats] FORMULA.qcir PROOF
```

It prints `s VERIFIED TRUE`, `s VERIFIED FALSE`, or `s NOT VERIFIED: ...`, and
exits with code 0 if the proof was verified. Text and binary proofs are
distinguished automatically.

**As a Lean theorem.** The commands `qlrup_true` and `qlrup_false` run the
same check inside Lean and register the result as a theorem whose statement
contains the contents of the QCIR file:

```lean
import QlrupChecker.Command

qlrup_false php "php.qcir" "php.qlrup"
-- php : ¬ (Qlrup.parseQcir "#QCIR-G14\n...").True
#print axioms php
```

```bash
./qlrup-theorem.sh FORMULA.qcir PROOF [true|false]
```

does this for a pair of files and prints the axioms of the resulting theorem.
The proof is checked while it streams through an opaque constant, so it is
neither stored in the Lean environment nor held in memory as a whole; see
`QlrupChecker/Command.lean` for the design (which follows the streaming import
of [lrat-catcher](https://github.com/leansolving/lrat-catcher)) and for a
discussion of what is trusted.

### Large proofs

Most of the steps in a proof are usually not needed to derive the empty
constraint. `qlrup-trim` (`tools/qlrup-trim.cc`, plain C++, built by `make`
into `.lake/build/bin/`) removes them, and adds deletion steps so that the
checker only keeps the constraints that are still going to be used:

```bash
make
.lake/build/bin/qlrup-trim --binary --formula formula.qcir proof.qlrup trimmed.qlrup
./qlrup-theorem.sh formula.qcir trimmed.qlrup
```

`--formula` matters for proofs with lazy expansion: the trimmer then also
drops the copies that nothing it keeps depends on, which are most of them.
The memory used by the check is then bounded by a block of steps plus the
constraints that are alive at the same time.

## What is trusted

- For the theorems `check_true_sound` and `check_false_sound`: the Lean kernel.
- For the meaning of a result: the definitions in `QlrupChecker/Qcir.lean`
  (the QCIR parser, well-formedness, and semantics). This file is short and
  does not depend on the rest of the checker. It imports the definitions of
  quantifier prefixes and assignments from `QbfLean/Syntax.lean` and
  `QbfLean/Semantics.lean`.
- For a theorem produced by `qlrup_true` or `qlrup_false`: additionally the
  Lean compiler (one `native_decide` axiom), and the reader that turns the proof
  file into steps, to the extent discussed in `Command.lean`. The reader is not
  trusted to parse correctly, because the check is sound for every sequence of
  steps.
- For the output of the `qlrup-check` executable: the Lean compiler, and the
  loop in `Main.lean`, which applies the verified function `runBlock` to
  successive blocks of steps. This loop is not covered by a theorem.

The solver, the trimmer, and the computation of what each gate depends on
(`mkCones`) are not trusted.

## How it works

| File | |
|---|---|
| `QbfLean/CNF.lean` | CNF formulas with clauses as lists of literals (a copy of `Std.Sat.CNF` from Lean core before v4.36). |
| `QbfLean/Syntax.lean`, `QbfLean/Semantics.lean` | **Trusted** (the parts used by `Qcir.lean`). Quantifier prefixes, assignments, and the semantics of a prefix (`evalPrefix`). |
| `QbfLean/QRes.lean` | Q-resolution on CNF formulas; the checker uses its lemmas about clauses. |
| `Qcir.lean` | **Trusted.** Formulas, parser, semantics. |
| `Tseitin.lean` | The clauses that define the gates (`q.tseitin`), which hold under every assignment that gives each gate its value. |
| `Cone.lean` | For every gate, a bit mask of the variables its value depends on. The masks are computed by `mkCones` without proof; `conesOk` tests them, and `extend_congr_mask` proves that under a successful test the value of a gate only depends on the variables in its mask. |
| `Reduce.lean` | Universal reduction. A clause is read with every gate at its value, so it is a function of the assignment of the variables. `evalPrefixF_reduce`: if the formula with matrix `f` is true, `f` implies `ψ ∨ ℓ` for a literal `ℓ` of a universal variable `u`, and `ψ` depends neither on `u` nor on an existential variable quantified after `u`, then the formula with matrix `f ∧ ψ` is true. `reduceList` removes the universal literals of a clause that no existential variable or gate of the clause depends on. |
| `Derive.lean` | Resolution and universal reduction on sets of literals. |
| `Check.lean` | Checks for original clauses (a clause of the encoding, possibly with additional literals) and derived clauses (a chain of resolution steps on arbitrary pivots followed by reduction; if that fails, the chain is tried again with reduction after every step). Invariant: if `q` is true, then so is the formula with a matrix `f` that implies the matrix of `q` and all clauses derived so far, read with the gates at their values. |
| `AddGate.lean` | A formula with one more gate: its truth, the values of its gates and the masks are those of the formula before. |
| `Copy.lean` | A true formula stays true when its matrix is strengthened by "if the assignment holds then `y = b`" for one value `b`, if the assignment covers every universal variable before the existential variable `y`. |
| `Ghost.lean` | The formula of the checker has a gate without inputs for every copy of a variable; a *ghost* has other gates without inputs there. What the checker tests only depends on the inputs of the gates, so it holds for every ghost. |
| `Image.lean` | Gates under an assignment of variables. The *image* of a gate is a constant or a literal that has the value of the gate in every play in which the assignment holds (and that agrees with what is known of the copies of variables); it is computed by folding the images of the inputs, and a result with several inputs is looked up among the gates. Only the gates that are needed are visited. |
| `Inst.lean` | The instance of a clause under an assignment: the literals the assignment makes false and the images of the literals of the clause. It follows from the clause, and is then reduced as any clause. |
| `Run.lean` | The checker for a sequence of blocks of steps, and the main theorems. The steps of lazy expansion add gates, so the state holds the formula as it is now. The invariant (`InvW`): if the given formula is true, there are a ghost of that formula and a matrix `f` such that the formula with matrix `f` is true and `f` implies the matrix of the ghost, the clauses, and what the copies of variables stand for. Terms are checked as clauses of the *dual* formula (quantifiers swapped, output negated): a term of `q` is the negation of a clause of `q.dual`, and `q` is true iff `q.dual` is false (`Qcir.dual_true`). |
| `Reader.lean` | Reads steps from text and binary proof files. Not verified. |
| `tools/qlrup-trim.cc` | The proof trimmer: C++, not verified, not part of the Lean build (`make`). Its output is checked like any proof. |
| `Command.lean` | `qlrup_true` and `qlrup_false`. |

Resolution is allowed on universal pivots (and term resolution on existential
ones), so the proofs of the QU-resolution mode of miniQU can be checked as well
as those of the Q-resolution mode.

Reduction follows what a variable depends on, as the proof format defines it: a
gate variable depends on the variables in the cone of its gate and on what the
variables of its own quantifier in the cone depend on. Proofs written with
`--conedeps` reduce accordingly. A solver that places each gate variable in the
prefix after the cone of the gate and reduces by position removes fewer
literals, so its proofs are checked by the same rule.

## Lazy expansion

miniQU's lazy expansion (`--expand`, `--expanddual`) writes three more kinds
of steps (`doc/proof-format.md`, "Instantiation"): `e` sets an assignment of
variables, `x` declares a copy of a gate or of a variable under it, and `i`
gives a constraint under it.

- A copy of a gate is a new gate of the formula: the conjunction or
  disjunction of the images of the inputs of its base.
- A copy of an existential variable `y` is accepted if the assignment covers
  every universal variable before `y`. Then `y` has one value in all plays in
  which the assignment holds, a constant of the strategy
  (`Copy.lean`, `skolem_const`). The checker cannot know the constant; its
  formula has a gate without inputs in that place, and the invariant is about
  the formula with the right constants (`Ghost.lean`).
- An instance is the premise with every literal replaced by its image,
  together with the literals the assignment makes false, which reduction then
  removes.

Terms are the same in the dual formula. The literals of an `x` step are not
read: what a copy stands for follows from the current assignment.

Not supported: the two clauses of an extension step (`o` with a copy as the
gate, other than the clauses of the definition of a copy of a gate). Proofs
written with `--expandproof=0` or an `--expandmode` other than 0 use them and
are rejected.

## Restrictions

- Gates must be defined before they are used, and quantifiers must precede
  gate definitions. (miniQU itself accepts gates in any order.)
- Constraints must not contain complementary literals, so proofs with
  long-distance resolution (mode 2 of miniQU) cannot be checked.
- Memory use is roughly ten times the size of the QCIR file plus the
  constraints that are alive, so formulas of several hundred megabytes need
  many gigabytes.

## Tests

```bash
MINIQU_REPO=/path/to/miniQU ./test.sh 1 40
```

generates random instances with the scripts in the `tests` directory of a
miniQU checkout, runs miniQU (`$MINIQU`, by default
`$MINIQU_REPO/build/release/bin/miniQU`) with proof logging in several
configurations, and compares the result of the checker with the reference
checker `tests/qlrup_check.py` of miniQU, also on corrupted proofs. If the trimmer
has been built, every accepted proof is also trimmed and checked again.
