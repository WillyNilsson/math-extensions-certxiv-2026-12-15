# Fixed queries and single-entry systems in Lean

[Complete types, hashes and axiom lists](theorems.json) · [Local replay transcript](replay.txt) · [Source of the single-fold theorem](vendor/README.md)

Willy Nilsson directed this research. ChatGPT and Codex developed the mathematical arguments, Lean proofs and checks. This project has its own lockfile and registry. The root Extensions theorem count excludes it. The statements below use the prefix `FixedQuery` unless explicitly indicated. They cover specified claims from *Every fixed query is computable, but the theory needs two jumps* and the separate coefficient paper. They do not establish all the claims of the former article.

## What is now unconditional

| Statement | Start here | Scope |
| --- | --- | --- |
| Theorem 1.1(1), recursiveness | [Front.every_fixed_query](FixedQuery/FixedDecider.lean) | All bases at least two, every finite arity, every quantifier alternation. No separation, number-theory, automaton or oracle premise. |
| Theorem 1.1(2–3), Turing degrees | [Tarski.compiler_degree, positive_degree and truth_degree](FixedQuery/SentenceDegree.lean) | Same coded language in both directions, including compilers allowed to diverge outside the positive fragment. |
| Positive truth and table hardness | [Tarski.positive_complete and table_hardness](FixedQuery/SentenceComplete.lean) | Positive existential truth is complete for computably enumerable predicates. Every truth table on infinitude reduces to single formulas. |
| Corollary 8.2 and Proposition 8.3 | [AllTargets.uniform_long](FixedQuery/AllTargetMatrix.lean) and [Promise.halting](FixedQuery/Promise.lean) | The all-target result and the singleton hardness direction. |
| Two sorts of inputs | [Front.fixed_open](FixedQuery/FreeIndex.lean) | Natural values, indices and computable unary predicates on indices. The sorts communicate through the sequence terms. There is no operation converting an index to its ordinary numerical value. |
| Theorem 6.1 | [Wiring.marker](FixedQuery/Marker.lean) and [inverse](FixedQuery/Inverse.lean) | The actual templates, label and full raw solution. Input is encoded as a power. Every active coordinate has index at least its label and at most three times the anchor index. |
| Theorems 1.1(4), 8.1 | [Tape.arbitrary_cost and answer_iff](FixedQuery/TapeCost.lean) | Same pair of templates for every computable bound. One coefficient gives a computable query, an ordinary printer, a unique complete leading record for the correct answer at every input and the stated time and size lower bounds. |
| Selected-family degrees | [classification](FixedQuery/Classification.lean) | Two fixed arities chosen before the base. Compiling a cutoff, a winning bit or every field of the leading tuple has exactly second-jump degree. This includes the all-slot specialization used in Proposition 7.1. |
| Theorem 8.4 | [Wiring.realization](FixedQuery/Marker.lean), then [Numerical.Realization.sharp](FixedQuery/Numerical.lean) | Exact real minimax value of one half on the designated specialization for computable prefix schedules growing pointwise, with the specified partial-proposal convention and no labelled feedback. |
| Theorem 1.3 | [DriftSyntax.polynomial_multiplication](FixedQuery/DriftSyntax.lean) | Positive existential multiplication with the hypotheses on rational polynomials and integrality stated in the paper. The case $nB^n+n$ has a separate specialization. |
| Direct coefficient spectra | [Direct.uniform_spectrum, spectrum, labeled_spectrum, sparse_spectrum](FixedQuery/Spectrum.lean) | The input itself, including zero, is the varying entry. A common column count works across all sets and bases. The distinct sparse statement allows the column count to grow. |
| Full fibers and their counts | [Direct.uniform and the Family fields](FixedQuery/DirectMarker.lean), [Direct.finite_counts](FixedQuery/DirectCount.lean) | Computable labels and partial computable inverse. A single system per base can have positive finite strictly increasing counts eventually exceeding every total computable function. |

## Fixed formulas, from syntax to a recursive predicate

[EliminateSyntax](FixedQuery/EliminateSyntax.lean) defines the two-sorted syntax. Expressions use integer affine combinations, and value variables bound by a quantifier range over naturals. Write $x<y$ as the negation of $0\le x-y$, equality as both weak inequalities and universal quantifiers by negated existentials. The range constructor has the actual membership semantics. The endpoint applies to this syntax, without a textual parser.

[Eliminate](FixedQuery/Eliminate.lean) supplies a recursive syntax transformation and proves its semantics. The key [change of an affine test](FixedQuery/EliminateJump.lean) across one common modulus yields a bounded signed residual. [Substitution](FixedQuery/EliminateSubst.lean) checks divisibility and rescales all tests using a positive denominator. Fresh index variables cannot capture those of the original formula.

[Flatten](FixedQuery/Flatten.lean) separates the inputs from sequence terms. [SeparationPositive](FixedQuery/SeparationPositive.lean) splits rows recursively at empty blocks, testing the low sum when the high sum cancels. [Residue](FixedQuery/Residue.lean) handles every positive modulus. [ToPoints](FixedQuery/ToPoints.lean) puts the input part in block zero and chooses a stage for the entire formula. [IndexForm](FixedQuery/IndexForm.lean) supplies both kinds of atoms. [Local](FixedQuery/Local.lean) handles shared witnesses and mixed near and far literals under alternating quantifiers.

[SuffixWord](FixedQuery/SuffixWord.lean) uses a direct induction on position quantifiers. [SuffixEx](FixedQuery/SuffixEx.lean) maintains all states reached by placing the new mark exactly once before the cut and one state with no such mark. For a mark at or beyond the cut, [Reach](FixedQuery/Reach.lean) uses a finite monitor with an absorbing success state. A fixed table of merging runs in [Runs](FixedQuery/Runs.lean) gives computability of the output. Existence of this table for the fixed word is the nonuniform step. Earlier conditional statements about supplied automata are retained for other uses.

## Compiling a formula supplied as data

[Sentence](FixedQuery/Sentence.lean) encodes the addition graph, weak order, equality to a constant and membership, plus negation, conjunction and existential binding. The same semantics is used in both directions. Each input is a code for a stack of values with zero default. The first free variable is its head. Pairing a new value with the stack binds a variable. Every child has smaller code than its parent.

For a fixed code $z$, [finite choice](FixedQuery/TarskiFinite.lean) gives one ordinary program answering every code up to $z$ on every assignment. There need be no computable list of such programs. A candidate is correct precisely when it is total and its zero set is the domain of a [local semidecision procedure](FixedQuery/TarskiStep.lean). A negation requires a nonzero return, so silence does not count. The proof of [the equations](FixedQuery/TarskiUpper.lean) uses induction on the code. [Searching for such a candidate](FixedQuery/Tarski.lean) takes the second jump. After specialization, the ordinary program returned to the user needs no oracle.

For the converse, [positive code constructors](FixedQuery/SentenceExpress.lean) write the varying coefficient as repeated addition. [SentenceRows](FixedQuery/SentenceRows.lean) and [SentenceBind](FixedQuery/SentenceBind.lean) impose the collected rows and bind every column. [SentenceFamily](FixedQuery/SentenceFamily.lean) uses the domains of ordinary programs as the label sets. [SentenceExtract](FixedQuery/SentenceExtract.lean) only calls a promised compiler on positive formulas. See [the Turing degrees](FixedQuery/SentenceDegree.lean). The degree statement on arbitrary oracles is `Tarski.compiler_domains`. The output code convention uses zero for rejection, whereas the internal table uses zero for truth.

[Positive truth](FixedQuery/SentencePositive.lean) also has a uniform semidecider rejecting malformed syntax by nonacceptance. [SentenceComplete](FixedQuery/SentenceComplete.lean) proves many-one completeness for that grammar and a distinct lower bound for full truth. The [truth-table reduction](FixedQuery/SentenceTable.lean) converts a computable list of questions about infinite domains and a computable Boolean output rule into a single expression. Its truth is independent of the assignment. The reverse, nonadaptive upper reduction is still a written argument.

## Geometry of the marked entry

[Pivot](FixedQuery/Pivot.lean) is needed when collecting the earlier power-input equations. `OneRow` by itself permits an additive offset at the pivot. `Wiring.marker_exact` ties a new column to the old one and puts the varying term on the new column alone. The extra coordinate preserves the label, bounds and entire solution fiber via primitive recursive maps. The independent direct-coefficient construction has its own collected pivot in [DirectMarker](FixedQuery/DirectMarker.lean). The combined labeled theorem [Article](FixedQuery/Article.lean) is now included in the audited umbrella.

[AllTargets](FixedQuery/AllTargets.lean) arranges the alternating events. [AllTargetMatrix](FixedQuery/AllTargetMatrix.lean) proves the all-input witness bound with fixed dimensions at a given base. The same number fills two matrix positions. Only one right-hand side then varies. [Promise](FixedQuery/Promise.lean) and [PromiseConverse](FixedQuery/PromiseConverse.lean) give sparse hardness with empty or singleton fibers and a converse for templates with a separate unit target row. That special row leaves solvability independent of the target. Each fixed template admits a compiler relative to halting, uniform in the coefficient.

## The arithmetic and the compiler

The [vendor manifest](vendor/manifest.json) separates OpenAI's original polynomial representation and its compatibility edits from the local proof. [Synthesis](FixedQuery/Synthesis.lean) represents signed polynomials by pairs of natural expressions. [Single](FixedQuery/Single.lean) applies `OAI.SingleFold.main`. [Uniform](FixedQuery/Uniform.lean) fixes the program port on one ternary network. [Wiring](FixedQuery/Wiring.lean), [Gates](FixedQuery/Gates.lean), [Rows](FixedQuery/Rows.lean) and [Indexed](FixedQuery/Indexed.lean) allocate and test each raw pin. [Tag](FixedQuery/Tag.lean) constructs both the slot and index-window inputs to the earlier conditional theorems.

[Second](FixedQuery/Second.lean) equates the ability to decide infinitude with the ability to decide every domain relative to ordinary halting. [One](FixedQuery/One.lean) and [SecondOne](FixedQuery/SecondOne.lean) use one request for a correct solver. [OneProfile](FixedQuery/OneProfile.lean) also recovers the complete finite graph when the domain is finite. [OneMenu](FixedQuery/OneMenu.lean) and [Adaptive](FixedQuery/Adaptive.lean) rule out computably bounded numbers of finite-alphabet replies for the reverse task. [Tuple](FixedQuery/Tuple.lean) retains every field, including the inactive slots. [Tape](FixedQuery/Tape.lean) counts transitions of finite deterministic multitape descriptions on canonical binary input, with one symbol for zero.

## Boundaries of this verification

* The remaining parts of Theorem 1.1 include polynomial bit complexity, the nonadaptive upper bound for sentence truth, the particular jump numbering and the polynomial-time output requirement. The general recurrence theorem 1.2 needs additional number theory and effective presentation steps. The fixed-word induction alone gives no uniform compiler.
* [Table](FixedQuery/Table.lean) and [Refinement](FixedQuery/Refinement.lean) cover bounded search and refined keys given a valid joint table. The Python compiler is tested separately. The general finite-fiber size and promise upper bounds of Section 8 are further obligations. [Comparison](FixedQuery/Comparison.lean) checks the 28 comparisons with arguments evaluated as numbers. The three-index transfer is relative to the target decider.
* No model-invariance theorem, optimal dimension, priority determination or independent human review is claimed. A kernel replay uses Lean's own implementation.

## Reproduce

From this directory use Lean 4.33.1 and the locked Mathlib revision.

```bash
mapfile -t roots < <(awk '/^import Mathlib\./ {print $2}' FixedQuery/*.lean OAI/NumberTheory/SingleFold/*.lean | sort -u)
lake exe cache get "${roots[@]}"
lake build
python3 -I -S -B check.py
```

The check validates the vendor manifest and dependencies, compiles all 134 local and 28 imported proof modules plus the umbrella in a fresh directory, audits declarations and runs `leanchecker --fresh -v FixedQuery`. The registry distinguishes 969 local and 630 upstream public entries, including supporting lemmas. Every declaration in scope is audited, including internal ones omitted from this count. Only `propext`, `Classical.choice` and `Quot.sound` are admitted. Use `--jobs 1` for lower peak memory. Use `--write` only when intentionally regenerating the registry after proof changes.

The original proof sources are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). OpenAI's proof retains the [Apache 2.0 licence](vendor/LICENSE). External dependencies retain their respective licences.
