# Lean results for Every fixed query is computable, but the theory needs two jumps

[Manuscript](../fixed-query-v3.pdf) · [Referee response](../RESPONSE.md) · [Fully qualified declarations, types and axiom lists](theorems.json)

Willy Nilsson directed the research. ChatGPT and Codex developed the mathematical arguments, wrote the Lean code and ran the checks. This is a separate pinned project for the frontier paper. It has its own theorem registry and is outside the root Extensions count.

## What has been proved

**Theorem 1.3 has an end-to-end Lean proof.** For an integer base B ≥ 2 and nonconstant rational polynomials P and Q, assume P has positive leading coefficient and every value P(n)Bⁿ + Q(n) is integral. A single positive existential formula with three free variables defines z = xy using addition, order and membership in the nonnegative range. Its finite syntax has no multiplication constructor. The result quantifies over all natural inputs, includes initial exceptions, and proves existence of a formula. It makes no claim of an efficient compiler.

Start with [the statement and syntax](FixedQuery/DriftSyntax.lean), especially `FixedQuery.DriftSyntax.polynomial_multiplication` and `FixedQuery.DriftSyntax.concrete_multiplication`. The latter handles nBⁿ+n directly. The general derivation passes through [PolynomialDrift](FixedQuery/PolynomialDrift.lean), [TailEstimate](FixedQuery/TailEstimate.lean), [Differences](FixedQuery/Differences.lean), [Windows](FixedQuery/Windows.lean), [GeneralDrift](FixedQuery/GeneralDrift.lean), [Drift](FixedQuery/Drift.lean) and [Square](FixedQuery/Square.lean). It proves the tail comparisons and extraction of the two readings, constructs multiplication via a guarded square, and translates the construction to an inductively defined formula with its own semantics.

**Theorem 1.1 remains a written proof with checked components.** The most important boundary is the passage from a computably enumerable relation to the two raw marked systems of Theorem 6.1. In particular, a formal account of a trace or of a representation as a premise does not construct that representation.

| Paper | Checked statements to inspect | Remaining dependencies and limits |
| --- | --- | --- |
| §2 | [Local](FixedQuery/Local.lean) proves `FixedQuery.Local.projection` and `FixedQuery.Local.compile_correct` by semantic induction. It covers shared witnesses, mixed distances, negative literals, arbitrary alternation, and a common suffix. [LocalComputable](FixedQuery/LocalComputable.lean) proves `FixedQuery.Local.fixed_query_computable`. | Supply an effective representation as a point formula, effective block data and a deterministic Muller automaton recognizing the projected word sentence. The arithmetic translation, including Lemma 2.1, and the general automata construction remain open here. |
| §§2–3, 7 | [Runs](FixedQuery/Runs.lean) gives synchronized runs, finite tables, computable prefix simulation, threshold stabilization, both directions for Π₂ tables and INF, and `FixedQuery.Runs.decider_programs` for valid tables. | These are conditional on the specified effective data and semantics. There is no derivation of the general recurrence separation theorem, Evertse input or abstract jump hierarchy. |
| §4 | [Table](FixedQuery/Table.lean) proves the dyadic separation and empty-band inequalities, simultaneous reset, certificate bounds, Exact Cover equivalence and search correctness given a joint table. | A fixed table exists nonuniformly. Complexity classes, a complete Presburger front end, and the Python implementation remain outside the proof. |
| §§4, 9 | [Three](FixedQuery/Three.lean) and [ThreeFO](FixedQuery/ThreeFO.lean) prove the three-index comparison reduction and the source-to-target formula translation for all sign outcomes. | The target theory's decider is an input. Moving-endpoint periodicity of the direct solver has a written proof. |
| §§5–6 | `FixedQuery.Square.guard_iff`, [Anchor](FixedQuery/Anchor.lean) including `FixedQuery.Anchor.frame_iff`, position and digit recovery, unique padding, path realizations, variable coefficient, remainder, product and square identities. | No full single-fold exponential representation theorem, general circuit compiler, or global linear-system synthesis and bijection yet. |
| §§7–8 | [Compiler](FixedQuery/Compiler.lean) proves `FixedQuery.Compiler.arbitrary_matrix`. [Family](FixedQuery/Family.lean) proves `FixedQuery.First.family_reduction`. These use Mathlib partial recursive program codes and a primitive recursive transformation of the first compiled code. | A marked representation and computable specialization to exclusively positive events are explicit inputs. The result for arbitrary computable Π₂ matrices is an operational reduction. No formal equivalence to a separately defined oracle degree is asserted. |
| §8 | [First](FixedQuery/First.lean), [Diagonal](FixedQuery/Diagonal.lean), [Family](FixedQuery/Family.lean) prove preservation of the answer, total unique selection with tag ties and absence, quantifier duality, `FixedQuery.First.Trace.winning_large` and `FixedQuery.First.Trace.no_bound`. | The semantic two-record matrix uses canonical optional tuples. Per-tag separation suffices for totality. Timing and growth need an exact trace, its spacing and the indicated simulator behavior. The self-input program, machine cost semantics and its translation to raw formulas remain written. |
| §9 | [Events](FixedQuery/Events.lean) and [Comparison](FixedQuery/Comparison.lean) prove `FixedQuery.Comparison.multiplication_existsUnique`. A typed conjunction counts 28 comparison occurrences and uniquely determines the output and all 24 auxiliaries. | Arguments are evaluated natural numbers. The syntactic restriction to affine terms is read directly from the definitions. |

## Extension after version 2

The [minimax note](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9d19cb97d5b5952e7c6b6d93a086e9ffb98a8526/research/frontier/decision/minimax.md) proves a sharp half-error bound for successive guesses at a solver on the initial-segment subfamily. [Minimax](FixedQuery/Minimax.lean) contains `FixedQuery.Minimax.lower`, `FixedQuery.Minimax.upper` and `FixedQuery.Minimax.family_lower`. [Majority](FixedQuery/Majority.lean) counts rejections by finite simulation, and [Half](FixedQuery/Half.lean) gives exact parity bounds. [Revision](FixedQuery/Revision.lean) gives an independent diagonal for arbitrary changes of solver, [Limit](FixedQuery/Limit.lean) gives a non-limit-computable predicate and [Learning](FixedQuery/Learning.lean) rules out eventual confinement to any finite set of correct codes. The marked representation remains a hypothesis in the lower bounds.

The [separate certXiv software record](https://certxiv.org/lean/lean-e515174352561983dcbcc0aav1) contains only the eight proof modules needed by Theorem 1.3. It archives the code with the journal's automated check unavailable for this Mathlib profile. The [archive](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9d19cb97d5b5952e7c6b6d93a086e9ffb98a8526/research/frontier/decision/v2/polynomial-drift-lean.zip) is reproducible in the research repository with `python3 ../v2/package_drift.py --write`. Without the flag the script checks every included file against the pinned, audited sources.

## Reproduce

Use the repository's Lean 4.33.1 toolchain and pinned Mathlib. From this directory on a clean checkout run

```bash
mapfile -t roots < <(awk '/^import Mathlib\./ {print $2}' FixedQuery/*.lean | sort -u)
lake exe cache get "${roots[@]}"
python3 -I -S -B check.py
```

The check compares dependency revisions to the lock, compiles all 27 modules and their umbrella into a fresh temporary directory, runs [Audit.lean](Audit.lean) over every local declaration, then calls `leanchecker --fresh -v FixedQuery`. The audit rejects local axioms and every dependency outside `propext`, `Classical.choice`, and `Quot.sound`. The replay uses the Lean distribution's kernel. It is not a second implementation. The [registry](theorems.json) records input hashes and 411 public theorem rows after filtering internal and generated declarations. This count includes supporting lemmas. To update the registry after proof changes, inspect the changes and use `check.py --write`.

The main repository runs this target in [tools/lean-ci.sh](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9d19cb97d5b5952e7c6b6d93a086e9ffb98a8526/tools/lean-ci.sh) with its pinned dependency cache and also checks the v2 transcript. Standard Lake builds may be used for interactive development. The temporary proof directory for the audit has no earlier project objects.

## Next verification milestones

1. Use a typed linear-system syntax with explicit variable slots. Prove a bijection from arbitrary circuits over the single-fold normal form to the raw marker systems, accounting for every slack and padding choice.
2. Connect ordinary point elimination, block separation and finite colors to the formula input of the checked projection. Then discharge the automaton premise.
3. Produce the self-input machine and its trace, including termination after each emission, under a specific clocked machine model. Derive the paper's two-sided syntactic claim from that trace.
4. Formalize the external number theory and computability inputs before claiming an end-to-end proof of the main result.

The new mathematical proof sources for this article are distributed with it under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External packages retain their own licences.
