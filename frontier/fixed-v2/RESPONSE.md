# Revision of certXiv 2612.00110

Willy Nilsson directed the research. ChatGPT and Codex developed the proofs, code and response. This revision preserves the first edition. The item numbers below follow the referee report. Section numbers refer to the revision.

1. **Full single-fold input.** Section 6 states the quantified theorem for every enumerable subset of the nonnegative integer tuples. Equations (2) and (6) on pages 80–81 of [Matiyasevich](https://www.mathnet.ru/eng/znsl3816) give the exponential single-fold condition and its normal form. All auxiliary variables, including the exponent, belong to the unique tuple. The subsequent division has a unique quotient and a unique remainder. The square guard, digit ordering, moves and boundary remove further choices. This uses an exponential equation.
2. **Separation.** Section 3 states the product bound for algebraic integers with no vanishing nonempty subsum. It defines the normalized absolute values and the maximum over complex embeddings used by [Evertse, Theorem 2](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5). Scaling clears the polynomial denominators, and the bases are units outside the chosen places. The rational total is evaluated at a single archimedean place attaining the maximum.
3. **Bibliographic identities.** The two sources previously misidentified by automatic matching are now full, linked primary-source footnotes in Sections 3 and 7. The intended sources are Evertse (1984) and [Andrew Marks, February 25, 2024, Proposition 17.5, p. 72](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=72). The latter argument is included. The companion source map gives the exact works. We cannot edit the journal's historical registry.
4. **Function language.** Section 4 invokes [Semënov (1984), Theorem 2, pp. 616–617](https://www.mathnet.ru/eng/im1415). Translates of the exponential reduce to rational multiples of the same exponential. Residues follow a finite orbit. Karimov, Nieuwveld and Ouaknine give context in Section 1.4. No inference depends on the earlier predicate paper.
5. **Threshold implementation.** The direct proof following Proposition 4.2 covers permutation, padding, both periods, affine sampling, narrow intervals, nonintegral endpoints, exact cutoffs, both implications for the infinity flag, ordinary-variable projection and the earliest cut optimization. The proof of the proposition also gives a separate route through a decision theorem.
6. **Quantifiers.** Section 1 fixes the diagonal halting set K and its jump J. Section 7 explains the many-one equivalence between INF and the complement of J. Section 4 explicitly restricts the empty-band number to 0 through k.
7. **Replay.** The companion README runs each entry of the current manifest, checking its files and comparing its output. The direction of each test is identified below.

## Additional results

Theorem 8.1 incorporates the proposed same-tag guard. The two guards select a single full leading witness on the diagonal stream without changing the predicate. The revision orders events by twice their anchor plus the tag and provides canonical absent records. One fixed family therefore has a unique winning record pair even at an empty stream or a tie. The compiler lower bound for this family uses two adaptive compiler calls. A specially spaced program for each computable bound forces its second selected record to be large at every input and defeats the proposed time bound. The size statement belongs to this presentation.

## What each finite comparison establishes

| Check | Scope of comparison |
| --- | --- |
| Filtered finite tables | Equality of the computed and independently enumerated tables for the stated forced finite patterns, including the maxima. |
| Moving and close roots | Equality of filtered tables with independently constructed endpoint or interval examples. Large-gap samples support the predicted infinite flags. Unboundedness needs the proof in Section 4. |
| Mixed queries | Both answers against the exact bounded image for the tested targets. The grid of signed triples separately tests inclusion and absence of underestimation only. It cannot exclude extra table entries. |
| Front end | Both answers on elementary reference predicates, plus affirmative instances of the endpoint construction. |
| Markers | Direct integer comparisons with sparse signs, positive circuits, selected rejected perturbations and coefficient equivalence for sampled pairs. No enumeration of all alternative raw tuples. |
| Blocks and drift | Direct comparison of signs, finite quantifier elimination and periodic-state answers, a two-way adjacent-index test on a grid, and recovery on genuine triples. |
| Named-index tests | Both comparisons at consecutive boundary points, direct difference identities and a divisibility equivalence on a grid. Product tests check the correct value and selected wrong alternatives. The finite code does not exhaust 28-test assignments. |
| First and second records | Equality of all surviving candidates with direct first-event lookup on 5,460 streams and 67,356 covered inputs. The old guard has multiple witnesses at 28,216 inputs. A separate complete power-set check covers 1,280 thresholds with ties and missing records. The size check evaluates 44,244 thresholds on short padded prefixes. |

The journal replay concerns finite code. The separate Lean project checks mathematical statements, with the hypotheses of each statement exposed. Independent expert review and a complete Lean derivation of the main theorem remain open.
