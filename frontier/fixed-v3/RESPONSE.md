# Response to the second review

Every fixed query is computable, but the theory needs two jumps · third edition · 15 December 2026

Willy Nilsson directed the research. ChatGPT and Codex developed the arguments, wrote the revision and carried out the checks.

## Six requested changes

1. **Simultaneous tables.** Proposition 4.2 uses separate sets of rows for signs and residues. A wide congruence uses unary residue choices shared by every occurrence of each column. Sum the residues with the row coefficients and test the modulus on the resulting sum. Intersect the choices with the sign constraints before taking any maximum. This avoids introducing a sign test on a wide row. The additional replay compares the resulting decisions with direct evaluation.
2. **Single-fold representation.** Section 6 gives the quantified uniqueness condition, the normal form and the locations of formulas (2) and (6) on pages 80–81 of Matiyasevich. It also explains a reduction of variable powers to fixed-base powers, multiplication and a uniquely determined quotient and remainder. The proof includes the zero cases. The underlying representation theorem remains an external input.
3. **Historical scope.** Sections 1 and 4 identify the two distinct passages in Karimov, Nieuwveld and Ouaknine, §1.4, page 9, and give the hypotheses used from Semënov, Theorem 2, pages 616–617. The [source map](source-map.json) lists the editions and locations.
4. **Number field normalization.** Section 3 specifies the chosen subset of places, integrality, deletion of vanishing subsums, the surviving dimension, the maximum conjugate norm and the local degree weights in Evertse, Theorem 2. In particular the complex place contributes its factor of two. The proof explains where rationality of the surviving sum is used.
5. **Machine-checked scope.** The third edition is accompanied by a [pinned Lean project](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/9d19cb97d5b5952e7c6b6d93a086e9ffb98a8526/research/frontier/decision/lean), also included in the edition repository under `frontier/fixed-v3/lean`. Its README maps checked results to outstanding assumptions. The registry gives exact types, file hashes and axiom dependencies. The recorded Lean 4.33.1 replay covers 27 modules and the registry has 411 public entries including supporting lemmas. Theorem 1.3 has an end-to-end formal proof. Theorem 1.1 remains a written proof with checked components. The journal's finite replay runs Python only.
6. **Abstract.** The uniqueness claim concerns the displayed leading tuples. The size lower bound applies to the specified presentation. Neither assertion concerns all equivalent definitions.

## Added result

Theorem 8.4 allows unlimited revisions of a proposed solver. On the positive-event subfamily every target is an initial segment, including the empty and full sets. A computable proposer sees the coefficient and stage without labelled samples. For any computable prefix schedule tending to infinity on each coefficient, some fixed coefficient has limiting upper error fraction at least one half. Accepting just the even inputs attains the matching worst-case bound. Divergence receives credit on positive inputs under the specified rejection convention.

The [proof note](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/9d19cb97d5b5952e7c6b6d93a086e9ffb98a8526/research/frontier/decision/minimax.md) gives the finite inequalities and the reduction. Lean checks the inequalities and computability argument under the marked representation and specialization hypotheses. The conversion to the limiting fraction is written. The finite controls check 8,385 parity cases, 45,057 prefix comparisons, 93,312 simultaneous residue tests and 693 power cases. They do not prove the infinite statements.

To reproduce the edition controls, run `sha256sum -c SHA256SUMS` and `python3 -I -S -B verify.py | diff -u expected.txt -` in the directory containing this response. The Lean project has separate build instructions.
