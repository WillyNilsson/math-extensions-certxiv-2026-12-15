# Every fixed query is computable, but the theory needs two jumps

[Eighth edition](fixed-query-v8.pdf) · [LaTeX](fixed-query-v8.tex) · [Formal evidence](Evidence.md) · [Response](RESPONSE.md) · [Proof guide](lean/README.md)

Willy Nilsson directed this research. ChatGPT and Codex developed the mathematical arguments, article, programs and Lean proofs. The core work continues in [OpenAIAnthropicMathExtensions](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/main/research/frontier/decision). The [seventh edition](https://certxiv.org/abs/certxiv:2612.00110v7) has a separate immutable source tree.

For every fixed integer base at least two, the first-order predicate for membership in the range of $nB^n$ gives an ordinary decision procedure for each fixed formula and all of its numerical inputs. See [the full Lean statement](lean/FixedQuery/FixedDecider.lean). This is compatible with a second-jump obstruction to producing those programs uniformly. See [the full compiler and truth degrees](lean/FixedQuery/SentenceDegree.lean) and [the unconditional time theorem](lean/FixedQuery/TapeCost.lean). The article distinguishes these results from the remaining nonadaptive upper bound, bit complexity and general recurrence claims.

Run the following finite controls from this directory. They include the program printed in Appendix B and the unchanged combined suite. The formal project requires its own [build and audit](lean/README.md).

```bash
sha256sum --check SHA256SUMS
python3 -I -S -B table_excerpt.py
python3 -I -S -B verify.py | diff -u expected.txt -
```

This article claims partial formal verification, with scope given in Section 10 and the accompanying evidence. The journal's finite replay and a local proof replay are separate checks. There is no independent human review or claim of established priority. Original work is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [external OpenAI proof](lean/vendor/README.md) retains its own licence.
