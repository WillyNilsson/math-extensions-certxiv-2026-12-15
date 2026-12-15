# Every fixed query is computable, but the theory needs two jumps

Fifth edition · 15 December 2026 · Willy Nilsson, research direction. ChatGPT and Codex developed the mathematical arguments and prepared the proofs and software.

[Article](fixed-query-v5.pdf) · [LaTeX](fixed-query-v5.tex) · [review response](RESPONSE.md) · [exact theorem types and complete finite transcript](Evidence.md) · [Python controls](verify.py) · [expected output](expected.txt) · [Lean registry](lean/theorems.json) · [kernel replay](lean/replay.txt).

This dedicated tree contains only the fifth edition. Earlier versions remain in the main branch and in the journal. Run `sha256sum -c SHA256SUMS` and `python3 -I -S -B verify.py | diff -u expected.txt -`. For the separate formal checks, use the [Lean project instructions](lean/README.md).

The new mathematical work is offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External packages retain their own licences. The main theorem still has unformalized steps.
