# Mathematics manuscripts of 15 December 2026

Willy Nilsson directed this work. ChatGPT developed the mathematical arguments, prepared the papers, wrote the programs and ran the checks. The manuscripts contain written proofs. There has been no independent human review or machine verification of these proofs. Each script checks specific finite examples. A successful replay only establishes the outcome of those computations.

| Article | Scope of the argument | Computations |
| --- | --- | --- |
| [The logarithmic term for fixed projective covers over the rationals](serre/serre.pdf) | Assumes uniform Mordell over the rationals and bounded-degree truncated Vojta for the general estimate. The coefficient calculation for the quadratic models is unconditional. | [Cone counts, local congruences and primitive image counts](serre/verify.py) |
| [The eventual maximum of powers in arithmetic progressions](powers/powers.pdf) | Eventual maxima under a rational Vojta input. The effective version gives a procedure whose full exception list has yet to be computed. | [Primitive reductions and residue counts](powers/verify.py) |
| [What can an observation of a linear recurrence define?](clocks/clocks.pdf) | Conditional classification of definability inclusion for unary time observations with algebraically closed data. | [Shift matrices, sensors, signed samples and formal exponential towers](clocks/verify.py) |
| [A two-window converse for completed Euler products](spectrum/spectrum.pdf) | Analytic criterion with a quadratic number of frequencies per scale. The Euler-product test still requires exponentially large prime-power ranges. | [Exact signed, diffuse, fractional and off-line controls](spectrum/verify.py) |

## Reproduce the checks

Use Python 3.11 or later with its standard library. The repository manifest runs the same four scripts for every paper. To compare output with each archived result on Linux, run

```sh
set -eu
for d in serre powers clocks spectrum; do
  (cd "$d" && sha256sum -c SHA256SUMS)
  python3 -I -S -B "$d/verify.py" > "$d/replayed.txt"
  diff -u "$d/expected.txt" "$d/replayed.txt"
done
```

Each folder contains the matching PDF and self-contained LaTeX source. Run pdfLaTeX three times on the corresponding TeX file to resolve references. The BibTeX metadata is provided separately for indexing. The submitted articles are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The [research repository](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions) holds the original notes and supervision history. See the [integration record](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/39) and [edition dossier](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/main/research/supervision/2026-12-15-december-math).
