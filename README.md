# Mathematics manuscripts of 15 December 2026

Willy Nilsson directed this work. ChatGPT developed the mathematical arguments, prepared the papers, wrote the programs and ran the checks. The manuscripts contain written proofs. Independent expert review remains open. The fixed-query revision has a separate Lean component project. No article in this manifest claims complete kernel verification. Each script checks specific finite examples. A successful replay only establishes the outcome of those computations.

## December research papers

| Manuscript | Scope | Finite checks |
| --- | --- | --- |
| [Recovering time from a set of recurrence values](frontier/universality/recovering-time-v2.pdf) | First-order decidability and relative definability for finite unions of simple integer recurrence ranges. Includes positive existential undecidability and a universal family of linear systems with one varying coefficient. Uses classical inputs. | [Signed state recovery, trace identities and finite word decoding](frontier/universality/verify.py) |
| [Rational squares in sets of small doubling](frontier/rudin/rudin.pdf) | Conditional on the specified height input, plus the zero hypothesis for the logarithmic bound. | [Finite fields, transfer of square values and weighted energies](frontier/rudin/verify.py) |
| [Computing return times for split rational maps](frontier/orbits/orbits.pdf) | Conditional on effective truncated Vojta. The extensions name additional hypotheses. | [Specialized hits, local estimates and finite projections](frontier/orbits/verify.py) |

The [first journal edition](frontier/existential/recovering-time.pdf) of Recovering Time and its [original manifest](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/b52aadb7a1c7b0b6daecc3af64755988547be609) are preserved. The second edition adds Theorem 7.5 and new finite controls. The [first recurrence draft](frontier/time/time.pdf) predates the positive existential proof and was superseded before publication. The current manifest lists all active checks, including the fixed-query suite and its supplement. To replay a new one, enter its paper folder, run `python3 verify.py` and compare the output to `expected.txt`. The `SHA256SUMS` files bind each new source, PDF, script and transcript. No general theorem or upstream result has been checked by these scripts.

## Second editions

The [first editions and original manifest](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/53a4f263a120a0fb14dd37171cc22c9d2e7aac12) remain available. The previous manifest at [363f80a](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/363f80a8c4a888adfd505edea1ac59404e3d34ce) selects the four scripts under [v2](v2). Each version has its own file hashes. The analytic and logical arguments are written proofs. The finite computations do not establish them.

| Article | Changes |
| --- | --- |
| [Projective covers](v2/serre/serre-v2.pdf) | Separates the unconditional coefficient calculation, details the height and sieve hypotheses, and adds lattice tests. |
| [Powers in progressions](v2/powers/powers-v2.pdf) | Clarifies the arithmetic input and the signed shift, and tests the indicator formula against direct enumeration. |
| [Recurrence observations](v2/clocks/clocks-v2.pdf) | Adds a many-time reduction and a fixed quartic family with computable proper slices of size at most one. |
| [Completed Euler products](v2/spectrum/spectrum-v2.pdf) | Reduces the number of frequencies per scale to O(R log(2R)) for the entire criterion. The analogous quotient result uses interior analyticity of the autocorrelation. |

## First editions

| Article | Scope of the argument | Computations |
| --- | --- | --- |
| [The logarithmic term for fixed projective covers over the rationals](serre/serre.pdf) | Assumes uniform Mordell over the rationals and bounded-degree truncated Vojta for the general estimate. The coefficient calculation for the quadratic models is unconditional. | [Cone counts, local congruences and primitive image counts](serre/verify.py) |
| [The eventual maximum of powers in arithmetic progressions](powers/powers.pdf) | Eventual maxima under a rational Vojta input. The effective version gives a procedure whose full exception list has yet to be computed. | [Primitive reductions and residue counts](powers/verify.py) |
| [What can an observation of a linear recurrence define?](clocks/clocks.pdf) | Conditional classification of definability inclusion for unary time observations with algebraically closed data. | [Shift matrices, sensors, signed samples and formal exponential towers](clocks/verify.py) |
| [A two-window converse for completed Euler products](spectrum/spectrum.pdf) | Analytic criterion with a quadratic number of frequencies per scale. The Euler-product test still requires exponentially large prime-power ranges. | [Exact signed, diffuse, fractional and off-line controls](spectrum/verify.py) |

## Reproduce the checks

Use Python 3.11 or later at the repository root. Read the eleven entries from the manifest, check every checksum and compare the complete output of each isolated script with its own archived transcript.

```sh
python3 - <<'PYTHON'
from pathlib import Path
import hashlib, json, subprocess, sys
checks = json.loads(Path("certxiv.json").read_text())["checks"]
for check in checks:
    script = Path(check["run"])
    root = script.parent
    for line in (root / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"hash mismatch in {root / name}")
    out = subprocess.check_output([sys.executable, "-I", "-S", "-B", str(script)],
                                  timeout=check["timeout_seconds"])
    if out != (root / "expected.txt").read_bytes():
        raise SystemExit(f"unexpected output from {script}")
    print("passed", script)
PYTHON
```

Each folder contains the matching PDF and self-contained LaTeX source. Run pdfLaTeX three times on the corresponding TeX file to resolve references. The fixed-query paper includes its bibliography in the source. The submitted articles are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The [research repository](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions) holds the original notes and supervision history. See the [integration record](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/39) and [edition dossier](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/main/research/supervision/2026-12-15-december-math).

## Fixed queries and two jumps

[Fourth edition](frontier/fixed-v4/fixed-query-v4.pdf) · [LaTeX](frontier/fixed-v4/fixed-query-v4.tex) · [response and limits](frontier/fixed-v4/RESPONSE.md) · [combined Python source](frontier/fixed-v4/verify.py) · [complete transcript](frontier/fixed-v4/expected.txt) · [Lean sources](frontier/fixed-v4/lean) · [exact registry](frontier/fixed-v4/lean/theorems.json).

The [combined result](frontier/fixed-v4/lean/FixedQuery/Numerical.lean) connects the numerical formulas to the unique answer, compiler, growth and optimal error statements under a common arithmetic hypothesis. The end-to-end proof of Theorem 1.3 and the outstanding steps for the main theorem are detailed in the [verification map](frontier/fixed-v4/lean/README.md).

[Third edition](frontier/fixed-v3/fixed-query-v3.pdf) · [LaTeX](frontier/fixed-v3/fixed-query-v3.tex) · [six revisions and new theorem](frontier/fixed-v3/RESPONSE.md) · [Lean sources and verification scope](frontier/fixed-v3/lean) · [replay](frontier/fixed-v3/verify.py).

Theorem 8.4 gives the sharp asymptotic error bound for successive computable solver proposals without labelled examples. The [Lean registry](frontier/fixed-v3/lean/theorems.json) records exact types and assumptions separately from the finite checks. The archived [proof project](frontier/fixed-v3/lean) includes a complete proof of Theorem 1.3 and partial formalizations of the main result.

[Second edition](frontier/fixed-v2/fixed-query-v2.pdf) · [LaTeX](frontier/fixed-v2/fixed-query-v2.tex) · [scope of every finite test and response to the referee](frontier/fixed-v2/RESPONSE.md) · [primary sources](frontier/fixed-v2/source-map.json) · [additional replay](frontier/fixed-v2/verify.py).

The first suite remains in the manifest. The supplement compares both guards against direct lookup and tests ties, missing records and padded prefixes. The [Lean project](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/main/research/frontier/decision/lean) is checked separately. The article's main theorem remains a written proof.

### Original edition

[Manuscript](frontier/decision/fixed.pdf) · [LaTeX](frontier/decision/fixed.tex) · [finite replay](frontier/decision/verify.py).

The isolated replay is bundled from the [main project](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/main/research/frontier/decision). The tests cover the three-column solver, digit arithmetic, perturbations, finite block examples and comparisons on named indices. No program solves the general compiler problem or checks the infinite mathematical claims.

```sh
cd frontier/decision
sha256sum -c SHA256SUMS
python3 -I -S -B verify.py | diff -u expected.txt -
```
