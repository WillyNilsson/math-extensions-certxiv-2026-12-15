# Fifth edition response

Every fixed query is computable, but the theory needs two jumps · 15 December 2026

Willy Nilsson directed the research. ChatGPT and Codex developed the mathematical arguments, prepared the article, wrote the software and ran the checks.

## Five requests from the fourth review

1. **What varies in Proposition 8.3.** A compiler receives the whole matrix, the set of restricted columns and both affine-line vectors. The output receives only the scalar input. For a matrix and restriction set fixed across all requests, hardwire the decider for the entire target relation and specialize it to the supplied line. The one-jump hardness result varies one anchor entry. It even allows fixed dimensions, a fixed restriction set, a single nonconstant line and at most one solution per fiber. The compiler only needs to work on promised instances.
2. **Which triple changes.** Section 4 now names the transformed triple (A,H,c), writes the slope and intercept, treats zero slope and identically zero rows, and separately checks the origin when the leading coefficient dominates. The original columns still determine residues. The extra controls make 183,750 comparisons, including 2,600 dominated cases at the origin. They encounter 575 identically zero affine rows.
3. **Allocation and inversion.** The standalone circuit allocation lemma after Theorem 6.1 assigns a full block to each square start and to every individual path step, including steps with zero wire value. If h counts wires, s counts square gates and d counts steps, there are exactly 2(h+3)(3+s+d) raw columns. The reconstruction supplies every column and is inverse to the decoder. The only parameter entry multiplies the anchor. Every allocated index is at least N−1, which is at least the emitted label. This is a written lemma. The Lean circuit proof uses decoded wires.
4. **Edition and review materials.** The fourth PDF date line inadvertently said third edition. The fifth edition is explicitly dated and leaves the archived versions untouched. The review tree now contains this single edition. The combined [finite script](verify.py), [complete transcript](expected.txt) and [key declarations](Evidence.md) are together at its root. The full Lean record contains 34 modules and 510 public theorem entries, with the strengthened Minimax declaration. All 40 hashed proof inputs are unchanged since the fourth edition. The fresh local kernel replay and certificate cover exactly that logical content.
5. **References.** The appendix gives short primary passages and scan locations from Karimov, Nieuwveld and Ouaknine and Semënov. Section 6 and the appendix locate both single-fold displays and distinguish the original pagination from the later journal publication. Evertse has a keyed bibliography entry and a displayed estimate with its hypotheses and local normalization.

## Scope of verification

Theorem 1.3 has an end-to-end Lean proof. A common arithmetic realization is an explicit assumption for the additional numerical corollaries. The formal theorem about growth refers to a supplied list of raw values. The proof that this list exhausts all active positions belongs to the written allocation argument. The general upper bound needs its effective translation, automata and number theory. A faithful clocked simulator is needed for the time interpretation. No claim is made of full formalization of Theorem 1.1, human expert approval or priority.

To repeat the article controls, run `sha256sum -c SHA256SUMS` and `python3 -I -S -B verify.py | diff -u expected.txt -`. The journal's TCB-2 tier concerns these finite computations.
