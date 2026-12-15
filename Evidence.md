# Evidence for the fifth edition

Willy Nilsson directed this work. ChatGPT and Codex wrote the proofs, software and article. The exact types below are generated from the recorded declaration audit. All listed hypotheses matter. The 510 public entries include supporting lemmas. They do not measure a percentage of the manuscript.

The standalone review tree contains only one article, one version of the Lean project and one combined finite replay. Its proof files have the same hashes as [the checked research sources](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/8628494f9eabaa6e7ca96dc741bcba3307447e80/research/frontier/decision/lean). Use the files below relative to the root of the review tree.

- The article, [finite controls](verify.py), [expected output](expected.txt) and [answers to the review](RESPONSE.md) are at the root.
- `lean/theorems.json` contains every public theorem type and dependency list plus the hashes of all 40 inputs. `lean/replay.txt` records the successful fresh kernel replay. `lean/Audit.lean` checks local declarations. From `lean`, follow the README to load the pinned packages and run `python3 -I -S -B check.py`.
- Start in `lean/FixedQuery/Numerical.lean`. The assumed realization bundles a finite system at each coefficient with a link to the arithmetic presentation of the emission relation. Its construction for the actual templates remains a written result. The common system, specializations and time model are addressed in `Interface.lean`, `Raw.lean` and `Emission.lean`.
- `Asymptotic.lean` proves the real minimax equality. `Minimax.lean` includes the explicit image witness in its integer lower bound. `Refinement.lean` reduces the simultaneous table under its validity premise.
- `Circuit.lean` proves the statement on decoded wires. The new allocation lemma, the promise problem of Proposition 8.3 and the full upper bound are outside the formal claim. Theorem 1.3 is formalized in `DriftSyntax.lean`.

## Finite transcript

```text
{"finite_cutoff_tables": 16, "mixed_queries": 560, "moving_root_tables": 8, "narrow_interval_tables": 3, "signed_triples": 263424, "special_queries": 190}
Sparse arithmetic agrees with 3000 direct integer evaluations.
Nine altered witnesses rejected at the intended rows.
20 interlocked arithmetic witnesses and 156 paired inputs checked.
Finite controls only. No universal system or infinite theorem was verified.
{"block_comparisons": 5400, "drift_pairs": 63990, "recovered_drift_triples": 790, "simultaneous_projection": 2400, "suffix_starts": 924, "vanishing_leading_runs": 2702}
{"boundary_pairs": 15840, "divisibility_tests": 3600, "event_tests": 7920, "product_tests": 5000}
{"covered": 67356, "keyed_thresholds": 1280, "old_multiple": 28216, "padded_thresholds": 44244, "streams": 5460}
Finite checks of ordered selection, ties, absence and size only.
{"parity": 8385, "powers": 693, "prefix_errors": 45057, "simultaneous": 93312}
Finite counts, shared residues and power gates only.
{"reduced_tables": 720, "threshold_queries": 30096}
Finite records only. The separate Lean project checks the abstract projection.
{"dominated_at_origin": 2600, "identically_zero_affine_rows": 575, "transformed_signs": 183750}
Finite sign comparisons only. No verification of the full scan or compiler.
```

## FixedQuery.Numerical.Realization.every_coefficient

`lean/FixedQuery/Numerical.lean`

```lean
∀ {B n m : ℕ} (M : FixedQuery.Numerical.Realization B n m) (z b : ℕ),
  (∃! q, M.win z q.1 b q.2) ∧
    (M.yes z b ↔
      ∀ (w : Bool → FixedQuery.Raw.Fields n m),
        ∃ x y,
          ¬FixedQuery.Raw.Form.holds (FixedQuery.Numerical.rangeB B) (FixedQuery.Raw.env b w x y)
              (FixedQuery.Raw.matrix (M.data z) false))
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Numerical.Realization.compile_lower

`lean/FixedQuery/Numerical.lean`

```lean
∀ {B n m : ℕ} (M : FixedQuery.Numerical.Realization B n m) (compiler : ℕ → Nat.Partrec.Code),
  (∀ (z : ℕ), FixedQuery.Compiler.Decides (compiler z) (M.yes z)) →
    ∀ (e : Nat.Partrec.Code),
      0 ∈
          (compiler
                (FixedQuery.Interface.Representation.specialize B
                  (FixedQuery.Compiler.reject
                    (compiler (FixedQuery.Interface.Representation.specialize B e))))).eval
            0 ↔
        FixedQuery.Runs.InfDomain e
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Numerical.Realization.hard_coefficient

`lean/FixedQuery/Numerical.lean`

```lean
∀ {B n m : ℕ} (M : FixedQuery.Numerical.Realization B n m) {sim : FixedQuery.First.Simulator}
  {f : ℕ → ℕ},
  (Computable₂ fun p => sim p.1 p.2) →
    Computable f →
      ∃ z,
        (∃ p, z = FixedQuery.Interface.coefficient B p) ∧
          (∀ (j : Bool) (b : ℕ) (w : Bool → FixedQuery.Raw.Fields n m),
              M.win z j b w →
                f (FixedQuery.First.bits b) < ((w true).l (M.data z).a).size ∨
                  f (FixedQuery.First.bits b) < ((w true).r (M.data z).d).size) ∧
            ∀ (k c n₀ : ℕ),
              ¬∀ (b : ℕ),
                  n₀ ≤ b →
                    c * (1 + f (FixedQuery.First.bits b)) ≤ FixedQuery.First.allowance f b →
                      ∃ bit,
                        sim k b (FixedQuery.First.allowance f b) = some bit ∧
                          (M.yes z b ↔ bit = true)
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Numerical.Realization.sharp

`lean/FixedQuery/Numerical.lean`

```lean
∀ {B n m : ℕ} (M : FixedQuery.Numerical.Realization B n m) {length : ℕ → ℕ → ℕ},
  Computable₂ length →
    (∀ (e : Nat.Partrec.Code),
        Filter.Tendsto (length (FixedQuery.Interface.Representation.specialize B e)) Filter.atTop
          Filter.atTop) →
      (∀ (A : FixedQuery.Asymptotic.Proposal),
          ∃ e, 1 / 2 ≤ M.loss length A (FixedQuery.Interface.Representation.specialize B e)) ∧
        ⨅ A, M.risk length A = 1 / 2 ∧
          ∃ c,
            (∀ (b : ℕ), c.eval b = Part.some (1 - b % 2)) ∧
              M.risk length (FixedQuery.Asymptotic.constant c) = 1 / 2
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Minimax.family_lower

`lean/FixedQuery/Minimax.lean`

```lean
∀ {α : Type} [Nonempty α] (F : ℕ → FixedQuery.First.System α) (key : Nat.Partrec.Code → ℕ),
  Computable key →
    (∀ (z : ℕ), (F z).PerTag) →
      ∀ (marks : (c : Nat.Partrec.Code) → FixedQuery.Compiler.Marked c (F (key c))),
        (∀ (c : Nat.Partrec.Code) (x : α), (F (key c)).valid x → (F (key c)).tag x = true) →
          ∀ {propose : ℕ → ℕ → Nat.Partrec.Code},
            Computable₂ propose →
              ∀ {length : ℕ → ℕ → ℕ},
                Computable₂ length →
                  ∃ z C,
                    (∃ e, z = key e) ∧
                      (∀ (i j : ℕ), i ≤ j → (F z).answer true j → (F z).answer true i) ∧
                        ∀ (N : ℕ),
                          ∃ s ≥ N,
                            length z s ≤
                              2 *
                                  FixedQuery.Half.errors
                                    (FixedQuery.Minimax.rejection (propose z s)) ((F z).answer true)
                                    (length z s) +
                                C
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Asymptotic.minimax

`lean/FixedQuery/Asymptotic.lean`

```lean
∀ {α : Type} [Nonempty α] (F : ℕ → FixedQuery.First.System α) (key : Nat.Partrec.Code → ℕ),
  Computable key →
    (∀ (z : ℕ), (F z).PerTag) →
      ∀ (marks : (e : Nat.Partrec.Code) → FixedQuery.Compiler.Marked e (F (key e))),
        (∀ (e : Nat.Partrec.Code) (x : α), (F (key e)).valid x → (F (key e)).tag x = true) →
          ∀ {length : ℕ → ℕ → ℕ},
            Computable₂ length →
              (∀ (e : Nat.Partrec.Code),
                  Filter.Tendsto (length (key e)) Filter.atTop Filter.atTop) →
                (∀ (A : FixedQuery.Asymptotic.Proposal),
                    ∃ e, 1 / 2 ≤ FixedQuery.Asymptotic.rate F length A (key e)) ∧
                  ⨅ A, FixedQuery.Asymptotic.worst F key length A = 1 / 2 ∧
                    ∃ c,
                      (∀ (b : ℕ), c.eval b = Part.some (1 - b % 2)) ∧
                        FixedQuery.Asymptotic.worst F key length
                            (FixedQuery.Asymptotic.constant c) =
                          1 / 2
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Interface.Representation.perTag

`lean/FixedQuery/Interface.lean`

```lean
∀ {B : ℕ} {α : Type} [inst : Primcodable α] (M : FixedQuery.Interface.Representation B α) (z : ℕ),
  (M.F z).PerTag
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Interface.Representation.high_iff

`lean/FixedQuery/Interface.lean`

```lean
∀ {B : ℕ} {α : Type} [inst : Primcodable α] (M : FixedQuery.Interface.Representation B α)
  (S : FixedQuery.Interface.Specialization) (c : Nat.Partrec.Code),
  (∀ (k : ℕ),
      ∃ x,
        (M.F (FixedQuery.Interface.Representation.key B S c)).valid x ∧
          ∀ v ∈ M.raw x, ∃ i, k ≤ i ∧ v = i * B ^ i) ↔
    FixedQuery.Runs.InfDomain c
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Interface.Representation.minimax

`lean/FixedQuery/Interface.lean`

```lean
∀ {B : ℕ} {α : Type} [inst : Primcodable α] (M : FixedQuery.Interface.Representation B α)
  [Nonempty α] {length : ℕ → ℕ → ℕ},
  Computable₂ length →
    (∀ (c : Nat.Partrec.Code),
        Filter.Tendsto (length (FixedQuery.Interface.Representation.specialize B c)) Filter.atTop
          Filter.atTop) →
      (∀ (A : FixedQuery.Asymptotic.Proposal),
          ∃ c,
            1 / 2 ≤
              FixedQuery.Asymptotic.rate M.F length A
                (FixedQuery.Interface.Representation.specialize B c)) ∧
        ⨅ A,
              FixedQuery.Asymptotic.worst M.F (FixedQuery.Interface.Representation.specialize B)
                length A =
            1 / 2 ∧
          ∃ c,
            (∀ (b : ℕ), c.eval b = Part.some (1 - b % 2)) ∧
              FixedQuery.Asymptotic.worst M.F (FixedQuery.Interface.Representation.specialize B)
                  length (FixedQuery.Asymptotic.constant c) =
                1 / 2
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Raw.syntax_diagonal

`lean/FixedQuery/Raw.lean`

```lean
∀ {n m : ℕ} (U : ℕ → Prop) [inst : Primcodable (FixedQuery.Raw.Event n m)]
  (M : FixedQuery.Emission.Presentation (FixedQuery.Raw.Event n m))
  (data : Nat.Partrec.Code → FixedQuery.Raw.Input n m),
  (∀ (p : Nat.Partrec.Code), M.system p = FixedQuery.Raw.sys (data p) U) →
    ∀ {sim : FixedQuery.First.Simulator} {f : ℕ → ℕ},
      (Computable₂ fun p => sim p.1 p.2) →
        Computable f →
          ∃ p,
            (∀ (b : ℕ), ∃! q, FixedQuery.Raw.works (data p) U q.1 b q.2) ∧
              (∀ (b : ℕ),
                  (∃ w, FixedQuery.Raw.works (data p) U true b w) ↔
                    ∀ (w : Bool → FixedQuery.Raw.Fields n m),
                      ∃ x y,
                        ¬FixedQuery.Raw.Form.holds U (FixedQuery.Raw.env b w x y)
                            (FixedQuery.Raw.matrix (data p) false)) ∧
                (∀ (j : Bool) (b : ℕ) (w : Bool → FixedQuery.Raw.Fields n m),
                    FixedQuery.Raw.works (data p) U j b w →
                      f (FixedQuery.First.bits b) < ((w true).l (data p).a).size ∨
                        f (FixedQuery.First.bits b) < ((w true).r (data p).d).size) ∧
                  ∀ (k c n₀ : ℕ),
                    ¬∀ (b : ℕ),
                        n₀ ≤ b →
                          c * (1 + f (FixedQuery.First.bits b)) ≤ FixedQuery.First.allowance f b →
                            ∃ bit,
                              sim k b (FixedQuery.First.allowance f b) = some bit ∧
                                ((∃ w, FixedQuery.Raw.works (data p) U true b w) ↔ bit = true)
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Emission.time_and_size

`lean/FixedQuery/Emission.lean`

```lean
∀ {α : Type} [inst : Primcodable α] (M : FixedQuery.Emission.Presentation α) [Nonempty α]
  {sim : FixedQuery.First.Simulator} {f : ℕ → ℕ},
  (Computable₂ fun p => sim p.1 p.2) →
    Computable f →
      ∃ p,
        FixedQuery.Emission.Program M (FixedQuery.Emission.diagonal sim f)
            (FixedQuery.First.advance f) p ∧
          (∀ (k c n : ℕ),
              ¬∀ (b : ℕ),
                  n ≤ b →
                    c * (1 + f (FixedQuery.First.bits b)) ≤ FixedQuery.First.allowance f b →
                      ∃ bit,
                        sim k b (FixedQuery.First.allowance f b) = some bit ∧
                          ((M.system p).answer true b ↔ bit = true)) ∧
            ∀ (j : Bool) (b : ℕ) (r : FixedQuery.First.System.Records α),
              (∀ (w : α), (M.system p).matrix j b r w) →
                ∃ x y,
                  r = (some x, some y) ∧ f (FixedQuery.First.bits b) < ((M.system p).anchor y).size
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Circuit.compile_iff

`lean/FixedQuery/Circuit.lean`

```lean
∀ {B n K : ℕ} {α : Type},
  1 < B →
    0 < K →
      ∀ (z : ℕ) (e f : FixedQuery.Circuit.Expr n) (inputs : α → FixedQuery.Circuit.Values n)
        (j : Fin n) (d : ℕ),
        (∀ (w : α), inputs w j = d) →
          have q := FixedQuery.Circuit.compile e f;
          have valid := FixedQuery.Circuit.Accept q.program B K z (q.input j) q.left q.right inputs;
          ((∃ t, valid t) ↔
              z = B ^ d ∧
                ∃ w,
                  FixedQuery.Circuit.Expr.eval (inputs w) e =
                    FixedQuery.Circuit.Expr.eval (inputs w) f) ∧
            ((∃! t, valid t) ↔
              z = B ^ d ∧
                ∃! w,
                  FixedQuery.Circuit.Expr.eval (inputs w) e =
                    FixedQuery.Circuit.Expr.eval (inputs w) f)
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.Refinement.reduce_eq

`lean/FixedQuery/Refinement.lean`

```lean
∀ {k : ℕ} {σ τ : Type} [inst : DecidableEq τ] {T : FixedQuery.Table.Entries k σ}
  {keys : FixedQuery.Table.Mask k → List σ} (π : σ → τ),
  FixedQuery.Refinement.Covers T keys →
    ∀ {summ : FixedQuery.Table.Mask k → FixedQuery.Table.Point k → σ},
      FixedQuery.Table.Valid summ T →
        ∀ {U : FixedQuery.Table.Entries k τ},
          FixedQuery.Table.Valid (fun I y => π (summ I y)) U →
            FixedQuery.Refinement.reduce π T keys = U
```

Axiom dependencies are Classical.choice, Quot.sound, propext.

## FixedQuery.DriftSyntax.polynomial_multiplication

`lean/FixedQuery/DriftSyntax.lean`

```lean
∀ {B : ℕ},
  2 ≤ B →
    ∀ (P Q : Polynomial ℚ),
      0 < P.natDegree →
        0 < Q.natDegree →
          0 < P.leadingCoeff →
            (∀ (n : ℕ), ∃ z, ↑z = Polynomial.eval (↑n) P * ↑B ^ n + Polynomial.eval (↑n) Q) →
              ∃ φ,
                ∀ (x y z : ℕ),
                  φ.holds (FixedQuery.GeneralDrift.PolynomialRange B P Q) ((((), x), y), z) ↔
                    z = x * y
```

Axiom dependencies are Classical.choice, Quot.sound, propext.
