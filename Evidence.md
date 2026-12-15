# Fixed queries, eighth edition

Willy Nilsson directed the research. ChatGPT and Codex developed the mathematics, formalizations and checks. The Lean project covers 134 local modules and 28 imported modules. Its 969 local and 630 imported public registry rows include supporting lemmas. Only the three standard axioms are allowed. The journal's computational replay concerns the finite Python controls.

## Read the claims in order

1. `Front.every_fixed_query` uses syntax and no oracle. `Tarski.sat_fixed` instantiates this proof for the formula codes used in both directions. Free variables use a finite stack with zero default.
2. `Tarski.equations` reduces correctness of a table to local obligations. `Tarski.compiler_domains` gives the exact degree using domains relative to halting. `Tarski.positive_degree` permits divergence off the positive fragment. No cost bound is imposed on the returned decider.
3. `Tarski.truth_degree` concerns truth with all free variables zero. Hard formulas have the same value in every environment. `Tarski.table_hardness` gives only one direction for truth tables. The precise target there is the infinitude predicate. `Tarski.positive_complete` uses a grammar of four atomic forms, conjunction and existential binding.
4. `Wiring.marker_exact` provides the fresh column and the collected coefficient. `classification` and `Tape.arbitrary_cost` cover specific families, records and the deterministic machine convention. `AllTargets.uniform_long` fixes all dimensions before the time bound. `Promise.halting` treats the isolated target family. Its decision is constant in the target, even though its solution tuple changes.

## Remaining formal obligations

The proofs above do not give the nonadaptive upper reduction for the full sentence theorem, uniform compilation with a polynomial-time output guarantee, general recurrence separation, the general finite-fiber promise upper bound or correctness of the complete Python solver. The article distinguishes other syntax and cost-model boundaries. There is no claim of independent human review.


## Primary source of the polynomial theorem

Use the [OpenAI family 242 record](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/242.md), commit `d8a83e95f2784780115951f4e26343f0de305676`. This is the polynomial theorem about single-fold representations. Matiyasevich's 2010 finite-fold paper is a different bibliographic record. His exponential theorem is used in the written argument of the fixed-query article. None of the coefficient proofs import a statement about powerful progressions.

In this archive the port lives under `lean/OAI/NumberTheory/SingleFold/`. The upstream header of Model imports Mathlib. The port replaces that import with explicit imports and adds a notice. All definitions in this file and the whole Main file are unchanged. Compare the file digests with `lean/vendor/manifest.json`. The two source extracts below reproduce the definitions and final proof from the upstream files under the [Apache 2.0 licence](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/LICENSE). The license is also included in `lean/vendor/LICENSE`.

**[Model.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/SingleFold/Model.lean)**

Upstream SHA-256 `e603583c55bb90f3db90b67f927df8fa0493a21f9812b5e042f9f58625a6ef51`

Port SHA-256 `98d177ac44d934265afdfea078d0045b4e4331b4f557ab9d6367dd3e1ecc32eb`

```lean
import Mathlib

namespace OAI

namespace SingleFold

/-- Evaluation over the integers of an integer polynomial at natural inputs. -/
noncomputable def evalNat {n m : ℕ} (P : MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (a : Fin n → ℕ) (w : Fin m → ℕ) : ℤ :=
  MvPolynomial.eval (Sum.elim (fun i => (a i : ℤ)) (fun j => (w j : ℤ))) P

/-- Exact existence on members, no witness on nonmembers, and uniqueness of the
whole witness on every input. No coordinates are hidden outside `w`. -/
def Represents {n m : ℕ} (P : MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (S : Set (Fin n → ℕ)) : Prop :=
  ∀ a, (a ∈ S ↔ ∃ w, evalNat P a w = 0) ∧
    ∀ w v, evalNat P a w = 0 → evalNat P a v = 0 → w = v

/-- Single-fold representation with positive input and witness lengths. -/
def MainStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (S : Set (Fin n → ℕ)), REPred (fun a => a ∈ S) →
    ∃ (m : ℕ), 1 ≤ m ∧ ∃ P : MvPolynomial (Fin n ⊕ Fin m) ℤ, Represents P S

end SingleFold

end OAI
```

**[Main.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/SingleFold/Main.lean)**

Upstream SHA-256 `ae4c93ba2a67225c9ffb640f9291de84e9b382d815e27fe46fb539f1d3412b31`

Port SHA-256 `ae4c93ba2a67225c9ffb640f9291de84e9b382d815e27fe46fb539f1d3412b31`

```lean
import OAI.NumberTheory.SingleFold.RecursiveEnumeration

namespace OAI

namespace SingleFold
open Compiler

theorem recursively_enumerable_sf {n : ℕ} {p : (Fin n → ℕ) → Prop} (hp : REPred p) : SF p := by
  obtain ⟨Q,hQ,hD,M,hM⟩:=TM2Macro.exists_counter hp
  let := hQ
  let := hD
  have hc := CounterCompilation.halts_sf M
  have hi : MapSF (TM2Macro.counterInput (n:=n)) := by
    apply MapSF.vector
    intro j
    cases hs : TM2Macro.inputSlot j with
    | none => simpa only [TM2Macro.counterInput,hs,Option.elim_none] using (ScalarSF.const (α:=Fin n) 0)
    | some i => simpa only [TM2Macro.counterInput,hs,Option.elim_some] using ScalarSF.proj i
  exact (hi.pullback hc).congr (fun a=>(hM a).symm)

theorem main : MainStatement := by
  intro n _ S hS
  obtain ⟨r⟩:=recursively_enumerable_sf hS
  obtain ⟨m,hm,P,hP,hU⟩:=export_polynomial r
  exact ⟨m,hm,P,fun a=>⟨hP a,hU a⟩⟩
end SingleFold

end OAI
```

To compare the port with an independent checkout of openai/math that contains this commit, run the following command inside `lean`.

```bash
python3 -I -S -B vendor/check.py --upstream /path/to/openai/math
```

The check compares 28 upstream Lean objects and the license, applies the recorded edits in memory and verifies the local bytes. A fresh kernel replay is a separate step. In a release checkout, enter `lean`, follow its README to obtain the pinned Mathlib cache and run `python3 -I -S -B check.py`. The test aborts on a changed source, a missing module in the import closure, a disallowed axiom, a failed replay or a mismatch with the registry. This local procedure is independent of the journal's automated screening.


## Printed Lean statements

### FixedQuery.Front.every_fixed_query

Source `lean/FixedQuery/FixedDecider.lean`

```lean
∀ (B : ℕ),
  2 ≤ B →
    ∀ {n : ℕ} (p : FixedQuery.Eliminate.Query Unit Empty (Fin n) Empty),
      ComputablePred fun x =>
        FixedQuery.Eliminate.Query.sat (fun x i => ↑(i * B ^ i)) Empty.elim (fun a => ↑(x a))
          Empty.elim p
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Front.fixed_open

Source `lean/FixedQuery/FreeIndex.lean`

```lean
∀ {X A U I : Type} [inst : Primcodable X] {B : ℕ} {g : U → ℕ → Prop} {u : X → A → ℕ} {v : X → I → ℕ}
  (b : X),
  2 ≤ B →
    (∀ (a : U), ComputablePred (g a)) →
      (∀ (a : A), Computable fun x => u x a) →
        (∀ (i : I), Computable fun x => v x i) →
          ∀ (p : FixedQuery.Eliminate.Query Unit U A I),
            ComputablePred fun x =>
              FixedQuery.Eliminate.Query.sat (FixedQuery.Front.seq B) g (fun a => ↑(u x a)) (v x) p
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Tarski.sat_fixed

Source `lean/FixedQuery/Sentence.lean`

```lean
∀ (B : ℕ), 2 ≤ B → ∀ (z : ℕ), ComputablePred (FixedQuery.Tarski.sat B z)
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Tarski.equations

Source `lean/FixedQuery/TarskiUpper.lean`

```lean
∀ (B z : ℕ) (c : Nat.Partrec.Code),
  FixedQuery.Tarski.good (FixedQuery.Tarski.step B) z c ↔
    (∀ (x : ℕ), (c.eval x).Dom) ∧
      ∀ (x : ℕ),
        0 ∈ c.eval x ↔
          (Nat.unpair x).1 ≤ z ∧ FixedQuery.Tarski.sat B (Nat.unpair x).1 (Nat.unpair x).2
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Tarski.compiler_degree

Source `lean/FixedQuery/SentenceDegree.lean`

```lean
∀ (B : ℕ),
  2 ≤ B →
    ∀ (O : Set (ℕ →. ℕ)),
      FixedQuery.Jump.Compiles O (FixedQuery.Tarski.sat B) ↔
        Nat.RecursiveIn O FixedQuery.Jump.infOracle
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Tarski.compiler_domains

Source `lean/FixedQuery/SentenceDegree.lean`

```lean
∀ (B : ℕ),
  2 ≤ B →
    ∀ (O : Set (ℕ →. ℕ)),
      FixedQuery.Jump.Compiles O (FixedQuery.Tarski.sat B) ↔
        ∀ (g : ℕ →. ℕ),
          Nat.RecursiveIn {FixedQuery.Jump.haltOracle} g →
            Nat.RecursiveIn O fun x => Part.some (if (g x).Dom then 0 else 1)
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Tarski.positive_degree

Source `lean/FixedQuery/SentenceDegree.lean`

```lean
∀ (B : ℕ),
  2 ≤ B →
    ∀ (O : Set (ℕ →. ℕ)),
      FixedQuery.Tarski.PositivePromise B O ↔ Nat.RecursiveIn O FixedQuery.Jump.infOracle
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Tarski.truth_degree

Source `lean/FixedQuery/SentenceDegree.lean`

```lean
∀ (B : ℕ),
  2 ≤ B →
    ∀ (O : Set (ℕ →. ℕ)),
      Nat.RecursiveIn O (FixedQuery.Tarski.truth B) ↔ Nat.RecursiveIn O FixedQuery.Jump.infOracle
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Tarski.table_hardness

Source `lean/FixedQuery/SentenceComplete.lean`

```lean
∀ (B : ℕ),
  2 ≤ B →
    ∀ {P : ℕ → Prop},
      FixedQuery.Tarski.TTInf P →
        ∃ G, Computable G ∧ ∀ (z x : ℕ), FixedQuery.Tarski.sat B (G z) x ↔ P z
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Tarski.positive_complete

Source `lean/FixedQuery/SentenceComplete.lean`

```lean
∀ (B : ℕ),
  2 ≤ B →
    (REPred fun z => FixedQuery.Tarski.Positive z ∧ FixedQuery.Tarski.sat B z 0) ∧
      ∀ (P : ℕ → Prop),
        REPred P →
          ∃ g,
            Computable g ∧
              ∀ (z : ℕ),
                FixedQuery.Tarski.Positive (g z) ∧ ∀ (x : ℕ), FixedQuery.Tarski.sat B (g z) x ↔ P z
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Wiring.marker_exact

Source `lean/FixedQuery/Pivot.lean`

```lean
∀ (S : Set (Fin 2 → ℕ)),
  (REPred fun a => a ∈ S) →
    ∃ n a,
      ∀ (B : ℕ),
        1 < B →
          ∃ M N,
            FixedQuery.Wiring.Pivot.Transport B a M.form N.form ∧
              N.label = M.label ∘ FixedQuery.Wiring.Pivot.old ∧
                ∃ m A s,
                  FixedQuery.Direct.SingleEntry (Fin.last n) A s ∧
                    ∀ (z : ℕ) (y : FixedQuery.Raw.Vec (n + 1)),
                      FixedQuery.Direct.Solves B A s z y ↔
                        FixedQuery.Raw.Form.holds (FixedQuery.Numerical.rangeB B) y (N.form z)
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Direct.article_fibers

Source `lean/FixedQuery/Article.lean`

```lean
∃ n a,
  ∀ (S : Set (Fin 2 → ℕ)),
    (REPred fun x => x ∈ S) →
      ∀ (B : ℕ),
        1 < B →
          ∃ m A s d f,
            FixedQuery.Direct.SingleEntry a A s ∧
              Computable d ∧
                Partrec₂ f ∧
                  (∀ (z t : ℕ), (f z t).Dom ↔ FixedQuery.Wiring.pair z t ∈ S) ∧
                    (∀ (z t : ℕ) (x : FixedQuery.Raw.Vec n),
                        x ∈ f z t ↔ FixedQuery.Direct.Solves B A s z x ∧ d x = t) ∧
                      ∀ (z : ℕ) (x : FixedQuery.Raw.Vec n),
                        FixedQuery.Direct.Solves B A s z x →
                          ∀ (i : Fin n), ∃ k ≥ d x, x i = k * B ^ k
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Jump.second_jump

Source `lean/FixedQuery/Second.lean`

```lean
∀ {O : Set (ℕ →. ℕ)},
  Nat.RecursiveIn O FixedQuery.Jump.infOracle ↔
    ∀ (g : ℕ →. ℕ),
      Nat.RecursiveIn {FixedQuery.Jump.haltOracle} g →
        Nat.RecursiveIn O fun x => Part.some (if (g x).Dom then 0 else 1)
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.classification

Source `lean/FixedQuery/Classification.lean`

```lean
∃ n m, ∀ (B : ℕ), 1 < B → ∃ M, FixedQuery.Classified M
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Tape.arbitrary_cost

Source `lean/FixedQuery/TapeCost.lean`

```lean
∃ n m,
  ∀ (B : ℕ),
    1 < B →
      ∃ R,
        FixedQuery.Classified R ∧
          ∀ (f : ℕ → ℕ),
            Computable f →
              ∃ z,
                (∃ p, z = FixedQuery.Interface.coefficient B p) ∧
                  ((∃ c, FixedQuery.Compiler.Decides c (R.yes z)) ∧
                      ∃ d, FixedQuery.Tuple.Prints R z d) ∧
                    (∀ (b : ℕ), ∃! q, R.win z q.1 b q.2) ∧
                      (∀ (b : ℕ) (j : Bool), (∃! w, R.win z j b w) ↔ (R.yes z b ↔ j = true)) ∧
                        (∀ (j : Bool) (b : ℕ) (w : Bool → FixedQuery.Raw.Fields n m),
                            R.win z j b w →
                              f (FixedQuery.First.bits b) < ((w true).l (R.data z).a).size ∨
                                f (FixedQuery.First.bits b) < ((w true).r (R.data z).d).size) ∧
                          (∀ (M : FixedQuery.Tape.Machine) (c N : ℕ),
                              ∃ b ≥ N,
                                N ≤ FixedQuery.First.bits b ∧
                                  ¬FixedQuery.Tape.CorrectWithin M b
                                      (c * (1 + f (FixedQuery.First.bits b))) (R.yes z)) ∧
                            ∀ (M : FixedQuery.Tape.Machine),
                              ¬FixedQuery.Tape.EventuallyDecides M (R.yes z) f
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.AllTargets.uniform_long

Source `lean/FixedQuery/AllTargetMatrix.lean`

```lean
∃ n,
  ∀ (B : ℕ),
    1 < B →
      ∃ m k A C c τ p q u v a d,
        FixedQuery.AllTargets.TwoEntries A p q u v ∧
          τ ≠ p ∧
            τ ≠ q ∧
              a ≠ d ∧
                (∀ (i : Fin k) (j : Fin m), -1 ≤ C i j ∧ C i j ≤ 1) ∧
                  (∀ (i : Fin k), c i = 0 ∨ c i = -1) ∧
                    ∀ (f : ℕ → ℕ),
                      Computable f → ∃ z, FixedQuery.AllTargets.Long B (A z) C c τ a d f
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Promise.halting

Source `lean/FixedQuery/Promise.lean`

```lean
∀ {B : ℕ},
  1 < B →
    ∃ r d T,
      T.Represents B FixedQuery.Jump.halts ∧
        ∀ (O : Set (ℕ →. ℕ)),
          FixedQuery.Jump.Compiles O (T.answer B) ↔ Nat.RecursiveIn O FixedQuery.Jump.haltOracle
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Promise.compiler_degree

Source `lean/FixedQuery/PromiseConverse.lean`

```lean
∀ {B : ℕ},
  1 < B →
    ∀ (O : Set (ℕ →. ℕ)),
      (∀ (m n : ℕ) (T : FixedQuery.Promise.Template m n), FixedQuery.Jump.Compiles O (T.answer B)) ↔
        Nat.RecursiveIn O FixedQuery.Jump.haltOracle
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Numerical.Realization.sharp

Source `lean/FixedQuery/Numerical.lean`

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

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.DriftSyntax.polynomial_multiplication

Source `lean/FixedQuery/DriftSyntax.lean`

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

The recorded axioms are Classical.choice, Quot.sound, propext.

### OAI.SingleFold.main

Source `lean/OAI/NumberTheory/SingleFold/Main.lean`

```lean
OAI.SingleFold.MainStatement
```

The recorded axioms are Classical.choice, Quot.sound, propext.
