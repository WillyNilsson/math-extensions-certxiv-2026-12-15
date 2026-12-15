# Seventh edition evidence and unresolved claims

The proof guide at `lean/README.md` in the release tree gives the dependency graph and clean replay instructions. In the development repository the same files are in the sibling `lean` directory. The kernel uses Lean 4.33.1. The registry records 860 local and 630 upstream public entries. This inventory includes supporting lemmas. Every declaration in the audited namespaces is checked. Only Lean's three standard axioms occur.

## Reading the endpoints

- The fixed-query theorem begins with the base and a well-formed formula. It assumes no semantic locality, correct compiler, automaton or external oracle. The value sort and index sort are distinct even though both are interpreted by naturals. The language permits comparisons of signed affine terms and direct membership in the nonnegative range.
- The second-jump classification is for specific systems with two arities fixed before choosing the base. The time statement then chooses a coefficient after the computable bound. It quantifies over machine descriptions and permits failure at arbitrarily large input lengths. The printed leading tuple includes the optional record and its inactive zeros.
- The Boolean combination defining the general truth-table reduction, complexity on binary inputs, the finite-fiber promise, and the general number-theoretic separation theorem have further proof obligations. No full-paper formalization is claimed. The registry concerns the declarations it states, not parsing the manuscript text.

## Signatures copied from the audit

### FixedQuery.Front.every_fixed_query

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

### FixedQuery.Eliminate.Query.sat_compile

```lean
∀ {S U A I : Type} (f : S → ℕ → ℤ) (g : U → ℕ → Prop) (ρ : A → ℤ) (ν : I → ℕ)
  (p : FixedQuery.Eliminate.Query S U A I),
  FixedQuery.Eliminate.Form.sat f g ρ ν p.compile ↔ FixedQuery.Eliminate.Query.sat f g ρ ν p
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Suffix.point

```lean
∀ {I X : Type} [inst : Primcodable I] [inst_1 : Primcodable X] {B : FixedQuery.Local.Blocks I}
  (p : FixedQuery.Local.Formula B Empty),
  p.Effective →
    Computable₂ B.cells →
      Computable B.start →
        ∀ {choose : X → I},
          Computable choose →
            ∀ {P : X → Prop},
              (∀ (x : X), P x ↔ FixedQuery.Local.Formula.sat (choose x) p Empty.elim) →
                ComputablePred P
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Wiring.marker

```lean
∀ (S : Set (Fin 2 → ℕ)),
  (REPred fun a => a ∈ S) → ∃ n a, ∀ (B : ℕ), 1 < B → Nonempty (FixedQuery.Wiring.Marker S B n a)
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Wiring.realization

```lean
∃ n m, ∀ (B : ℕ), 1 < B → ∃ M, FixedQuery.Slots.Covers M ∧ FixedQuery.Jump.IndexWindow M
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.classification

```lean
∃ n m, ∀ (B : ℕ), 1 < B → ∃ M, FixedQuery.Classified M
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Tape.arbitrary_cost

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

### FixedQuery.Jump.second_jump

```lean
∀ {O : Set (ℕ →. ℕ)},
  Nat.RecursiveIn O FixedQuery.Jump.infOracle ↔
    ∀ (g : ℕ →. ℕ),
      Nat.RecursiveIn {FixedQuery.Jump.haltOracle} g →
        Nat.RecursiveIn O fun x => Part.some (if (g x).Dom then 0 else 1)
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.Numerical.Realization.sharp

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

### FixedQuery.One.profile_witness

```lean
∀ {B n m : ℕ} (M : FixedQuery.Numerical.Realization B n m),
  FixedQuery.Jump.IndexWindow M → FixedQuery.One.ProfileEquivalent M.yes
```

The recorded axioms are Classical.choice, Quot.sound, propext.

### FixedQuery.DriftSyntax.polynomial_multiplication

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

### FixedQuery.Direct.uniform_spectrum

```lean
∃ n a,
  ∀ (P : ℕ → Prop),
    REPred P →
      ∀ (B : ℕ),
        1 < B →
          ∃ m A s,
            FixedQuery.Direct.SingleEntry a A s ∧
              (∀ (z : ℕ), P z ↔ ∃ x, FixedQuery.Direct.Solves B A s z x) ∧
                ∀ (z : ℕ) (x y : FixedQuery.Raw.Vec n),
                  FixedQuery.Direct.Solves B A s z x → FixedQuery.Direct.Solves B A s z y → x = y
```

The recorded axioms are Classical.choice, Quot.sound, propext.
