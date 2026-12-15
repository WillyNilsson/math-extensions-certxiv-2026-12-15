import FixedQuery.SentenceRows

/-!
# Binding every column of a fixed integer matrix

The first n positions in the stack hold the candidate vector. The former
head moves to position n and still holds the query threshold. Closing
that one free position gives a sentence with a universal threshold and an
existential block of candidate entries.
-/

namespace FixedQuery.Tarski

open Raw (Vec)
open Direct (SingleEntry Solves)

variable {B n m : ℕ}

private def stack : {k : ℕ} → Vec k → ℕ → ℕ
  | 0, _, x => x
  | k+1, v, x => Nat.pair (v 0) (stack (k := k) (fun i => v i.succ) x)

private theorem stack_slot (v : Vec n) (x : ℕ) (i : Fin n) :
    lookup (stack v x) i.val = v i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [stack]
    | succ i =>
      rw [stack,Fin.val_succ,lookup_pair_succ]
      exact ih (fun j => v j.succ) i

private theorem stack_old (v : Vec n) (x i : ℕ) :
    lookup (stack v x) (i+n) = lookup x i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stack,← Nat.add_assoc,lookup_pair_succ]
    exact ih (fun j => v j.succ)

private theorem stack_head (v : Vec n) (x : ℕ) : lookup (stack v x) n = lookup x 0 := by
  simpa only [Nat.zero_add] using stack_old v x 0

private def closeCode (c : ℕ) : ℕ :=
  Nat.pair 4 (Nat.pair 6 (Nat.pair 4 c + 1) + 1) + 1

private theorem close_comp : Computable closeCode := by
  have wrap (k : ℕ) : Computable (fun c : ℕ => Nat.pair k c + 1) :=
    Computable.succ.comp (Primrec₂.natPair.to_comp.comp (Computable.const k) Computable.id)
  exact (wrap 4).comp ((wrap 6).comp (wrap 4))

private theorem sat_close (B c x : ℕ) :
    sat B (closeCode c) x ↔ ∀ b : ℕ, sat B c (Nat.pair b x) := by
  classical
  simp [closeCode,sat_succ]

private theorem stack_step (P : ℕ → ℕ → Prop) (n z x : ℕ) :
    (∃ v : Vec n, ∃ y, P z (Nat.pair y (stack v x))) ↔
      ∃ v : Vec (n+1), P z (stack v x) := by
  constructor
  · rintro ⟨v,y,h⟩
    refine ⟨Fin.cons (α := fun _ => ℕ) y v,?_⟩
    simpa only [stack,Fin.cons_zero,Fin.cons_succ] using h
  · rintro ⟨v,h⟩
    exact ⟨fun i => v i.succ,v 0,h⟩

private theorem bind_vec (n : ℕ) {P : ℕ → ℕ → Prop} (hp : Express B P) :
    Express B (fun z x => ∃ v : Vec n, P z (stack v x)) := by
  induction n generalizing P with
  | zero =>
    exact hp.of_iff (fun _ _ => ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩)
  | succ n ih => exact (ih hp.ex).of_iff (stack_step P n)

/-- A guard on a fixed subset of the candidate columns. The original
threshold is the first free variable beyond the n new binders. -/
theorem express_guarded {k : ℕ} {P : ℕ → Vec n → Prop}
    (hp : Express B (fun z x => P z (fun i => lookup x i.val))) (cols : Fin k → Fin n) :
    Express B (fun z x => ∃ v, P z v ∧ ∀ i, lookup x 0 ≤ v (cols i)) := by
  have guard : Express B (fun _ x => ∀ i, lookup x n ≤ lookup x (cols i).val) :=
    Express.all (R := fun i _ x => lookup x n ≤ lookup x (cols i).val)
      (fun i => Express.le _ _)
  apply (bind_vec n (hp.and guard)).of_iff
  intro z x
  apply exists_congr
  intro v
  simp only [stack_slot,stack_head]

/-- A computable map from codes of positive unary queries to closed
universal tests. All environments give the same answer for each result. -/
theorem express_every {P : ℕ → ℕ → Prop}
    (hp : Express B (fun z x => P z (lookup x 0))) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ z x, sat B (g z) x ↔ ∀ b : ℕ, P z b := by
  obtain ⟨c,hc,_,he⟩ := hp
  refine ⟨fun z => closeCode (c z),close_comp.comp hc,fun z x => ?_⟩
  simp only [sat_close,he,lookup_pair_zero]

variable {a : Fin n} {A : ℕ → Fin (m+1) → Fin n → ℤ} {s : Fin (m+1) → Bool}

/-- The target at the head of the original environment bounds one
designated coordinate. All other columns are existentially bound too. -/
theorem express_line (B : ℕ) (pivot : SingleEntry a A s) (j : Fin n) :
    Express B (fun z x => ∃ v, Solves B A s z v ∧ lookup x 0 ≤ v j) := by
  apply (express_guarded (P := Solves B A s) (express_matrix B pivot Fin.val)
    (fun _ : Fin 1 => j)).of_iff
  intro z x
  simp only [forall_const]

/-- A common lower bound on every column of one simultaneous solution. -/
theorem express_high (B : ℕ) (pivot : SingleEntry a A s) :
    Express B (fun z x => ∃ v, Solves B A s z v ∧ ∀ i, lookup x 0 ≤ v i) :=
  express_guarded (P := Solves B A s) (express_matrix B pivot Fin.val) id

/-- The extra universal quantifier binds the threshold as well. -/
theorem express_unbounded (B : ℕ) (pivot : SingleEntry a A s) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ z x, sat B (g z) x ↔
      ∀ b : ℕ, ∃ v, Solves B A s z v ∧ ∀ i, b ≤ v i :=
  express_every (P := fun z b => ∃ v, Solves B A s z v ∧ ∀ i, b ≤ v i)
    (express_high B pivot)

end FixedQuery.Tarski
