import FixedQuery.SentenceExpress
import FixedQuery.DirectMarker

/-!
# Positive codes for homogeneous integer systems

A fresh pair of variables records a summand and the remaining sum, and
two more record the positive and negative parts of a signed row. Every
coefficient may have computable positive and negative parts. The matrix
used for the lower bound is the special case with one varying entry.
-/

namespace FixedQuery.Tarski

variable {B n m : ℕ}

/-- Uniformly express the graph of a finite natural linear combination.
The addresses may repeat, including the address of the result. -/
theorem express_nat_sum {c : ℕ → Fin n → ℕ}
    (hc : ∀ i, Computable (fun z => c z i)) (r : Fin n → ℕ) (j : ℕ) :
    Express B (fun z x => lookup x j = ∑ i, c z i * lookup x (r i)) := by
  induction n generalizing j with
  | zero =>
    exact (Express.const j 0).of_iff (fun _ _ => by simp)
  | succ n ih =>
    have head : Express B (fun z x =>
        lookup x 1 = c z 0 * lookup x (r 0 + 1 + 1)) :=
      Express.mul_comp 1 (r 0 + 1 + 1) (hc 0)
    have tail := ih (c := fun z i => c z i.succ) (fun i => hc i.succ)
      (fun i => r i.succ + 1 + 1) 0
    refine (head.and (tail.and (Express.add 1 0 (j + 1 + 1)))).ex.ex.of_iff ?_
    intro z x
    simp only [lookup_pair_zero, lookup_pair_succ, Fin.sum_univ_succ (n := n)]
    constructor
    · rintro ⟨u, v, hu, hv, h⟩
      rw [← h, hu, hv]
    · intro h
      exact ⟨_, _, rfl, rfl, h.symm⟩

private theorem split_dot (c : Fin n → ℤ) (x : Fin n → ℕ) :
    Direct.dot c x =
      ((∑ i, (c i).toNat * x i : ℕ) : ℤ) - ((∑ i, (-c i).toNat * x i : ℕ) : ℤ) := by
  rw [Direct.dot, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.natCast_mul, Int.natCast_mul, ← sub_mul]
  have h : ((c i).toNat : ℤ) - (-c i).toNat = c i := by omega
  rw [h]

private theorem express_compare (strict : Bool) (i j : ℕ) :
    Express B (fun _ x => if strict then lookup x i < lookup x j
      else lookup x i = lookup x j) := by
  cases strict
  · exact Express.eq i j
  · exact Express.lt i j

/-- A signed row can be tested using two natural sums and one comparison. -/
theorem express_row {c : ℕ → Fin n → ℤ}
    (hc : ∀ i, Computable (fun z => (c z i).toNat) ∧
      Computable (fun z => (-c z i).toNat))
    (strict : Bool) (r : Fin n → ℕ) :
    Express B (fun z x => if strict then Direct.dot (c z) (fun i => lookup x (r i)) < 0
      else Direct.dot (c z) (fun i => lookup x (r i)) = 0) := by
  have pos := express_nat_sum (B := B) (c := fun z i => (c z i).toNat)
    (fun i => (hc i).1) (fun i => r i + 1 + 1) 1
  have neg := express_nat_sum (B := B) (c := fun z i => (-c z i).toNat)
    (fun i => (hc i).2) (fun i => r i + 1 + 1) 0
  refine (pos.and (neg.and (express_compare strict 1 0))).ex.ex.of_iff ?_
  intro z x
  simp only [lookup_pair_zero, lookup_pair_succ, split_dot, sub_neg, sub_eq_zero,
    Int.ofNat_lt, Int.natCast_inj]
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    rwa [hu, hv] at h
  · intro h
    exact ⟨_, _, rfl, rfl, h⟩

/-- Compile all recurrence filters and signed rows. The number of rows
and columns is fixed, while the coefficient parameter is an input. -/
theorem express_matrix_of_computable {A : ℕ → Fin (m+1) → Fin n → ℤ}
    {s : Fin (m+1) → Bool} (B : ℕ)
    (hc : ∀ i j, Computable (fun z => (A z i j).toNat) ∧
      Computable (fun z => (-A z i j).toNat))
    (r : Fin n → ℕ) :
    Express B (fun z x => Direct.Solves B A s z (fun i => lookup x (r i))) := by
  have ranges : Express B (fun _ x => ∀ i, Numerical.rangeB B (lookup x (r i))) :=
    Express.all (R := fun i _ x => Numerical.rangeB B (lookup x (r i)))
      (fun i => Express.range (r i))
  refine ranges.and (Express.all (R := fun i z x =>
    if s i then Direct.dot (A z i) (fun j => lookup x (r j)) < 0
    else Direct.dot (A z i) (fun j => lookup x (r j)) = 0) ?_)
  intro i
  exact express_row (c := fun z => A z i) (hc i) (s i) r

/-- For a single varying entry no coefficient oracle is needed. -/
theorem express_matrix {n m : ℕ} {a : Fin n} {A : ℕ → Fin (m+1) → Fin n → ℤ}
    {s : Fin (m+1) → Bool} (B : ℕ) (pivot : Direct.SingleEntry a A s) (r : Fin n → ℕ) :
    Express B (fun z x => Direct.Solves B A s z (fun i => lookup x (r i))) := by
  refine express_matrix_of_computable B ?_ r
  intro i j
  by_cases h : i ≠ 0 ∨ j ≠ a
  · exact ⟨(Computable.const (A 0 i j).toNat).of_eq (fun z => by rw [pivot.2.2 z 0 i j h]),
      (Computable.const (-A 0 i j).toNat).of_eq (fun z => by rw [pivot.2.2 z 0 i j h])⟩
  · push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Computable.id.of_eq (fun z => by simp [pivot.2.1]),
      (Computable.const 0).of_eq (fun z => by rw [pivot.2.1]; omega)⟩

end FixedQuery.Tarski
