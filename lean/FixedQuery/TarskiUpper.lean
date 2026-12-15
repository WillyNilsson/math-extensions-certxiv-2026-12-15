import FixedQuery.Sentence
import FixedQuery.Tarski
import FixedQuery.TarskiFinite
import FixedQuery.TarskiStep

/-!
# Unrestricted compilation for the coded language

For a fixed code z the satisfaction relation for all codes up to z is
computable by finite choice. To find one such table we only need to
verify totality and the local satisfaction equations. Both conditions
fit into a single universal-existential test on computations, regardless
of the quantifier depth. The compiler returns ordinary programs.
-/
namespace FixedQuery.Tarski

open Nat.Partrec (Code)

variable {B z : ℕ} {c : Code}

private def Correct (B z : ℕ) (c : Code) (i : ℕ) : Prop :=
  ∀ x, 0 ∈ c.eval (Nat.pair i x) ↔ i ≤ z ∧ sat B i x

private theorem next (ht : ∀ v, (c.eval v).Dom) (k x : ℕ)
    (ih : ∀ i < k+1, Correct B z c i) :
    (step B z c (Nat.pair (k+1) x)).Dom ↔ k+1 ≤ z ∧ sat B (k+1) x := by
  by_cases hz : k+1 ≤ z
  · have u := Nat.unpair_right_le k
    have l := Nat.unpair_left_le k.unpair.2
    have r := Nat.unpair_right_le k.unpair.2
    have small (i : ℕ) (hi : i ≤ k) (v : ℕ) :
        0 ∈ c.eval (Nat.pair i v) ↔ sat B i v :=
      (ih i (by omega) v).trans (and_iff_right (by omega))
    rw [step_succ B z k x c ht hz, and_iff_right hz, sat_succ]
    simp only [small _ u, small _ (l.trans u), small _ (r.trans u)]
  · exact iff_of_false (fun h => hz (step_cut h).2) (fun h => hz h.1)

/-- The local equations characterize exactly one *predicate* on tables.
The ordinary program realizing it need not be unique. -/
theorem equations (B z : ℕ) (c : Code) :
    good (step B) z c ↔
      (∀ x, (c.eval x).Dom) ∧ ∀ x, 0 ∈ c.eval x ↔ x.unpair.1 ≤ z ∧ sat B x.unpair.1 x.unpair.2 := by
  have base (x : ℕ) : (step B z c (Nat.pair 0 x)).Dom ↔ 0 ≤ z ∧ sat B 0 x :=
    iff_of_false (fun h => (Nat.lt_irrefl 0) (step_cut h).1) (fun h => sat_zero B x h.2)
  constructor
  · rintro ⟨ht,he⟩
    have hi (i : ℕ) : Correct B z c i := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro x
        rw [he]
        cases i with
        | zero => exact base x
        | succ k => exact next ht k x ih
    refine ⟨ht,fun x => ?_⟩
    simpa only [Nat.pair_unpair] using hi x.unpair.1 x.unpair.2
  · rintro ⟨ht,he⟩
    have hi (i : ℕ) : Correct B z c i := by
      intro x
      simpa only [Nat.unpair_pair] using he (Nat.pair i x)
    have hc (i x : ℕ) :
        0 ∈ c.eval (Nat.pair i x) ↔ (step B z c (Nat.pair i x)).Dom := by
      rw [hi i x]
      cases i with
      | zero => exact (base x).symm
      | succ k => exact (next ht k x (fun j _ => hi j)).symm
    refine ⟨ht,fun x => ?_⟩
    simpa only [Nat.pair_unpair] using hc x.unpair.1 x.unpair.2

theorem upper (B : ℕ) (hB : 2 ≤ B) {O : Set (ℕ →. ℕ)}
    (hO : Nat.RecursiveIn O Jump.infOracle) : Jump.Compiles O (sat B) := by
  apply specialize
  apply compile (step_computable B hB) _ _ hO
  · intro z
    obtain ⟨c,hc⟩ := table (sat B) (sat_fixed B hB) z
    exact ⟨c,(equations B z c).mpr hc⟩
  · intro z c h
    obtain ⟨ht,he⟩ := (equations B z c).mp h
    exact ⟨ht,fun x => (he x).trans not_not.symm⟩

end FixedQuery.Tarski
