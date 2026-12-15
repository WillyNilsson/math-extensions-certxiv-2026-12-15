import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.ExistsUnique

/-!
# Strict integer rows as equations

An equality receives no new column. Each strict row receives one fresh
natural variable with coefficient +1 and right-hand side −1. Projection
to the original coordinates preserves each solution with multiplicity one.
-/
namespace FixedQuery.Slack
variable {m : ℕ}

abbrev Indices (s : Fin m → Bool) := {i : Fin m // s i = true}

def coeff (s : Fin m → Bool) (i : Fin m) (j : Indices s) : ℤ :=
  if i = j.val then 1 else 0

def rhs (s : Fin m → Bool) (i : Fin m) : ℤ := if s i then -1 else 0

theorem strict (s : Fin m → Bool) (y : Indices s → ℕ) {i : Fin m} (hi : s i = true) :
    (∑ j, coeff s i j * (y j : ℤ)) = (y ⟨i,hi⟩ : ℤ) := by
  rw [Finset.sum_eq_single (⟨i,hi⟩ : Indices s)]
  · simp [coeff]
  · intro j _ hj
    have ne : i ≠ j.val := fun e => hj (Subtype.ext e.symm)
    simp [coeff,ne]
  · simp

theorem equal (s : Fin m → Bool) (y : Indices s → ℕ) {i : Fin m} (hi : s i = false) :
    (∑ j, coeff s i j * (y j : ℤ)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have ne : i ≠ j.val := by
    intro e
    rw [e,j.property] at hi
    contradiction
  simp [coeff,ne]

theorem sound (s : Fin m → Bool) (f : Fin m → ℤ) (y : Indices s → ℕ)
    (h : ∀ i, f i + ∑ j, coeff s i j * (y j : ℤ) = rhs s i) :
    ∀ i, if s i then f i < 0 else f i = 0 := by
  intro i
  have he := h i
  cases hi : s i with
  | false =>
    rw [equal s y hi,add_zero] at he
    simpa [rhs,hi] using he
  | true =>
    rw [strict s y hi] at he
    simp only [rhs,hi,if_true] at he ⊢
    omega

theorem «convert» (s : Fin m → Bool) (f : Fin m → ℤ) :
    (∀ i, if s i then f i < 0 else f i = 0) ↔
      ∃! y : Indices s → ℕ, ∀ i, f i + ∑ j, coeff s i j * (y j : ℤ) = rhs s i := by
  constructor
  · intro h
    let y (j : Indices s) := (-1 - f j.val).toNat
    have good (i : Fin m) : f i + ∑ j, coeff s i j * (y j : ℤ) = rhs s i := by
      have hh := h i
      cases hi : s i with
      | false =>
        rw [equal s y hi,add_zero]
        simpa [rhs,hi] using hh
      | true =>
        rw [strict s y hi]
        simp only [y,rhs,hi,if_true] at hh ⊢
        omega
    refine ⟨y,good,fun z hz => ?_⟩
    funext j
    have he := (hz j.val).trans (good j.val).symm
    rw [strict s z j.property, strict s y j.property] at he
    exact Int.natCast_inj.mp (add_left_cancel he)
  · rintro ⟨y,h,_⟩
    exact sound s f y h

end FixedQuery.Slack
