import FixedQuery.SentenceDegree
import FixedQuery.SentenceTable
import FixedQuery.SentencePositive

/-!
# Many-one lower bounds and the exact positive truth set

An empty environment assigns zero to every remaining free variable.
The reductions actually have the stated semantics in every environment.
The first theorem is the hardness direction for truth tables. No
nonadaptive upper reduction is inferred from the compiler construction.
-/
namespace FixedQuery.Tarski

/-- All Boolean combinations given by a computable truth table on
infinitude reduce to single codes. -/
theorem table_hardness (B : ℕ) (hB : 2 ≤ B) {P : ℕ → Prop} (ht : TTInf P) :
    ∃ G : ℕ → ℕ, Computable G ∧ ∀ z x, sat B (G z) x ↔ P z :=
  ht.to_sat (inf_reduces B hB)

/-- Completeness under ordinary many-one reductions. -/
theorem positive_complete (B : ℕ) (hB : 2 ≤ B) :
    REPred (fun z => Positive z ∧ sat B z 0) ∧
    ∀ P : ℕ → Prop, REPred P →
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ z, Positive (g z) ∧ (∀ x, sat B (g z) x ↔ P z) := by
  refine ⟨positive_re B hB, fun P hP => ?_⟩
  obtain ⟨g,hg,h,s⟩ := positive_hard B hB P hP
  exact ⟨g,hg,fun z => ⟨h z,s z⟩⟩

end FixedQuery.Tarski
