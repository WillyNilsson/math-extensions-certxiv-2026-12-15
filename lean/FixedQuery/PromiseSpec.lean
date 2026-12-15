import FixedQuery.Spectrum
import FixedQuery.JumpCanonical

/-!
# Single-entry matrices with a one-coordinate target

Every varying matrix entry is the parameter itself. The right side
moves on a fixed affine line in its last coordinate. All variables range
over the naturals, and the columns in J additionally lie in the recurrence.
-/

namespace FixedQuery.Promise
open Direct Raw Numerical Computable
open Nat.Partrec (Code)
open scoped Classical

variable {B m n : ℕ} {P : ℕ → Prop}

/-- An ordinary column is a unit column whose row contains no other
ordinary column. A final equation fixes one ordinary coordinate at b. -/
structure Template (m n : ℕ) where
  A : ℕ → Fin (m+1) → Fin n → ℤ
  a : Fin n
  J : Set (Fin n)
  u : Fin (m+1) → ℤ
  pivot : a ∈ J
  entry : ∀ z, A z 0 a = z
  frozen : ∀ z w i j, i ≠ 0 ∨ j ≠ a → A z i j = A w i j
  sparse : Sparse a A
  origin : u (Fin.last m) = 0
  targets : ∀ i, u i = -1 ∨ u i = 0
  ordinary : ∀ j ∉ J, ∃ i,
    (∀ z r, A z r j = if r = i then 1 else 0) ∧
    ∀ k ∉ J, A 0 i k ≠ 0 → k = j
  last : ∃ j ∉ J, ∀ z k, A z (Fin.last m) k = if k = j then 1 else 0

private theorem eval0 (b : ℕ) : Code.zero.eval b = Part.some 0 := rfl

private theorem eval1 (b : ℕ) : (Code.comp .succ .zero).eval b = Part.some 1 := by
  exact Part.bind_some 0 (fun x => Part.some (Nat.succ x))

namespace Template

variable (T : Template m n)

def target (b : ℕ) (i : Fin (m+1)) : ℤ :=
  T.u i + if i = Fin.last m then (b : ℤ) else 0

theorem affine (b : ℕ) (i : Fin (m+1)) :
    T.target b i = T.u i + (b : ℤ) * (if i = Fin.last m then 1 else 0) := by
  by_cases h : i = Fin.last m <;> simp [target,h]

theorem injective_target : Function.Injective T.target := by
  intro b c h
  have eq := congrFun h (Fin.last m)
  simpa [target] using eq

def fiber (B z b : ℕ) : Set (Vec n) :=
  {x | (∀ j ∈ T.J, rangeB B (x j)) ∧ ∀ i, dot (T.A z i) x = T.target b i}

def answer (B z b : ℕ) : Prop := (T.fiber B z b).Nonempty

def Represents (B : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ z b, (T.answer B z b ↔ P z) ∧ (T.fiber B z b).Subsingleton

theorem Represents.promise {T : Template m n} (h : T.Represents B P) (z b : ℕ) :
    (T.fiber B z b).Finite := (h z b).2.finite

theorem Represents.single {T : Template m n} (h : T.Represents B P) (z b : ℕ) :
    P z ↔ ∃! x, x ∈ T.fiber B z b := by
  rw [← (h z b).1]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,hx,fun _ hy => (h z b).2 hy hx⟩, ExistsUnique.exists⟩

theorem fixed_output {T : Template m n} (h : T.Represents B P) (z : ℕ) :
    (∃ d : Code, Compiler.Decides d (T.answer B z) ∧
      ∀ b, d.eval b = Part.some 0) ∨
    ∃ d : Code, Compiler.Decides d (T.answer B z) ∧
      (∀ b, d.eval b = Part.some 1) := by
  by_cases hz : P z
  · right
    refine ⟨.comp .succ .zero,⟨fun b => by rw [eval1]; trivial,fun b => ?_⟩,eval1⟩
    simp [eval1, (h z b).1, hz]
  · left
    refine ⟨.zero,⟨fun b => by rw [eval0]; trivial,fun b => ?_⟩,eval0⟩
    simp [eval0, (h z b).1, hz]

end Template

private def flip (v : ℕ) := (decide (v = 0)).toNat

private theorem flip_comp : Computable flip :=
  (Primrec.dom_finite Bool.toNat).to_comp.comp
    (Primrec.eq.decide.to_comp.comp Computable.id (const 0))

private def select (v : ℕ) : Code :=
  if v = 0 then .comp .succ .zero else .zero

private theorem select_comp : Computable select :=
  ((Primrec.eq.decide.to_comp.comp Computable.id (const 0)).cond
    (const (Code.comp .succ .zero)) (const Code.zero)).of_eq fun _ => by
      simp [select,Bool.cond_decide]

/-- Every correct compiler, even without a running-time requirement on
its outputs, decides P. Conversely a decision oracle for P suffices to
return one of two fixed constant programs. -/
theorem constant_degree {Q : ℕ → ℕ → Prop} (h : ∀ z b, Q z b ↔ P z) (O : Set (ℕ →. ℕ)) :
    Jump.Compiles O Q ↔
      Nat.RecursiveIn O (fun z => Part.some (if P z then 0 else 1)) := by
  constructor
  · rintro ⟨c,hc,ok⟩
    have read : Partrec (fun v => (Jump.decodeCode v).eval 0) :=
      Code.eval_part.comp Jump.decodeCode_computable (const 0)
    have post : Partrec (fun v => ((Jump.decodeCode v).eval 0).map flip) :=
      read.map (flip_comp.comp snd)
    apply ((Partrec.nat_iff.mp post).recursiveIn.comp hc).of_eq
    intro z
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp ((ok z).total 0)
    have eq := (ok z).spec 0
    rw [Part.eq_some_iff.mpr hv, Part.mem_some_iff, h z 0] at eq
    by_cases hz : P z
    · have hne : v ≠ 0 := fun he => eq.mp he.symm hz
      simp [Part.eq_some_iff.mpr hv,flip,hne,hz]
    · have he := (eq.mpr hz).symm
      simp [Part.eq_some_iff.mpr hv,flip,he,hz]
  · intro test
    have mk : Nat.RecursiveIn O (fun v => Part.some (Encodable.encode (select v))) :=
      RecursiveIn.iff_nat.mp (Computable.encode.comp select_comp).computableIn
    refine ⟨fun z => select (if P z then 0 else 1), (mk.comp test).of_eq (fun _ => by simp),
      fun z => ⟨fun b => ?_,fun b => ?_⟩⟩
    · by_cases hz : P z <;> simp [select,hz,eval0,eval1]
    · by_cases hz : P z <;> simp [select,hz,eval0,eval1,h z b]

theorem degree {T : Template m n} (h : T.Represents B P) (O : Set (ℕ →. ℕ)) :
    Jump.Compiles O (T.answer B) ↔
      Nat.RecursiveIn O (fun z => Part.some (if P z then 0 else 1)) :=
  constant_degree (fun z b => (h z b).1) O

end FixedQuery.Promise
