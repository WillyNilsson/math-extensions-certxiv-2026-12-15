import FixedQuery.DirectMarker

/-!
# Every target is feasible and all solutions have a large coordinate

Emit alternating tags and advance past the prescribed size after each
emission. For any two different eligible events, the later anchor is
already large. This applies to every admissible pair without selecting
the first or second event.
-/

namespace FixedQuery.AllTargets

open Nat.Partrec (Code)
open First Emission
open Interface (coefficient coefficient_computable)
open Direct (Family Solves width anchorD pivotD SingleEntry)
open Numerical (rangeB)
open Raw (Vec)

private def parity (i _x : ℕ) : Bool := decide (i % 2 = 1)

private theorem parity_comp : Computable₂ parity :=
  Primrec.eq.decide.to_comp.comp
    (Primrec.nat_mod.to_comp.comp Computable.fst (Computable.const 2)) (Computable.const 1)

variable {α : Type} {S : System α} {f : ℕ → ℕ}

private theorem later (e : Trace S) (hg : ∀ i, e.input (i+1) = advance f (S.anchor (e.row i)))
    {b i j : ℕ} (hi : b ≤ S.anchor (e.row i)) (h : i < j) :
    f (bits b) < (S.anchor (e.row j)).size := by
  apply large_after f hi
  rw [← hg i]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with he|hl
  · subst j
    exact e.floor _
  · exact (e.floor _).trans (e.increasing hl).le

/-- Only cofinality requires alternation. Distinct tags suffice for the
lower bound because they force two different stages of the same trace. -/
theorem alternating [Primcodable α] (M : Presentation α) (hf : Computable f) :
    ∃ p : Code, ∀ b : ℕ,
      (∀ j : Bool, ∃ x, (M.system p).valid x ∧ (M.system p).tag x = j ∧
        b ≤ (M.system p).anchor x) ∧
      (∀ x y, (M.system p).valid x → (M.system p).valid y →
        (M.system p).tag x ≠ (M.system p).tag y →
        b ≤ (M.system p).anchor x → b ≤ (M.system p).anchor y →
        f (bits b) < ((M.system p).anchor x).size ∨
          f (bits b) < ((M.system p).anchor y).size) := by
  obtain ⟨p,hp⟩ := program_exists M parity (advance f) parity_comp (advance_computable hf)
  obtain ⟨e,_,ht,hg,_⟩ := trace_of_program hp parity_comp (advance_computable hf) (advance_gt f)
  refine ⟨p,fun b => ⟨?_,?_⟩⟩
  · intro j
    let i := 2 * b + j.toNat
    refine ⟨e.row i,e.valid _,(ht i).trans ?_,(show b ≤ i by unfold i; omega).trans
      ((e.input_floor _).trans (e.floor _))⟩
    cases j <;> simp [parity,i,Nat.add_mod]
  · intro x y hx hy hd hb hc
    obtain ⟨i,rfl⟩ := (e.cover x).mp hx
    obtain ⟨j,rfl⟩ := (e.cover y).mp hy
    rcases Nat.lt_trichotomy i j with hij|hij|hij
    · exact Or.inr (later e hg hb hij)
    · subst j
      exact (hd rfl).elim
    · exact Or.inl (later e hg hc hij)

/-- The coefficient is a power of B encoding a program. Its label is the
second argument of the relation represented by the matrix. -/
private def requests (B : ℕ) (j : Bool) : Set (Fin 2 → ℕ) :=
  {a | ∃ p : Code, coefficient B p = a 0 ∧ Emitted p (j,a 1)}

private theorem requests_re (B : ℕ) (j : Bool) : REPred (fun a => a ∈ requests B j) := by
  let test (a : Fin 2 → ℕ) (v : Code × ℕ) :=
    cond (decide (coefficient B v.1 = a 0) && certificate (v.1,j,a 1) v.2) (some 0) none
  have ht : Computable₂ test := by
    open Computable in
    exact (Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp ((coefficient_computable B).comp (fst.comp snd))
        (fin_app.comp fst (const 0)))
      (certificate_computable.comp
        ((fst.comp snd).pair ((const j).pair (fin_app.comp fst (const 1))))
        (snd.comp snd))).cond (const (some 0)) (const none)
  apply (Partrec.rfindOpt ((Computable.bind_decode_iff (f := test)).mpr ht)).dom_re.of_eq
  intro a
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨i,u,hi⟩
    rw [Option.mem_def,Option.bind_eq_some_iff] at hi
    obtain ⟨⟨p,t⟩,_,hy⟩ := hi
    simp only [test,cond_eq_ite] at hy
    split at hy
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_iff] at h
      exact ⟨p,h.1,(emitted_iff _ _).mpr ⟨t,h.2⟩⟩
    · contradiction
  · rintro ⟨p,hp,he⟩
    obtain ⟨t,ht⟩ := (emitted_iff _ _).mp he
    exact ⟨Encodable.encode (p,t),0,by simp [test,hp,ht]⟩

private noncomputable def tagged {B h l : ℕ} {j : Bool} (hB : 1 < B)
    (M : Family (requests B j) B h l) : Tag B j (width h l) where
  form := M.form
  a := anchorD
  label := M.label
  decode := M.decode
  accept := M.accept
  test := M.test
  spec := M.spec
  single := M.single
  anchor := M.anchor
  bounds := M.bounds
  supported z x hx := by
    obtain ⟨p,hp,_⟩ := (M.hit z (M.label x)).mpr ⟨x,hx,rfl⟩
    exact ⟨Encodable.encode p,hp.symm⟩
  hit p t := by
    rw [← M.hit]
    constructor
    · exact fun h => ⟨p,rfl,h⟩
    · rintro ⟨q,hq,h⟩
      have he : q = p := Encodable.encode_injective ((Nat.pow_right_inj hB).mp hq)
      exact he ▸ h

/-- The two widths are fixed before the base. Even after fixing the base,
both integer matrices and their marked entries are fixed before choosing
the computable bound. The numerical coefficient can depend on that bound,
and the target varies only after the coefficient is fixed. -/
theorem templates :
    ∃ (n m : ℕ), ∀ B : ℕ, 1 < B →
      ∃ (r s : ℕ) (L : ℕ → Fin (r+1) → Fin n → ℤ) (R : ℕ → Fin (s+1) → Fin m → ℤ)
        (l : Fin (r+1) → Bool) (t : Fin (s+1) → Bool) (a : Fin n) (d : Fin m),
        (∃ i : Fin n, SingleEntry i L l) ∧ (∃ i : Fin m, SingleEntry i R t) ∧
        ∀ f : ℕ → ℕ, Computable f → ∃ z, ∀ b : ℕ,
          (∃ x y, Solves B L l z x ∧ Solves B R t z y ∧ b ≤ x a ∧ b ≤ y d) ∧
          (∀ x y, Solves B L l z x → Solves B R t z y → b ≤ x a → b ≤ y d →
            f (bits b) < (x a).size ∨ f (bits b) < (y d).size) := by
  obtain ⟨h,k,all⟩ := Direct.uniform
  refine ⟨width h k,width h k,fun B hB => ?_⟩
  obtain ⟨P⟩ := all (requests B false) (requests_re _ _) B hB
  obtain ⟨Q⟩ := all (requests B true) (requests_re _ _) B hB
  obtain ⟨r,L,l,hl,el⟩ := P.matrix
  obtain ⟨s,R,t,ht,er⟩ := Q.matrix
  let M := Tag.realize hB (tagged hB P) (tagged hB Q)
  refine ⟨r,s,L,R,l,t,anchorD,anchorD,⟨pivotD,hl⟩,⟨pivotD,ht⟩,fun f hf => ?_⟩
  obtain ⟨p,hp⟩ := alternating M.toPresentation hf
  let z := coefficient B p
  refine ⟨z,fun b => ⟨?_,?_⟩⟩
  · obtain ⟨x,hx,tx,bx⟩ := (hp b).1 false
    obtain ⟨y,hy,ty,by'⟩ := (hp b).1 true
    cases x with
    | inr _ => exact Bool.noConfusion (show true = false from tx)
    | inl x =>
      cases y with
      | inl _ => exact Bool.noConfusion (show false = true from ty)
      | inr y => exact ⟨x,y,(el z x).mp hx,(er z y).mp hy,bx,by'⟩
  · intro x y hx hy bx by'
    exact (hp b).2 (.inl x) (.inr y) ((el z x).mpr hx) ((er z y).mpr hy)
      (by exact Bool.false_ne_true) bx by'

end FixedQuery.AllTargets
