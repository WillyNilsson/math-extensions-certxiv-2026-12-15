import FixedQuery.SentenceExpress
import FixedQuery.Runs

/-!
# Uniform semidecision of positive existential truth

The syntax check is exact, including the reserved zeros in order and
membership atoms. A single program searches for a pair of finite runs
at a conjunction, or a value and a finite run at a binder. Its recursive
calls are justified by strict descent in the formula code.
-/

namespace FixedQuery.Tarski
open Computable
open Nat.Partrec (Code)
open scoped Classical

private def legalAtom (t d : ℕ) : Bool :=
  decide (t = 0) || (decide (t = 1) && decide (d.unpair.2.unpair.2 = 0)) ||
    decide (t = 2) || (decide (t = 3) && decide (d.unpair.2 = 0))

private theorem legalAtom_comp : Computable₂ legalAtom := by
  apply Computable₂.mk
  have t : Computable fun v : ℕ × ℕ => v.1 := fst
  have k : Computable fun v : ℕ × ℕ => v.2.unpair.2 := snd.comp (Computable.unpair.comp snd)
  have l := snd.comp (Computable.unpair.comp k)
  exact Primrec.or.to_comp.comp
    (Primrec.or.to_comp.comp
      (Primrec.or.to_comp.comp (Primrec.eq.decide.to_comp.comp t (const 0))
        (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp t (const 1))
          (Primrec.eq.decide.to_comp.comp l (const 0))))
      (Primrec.eq.decide.to_comp.comp t (const 2)))
    (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp t (const 3))
      (Primrec.eq.decide.to_comp.comp k (const 0)))

private noncomputable def accepts (B : ℕ) (p : Code × ℕ) (w : ℕ) : Bool :=
  let z := p.2.unpair.1
  let x := p.2.unpair.2
  let t := z.pred.unpair.1
  let d := z.pred.unpair.2
  let a := w.unpair.1
  let b := w.unpair.2
  decide (0 < z) &&
  (bif decide (t = 5) then
    (Code.evaln a p.1 (Nat.pair d.unpair.1 x)).isSome &&
    (Code.evaln b p.1 (Nat.pair d.unpair.2 x)).isSome
  else bif decide (t = 6) then
    (Code.evaln a p.1 (Nat.pair d (Nat.pair b x))).isSome
  else legalAtom t d && decide (atom B t d x))

private theorem accepts_comp (B : ℕ) (hB : 2 ≤ B) : Computable₂ (accepts B) := by
  apply Computable₂.mk
  have req : Computable fun v : (Code × ℕ) × ℕ => v.1.2.unpair :=
    Computable.unpair.comp (snd.comp fst)
  have c : Computable fun v : (Code × ℕ) × ℕ => v.1.1 := fst.comp fst
  have z := fst.comp req
  have x := snd.comp req
  have k := Computable.unpair.comp (Computable.pred.comp z)
  have t := fst.comp k
  have d := snd.comp k
  have a : Computable fun v : (Code × ℕ) × ℕ => v.2.unpair.1 :=
    fst.comp (Computable.unpair.comp snd)
  have b : Computable fun v : (Code × ℕ) × ℕ => v.2.unpair.2 :=
    snd.comp (Computable.unpair.comp snd)
  have dlo := fst.comp (Computable.unpair.comp d)
  have dhi := snd.comp (Computable.unpair.comp d)
  have p := Code.primrec_evaln.to_comp.comp
    ((a.pair c).pair (Primrec₂.natPair.to_comp.comp dlo x))
  have q := Code.primrec_evaln.to_comp.comp
    ((b.pair c).pair (Primrec₂.natPair.to_comp.comp dhi x))
  have r := Code.primrec_evaln.to_comp.comp
    ((a.pair c).pair (Primrec₂.natPair.to_comp.comp d (Primrec₂.natPair.to_comp.comp b x)))
  have sol := Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp (const 0) z)
    ((Primrec.eq.decide.to_comp.comp t (const 5)).cond
      (Primrec.and.to_comp.comp (Primrec.option_isSome.to_comp.comp p)
        (Primrec.option_isSome.to_comp.comp q))
      ((Primrec.eq.decide.to_comp.comp t (const 6)).cond
        (Primrec.option_isSome.to_comp.comp r)
        (Primrec.and.to_comp.comp (legalAtom_comp.comp t d)
          ((atom_uniform B hB).decide.comp (t.pair (d.pair x))))))
  exact sol.of_eq fun _ => rfl

private theorem finite_run (e : Code) (x : ℕ) :
    (e.eval x).Dom ↔ ∃ n, (Code.evaln n e x).isSome = true := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨n,hn⟩ := Code.evaln_complete.mp h
    change Code.evaln n e x = some y at hn
    exact ⟨n,by simp [hn]⟩
  · rintro ⟨n,hn⟩
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hn
    exact ⟨y,Code.evaln_sound hy⟩

private def triggered (e : Code) (z x : ℕ) : Prop := (e.eval (Nat.pair z x)).Dom

private theorem trigger_succ (B : ℕ) (e : Code)
    (he : e.eval = fun y => Runs.witness (accepts B) (e,y)) (k x : ℕ) :
    triggered e (k+1) x ↔
      if k.unpair.1 = 5 then triggered e k.unpair.2.unpair.1 x ∧ triggered e k.unpair.2.unpair.2 x
      else if k.unpair.1 = 6 then ∃ y, triggered e k.unpair.2 (Nat.pair y x)
      else legalAtom k.unpair.1 k.unpair.2 = true ∧ atom B k.unpair.1 k.unpair.2 x := by
  rw [triggered,he,Runs.witness_dom]
  by_cases a : k.unpair.1 = 5
  · simp [accepts,a,triggered,finite_run]
    constructor
    · rintro ⟨w,h,h'⟩
      exact ⟨⟨_,h⟩,⟨_,h'⟩⟩
    · rintro ⟨⟨u,h⟩,⟨v,h'⟩⟩
      exact ⟨Nat.pair u v, by simpa using And.intro h h'⟩
  by_cases b : k.unpair.1 = 6
  · simp [accepts,b,triggered,finite_run]
    constructor
    · rintro ⟨w,h⟩
      exact ⟨_,_,h⟩
    · rintro ⟨y,u,h⟩
      exact ⟨Nat.pair u y, by simpa using h⟩
  simp [accepts,a,b]

private theorem legalAtom_sound (t d : ℕ) (h : legalAtom t d = true) :
    t ≠ 4 ∧ Positive (Nat.pair t d + 1) := by
  simp only [legalAtom, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
  rcases h with ((rfl | ⟨rfl,h⟩) | rfl) | ⟨rfl,h⟩
  · refine ⟨by decide, ?_⟩
    simpa [Emit.add] using Positive.add d.unpair.1 d.unpair.2.unpair.1 d.unpair.2.unpair.2
  · refine ⟨by decide, ?_⟩
    have e : Nat.pair d.unpair.1 (Nat.pair d.unpair.2.unpair.1 0) = d := by
      rw [← h, Nat.pair_unpair, Nat.pair_unpair]
    simpa only [Emit.le,e] using Positive.le d.unpair.1 d.unpair.2.unpair.1
  · exact ⟨by decide, by simpa [Emit.const] using Positive.const d.unpair.1 d.unpair.2⟩
  · refine ⟨by decide, ?_⟩
    have e : Nat.pair d.unpair.1 0 = d := by rw [← h, Nat.pair_unpair]
    simpa only [Emit.range,e] using Positive.range d.unpair.1

private theorem trigger_sound (B : ℕ) (e : Code)
    (he : e.eval = fun y => Runs.witness (accepts B) (e,y)) (z x : ℕ) :
    triggered e z x → Positive z ∧ sat B z x := by
  induction z using Nat.strong_induction_on generalizing x with
  | h z ih =>
    cases z with
    | zero => simp [triggered,he,Runs.witness_dom,accepts]
    | succ k =>
      rw [trigger_succ B e he, sat_succ]
      have hd := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      by_cases a : k.unpair.1 = 5
      · simp only [a, if_true, show (5:ℕ) ≠ 4 by decide, if_false]
        rintro ⟨p,q⟩
        obtain ⟨hp,sp⟩ := ih _ ((Nat.unpair_left_le _).trans_lt hd) x p
        obtain ⟨hq,sq⟩ := ih _ ((Nat.unpair_right_le _).trans_lt hd) x q
        exact ⟨by simpa only [Emit.conj,Nat.pair_unpair,← a] using Positive.conj hp hq,sp,sq⟩
      by_cases b : k.unpair.1 = 6
      · simp only [b,if_true, show (6:ℕ) ≠ 4 by decide, show (6:ℕ) ≠ 5 by decide, if_false]
        rintro ⟨y,h⟩
        obtain ⟨hp,sp⟩ := ih _ hd _ h
        exact ⟨by simpa only [Emit.ex,← b,Nat.pair_unpair] using Positive.ex hp,y,sp⟩
      simp only [a,b,if_false]
      rintro ⟨h,s⟩
      obtain ⟨ne,hp⟩ := legalAtom_sound _ _ h
      rw [if_neg ne,Nat.pair_unpair] at *
      exact ⟨hp,s⟩

private theorem trigger_complete (B : ℕ) (e : Code)
    (he : e.eval = fun y => Runs.witness (accepts B) (e,y)) (z x : ℕ) (h : Positive z) :
    sat B z x → triggered e z x := by
  induction h generalizing x with
  | add | le | const | range =>
    simp [Emit.add,Emit.le,Emit.const,Emit.range,trigger_succ B e he,sat_succ,legalAtom]
  | conj _ _ ih ih' =>
    rw [Emit.sat_conj]
    simp only [Emit.conj,trigger_succ B e he,Nat.unpair_pair,if_true]
    exact And.imp (ih _) (ih' _)
  | ex _ ih =>
    rw [Emit.sat_ex]
    simp only [Emit.ex,trigger_succ B e he,Nat.unpair_pair,show (6:ℕ) ≠ 5 by decide,if_false,if_true]
    exact Exists.imp fun _ => ih _

/-- Uniformly in both the formula and its environment, the set of true
positive codes is recursively enumerable. All nonpositive codes are excluded. -/
theorem positive_re_pair (B : ℕ) (hB : 2 ≤ B) :
    REPred (fun p : ℕ × ℕ => Positive p.1 ∧ sat B p.1 p.2) := by
  have hc : Partrec₂ (fun e y => Runs.witness (accepts B) (e,y)) :=
    Runs.witness_partrec (accepts_comp B hB)
  obtain ⟨e,he⟩ := Code.fixed_point₂ hc
  apply (Code.eval_part.comp (const e) Primrec₂.natPair.to_comp).dom_re.of_eq
  rintro ⟨z,x⟩
  exact ⟨trigger_sound B e he z x,fun h => trigger_complete B e he z x h.1 h.2⟩

/-- Uniform semidecision with the all-zero initial environment. -/
theorem positive_re (B : ℕ) (hB : 2 ≤ B) : REPred (fun z => Positive z ∧ sat B z 0) :=
  Partrec.comp (positive_re_pair B hB) (Computable.id.pair (const 0))

end FixedQuery.Tarski
