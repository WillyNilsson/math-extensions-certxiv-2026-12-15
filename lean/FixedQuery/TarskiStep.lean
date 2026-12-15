import FixedQuery.SentenceAtom
import FixedQuery.Runs

/-! A semidecision procedure for one application of the satisfaction equations.
The candidate answers zero for truth internally. A negation needs evidence
of a nonzero return, so silence never suffices. -/

namespace FixedQuery.Tarski
open Computable
open Nat.Partrec (Code)
open scoped Classical

private abbrev Request := (ℕ × Code) × ℕ

private noncomputable def test (B : ℕ) (p : Request) (w : ℕ) : Bool :=
  let z := p.1.1
  let c := p.1.2
  let i := p.2.unpair.1
  let x := p.2.unpair.2
  let t := i.pred.unpair.1
  let d := i.pred.unpair.2
  let a := w.unpair.1
  let b := w.unpair.2
  decide (0 < i) && decide (i ≤ z) &&
  (bif decide (t = 4) then
    !(decide ((Code.evaln a c (Nat.pair d x)).getD 0 = 0))
  else bif decide (t = 5) then
    decide (Code.evaln a c (Nat.pair d.unpair.1 x) = some 0) &&
    decide (Code.evaln b c (Nat.pair d.unpair.2 x) = some 0)
  else bif decide (t = 6) then
    decide (Code.evaln a c (Nat.pair d (Nat.pair b x)) = some 0)
  else decide (atom B t d x))

set_option maxHeartbeats 300000 in
private theorem effective (B : ℕ) (hB : 2 ≤ B) : Computable₂ (test B) := by
  apply Computable₂.mk
  have req : Computable fun v : Request × ℕ => v.1.2.unpair :=
    Computable.unpair.comp (snd.comp fst)
  have z : Computable fun v : Request × ℕ => v.1.1.1 := fst.comp (fst.comp fst)
  have c : Computable fun v : Request × ℕ => v.1.1.2 := snd.comp (fst.comp fst)
  have i := fst.comp req
  have x := snd.comp req
  have k := Computable.unpair.comp (Computable.pred.comp i)
  have t := fst.comp k
  have d := snd.comp k
  have a : Computable fun v : Request × ℕ => v.2.unpair.1 :=
    fst.comp (Computable.unpair.comp snd)
  have b : Computable fun v : Request × ℕ => v.2.unpair.2 :=
    snd.comp (Computable.unpair.comp snd)
  have dlo := fst.comp (Computable.unpair.comp d)
  have dhi := snd.comp (Computable.unpair.comp d)
  have probe := Code.primrec_evaln.to_comp.comp
    ((a.pair c).pair (Primrec₂.natPair.to_comp.comp d x))
  have p := Code.primrec_evaln.to_comp.comp
    ((a.pair c).pair (Primrec₂.natPair.to_comp.comp dlo x))
  have q := Code.primrec_evaln.to_comp.comp
    ((b.pair c).pair (Primrec₂.natPair.to_comp.comp dhi x))
  have r := Code.primrec_evaln.to_comp.comp
    ((a.pair c).pair (Primrec₂.natPair.to_comp.comp d (Primrec₂.natPair.to_comp.comp b x)))
  have solution := Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp (const 0) i)
      (Primrec.nat_le.decide.to_comp.comp i z))
    ((Primrec.eq.decide.to_comp.comp t (const 4)).cond
      (Primrec.not.to_comp.comp
        (Primrec.eq.decide.to_comp.comp (probe.option_getD (const 0)) (const 0)))
      ((Primrec.eq.decide.to_comp.comp t (const 5)).cond
        (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp p (const (some 0)))
          (Primrec.eq.decide.to_comp.comp q (const (some 0))))
        ((Primrec.eq.decide.to_comp.comp t (const 6)).cond
          (Primrec.eq.decide.to_comp.comp r (const (some 0)))
          ((atom_uniform B hB).decide.comp (t.pair (d.pair x))))))

  apply solution.of_eq
  intro v
  rfl

noncomputable def step (B z : ℕ) (c : Code) (v : ℕ) : Part ℕ :=
  Runs.witness (test B) ((z,c),v)

theorem step_computable (B : ℕ) (hB : 2 ≤ B) :
    Partrec (fun p : ℕ × Code × ℕ => step B p.1 p.2.1 p.2.2) :=
  (Runs.witness_partrec (effective B hB)).comp
    ((fst.pair (fst.comp snd)).pair (snd.comp snd))

theorem step_cut {B z i x : ℕ} {c : Code} (h : (step B z c (Nat.pair i x)).Dom) :
    0 < i ∧ i ≤ z := by
  obtain ⟨w,hw⟩ := (Runs.witness_dom _ _).mp h
  simp only [test, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_iff] at hw
  exact hw.1

private theorem negative (c : Code) (v : ℕ) (ht : (c.eval v).Dom) :
    (∃ n, (Code.evaln n c v).getD 0 ≠ 0) ↔ ¬ 0 ∈ c.eval v := by
  constructor
  · rintro ⟨n,h⟩ h0
    cases hn : Code.evaln n c v with
    | none => simp [hn] at h
    | some m =>
      have he := Part.mem_unique (Code.evaln_sound (x := m) hn) h0
      simp [hn,he] at h
  · intro hn
    obtain ⟨v',hv'⟩ := Part.dom_iff_mem.mp ht
    obtain ⟨n,h⟩ := Code.evaln_complete.mp hv'
    change Code.evaln n c v = some v' at h
    exact ⟨n,by simpa [h] using (show v' ≠ 0 from fun eq => hn (eq ▸ hv'))⟩

theorem step_succ (B z k x : ℕ) (c : Code) (ht : ∀ v, (c.eval v).Dom) (hz : k+1 ≤ z) :
    (step B z c (Nat.pair (k+1) x)).Dom ↔
      if k.unpair.1 = 4 then ¬ 0 ∈ c.eval (Nat.pair k.unpair.2 x)
      else if k.unpair.1 = 5 then
        0 ∈ c.eval (Nat.pair k.unpair.2.unpair.1 x) ∧
        0 ∈ c.eval (Nat.pair k.unpair.2.unpair.2 x)
      else if k.unpair.1 = 6 then ∃ y, 0 ∈ c.eval (Nat.pair k.unpair.2 (Nat.pair y x))
      else atom B k.unpair.1 k.unpair.2 x := by
  rw [step, Runs.witness_dom]
  by_cases a : k.unpair.1 = 4
  · simp [test,hz,a, ← negative c _ (ht _)]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨_,hw⟩
    · rintro ⟨n,hn⟩
      exact ⟨Nat.pair n 0, by simpa using hn⟩
  by_cases b : k.unpair.1 = 5
  · simp [test,hz,b,Code.evaln_complete]
    constructor
    · rintro ⟨w,h,h'⟩
      exact ⟨⟨_,h⟩,⟨_,h'⟩⟩
    · rintro ⟨⟨u,h⟩,⟨v,h'⟩⟩
      exact ⟨Nat.pair u v, by simpa using And.intro h h'⟩
  by_cases e : k.unpair.1 = 6
  · simp [test,hz,e,Code.evaln_complete]
    constructor
    · rintro ⟨w,h⟩
      exact ⟨_,_,h⟩
    · rintro ⟨y,u,h⟩
      exact ⟨Nat.pair u y, by simpa using h⟩
  simp [test,hz,a,b,e]

end FixedQuery.Tarski
