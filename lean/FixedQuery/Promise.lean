import FixedQuery.PromiseSpec
import FixedQuery.Slack

/-!
# Finite-fiber hardness on a fixed line

A sparse homogeneous system has a unique completion after adding one
ordinary slack for each strict row. Append the isolated ordinary
coordinate y with equation y = b. The dimensions, target line and
recurrence columns are fixed before the input program is chosen.
-/

namespace FixedQuery.Promise
open Direct Raw Numerical Computable
open Nat.Partrec (Code)

variable {m n B : ℕ} {a : Fin n} {P : ℕ → Prop}
    {A : ℕ → Fin (m+1) → Fin n → ℤ} {s : Fin (m+1) → Bool}

namespace Lift
noncomputable section

private abbrev Col (n : ℕ) (s : Fin (m+1) → Bool) :=
  Option (Fin n ⊕ Slack.Indices s)

private abbrev size (n : ℕ) (s : Fin (m+1) → Bool) := Fintype.card (Col n s)

private def E (n : ℕ) (s : Fin (m+1) → Bool) : Col n s ≃ Fin (size n s) :=
  Fintype.equivFin _

private def old (s : Fin (m+1) → Bool) (j : Fin n) : Fin (size n s) := E n s (some (.inl j))

private def component (A : ℕ → Fin (m+1) → Fin n → ℤ) (s : Fin (m+1) → Bool)
    (z : ℕ) (i : Fin (m+1)) : Col n s → ℤ
  | none => 0
  | some (.inl j) => A z i j
  | some (.inr j) => Slack.coeff s i j

private def matrix (A : ℕ → Fin (m+1) → Fin n → ℤ) (s : Fin (m+1) → Bool)
    (z : ℕ) (i : Fin (m+2)) (j : Fin (size n s)) : ℤ :=
  Fin.lastCases (motive := fun _ => ℤ) (if j = E n s none then 1 else 0)
    (fun r => component A s z r ((E n s).symm j)) i

private theorem original (z : ℕ) (i : Fin (m+1)) (j : Fin n) :
    matrix A s z i.castSucc (old s j) = A z i j := by
  simp [matrix,old,component]

private theorem at_last (z : ℕ) (j : Fin (size n s)) :
    matrix A s z (Fin.last (m+1)) j = if j = E n s none then 1 else 0 :=
  Fin.lastCases_last

private theorem ordinary_row (j : Option (Slack.Indices s)) (z : ℕ) (i : Fin (m+2)) :
    matrix A s z i (E n s (j.map Sum.inr)) =
      if i = (j.elim (Fin.last (m+1)) (fun k => k.val.castSucc)) then 1 else 0 := by
  cases i using Fin.lastCases with
  | last =>
    cases j with
    | none => simp [at_last]
    | some j => simp [at_last,Ne.symm (Fin.castSucc_ne_last j.val)]
  | cast i =>
    cases j with
    | none => simp [matrix,component]
    | some j => simp [matrix,component,Slack.coeff]

private theorem fresh (s : Fin (m+1) → Bool) (j : Option (Slack.Indices s)) :
    E n s (j.map Sum.inr) ∉ Set.range (old (n := n) s) := by
  rintro ⟨k,h⟩
  cases j <;> simp [old] at h

private theorem identify (s : Fin (m+1) → Bool) {j : Fin (size n s)}
    (h : j ∉ Set.range (old (n := n) s)) :
    ∃ k : Option (Slack.Indices s), j = E n s (k.map Sum.inr) := by
  obtain ⟨_|(i|i),rfl⟩ := (E n s).surjective j
  · exact ⟨none,rfl⟩
  · exact (h ⟨i,rfl⟩).elim
  · exact ⟨some i,rfl⟩

private theorem ordinary_unique (j k : Option (Slack.Indices s))
    (h : j.elim (Fin.last (m+1)) (fun u => u.val.castSucc) =
      k.elim (Fin.last (m+1)) (fun u => u.val.castSucc)) : j = k := by
  cases j with
  | none =>
    cases k with
    | none => rfl
    | some k => exact ((Fin.castSucc_ne_last k.val) h.symm).elim
  | some j =>
    cases k with
    | none => exact ((Fin.castSucc_ne_last j.val) h).elim
    | some k => exact congrArg some (Subtype.ext (Fin.castSucc_inj.mp h))

private theorem away {i : Fin (m+1)} {j : Fin n}
    (h : i.castSucc ≠ 0 ∨ old s j ≠ old s a) : i ≠ 0 ∨ j ≠ a := by
  by_contra! contra
  exact h.elim (fun hi => hi (by simp [contra.1])) (fun hj => hj (congrArg (old s) contra.2))

private theorem thin (sp : Sparse a A) : Sparse (old s a) (matrix A s) := by
  constructor
  · intro z i j h
    by_cases hj : j ∈ Set.range (old (n := n) s)
    · obtain ⟨k,rfl⟩ := hj
      cases i using Fin.lastCases with
      | last => simp [at_last,old]
      | cast i => rw [original]; exact sp.1 z i k (away h)
    · obtain ⟨k,rfl⟩ := identify s hj
      rw [ordinary_row]
      split <;> simp
  · intro j
    by_cases hj : j ∈ Set.range (old (n := n) s)
    · obtain ⟨k,rfl⟩ := hj
      obtain ⟨p,q,r,h⟩ := sp.2 k
      refine ⟨p.castSucc,q.castSucc,r.castSucc,fun z i he => ?_⟩
      cases i using Fin.lastCases with
      | last => simp [at_last,old] at he
      | cast i =>
        rw [original] at he
        simpa only [Fin.castSucc_inj] using h z i he
    · obtain ⟨k,rfl⟩ := identify s hj
      refine ⟨k.elim (Fin.last (m+1)) (fun u => u.val.castSucc),0,0,fun z i he => ?_⟩
      rw [ordinary_row] at he
      exact .inl (by_contra fun ne => he (if_neg ne))

private def build (single : SingleEntry a A s) (sp : Sparse a A) :
    Template (m+1) (size n s) where
  A := matrix A s
  a := old s a
  J := Set.range (old s)
  u := Fin.lastCases 0 (Slack.rhs s)
  pivot := ⟨a,rfl⟩
  entry z := by
    simpa only [Fin.castSucc_zero] using
      (original (A := A) (s := s) z 0 a).trans (single.2.1 z)
  frozen z w i j h := by
    by_cases hj : j ∈ Set.range (old (n := n) s)
    · obtain ⟨k,rfl⟩ := hj
      cases i using Fin.lastCases with
      | last => rw [at_last,at_last]
      | cast i => rw [original,original]; exact single.2.2 z w i k (away h)
    · obtain ⟨k,rfl⟩ := identify s hj
      rw [ordinary_row,ordinary_row]
  sparse := thin sp
  origin := Fin.lastCases_last
  targets i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [Fin.lastCases_castSucc,Slack.rhs]
      split <;> simp
  ordinary j hj := by
    obtain ⟨v,rfl⟩ := identify s hj
    refine ⟨_,ordinary_row v,?_⟩
    intro k hk he
    obtain ⟨w,rfl⟩ := identify s hk
    rw [ordinary_row] at he
    have eq := ordinary_unique v w (by_contra fun ne => he (if_neg ne))
    rw [eq]
  last := ⟨_,fresh s none,at_last⟩

private def slacks (x : Vec (size n s)) (k : Slack.Indices s) := x (E n s (some (.inr k)))

private theorem split_dot (z : ℕ) (i : Fin (m+1)) (x : Vec (size n s)) :
    dot (matrix A s z i.castSucc) x =
      dot (A z i) (x ∘ old s) + ∑ k, Slack.coeff s i k * (slacks x k : ℤ) := by
  unfold dot
  rw [← (E n s).sum_comp,Fintype.sum_option,Fintype.sum_sum_type]
  simp [matrix,component,old,slacks]

private theorem last_dot (z : ℕ) (x : Vec (size n s)) :
    dot (matrix A s z (Fin.last (m+1))) x = x (E n s none) := by
  simp [dot,at_last,ite_mul]

private theorem decompose (single : SingleEntry a A s) (sp : Sparse a A)
    (B z b : ℕ) (x : Vec (size n s)) :
    x ∈ (build single sp).fiber B z b ↔
      (∀ j, rangeB B ((x ∘ old s) j)) ∧ x (E n s none) = b ∧
        ∀ i, dot (A z i) (x ∘ old s) + ∑ k, Slack.coeff s i k * (slacks x k : ℤ) =
          Slack.rhs s i := by
  unfold Template.fiber
  rw [Set.mem_ofPred_eq, Fin.forall_fin_succ']
  apply and_congr
  · exact ⟨fun h j => h _ ⟨j,rfl⟩,fun h _ ⟨j,e⟩ => e ▸ h j⟩
  rw [and_comm]
  apply and_congr
  · simp [Template.target,build,last_dot]
  · refine forall_congr' fun i => ?_
    simp [Template.target,build,split_dot]

private def assemble (s : Fin (m+1) → Bool) (x : Vec n) (y : Slack.Indices s → ℕ) (b : ℕ)
    (j : Fin (size n s)) : ℕ :=
  ((E n s).symm j).elim b (Sum.elim x y)

private theorem extend_solution (single : SingleEntry a A s) (sp : Sparse a A)
    (z b : ℕ) {x : Vec n} (sol : Solves B A s z x) :
    ∃! y, y ∈ (build single sp).fiber B z b ∧ y ∘ old s = x := by
  have one := (Slack.convert s (fun i => dot (A z i) x)).mp sol.2
  obtain ⟨y,hy⟩ := one.exists
  let w := assemble s x y b
  have hw : w ∘ old s = x := by funext i; simp [w,assemble,old]
  have hs : slacks w = y := by funext j; simp [slacks,w,assemble]
  have hb : w (E n s none) = b := by simp [w,assemble]
  refine ⟨w,⟨(decompose single sp B z b w).mpr ?_,hw⟩,?_⟩
  · rw [hw,hs]
    exact ⟨sol.1,hb,hy⟩
  · rintro u ⟨hit,hu⟩
    obtain ⟨_,ub,us⟩ := (decompose single sp B z b u).mp hit
    rw [hu] at us
    have same : slacks u = y := one.unique us hy
    funext j
    obtain ⟨_|(i|i),rfl⟩ := (E n s).surjective j
    · exact ub.trans hb.symm
    · exact congrFun (hu.trans hw.symm) i
    · exact congrFun (same.trans hs.symm) i

private theorem projects (single : SingleEntry a A s) (sp : Sparse a A)
    {z b : ℕ} {u : Vec (size n s)} (h : u ∈ (build single sp).fiber B z b) :
    Solves B A s z (u ∘ old s) := by
  obtain ⟨mem,_,eq⟩ := (decompose single sp B z b u).mp h
  exact ⟨mem,Slack.sound s (fun i => dot (A z i) (u ∘ old s)) (slacks u) eq⟩

/-- On every right-hand side, restriction to the old columns maps the
entire mixed fiber bijectively to the old homogeneous solution set. -/
theorem bijection (single : SingleEntry a A s) (sp : Sparse a A) :
    ∃ (d : ℕ) (T : Template (m+1) d) (ι : Fin n → Fin d),
      Function.Injective ι ∧ Set.range ι = T.J ∧ ι a = T.a ∧
      ∀ B z b, (∀ u ∈ T.fiber B z b, Solves B A s z (u ∘ ι)) ∧
        ∀ x, Solves B A s z x → ∃! u, u ∈ T.fiber B z b ∧ u ∘ ι = x := by
  refine ⟨_,build single sp,old s,?_,rfl,rfl,fun B z b =>
    ⟨fun _ h => projects single sp h,fun _ h => extend_solution single sp z b h⟩⟩
  intro i j h
  simpa [old] using h

end
end Lift

/-- Every enumerable spectrum occurs on a fixed line of empty or
singleton fibers. The positions of the restricted columns and the single
varying coefficient are fixed independently of both z and b. -/
theorem universal (hB : 1 < B) (hP : REPred P) :
    ∃ (r d : ℕ) (T : Template r d), T.Represents B P := by
  obtain ⟨n,m,a,A,s,entry,sp,hit,one⟩ := (sparse_spectrum hB P).mp hP
  obtain ⟨d,T,ι,_,_,_,lift⟩ := Lift.bijection entry sp
  refine ⟨_,d,T,fun z b => ?_⟩
  obtain ⟨back,forward⟩ := lift B z b
  constructor
  · rw [hit]
    exact ⟨fun ⟨u,hu⟩ => ⟨_,back u hu⟩, fun ⟨x,hx⟩ =>
      let ⟨u,hu,_⟩ := (forward x hx).exists
      ⟨u,hu⟩⟩
  · intro u hu v hv
    have theSame := one z _ _ (back v hv) (back u hu)
    exact (forward _ (back u hu)).unique ⟨hu,rfl⟩ ⟨hv,theSame⟩

private theorem halts_re : REPred Jump.halts := by
  have machine : Computable Jump.machine :=
    (Primrec.ofNat Code).to_comp.comp (fst.comp unpair)
  exact (Code.eval_part.comp machine (snd.comp unpair)).dom_re

/-- The parameter is the input itself, with no power substitution.
Every request satisfies the finite-fiber promise, including all no
instances. The lower bound needs only one evaluation at b = 0. -/
theorem halting (hB : 1 < B) :
    ∃ (r d : ℕ) (T : Template r d), T.Represents B Jump.halts ∧
      ∀ O, Jump.Compiles O (T.answer B) ↔ Nat.RecursiveIn O Jump.haltOracle := by
  obtain ⟨r,d,T,h⟩ := universal hB halts_re
  exact ⟨r,d,T,h,degree h⟩

end FixedQuery.Promise
