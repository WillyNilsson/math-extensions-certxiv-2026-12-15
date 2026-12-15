import FixedQuery.Sentence
import FixedQuery.Jump

/-!
# Compiling truth tables to single sentence codes

Both the list of questions and the Boolean procedure interpreting the
answers are ordinary computable functions. The compiler considers all
answer strings of the required length, including the empty string for a
computation asking no questions. It uses no oracle.
-/

namespace FixedQuery.Tarski
open Computable

open scoped Classical in
noncomputable def infBit (z : ℕ) : Bool := decide (Runs.InfDomain (Jump.decodeCode z))

theorem infBit_iff (z : ℕ) :
    infBit z = true ↔ Runs.InfDomain (Jump.decodeCode z) := by
  classical
  exact decide_eq_true_iff

/-- Nonadaptive truth-table reducibility to infinitude. The list length
may grow with the input. The Boolean postprocessor is total on all lists. -/
def TTInf (P : ℕ → Prop) : Prop :=
  ∃ q : ℕ → List ℕ, Computable q ∧ ∃ accept : ℕ → List Bool → Bool,
    Computable₂ accept ∧ ∀ z, P z ↔ accept z ((q z).map infBit) = true

namespace TTInf

private def flip (p : ℕ) := Nat.pair 4 p + 1
private def both (p q : ℕ) := Nat.pair 5 (Nat.pair p q) + 1
private def either (p q : ℕ) := flip (both (flip p) (flip q))

private theorem flip_comp : Computable flip :=
  (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 4) .id)).to_comp

private theorem both_comp : Computable₂ both :=
  (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 5) Primrec₂.natPair)).to_comp

private theorem either_comp : Computable₂ either :=
  flip_comp.comp (both_comp.comp (flip_comp.comp fst) (flip_comp.comp snd))

private theorem sat_flip (B p x : ℕ) : sat B (flip p) x ↔ ¬ sat B p x := by
  simp [flip, sat_succ]

private theorem sat_both (B p q x : ℕ) :
    sat B (both p q) x ↔ sat B p x ∧ sat B q x := by
  simp [both, sat_succ]

private theorem sat_either (B p q x : ℕ) :
    sat B (either p q) x ↔ sat B p x ∨ sat B q x := by
  simp only [either,sat_flip,sat_both]
  exact ⟨fun h => or_iff_not_imp_left.mpr (fun hp => not_not.mp (fun hq => h ⟨hp,hq⟩)),
    fun h ⟨hp,hq⟩ => h.elim hp hq⟩

private def strings (n : ℕ) : List (List Bool) :=
  Nat.rec (motive := fun _ => List (List Bool)) [[]]
    (fun _ s => s.map (List.cons false) ++ s.map (List.cons true)) n

private theorem strings_comp : Computable strings := by
  let step (_ : ℕ) (p : ℕ × List (List Bool)) :=
    p.2.map (List.cons false) ++ p.2.map (List.cons true)
  have hc : Primrec₂ step := by
    open Primrec in
      exact list_append.comp
        ((Primrec.snd.comp Primrec.snd).list_map (list_cons.comp (Primrec.const false) Primrec.snd))
        ((Primrec.snd.comp Primrec.snd).list_map (list_cons.comp (Primrec.const true) Primrec.snd))
  exact (Computable.nat_rec Computable.id (const [[]]) hc.to_comp)

private theorem strings_spec (n : ℕ) (w : List Bool) :
    w ∈ strings n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [strings]
  | succ n ih =>
    change w ∈ ((strings n).map (List.cons false) ++ (strings n).map (List.cons true)) ↔ _
    cases w with
    | nil => simp
    | cons b w => cases b <;> simp [ih]

private def fold {A : Type} (join : ℕ → ℕ → ℕ) (z : ℕ) (f : A → ℕ) (l : List A) :=
  l.foldl (fun c i => join c (f i)) z

private theorem fold_comp {X A : Type} [Primcodable X] [Primcodable A] (a : A)
    {join : ℕ → ℕ → ℕ} (hj : Computable₂ join) (z : ℕ)
    {f : X → A → ℕ} (hf : Computable₂ f) {l : X → List A} (hl : Computable l) :
    Computable (fun x => fold join z (f x) (l x)) := by
  let step (x : X) (p : ℕ × ℕ) := join p.2 (f x ((l x).getD p.1 a))
  have hs : Computable₂ step :=
    hj.comp (snd.comp snd) (hf.comp fst
      ((Primrec.list_getD a).to_comp.comp (hl.comp fst) (fst.comp snd)))
  refine (nat_rec (list_length.comp hl) (const z) hs).of_eq fun x => ?_
  have h (n : ℕ) (hn : n ≤ (l x).length) :
      Nat.rec (motive := fun _ => ℕ) z (fun k c => step x (k,c)) n =
        fold join z (f x) ((l x).take n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ht : n < (l x).length := hn
      rw [List.take_succ_eq_append_getElem ht]
      simp only [step,ih ht.le,fold,List.foldl_append,List.foldl_cons,List.foldl_nil]
      simp [List.getD_eq_getElem?_getD, ht]
  simpa using h _ (Nat.le_refl _)

private theorem sat_all {A : Type} (B x : ℕ) (f : A → ℕ) (l : List A) (z : ℕ) :
    sat B (fold both z f l) x ↔ sat B z x ∧ ∀ j ∈ l, sat B (f j) x := by
  induction l generalizing z with
  | nil => simp [fold]
  | cons i l ih =>
    change sat B (fold both (both z (f i)) f l) x ↔ _
    simp [ih,sat_both,and_assoc]

private theorem sat_any {A : Type} (B x : ℕ) (f : A → ℕ) (l : List A) (z : ℕ) :
    sat B (fold either z f l) x ↔ sat B z x ∨ ∃ j ∈ l, sat B (f j) x := by
  induction l generalizing z with
  | nil => simp [fold]
  | cons i l ih =>
    change sat B (fold either (either z (f i)) f l) x ↔ _
    simp [ih,sat_either,or_assoc]

variable {B : ℕ} {g : ℕ → ℕ}

private def bitCode (g : ℕ → ℕ) (q : List ℕ) (w : List Bool) (i : ℕ) : ℕ :=
  let c := g (q.getD i 0)
  cond (w.getD i false) c (flip c)

private theorem bit_spec (hg : ∀ z x, sat B (g z) x ↔ Runs.InfDomain (Jump.decodeCode z))
    (q : List ℕ) (w : List Bool) (i x : ℕ) :
    sat B (bitCode g q w i) x ↔ w.getD i false = infBit (q.getD i 0) := by
  unfold bitCode
  cases w.getD i false <;>
    simp [sat_flip,hg,← infBit_iff]

private def clause (g : ℕ → ℕ) (q : List ℕ) (w : List Bool) :=
  fold both (flip 0) (bitCode g q w) (List.range q.length)

private theorem clause_comp (hg : Computable g) : Computable₂ (clause g) := by
  have hb : Computable₂ (fun p : List ℕ × List Bool => bitCode g p.1 p.2) := by
    have hc : Computable (fun p : (List ℕ × List Bool) × ℕ => g (p.1.1.getD p.2 0)) :=
      hg.comp ((Primrec.list_getD 0).to_comp.comp (fst.comp fst) snd)
    exact Computable.cond ((Primrec.list_getD false).to_comp.comp (snd.comp fst) snd)
      hc (flip_comp.comp hc)
  exact fold_comp 0 both_comp (flip 0) hb
    (Primrec.list_range.to_comp.comp (list_length.comp fst))

private theorem clause_spec (hg : ∀ z x, sat B (g z) x ↔ Runs.InfDomain (Jump.decodeCode z))
    (q : List ℕ) (w : List Bool) (hw : w.length = q.length) (x : ℕ) :
    sat B (clause g q w) x ↔ w = q.map infBit := by
  simp only [clause,sat_all,sat_flip,sat_zero,not_false_eq_true,true_and,
    List.mem_range,bit_spec hg]
  constructor
  · intro h
    apply List.ext_getElem (by simp [hw])
    intro i h₁ h₂
    have hi : i < q.length := by simpa using h₂
    simpa [List.getD_eq_getElem?_getD,h₁,hi] using h i hi
  · rintro rfl i hi
    simp [List.getD_eq_getElem?_getD,hi]

private def branch (g : ℕ → ℕ) (q : ℕ → List ℕ) (accept : ℕ → List Bool → Bool)
    (z : ℕ) (w : List Bool) :=
  cond (accept z w) (clause g (q z) w) 0

private def compile (g : ℕ → ℕ) (q : ℕ → List ℕ) (accept : ℕ → List Bool → Bool)
    (z : ℕ) := fold either 0 (branch g q accept z) (strings (q z).length)

private theorem compile_comp (hg : Computable g) {q : ℕ → List ℕ} (hq : Computable q)
    {accept : ℕ → List Bool → Bool} (ha : Computable₂ accept) :
    Computable (compile g q accept) := by
  have hb : Computable₂ (branch g q accept) :=
    Computable.cond ha ((clause_comp hg).comp (hq.comp fst) snd) (const 0)
  exact fold_comp [] either_comp 0 hb (strings_comp.comp (list_length.comp hq))

private theorem compile_spec (hg : ∀ z x, sat B (g z) x ↔ Runs.InfDomain (Jump.decodeCode z))
    (q : ℕ → List ℕ) (accept : ℕ → List Bool → Bool) (z x : ℕ) :
    sat B (compile g q accept z) x ↔ accept z ((q z).map infBit) = true := by
  simp only [compile,sat_any,sat_zero,false_or,strings_spec]
  constructor
  · rintro ⟨w,hw,h⟩
    cases he : accept z w with
    | false => simp [branch,he,sat_zero] at h
    | true =>
      simp only [branch,he,cond_true] at h
      rw [← (clause_spec hg (q z) w hw x).mp h]
      exact he
  · intro h
    refine ⟨(q z).map infBit, List.length_map _, ?_⟩
    simp only [branch,h,cond_true]
    exact (clause_spec hg _ _ (List.length_map _) _).mpr rfl

/-- A computable map from INF instances to sentences lifts to a many-one
reduction for every nonadaptive truth table on INF. The single resulting
sentence has the desired truth value in every environment. -/
theorem to_sat {P : ℕ → Prop} (ht : TTInf P)
    (h : ∃ g : ℕ → ℕ, Computable g ∧
      ∀ z x, sat B (g z) x ↔ Runs.InfDomain (Jump.decodeCode z)) :
    ∃ G : ℕ → ℕ, Computable G ∧ ∀ z x, sat B (G z) x ↔ P z := by
  obtain ⟨q,hq,accept,ha,he⟩ := ht
  obtain ⟨g,hg,hs⟩ := h
  exact ⟨compile g q accept,compile_comp hg hq ha,
    fun z x => (compile_spec hs q accept z x).trans (he z).symm⟩

end TTInf
end FixedQuery.Tarski
