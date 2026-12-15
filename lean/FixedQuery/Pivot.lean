import FixedQuery.Marker
import FixedQuery.DirectMarker

/-!
# An exact pivot for the original power family

The old homogeneous summands in a marked equation may themselves contain
its marked column. Keep all old coordinates, append a copy of the anchor,
and use the copy solely for the changing summand and its defining equality.
This preserves the full tuple up to a primitive recursive bijection and
forces the collected coefficient in the first row to be exactly z.
-/

namespace FixedQuery.Wiring
open Raw Numerical Anchor

namespace Pivot
open Direct (dot)

variable {B n : ℕ} {a : Fin n} {form : ℕ → Raw.Form (Fin n)}

/-- Erase the last coordinate. -/
def old (x : Vec (n+1)) : Vec n := fun i => x i.castSucc

/-- Adjoin a copy of the original anchor after the old slots. -/
def copy (a : Fin n) (x : Vec n) : Vec (n+1) := Fin.lastCases (x a) x

@[simp] theorem copy_old (a : Fin n) (x : Vec n) (i : Fin n) :
    copy a x i.castSucc = x i := Fin.lastCases_castSucc _

@[simp] theorem copy_last (a : Fin n) (x : Vec n) :
    copy a x (Fin.last n) = x a := Fin.lastCases_last

@[simp] theorem old_copy (a : Fin n) (x : Vec n) : old (copy a x) = x :=
  funext (copy_old a x)

theorem copy_of_eq {y : Vec (n+1)} (h : y (Fin.last n) = y a.castSucc) :
    copy a (old y) = y := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [copy_last]; exact h.symm
  | cast j => exact copy_old a (old y) j

theorem old_primrec : Primrec (old (n := n)) := by
  apply Primrec.fin_curry.mpr
  exact ((Primrec.fin_curry₁ (f := Function.swap (old (n := n)))).mpr
    (fun i => coord_primrec i.castSucc)).swap

theorem copy_primrec (a : Fin n) : Primrec (copy a) := by
  apply Primrec.fin_curry.mpr
  suffices h : Primrec₂ (Function.swap (copy a)) from h.swap
  apply Primrec.fin_curry₁.mpr
  intro i
  induction i using Fin.lastCases with
  | last => exact (coord_primrec a).of_eq (fun x => (copy_last a x).symm)
  | cast j => exact (coord_primrec j).of_eq (fun x => (copy_old a x j).symm)

/-- In particular, adding the copy does not change any lower or upper
bound imposed on every coordinate. -/
theorem copy_all (a : Fin n) (x : Vec n) (P : ℕ → Prop) :
    (∀ i, P (copy a x i)) ↔ ∀ i, P (x i) := by
  rw [Fin.forall_fin_succ']
  simp only [copy_old, copy_last]
  exact ⟨And.left, fun h => ⟨h, h a⟩⟩

/- The fixed-row collection follows the private construction in
DirectMatrix, here for an arbitrary number of old columns. -/
variable {I : Type}

private def weights (f : I → Fin n) : Raw.Term I → Fin n → ℤ
  | .var i => fun j => if f i = j then 1 else 0
  | .lit _ => fun _ => 0
  | .add t u => fun j => weights f t j + weights f u j

private theorem dot_add (a b : Fin n → ℤ) (x : Raw.Vec n) :
    dot (fun j => a j + b j) x = dot a x + dot b x := by
  simp only [dot, add_mul, Finset.sum_add_distrib]

private theorem dot_sub (a b : Fin n → ℤ) (x : Raw.Vec n) :
    dot (fun j => a j - b j) x = dot a x - dot b x := by
  simp only [dot, sub_mul, Finset.sum_sub_distrib]

private theorem dot_weights (f : I → Fin n) {t : Raw.Term I} (ht : Hom t) (x : Raw.Vec n) :
    dot (weights f t) x = (t.val (x ∘ f) : ℤ) := by
  induction ht with
  | var i => simp [weights, dot, ite_mul, Raw.Term.val]
  | zero => simp [weights, dot, Raw.Term.val]
  | add _ _ p q => rw [weights, dot_add, p, q, Raw.Term.val, Int.natCast_add]

private def Fixed (U : ℕ → Prop) (P : Raw.Vec n → Prop) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Fin n → ℤ) (strict : Fin m → Bool),
    ∀ x, (∀ j, U (x j)) → (P x ↔ ∀ i, if strict i then dot (A i) x < 0 else dot (A i) x = 0)

variable {U : ℕ → Prop} {P Q : Raw.Vec n → Prop}

private theorem Fixed.empty (e : ∀ x, (∀ j, U (x j)) → P x) : Fixed U P :=
  ⟨0, Fin.elim0, Fin.elim0, fun x hx => ⟨fun _ i => i.elim0, fun _ => e x hx⟩⟩

private theorem Fixed.single (a : Fin n → ℤ) (s : Bool)
    (he : ∀ x, P x ↔ if s then dot a x < 0 else dot a x = 0) : Fixed U P := by
  refine ⟨1,fun _ => a,fun _ => s,fun x _ => ?_⟩
  exact (he x).trans ⟨fun h _ => h, fun h => h 0⟩

private theorem Fixed.both (p : Fixed U P) (q : Fixed U Q) : Fixed U (fun x => P x ∧ Q x) := by
  obtain ⟨m,A,s,ha⟩ := p
  obtain ⟨k,C,t,hc⟩ := q
  refine ⟨m+k,Fin.append A C,Fin.append s t,fun x hx => ?_⟩
  simp only [ha x hx, hc x hx]
  constructor
  · rintro ⟨h₁,h₂⟩ i
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left, Fin.append_left]; exact h₁ j
    | right j => rw [Fin.append_right, Fin.append_right]; exact h₂ j
  · intro rows
    constructor
    · exact fun i => by simpa only [Fin.append_left] using rows (i.castAdd k)
    · exact fun i => by simpa only [Fin.append_right] using rows (i.natAdd m)

private theorem Fixed.all {k : ℕ} {T : Fin k → Raw.Vec n → Prop} (ht : ∀ i, Fixed U (T i)) :
    Fixed U (fun x => ∀ i, T i x) := by
  induction k with
  | zero => exact Fixed.empty (fun _ _ i => i.elim0)
  | succ k ih =>
    have tail := ih (T := fun i => T i.succ) (fun i => ht i.succ)
    have eq : (fun x => ∀ i, T i x) = (fun x => T 0 x ∧ ∀ i : Fin k, T i.succ x) :=
      funext fun _ => propext Fin.forall_fin_succ
    rw [eq]
    exact (ht 0).both tail

private theorem fixed_positive {F : Raw.Form (Fin n)} (hf : Positive F) :
    Fixed U (fun x => F.holds U x) := by
  induction hf with
  | @eq a b ha hb =>
    apply Fixed.single (fun j => weights id a j - weights id b j) false
    intro x
    simp only [Raw.Form.holds, Bool.false_eq_true, if_false, dot_sub, dot_weights id ha,
      dot_weights id hb, Function.comp_id, sub_eq_zero, Int.natCast_inj]
  | @lt a b ha hb =>
    apply Fixed.single (fun j => weights id a j - weights id b j) true
    intro x
    simp only [Raw.Form.holds, if_true, dot_sub, dot_weights id ha, dot_weights id hb,
      Function.comp_id, sub_neg, Int.ofNat_lt, Nat.not_le]
  | mem i => exact Fixed.empty (fun _ hx => hx i)
  | both _ _ a b => exact a.both b
  | block _ ih => exact Fixed.all ih

/-- A collected matrix for the enlarged tuple. The first equality is
marked. The range checks are kept explicit for arbitrary raw formulas. -/
def Collected (B : ℕ) (g : ℕ → Form (Fin (n+1))) : Prop :=
  ∃ (m : ℕ) (A : ℕ → Fin (m+1) → Fin (n+1) → ℤ) (s : Fin (m+1) → Bool),
    Direct.SingleEntry (Fin.last n) A s ∧
    ∀ z y, Direct.Solves B A s z y ↔
      (∀ i, rangeB B (y i)) ∧ (g z).holds (rangeB B) y

private theorem collect {F : Form (Fin (n+1))} {u v : Term (Fin n)}
    (hf : Positive F) (hu : Hom u) (hv : Hom v) :
    Collected B (markedForm F (u.ren Fin.castSucc) (v.ren Fin.castSucc) (Fin.last n)) := by
  obtain ⟨m,C,s,hc⟩ := fixed_positive (U := rangeB B) hf
  let row : ℕ → Fin (n+1) → ℤ := fun z =>
    Fin.lastCases (z : ℤ) (fun j => weights id u j - weights id v j)
  have he (z : ℕ) (y : Vec (n+1)) :
      dot (row z) y = 0 ↔
        z * y (Fin.last n) + u.val (old y) = v.val (old y) := by
    have d : dot (row z) y =
        dot (fun j => weights id u j - weights id v j) (old y) +
        ((z * y (Fin.last n) : ℕ) : ℤ) := by
      unfold dot
      rw [Fin.sum_univ_castSucc]
      simp only [row, Fin.lastCases_last, Fin.lastCases_castSucc, old, Int.natCast_mul]
    rw [d, dot_sub, dot_weights id hu, dot_weights id hv, Function.comp_id]
    omega
  refine ⟨m,fun z => Fin.cons (row z) C,Fin.cons false s,
    ⟨Fin.cons_zero _ _,?_,?_⟩,?_⟩
  · intro z
    simp [row]
  · intro z w i j h
    cases i using Fin.cases with
    | zero =>
      have hj := h.resolve_left (not_not.mpr rfl)
      cases j using Fin.lastCases with
      | last => exact (hj rfl).elim
      | cast j => simp [row]
    | succ i => simp only [Fin.cons_succ]
  · intro z y
    simp only [Direct.Solves, Fin.forall_fin_succ (n := m), Fin.cons_zero, Fin.cons_succ,
      Bool.false_eq_true, if_false, he, markedForm_iff, term_ren]
    apply and_congr_right
    intro hy
    rw [← hc y hy]
    exact and_comm

end Pivot

open Pivot (copy old Collected)
variable {B n : ℕ} {a : Fin n} {form : ℕ → Form (Fin n)}

/-- Split off the varying occurrence without assuming that either fixed
term omits the original pivot. This part is independent of range support. -/
theorem OneRow.splitPivot (p : OneRow B a form) :
    ∃ g : ℕ → Form (Fin (n+1)), OneRow B (Fin.last n) g ∧ Collected B g ∧
      ∀ z y, (g z).holds (rangeB B) y ↔
        y (Fin.last n) = y a.castSucc ∧ (form z).holds (rangeB B) (old y) := by
  obtain ⟨F,u,v,hf,hu,hv,_,he⟩ := p
  let G := Form.both (.eq (.var (Fin.last n)) (.var a.castSucc)) (F.ren Fin.castSucc)
  have hg : Positive G := .both (.eq (.var _) (.var _)) (hf.ren Fin.castSucc)
  refine ⟨markedForm G (u.ren Fin.castSucc) (v.ren Fin.castSucc) (Fin.last n),
    ⟨_,_,_,hg,hu.ren Fin.castSucc,hv.ren Fin.castSucc,rfl,markedForm_iff _ _ _ _⟩,
    Pivot.collect hg hu hv,?_⟩
  intro z y
  rw [markedForm_iff, he]
  simp only [G, Form.holds, Term.val, form_ren, term_ren, Pivot.old, and_assoc]
  apply and_congr_right
  intro h
  rw [h]
  rfl

/-- Bi-implication in the original coordinates and an explicit inverse
law on the enlarged solution set. -/
def Pivot.Transport (B : ℕ) (a : Fin n) (form : ℕ → Form (Fin n))
    (g : ℕ → Form (Fin (n+1))) : Prop :=
  ∀ z y, (g z).holds (rangeB B) y ↔
    y (Fin.last n) = y a.castSucc ∧ (form z).holds (rangeB B) (old y)

theorem Pivot.Transport.copy_iff {g : ℕ → Form (Fin (n+1))}
    (h : Pivot.Transport B a form g) (z : ℕ) (x : Vec n) :
    (g z).holds (rangeB B) (copy a x) ↔ (form z).holds (rangeB B) x := by
  simp [h z]

/-- Equivalence of the full solution types, before quotienting by labels
or restricting the coefficient to powers. -/
def Pivot.Transport.equiv {g : ℕ → Form (Fin (n+1))}
    (h : Pivot.Transport B a form g) (z : ℕ) :
    {x : Vec n // (form z).holds (rangeB B) x} ≃
      {y : Vec (n+1) // (g z).holds (rangeB B) y} where
  toFun x := ⟨copy a x.val, (h.copy_iff z x.val).mpr x.property⟩
  invFun y := ⟨old y.val, ((h z y.val).mp y.property).2⟩
  left_inv x := Subtype.ext (Pivot.old_copy a x.val)
  right_inv y := Subtype.ext (Pivot.copy_of_eq ((h z y.val).mp y.property).1)

variable {S : Set (Fin 2 → ℕ)}

/-- A marker with the old labeling on the old coordinates. Every original
growth bound holds on the new coordinate because its value is copied. -/
theorem Marker.splitPivot (M : Marker S B n a) (hB : 1 < B) :
    ∃ N : Marker S B (n+1) (Fin.last n),
      Pivot.Transport B a M.form N.form ∧ N.label = M.label ∘ old ∧
      ∃ (m : ℕ) (A : ℕ → Fin (m+1) → Fin (n+1) → ℤ) (s : Fin (m+1) → Bool),
        Direct.SingleEntry (Fin.last n) A s ∧
        ∀ z y, Direct.Solves B A s z y ↔ (N.form z).holds (rangeB B) y := by
  classical
  obtain ⟨g,row,⟨m,A,s,pivot,mat⟩,h⟩ := M.row.splitPivot
  have tr : Pivot.Transport B a M.form g := h
  have hp : PrimrecRel (fun z y => (g z).holds (rangeB B) y) := by
    obtain ⟨F,u,v,_,_,_,he,_⟩ := row
    rw [he]
    exact marked_primrec hB F u v _
  have full (z : ℕ) (y : Vec (n+1)) (hy : (g z).holds (rangeB B) y) :
      ∃ N : ℕ, y (Fin.last n) = term B N ∧
        ∀ i, ∃ k : ℕ, M.label (old y) ≤ k ∧ k ≤ 3 * N ∧ y i = term B k := by
    obtain ⟨ha,hx⟩ := (h z y).mp hy
    obtain ⟨N,hn,hk⟩ := M.bounds z (old y) hx
    refine ⟨N,ha.trans hn,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => rw [ha]; exact hk a
    | cast j => exact hk j
  refine ⟨⟨g,row,M.label ∘ old,M.decode.comp Pivot.old_primrec.to_comp,
    _,hp.decide.to_comp,fun _ _ => decide_eq_true_iff,?_,?_,?_,?_,full⟩,
    tr,rfl,m,A,s,pivot,?_⟩
  · intro z y hy
    exact M.support z (old y) ((h z y).mp hy).2
  · intro e t
    rw [M.hit]
    constructor
    · rintro ⟨x,hx,hl⟩
      exact ⟨copy a x, (tr.copy_iff _ _).mpr hx, by simp [hl]⟩
    · rintro ⟨y,hy,hl⟩
      exact ⟨old y,((h _ y).mp hy).2,hl⟩
  · intro z y y' hy hy' hl
    obtain ⟨ha,hx⟩ := (h z y).mp hy
    obtain ⟨ha',hx'⟩ := (h z y').mp hy'
    have same := M.single z _ _ hx hx' hl
    exact (Pivot.copy_of_eq ha).symm.trans ((congrArg (copy a) same).trans
      (Pivot.copy_of_eq ha'))
  · intro z y y' hy hy' he
    obtain ⟨ha,hx⟩ := (h z y).mp hy
    obtain ⟨ha',hx'⟩ := (h z y').mp hy'
    exact M.anchor z _ _ hx hx' (ha.symm.trans (he.trans ha'))
  · intro z y
    rw [mat]
    refine ⟨And.right,fun hy => ⟨?_,hy⟩⟩
    intro i
    obtain ⟨_,_,hk⟩ := full z y hy
    obtain ⟨k,_,_,eq⟩ := hk i
    exact ⟨k,eq⟩

/-- Original power markers, now with an exact single matrix entry.
Both arities and the original anchor are chosen before the base. -/
theorem marker_exact (S : Set (Fin 2 → ℕ)) (hS : REPred (fun a => a ∈ S)) :
    ∃ (n : ℕ) (a : Fin n), ∀ B : ℕ, 1 < B →
      ∃ (M : Marker S B n a) (N : Marker S B (n+1) (Fin.last n)),
        Pivot.Transport B a M.form N.form ∧ N.label = M.label ∘ old ∧
        ∃ (m : ℕ) (A : ℕ → Fin (m+1) → Fin (n+1) → ℤ) (s : Fin (m+1) → Bool),
          Direct.SingleEntry (Fin.last n) A s ∧
          ∀ z y, Direct.Solves B A s z y ↔ (N.form z).holds (rangeB B) y := by
  obtain ⟨n,a,h⟩ := marker S hS
  refine ⟨n,a,fun B hB => ?_⟩
  obtain ⟨M⟩ := h B hB
  exact ⟨M,M.splitPivot hB⟩

end FixedQuery.Wiring
