import FixedQuery.AllTargets
import FixedQuery.DirectMarker
import FixedQuery.Slack

/-!
# One varying right-hand side and long witnesses

The restricted columns are the two disjoint systems. The ordinary columns
are their strict-row slacks and exactly two more natural numbers u,v. The
two extra equations read xₐ − u = b and y_d − v = xₐ − u. Only the first
right-hand side varies. All strict tests are eliminated.
-/
namespace FixedQuery.AllTargets
open Direct Numerical

/-- A fixed mixed system. The first array of unknowns is restricted to the
recurrence range. The second array ranges over all nonnegative integers. -/
def Mixed {I J R : Type} [Fintype I] [Fintype J] [DecidableEq R]
    (B : ℕ) (A : R → I → ℤ) (C : R → J → ℤ) (c : R → ℤ) (target : R)
    (b : ℕ) (x : I → ℕ) (y : J → ℕ) : Prop :=
  (∀ i, rangeB B (x i)) ∧ ∀ r,
    (∑ i, A r i * (x i : ℤ)) + (∑ j, C r j * (y j : ℤ)) =
      if r = target then (b : ℤ) else c r

variable {n m r s B : ℕ}

private abbrev Col (n m : ℕ) := Fin n ⊕ Fin m
private abbrev Row (r s : ℕ) := Fin (r+1) ⊕ Fin (s+1) ⊕ Bool
private abbrev Free (l : Fin (r+1) → Bool) (t : Fin (s+1) → Bool) :=
  Slack.Indices l ⊕ Slack.Indices t ⊕ Bool

private def target : Row r s := .inr (.inr false)
private def first : Row r s := .inl 0
private def second : Row r s := .inr (.inl 0)

variable (L : ℕ → Fin (r+1) → Fin n → ℤ) (R : ℕ → Fin (s+1) → Fin m → ℤ)
    (l : Fin (r+1) → Bool) (t : Fin (s+1) → Bool) (a : Fin n) (d : Fin m)

private def mainRows (z : ℕ) : Row r s → Col n m → ℤ
  | .inl i => Sum.elim (L z i) (fun _ => 0)
  | .inr (.inl j) => Sum.elim (fun _ => 0) (R z j)
  | .inr (.inr false) => Sum.elim (fun i => if a = i then 1 else 0) (fun _ => 0)
  | .inr (.inr true) => Sum.elim (fun i => if a = i then -1 else 0)
      (fun j => if d = j then 1 else 0)

private def ordinary : Row r s → Free l t → ℤ
  | .inl i => Sum.elim (Slack.coeff l i) (fun _ => 0)
  | .inr (.inl j) => Sum.elim (fun _ => 0) (Sum.elim (Slack.coeff t j) (fun _ => 0))
  | .inr (.inr false) => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
      (fun i => if i then 0 else -1))
  | .inr (.inr true) => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
      (fun i => if i then -1 else 1))

private def constants : Row r s → ℤ
  | .inl i => Slack.rhs l i
  | .inr (.inl j) => Slack.rhs t j
  | .inr (.inr _) => 0

private theorem assembly (B z b : ℕ) (x : Raw.Vec n) (y : Raw.Vec m)
    (p : Slack.Indices l → ℕ) (q : Slack.Indices t → ℕ) (u : Bool → ℕ) :
    Mixed B (mainRows L R a d z) (ordinary l t) (constants l t) target b
      (Sum.elim x y) (Sum.elim p (Sum.elim q u)) ↔
    ((∀ i, rangeB B (x i)) ∧ (∀ j, rangeB B (y j))) ∧
    (∀ i, dot (L z i) x + ∑ j, Slack.coeff l i j * (p j : ℤ) = Slack.rhs l i) ∧
    (∀ i, dot (R z i) y + ∑ j, Slack.coeff t i j * (q j : ℤ) = Slack.rhs t i) ∧
    (x a : ℤ) - u false = b ∧ (y d : ℤ) - u true = (x a : ℤ) - u false := by
  simp [Mixed, Sum.forall, Fintype.sum_sum_type, Bool.forall_bool,
    mainRows, ordinary, constants, target, dot, ite_mul]
  omega

private theorem solution_iff (B z b : ℕ) (x : Raw.Vec n) (y : Raw.Vec m) :
    (∃ w, Mixed B (mainRows L R a d z) (ordinary l t) (constants l t) target b
      (Sum.elim x y) w) ↔
    Solves B L l z x ∧ Solves B R t z y ∧ b ≤ x a ∧ b ≤ y d := by
  constructor
  · rintro ⟨w, hw⟩
    let p : Slack.Indices l → ℕ := fun i => w (.inl i)
    let q : Slack.Indices t → ℕ := fun i => w (.inr (.inl i))
    let u : Bool → ℕ := fun i => w (.inr (.inr i))
    have eta : w = Sum.elim p (Sum.elim q u) := by
      funext i
      rcases i with _ | (_ | _) <;> rfl
    rw [eta] at hw
    obtain ⟨⟨hx,hy⟩,hp,hq,hl,hr⟩ := (assembly L R l t a d B z b x y p q u).mp hw
    exact ⟨⟨hx, Slack.sound l _ p hp⟩,⟨hy,Slack.sound t _ q hq⟩,by omega,by omega⟩
  · rintro ⟨⟨hx,hl⟩,⟨hy,hr⟩,ha,hd⟩
    obtain ⟨p,hp,_⟩ := (Slack.convert l (fun i => dot (L z i) x)).mp hl
    obtain ⟨q,hq,_⟩ := (Slack.convert t (fun i => dot (R z i) y)).mp hr
    let u (j : Bool) := if j then y d - b else x a - b
    refine ⟨_,(assembly L R l t a d B z b x y p q u).mpr ⟨⟨hx,hy⟩,hp,hq,?_,?_⟩⟩ <;>
      simp only [u, if_false, if_true, Bool.false_eq_true] <;> omega

/-- The parameter used to select a bound occurs in two distinct entries,
with one entry in each of two different rows and columns. -/
def TwoEntries {I R : Type} (A : ℕ → R → I → ℤ) (p q : R) (u v : I) : Prop :=
  p ≠ q ∧ u ≠ v ∧ (∀ z, A z p u = z ∧ A z q v = z) ∧
  ∀ z w i j, (i ≠ p ∨ j ≠ u) → (i ≠ q ∨ j ≠ v) → A z i j = A w i j

/-- Two designated recurrence columns suffice to certify the size lower
bound in every solution. Which of the two is large can depend on the input. -/
def Long {I J R : Type} [Fintype I] [Fintype J] [DecidableEq R]
    (B : ℕ) (A : R → I → ℤ) (C : R → J → ℤ) (c : R → ℤ) (target : R)
    (a d : I) (f : ℕ → ℕ) : Prop :=
  ∀ b, (∃ x y, Mixed B A C c target b x y) ∧
    ∀ x y, Mixed B A C c target b x y →
      f (First.bits b) < (x a).size ∨ f (First.bits b) < (x d).size

private theorem two_entries {u : Fin n} {v : Fin m}
    (hu : SingleEntry u L l) (hv : SingleEntry v R t) :
    TwoEntries (mainRows L R a d) first second (.inl u) (.inr v) := by
  refine ⟨by simp [first,second], by simp, fun z => ⟨hu.2.1 z,hv.2.1 z⟩, ?_⟩
  intro z w i j h₁ h₂
  rcases i with i | (i | (_ | _)) <;> rcases j with j | j <;> try rfl
  · exact hu.2.2 z w i j (by simpa [first] using h₁)
  · exact hv.2.2 z w i j (by simpa [second] using h₂)

private theorem long_of_paired {z : ℕ} {f : ℕ → ℕ}
    (h : ∀ b : ℕ, (∃ x y, Solves B L l z x ∧ Solves B R t z y ∧ b ≤ x a ∧ b ≤ y d) ∧
      (∀ x y, Solves B L l z x → Solves B R t z y → b ≤ x a → b ≤ y d →
        f (First.bits b) < (x a).size ∨ f (First.bits b) < (y d).size)) :
    Long B (mainRows L R a d z) (ordinary l t) (constants l t) target (.inl a) (.inr d) f := by
  intro b
  constructor
  · obtain ⟨x,y,hxy⟩ := (h b).1
    exact ⟨Sum.elim x y, (solution_iff L R l t a d B z b x y).mpr hxy⟩
  · intro w q hw
    let x := fun i => w (.inl i)
    let y := fun j => w (.inr j)
    have eta : w = Sum.elim x y := by funext i; cases i <;> rfl
    rw [eta] at hw
    obtain ⟨hx,hy,ha,hd⟩ := (solution_iff L R l t a d B z b x y).mp ⟨q,hw⟩
    exact (h b).2 x y hx hy ha hd

section Numbering

variable {I J T : Type} [Fintype I] [Fintype J] [DecidableEq T]
    (ei : I ≃ Fin n) (ej : J ≃ Fin m) (et : T ≃ Fin r)
    {A : T → I → ℤ} {C : T → J → ℤ} {c : T → ℤ} {τ : T} {a d : I}

private theorem renumber (b : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ) :
    Mixed B (fun i j => A (et.symm i) (ei.symm j)) (fun i j => C (et.symm i) (ej.symm j))
      (c ∘ et.symm) (et τ) b x y ↔ Mixed B A C c τ b (x ∘ ei) (y ∘ ej) := by
  unfold Mixed
  apply and_congr
  · exact ei.forall_congr_right.symm
  · rw [← et.forall_congr_right]
    apply forall_congr'
    intro i
    rw [← ei.sum_comp, ← ej.sum_comp]
    simp

private theorem long_numbered {f : ℕ → ℕ} (h : Long B A C c τ a d f) :
    Long B (fun i j => A (et.symm i) (ei.symm j)) (fun i j => C (et.symm i) (ej.symm j))
      (c ∘ et.symm) (et τ) (ei a) (ei d) f := by
  intro b
  constructor
  · obtain ⟨x,y,hxy⟩ := (h b).1
    refine ⟨x ∘ ei.symm, y ∘ ej.symm, (renumber ei ej et b _ _).mpr ?_⟩
    simpa [Function.comp_def] using hxy
  · intro x y hxy
    exact (h b).2 _ _ ((renumber ei ej et b x y).mp hxy)

omit [Fintype I] [DecidableEq T] in
private theorem entries_numbered {A : ℕ → T → I → ℤ} {p q : T} {u v : I}
    (h : TwoEntries A p q u v) :
    TwoEntries (fun z i j => A z (et.symm i) (ei.symm j)) (et p) (et q) (ei u) (ei v) := by
  refine ⟨et.injective.ne h.1, ei.injective.ne h.2.1, ?_, ?_⟩
  · intro z
    simpa using h.2.2.1 z
  · intro z w i j hp hq
    apply h.2.2.2
    · simpa only [Ne, Equiv.symm_apply_eq] using hp
    · simpa only [Ne, Equiv.symm_apply_eq] using hq

end Numbering

private theorem ordinary_bounds (i : Row r s) (j : Free l t) :
    -1 ≤ ordinary l t i j ∧ ordinary l t i j ≤ 1 := by
  rcases i with _ | (_ | (_ | _)) <;> rcases j with _ | (_ | (_ | _)) <;>
    simp [ordinary,Slack.coeff] <;> split <;> decide

private theorem fixed_rhs (i : Row r s) : constants l t i = 0 ∨ constants l t i = -1 := by
  rcases i with _ | (_ | _) <;> simp [constants,Slack.rhs]

/-- Uniform version of Corollary 8.2. The count of restricted columns is
fixed before choosing the base. For that base there is just one family of
matrices. Selecting a bound changes the same integer in two marked entries.
After that choice only one right-hand side varies. -/
theorem uniform_long :
    ∃ n : ℕ, ∀ B : ℕ, 1 < B →
      ∃ (m k : ℕ) (A : ℕ → Fin k → Fin n → ℤ) (C : Fin k → Fin m → ℤ)
        (c : Fin k → ℤ) (τ p q : Fin k) (u v a d : Fin n),
        TwoEntries A p q u v ∧ τ ≠ p ∧ τ ≠ q ∧ a ≠ d ∧
        (∀ i j, -1 ≤ C i j ∧ C i j ≤ 1) ∧ (∀ i, c i = 0 ∨ c i = -1) ∧
        ∀ f : ℕ → ℕ, Computable f → ∃ z, Long B (A z) C c τ a d f := by
  obtain ⟨n,m,base⟩ := templates
  refine ⟨Fintype.card (Col n m), fun B hB => ?_⟩
  obtain ⟨r,s,L,R,l,t,a,d,⟨u,hu⟩,⟨v,hv⟩,he⟩ := base B hB
  let ei := Fintype.equivFin (Col n m)
  let ej := Fintype.equivFin (Free l t)
  let et := Fintype.equivFin (Row r s)
  refine ⟨_,_,fun z i j => mainRows L R a d z (et.symm i) (ei.symm j),
    fun i j => ordinary l t (et.symm i) (ej.symm j), constants l t ∘ et.symm,
    et target,et first,et second,ei (.inl u),ei (.inr v),ei (.inl a),ei (.inr d),
    entries_numbered ei et (two_entries L R l t a d hu hv),
    et.injective.ne (by simp [target,first]),et.injective.ne (by simp [target,second]),
    ei.injective.ne (by simp),fun _ _ => ordinary_bounds _ _ _ _,
    fun _ => fixed_rhs _ _ _,fun f hf => ?_⟩
  obtain ⟨z,hz⟩ := he f hf
  exact ⟨z,long_numbered ei ej et (long_of_paired L R l t a d hz)⟩

/-- For every computable bound there is a fixed system of integer
equations, with all targets attainable and every solution long in at
least one recurrence-restricted coordinate. -/
theorem all_targets (hB : 1 < B) {f : ℕ → ℕ} (hf : Computable f) :
    ∃ (n m k : ℕ) (A : Fin k → Fin n → ℤ) (C : Fin k → Fin m → ℤ)
      (c : Fin k → ℤ) (τ : Fin k), ∀ b,
      (∃ x y, Mixed B A C c τ b x y) ∧
      ∀ x y, Mixed B A C c τ b x y → ∃ i, f (First.bits b) < (x i).size := by
  obtain ⟨n,h⟩ := uniform_long
  obtain ⟨m,k,A,C,c,τ,_,_,_,_,a,d,_,_,_,_,_,_,spec⟩ := h B hB
  obtain ⟨z,hz⟩ := spec f hf
  refine ⟨n,m,k,A z,C,c,τ,fun b => ⟨(hz b).1,fun x y hxy => ?_⟩⟩
  rcases (hz b).2 x y hxy with ha | hd
  · exact ⟨a,ha⟩
  · exact ⟨d,hd⟩

end FixedQuery.AllTargets
