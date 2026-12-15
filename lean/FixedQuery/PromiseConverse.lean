import FixedQuery.Promise

/-!
# Exact spectra and compiler degrees on the sparse affine line

The target coordinate is a free unit column. Changing b therefore leaves
the answer unchanged for every template. A single ordinary program can
search for a solution at b = 0, with no promise on the number of witnesses.
-/
namespace FixedQuery.Promise
open Direct Raw Numerical Computable
open Nat.Partrec (Code)
open Wiring (coord_primrec block_primrec range_primrec)
open scoped Classical

variable {B m n : ℕ}

namespace Template

variable (T : Template m n)

private theorem transfer (z b c : ℕ) (h : T.answer B z b) : T.answer B z c := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨j,hj,hrow⟩ := T.last
  obtain ⟨i,hcol,_⟩ := T.ordinary j hj
  have hi : Fin.last m = i := by
    have hu := hcol 0 (Fin.last m)
    by_contra hn
    simp [hrow,hn] at hu
  subst i
  let y (k : Fin n) := if k = j then c else x k
  refine ⟨y,fun k hk => ?_,fun r => ?_⟩
  · have ne : k ≠ j := by rintro rfl; contradiction
    simpa [y,ne] using hx k hk
  by_cases hr : r = Fin.last m
  · subst r
    simp [dot,hrow,ite_mul,target,T.origin]
    simp [y]
  · have same : dot (T.A z r) y = dot (T.A z r) x := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hkj : k = j
      · subst k
        simp [hcol,hr]
      · simp [y,hkj]
    rw [same,he r]
    simp [target,hr]

theorem invariant (B z b c : ℕ) : T.answer B z b ↔ T.answer B z c :=
  ⟨T.transfer z b c,T.transfer z c b⟩

private theorem finiteSum {X : Type} [Primcodable X] {f : Fin n → X → ℕ}
    (h : ∀ i, Primrec (f i)) : Primrec (fun x => ∑ i, f i x) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact .const 0
  | succ k ih =>
    simp only [Fin.sum_univ_succ]
    exact Primrec.nat_add.comp (h 0) (ih (f := fun i => f i.succ) (fun _ => h _))

private theorem sum_comp (i : Fin (m+1)) (p : ℤ → ℕ) (hp : Primrec (fun z : ℕ => p z)) :
    Primrec (fun q : ℕ × Vec n => ∑ j, p (T.A q.1 i j) * q.2 j) := by
  apply finiteSum (f := fun j (q : ℕ × Vec n) => p (T.A q.1 i j) * q.2 j)
  intro j
  apply Primrec.nat_mul.comp _ ((coord_primrec j).comp .snd)
  by_cases h : i ≠ 0 ∨ j ≠ T.a
  · exact (Primrec.const (p (T.A 0 i j))).of_eq fun q => by rw [T.frozen q.1 0 i j h]
  · push Not at h
    exact (hp.comp Primrec.fst).of_eq fun q => by simp [h,T.entry]

private theorem row_primrec (i : Fin (m+1)) (u : ℤ) :
    PrimrecPred (fun q : ℕ × Vec n => dot (T.A q.1 i) q.2 = u) := by
  have pos := T.sum_comp i Int.toNat (Primrec.id.of_eq fun z => by simp)
  have neg := T.sum_comp i (fun v => (-v).toNat)
    ((Primrec.const 0).of_eq fun z => by simp)
  refine (Primrec.eq.comp (Primrec.nat_add.comp pos (.const (-u).toNat))
    (Primrec.nat_add.comp neg (.const u.toNat))).of_eq fun q => ?_
  have split : dot (T.A q.1 i) q.2 =
      ((∑ j, (T.A q.1 i j).toNat * q.2 j : ℕ) : ℤ) -
      ((∑ j, (-T.A q.1 i j).toNat * q.2 j : ℕ) : ℤ) := by
    rw [Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.natCast_mul,Int.natCast_mul,← sub_mul]
    congr 1
    omega
  omega

/-- All tests are primitive recursive jointly in the coefficient and
candidate vector at a fixed target, without a uniqueness assumption. -/
theorem fiber_primrec (hB : 1 < B) (b : ℕ) :
    PrimrecRel (fun z x => x ∈ T.fiber B z b) := by
  apply PrimrecPred.and _
    (block_primrec (P := fun i (q : ℕ × Vec n) => dot (T.A q.1 i) q.2 = T.target b i)
      (fun i => T.row_primrec i _))
  apply block_primrec (P := fun j (q : ℕ × Vec n) => j ∈ T.J → rangeB B (q.2 j))
  intro j
  by_cases h : j ∈ T.J
  · simpa only [h,true_implies] using (range_primrec hB).comp
      ((coord_primrec j).comp (Primrec.snd (α := ℕ)))
  · exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq fun _ => by simp [h]

/-- One ordinary program recognizes the answer for every b, taking z
alone as its input. -/
theorem program (hB : 1 < B) :
    ∃ c : Code, ∀ z b, T.answer B z b ↔ (c.eval z).Dom := by
  let check (z : ℕ) (x : Vec n) := decide (x ∈ T.fiber B z 0)
  have hc : Computable₂ check := (T.fiber_primrec hB 0).decide.to_comp
  obtain ⟨f,hf,hs,hh⟩ := Wiring.inverse check hc (fun _ => 0) (const 0)
  have hp : Partrec (fun z => (f z 0).map fun _ => 0) :=
    (hf.comp Computable.id (const 0)).map (const 0)
  obtain ⟨c,he⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp)
  refine ⟨c,fun z b => ?_⟩
  rw [T.invariant B z b 0,he]
  change T.answer B z 0 ↔ (f z 0).Dom
  constructor
  · rintro ⟨x,hx⟩
    exact hh z 0 x (decide_eq_true hx) rfl
  · intro hd
    exact ⟨_,of_decide_eq_true (hs z 0 _ (Part.get_mem hd)).1⟩

theorem enumerable (hB : 1 < B) (b : ℕ) : REPred (fun z => T.answer B z b) := by
  obtain ⟨c,hc⟩ := T.program hB
  exact (Code.eval_part.comp (const c) Computable.id).dom_re.of_eq (fun z => (hc z b).symm)

theorem upper (hB : 1 < B) {O : Set (ℕ →. ℕ)} (ho : Nat.RecursiveIn O Jump.haltOracle) :
    Jump.Compiles O (T.answer B) := by
  obtain ⟨c,hc⟩ := T.program hB
  apply (constant_degree hc O).mpr
  let key (z : ℕ) := Nat.pair (Encodable.encode c) z
  have hk : Computable key := Computable.encode.comp ((const c).pair Computable.id)
  have hk' : Nat.RecursiveIn O (fun z => Part.some (key z)) :=
    RecursiveIn.iff_nat.mp hk.computableIn
  apply (ho.comp hk').of_eq
  intro z
  simp [Jump.haltOracle,Jump.halts,Jump.machine,key,Nat.unpair_pair]

end Template

/-- Exact coefficient spectra on a nonconstant affine line of targets
under the empty-or-singleton promise. -/
theorem spectrum (hB : 1 < B) (P : ℕ → Prop) :
    REPred P ↔ ∃ (m n : ℕ) (T : Template m n), T.Represents B P := by
  refine ⟨universal hB,?_⟩
  rintro ⟨_,_,T,h⟩
  exact (T.enumerable hB 0).of_eq (fun z => (h z 0).1)

/-- The upper bound allows arbitrary cardinalities. Necessity follows
already from one template having only empty and singleton fibers.
The oracle is common to all templates. The compiler may depend on the
template, and is required to be uniform in the integer parameter z. -/
theorem compiler_degree (hB : 1 < B) (O : Set (ℕ →. ℕ)) :
    (∀ m n (T : Template m n), Jump.Compiles O (T.answer B)) ↔
      Nat.RecursiveIn O Jump.haltOracle := by
  constructor
  · intro all
    obtain ⟨m,n,T,_,h⟩ := halting hB
    exact (h O).mp (all m n T)
  · exact fun ho _ _ T => T.upper hB ho

end FixedQuery.Promise
