import FixedQuery.DirectMarker
import FixedQuery.Jump

/-!
# One matrix family for two infinitude reductions

For each program number the solutions correspond bijectively to the
halting inputs of that program. Each coordinate bounds the input from
above. This gives both a compiler lower bound for an anchor threshold
and a sentence lower bound with a simultaneous threshold on all columns.
-/
namespace FixedQuery.Tarski

open Nat.Partrec (Code)
open Encodable (encode)
open Computable

theorem hard_family (B : ℕ) (hB : 2 ≤ B) :
    ∃ (n m : ℕ) (a j : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ) (s : Fin (m+1) → Bool),
      Direct.SingleEntry a A s ∧
      (∀ O, Jump.Compiles O (fun z b => ∃ v, Direct.Solves B A s z v ∧ b ≤ v j) →
        Nat.RecursiveIn O Jump.infOracle) ∧
      (∀ z, Runs.InfDomain (Jump.decodeCode z) ↔
        ∀ b, ∃ v, Direct.Solves B A s z v ∧ ∀ i, b ≤ v i) := by
  let S : Set (Fin 2 → ℕ) := {p | ((Jump.decodeCode (p 0)).eval (p 1)).Dom}
  have hS : REPred (fun p => p ∈ S) := by
    have hc : Computable (fun p : Fin 2 → ℕ => Jump.decodeCode (p 0)) :=
      Jump.decodeCode_computable.comp (fin_app.comp Computable.id (const 0))
    have ht : Computable (fun p : Fin 2 → ℕ => p 1) := fin_app.comp Computable.id (const 1)
    exact (Code.eval_part.comp hc ht).dom_re
  obtain ⟨h,l,hf⟩ := Direct.uniform
  obtain ⟨M⟩ := hf S hS B hB
  obtain ⟨m,A,s,entry,eq⟩ := M.matrix
  have floor (z x) (hx : Direct.Solves B A s z x) (i) : M.label x ≤ x i := by
    obtain ⟨_,_,u⟩ := M.bounds z x ((eq z x).mpr hx)
    obtain ⟨k,hk,_,he⟩ := u i
    rw [he]
    exact hk.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < B)))
  have hit (z t : ℕ) : ((Jump.decodeCode z).eval t).Dom ↔
      ∃ x, Direct.Solves B A s z x ∧ M.label x = t :=
    (M.hit z t).trans (exists_congr fun x => and_congr_left' (eq z x))
  let D (z : ℕ) : First.System (Raw.Vec (Direct.width h l)) :=
    ⟨Direct.Solves B A s z, fun _ => true, fun x => x Direct.anchorD⟩
  let marked (z : ℕ) : Compiler.Marked (Jump.decodeCode z) (D z) :=
    ⟨M.label,hit z,fun x y hx hy he =>
      M.single z x y ((eq z x).mpr hx) ((eq z y).mpr hy) he,fun x hx => floor z x hx _⟩
  refine ⟨_,m,Direct.pivotD,Direct.anchorD,A,s,entry,?_,?_⟩
  · rintro O ⟨compiler,hc,ok⟩
    let codeMarked (e : Code) : Compiler.Marked e (D (encode e)) := by
      simpa only [Jump.decodeCode_encode] using marked (encode e)
    obtain ⟨_,hd,he⟩ := Jump.marked_of_inf encode Computable.encode (fun e => D (encode e))
      codeMarked compiler (fun e => ok (encode e)) hc Jump.decodeCode Jump.decodeCode_computable
      (fun x => Iff.rfl)
    exact Jump.normalize_inf hd he
  · intro z
    constructor
    · intro inf b
      obtain ⟨t,ht,dom⟩ := inf b
      obtain ⟨x,hx,rfl⟩ := (hit z t).mp dom
      exact ⟨x,hx,fun i => ht.trans (floor z x hx i)⟩
    · intro all
      apply (Compiler.all_iff (marked z)).mp
      intro b
      obtain ⟨x,hx,hall⟩ := all b
      exact ⟨x,hx,hall _⟩

end FixedQuery.Tarski
