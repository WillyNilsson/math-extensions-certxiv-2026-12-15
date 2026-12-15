import FixedQuery.SentenceBind
import FixedQuery.SentenceExtract
import FixedQuery.SentenceFamily
import FixedQuery.TarskiUpper
import FixedQuery.Spectrum
import FixedQuery.Second

/-!
# The compiler and truth degrees for actual codes

The upper and lower bounds use the same numbering and the same predicate
of satisfaction. The positive compiler can be partial away from its
promise. The input coefficient is expanded into a formula of additions.
No program cost bound is required of the output programs.
-/
namespace FixedQuery.Tarski

open scoped Classical
variable {O : Set (ℕ →. ℕ)}

/-- Even an oracle compiler defined only on positive existential queries
decides infinitude. -/
theorem lower (B : ℕ) (hB : 2 ≤ B) (h : PositivePromise B O) :
    Nat.RecursiveIn O Jump.infOracle := by
  obtain ⟨_,_,_,j,A,s,pivot,hard,_⟩ := hard_family B hB
  exact hard O (extract_partial (P := fun z b => ∃ v, Direct.Solves B A s z v ∧ b ≤ v j)
    (express_line B pivot j) h)

private theorem restrict_positive (B : ℕ) (h : Jump.Compiles O (sat B)) :
    PositivePromise B O := by
  obtain ⟨d,hd,ok⟩ := h
  exact PositiveCompiler.promise ⟨d,hd,fun z _ => ok z⟩

theorem compiler_degree (B : ℕ) (hB : 2 ≤ B) (O : Set (ℕ →. ℕ)) :
    Jump.Compiles O (sat B) ↔ Nat.RecursiveIn O Jump.infOracle :=
  ⟨fun h => lower B hB (restrict_positive B h), upper B hB⟩

theorem positive_degree (B : ℕ) (hB : 2 ≤ B) (O : Set (ℕ →. ℕ)) :
    PositivePromise B O ↔ Nat.RecursiveIn O Jump.infOracle :=
  ⟨lower B hB, fun h => restrict_positive B (upper B hB h)⟩

theorem compiler_domains (B : ℕ) (hB : 2 ≤ B) (O : Set (ℕ →. ℕ)) :
    Jump.Compiles O (sat B) ↔
      ∀ g : ℕ →. ℕ, Nat.RecursiveIn {Jump.haltOracle} g →
        Nat.RecursiveIn O (fun x => Part.some (if (g x).Dom then 0 else 1)) :=
  (compiler_degree B hB O).trans Jump.second_jump

/-- All reduction outputs have the same truth value in every environment. -/
theorem inf_reduces (B : ℕ) (hB : 2 ≤ B) :
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ z x, sat B (g z) x ↔ Runs.InfDomain (Jump.decodeCode z) := by
  obtain ⟨_,_,_,_,_,_,pivot,_,high⟩ := hard_family B hB
  obtain ⟨g,hg,h⟩ := express_unbounded B pivot
  exact ⟨g,hg,fun z x => (h z x).trans (high z).symm⟩

theorem positive_hard (B : ℕ) (hB : 2 ≤ B) (P : ℕ → Prop) (hP : REPred P) :
    Express B (fun z _ => P z) := by
  obtain ⟨_,a,all⟩ := Direct.uniform_spectrum
  obtain ⟨_,A,s,pivot,holds,_⟩ := all P hP B hB
  apply (express_line B pivot a).ex.of_iff
  intro z x
  rw [holds]
  constructor
  · rintro ⟨_,v,hv,_⟩
    exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨0,v,hv,by simp⟩

/-- Code truth with all free variables set to zero. Closing free
variables with zero suffices. The hard instances ignore the environment. -/
noncomputable def truth (B : ℕ) (z : ℕ) : Part ℕ :=
  Part.some (if sat B z 0 then 0 else 1)

theorem truth_degree (B : ℕ) (hB : 2 ≤ B) (O : Set (ℕ →. ℕ)) :
    Nat.RecursiveIn O (truth B) ↔ Nat.RecursiveIn O Jump.infOracle := by
  constructor
  · intro h
    obtain ⟨g,hg,ok⟩ := inf_reduces B hB
    have q : Nat.RecursiveIn O (fun z => Part.some (g z)) :=
      RecursiveIn.iff_nat.mp hg.computableIn
    exact (h.comp q).of_eq (fun z => by simp [truth,ok,Jump.infOracle])
  · intro h
    obtain ⟨d,hd,ok⟩ := upper B hB h
    have cv : Computable (fun y : ℕ => 1 - y) :=
      Primrec.nat_sub.to_comp.comp (Computable.const 1) Computable.id
    have run : Partrec (fun n : ℕ => ((Jump.decodeCode n).eval 0).map (fun y => 1-y)) :=
      (Nat.Partrec.Code.eval_part.comp Jump.decodeCode_computable
        (Computable.const 0)).map (cv.comp Computable.snd).to₂
    apply ((Partrec.nat_iff.mp run).recursiveIn.comp hd).of_eq
    intro z
    obtain ⟨r,hr⟩ := Part.dom_iff_mem.mp ((ok z).total 0)
    have e := (ok z).spec 0
    rw [Part.eq_some_iff.mpr hr,Part.mem_some_iff] at e
    change (Part.some (Encodable.encode (d z)) >>= fun k => ((Jump.decodeCode k).eval 0).map (fun y => 1-y)) = _
    simp [Part.eq_some_iff.mpr hr,truth]
    split <;> rename_i hh
    · have h' : 0 ≠ r := fun h' => e.mp h' hh
      omega
    · have h' := e.mpr hh
      omega

end FixedQuery.Tarski
