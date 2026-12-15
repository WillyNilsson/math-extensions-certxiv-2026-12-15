import FixedQuery.SentenceExpress
import FixedQuery.Jump

/-!
# From a compiler for positive formulas to an ordinary family of deciders

On parameter z ask the compiler for the code representing the z-th row.
Run its answer on the environment with the numerical input at the head
and a zero tail. The oracle is used only to obtain a program code.
-/

namespace FixedQuery.Tarski

open Nat.Partrec (Code)
open Computable
open Encodable (encode)

/-- Outside the positive fragment the compiler's code is unconstrained. -/
def PositiveCompiler (B : ℕ) (O : Set (ℕ →. ℕ)) : Prop :=
  ∃ compiler : ℕ → Code,
    Nat.RecursiveIn O (fun z => Part.some (encode (compiler z))) ∧
    ∀ z, Positive z → Compiler.Decides (compiler z) (sat B z)

/-- The stronger promise version permits divergence outside the fragment.
On every promised code it has to return an actual ordinary decider. -/
def PositivePromise (B : ℕ) (O : Set (ℕ →. ℕ)) : Prop :=
  ∃ compiler : ℕ →. ℕ, Nat.RecursiveIn O compiler ∧
    ∀ z, Positive z → ∃ c : Code, encode c ∈ compiler z ∧ Compiler.Decides c (sat B z)

theorem PositiveCompiler.promise {B : ℕ} {O : Set (ℕ →. ℕ)} (h : PositiveCompiler B O) :
    PositivePromise B O := by
  obtain ⟨d,hd,ok⟩ := h
  exact ⟨_,hd,fun z hz => ⟨d z,Part.mem_some_iff.mpr rfl,ok z hz⟩⟩

theorem extract_partial {B : ℕ} {P : ℕ → ℕ → Prop} {O : Set (ℕ →. ℕ)}
    (e : Express B (fun z x => P z (lookup x 0))) (h : PositivePromise B O) :
    Jump.Compiles O P := by
  obtain ⟨g,hg,hp,he⟩ := e
  obtain ⟨compiler,hc',answer⟩ := h
  choose d hd ok using fun z => answer (g z) (hp z)
  have hc : Partrec₂ (fun c : Code => fun b => c.eval (Nat.pair b 0)) :=
    Code.eval_part.comp fst (Primrec₂.natPair.to_comp.comp snd (const 0))
  obtain ⟨make,hm,run⟩ := Runs.specialize_program hc
  refine ⟨fun z => make (d z),?_,fun z => ?_⟩
  · have pre : Nat.RecursiveIn O (fun z => Part.some (g z)) :=
      RecursiveIn.iff_nat.mp hg.computableIn
    have pick : Nat.RecursiveIn O (fun z => Part.some (encode (d z))) := by
      apply (hc'.comp pre).of_eq
      intro z
      exact (Part.bind_some (g z) compiler).trans (Part.eq_some_iff.mpr (hd z))
    have post : Nat.RecursiveIn O (fun i => Part.some (encode (make (Jump.decodeCode i)))) :=
      RecursiveIn.iff_nat.mp
        (Computable.encode.comp (hm.comp Jump.decodeCode_computable)).computableIn
    apply (post.comp pick).of_eq
    intro z
    simp
  · have spec := ok z
    constructor
    · intro b
      rw [run]
      exact spec.total _
    · intro b
      simp only [run,spec.spec,he,lookup_pair_zero]

theorem extract {B : ℕ} {P : ℕ → ℕ → Prop} {O : Set (ℕ →. ℕ)}
    (e : Express B (fun z x => P z (lookup x 0))) (h : PositiveCompiler B O) :
    Jump.Compiles O P :=
  extract_partial e h.promise

end FixedQuery.Tarski
