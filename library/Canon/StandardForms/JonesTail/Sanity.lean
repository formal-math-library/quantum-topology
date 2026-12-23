/-
Tests for computable functions of link diagrams.
-/
import Canon.Diagram.Code.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.StandardForms.JonesTail
import Mathlib.Computability.Ackermann
import Mathlib.Computability.Halting

/-!
# Tests for computable functions of link diagrams

The numbers of crossings and of loops, the gluing and the over bits are computable, so computable
functions tell mirror images apart; a function that ignores the diagram is computable exactly when
it is computable in the usual sense, so the halting problem gives a function that is not
computable, as it does through the number of loops, and the Ackermann function one that is computable without being primitive recursive.
-/

namespace StandardForms.JonesTail

open Diagram

/-- The number of crossings is computable. -/
theorem isComputableOnDiagrams_numCrossings :
    IsComputableOnDiagrams fun (D : PD) (_ : Unit) => D.numCrossings :=
  ⟨fun l _ => l.headI, (Primrec.list_headI.to_comp.comp Computable.fst).to₂, fun _ _ => rfl⟩

/-- The number of components without crossings is computable. -/
theorem isComputableOnDiagrams_loops :
    IsComputableOnDiagrams fun (D : PD) (_ : Unit) => D.loops := by
  refine ⟨fun l _ => l.length - 1 - 5 * l.headI, ?_, fun D _ => ?_⟩
  · exact ((Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 5) Primrec.list_headI)).to_comp.comp
        Computable.fst).to₂
  · simp only [PD.length_codeList, show D.codeList.headI = D.numCrossings from rfl]
    omega

/-- The other end of the arc at each end of a crossing is computable from the diagram. -/
theorem isComputableOnDiagrams_edge :
    ∃ f : PD → ℕ → ℕ, IsComputableOnDiagrams f ∧
      ∀ (D : PD) (d : D.Dart), f D (D.dartIndex d) = D.dartIndex (D.edge d) := by
  refine ⟨fun D i => (D.codeList[1 + i]?).getD 0, ⟨fun l i => (l[1 + i]?).getD 0, ?_,
    fun _ _ => rfl⟩, fun D d => by simp [PD.getElem_codeList_edge]⟩
  exact (Computable.option_getD (Computable.list_getElem?.comp Computable.fst
    (Primrec.nat_add.to_comp.comp (Computable.const 1) Computable.snd)) (Computable.const 0)).to₂

/-- A computable function of a diagram tells the two trefoils apart. -/
theorem exists_isComputableOnDiagrams_trefoils :
    ∃ f : PD → Unit → ℕ, IsComputableOnDiagrams f ∧
      f Example.trefoilLeft () ≠ f Example.trefoilRight () := by
  refine ⟨fun D _ => (D.codeList[13]?).getD 0,
    ⟨fun l _ => (l[13]?).getD 0, ?_, fun _ _ => rfl⟩, by decide⟩
  exact (Computable.option_getD (Computable.list_getElem?.comp Computable.fst
    (Computable.const 13)) (Computable.const 0)).to₂

/-- A function that does not look at the diagram is computable exactly when it is computable. -/
theorem isComputableOnDiagrams_const_iff {α β : Type*} [Primcodable α] [Primcodable β]
    (f : α → β) : IsComputableOnDiagrams (fun (_ : PD) a => f a) ↔ Computable f := by
  refine ⟨fun ⟨g, hg, h⟩ => ?_, fun hf => ⟨fun _ a => f a,
    (hf.comp Computable.snd).to₂, fun _ _ => rfl⟩⟩
  exact (hg.comp (Computable.const (Example.unlink 0).codeList) Computable.id).of_eq
    fun a => h (Example.unlink 0) a

open Classical in
/-- Whether a program halts on `0` is not a computable function, whatever diagram it is given. -/
theorem not_isComputableOnDiagrams_halting :
    ¬ IsComputableOnDiagrams fun (_ : PD) (c : Nat.Partrec.Code) =>
      decide (Nat.Partrec.Code.eval c 0).Dom := fun h =>
  ComputablePred.halting_problem 0
    ⟨inferInstance, (isComputableOnDiagrams_const_iff _).1 h⟩

open Classical in
/-- Whether the program whose number is the count of loops halts is not computable from the
diagram, though for each single diagram it is one bit: one function must serve all diagrams. -/
theorem not_isComputableOnDiagrams_halting_loops :
    ¬ IsComputableOnDiagrams fun (D : PD) (_ : Unit) =>
      decide (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code D.loops) 0).Dom := by
  rintro ⟨g, hg, h⟩
  refine ComputablePred.halting_problem 0 ⟨inferInstance, ?_⟩
  have hcode : Computable fun c : Nat.Partrec.Code =>
      (Example.unlink (Encodable.encode c)).codeList := by
    refine ((Primrec.list_cons.comp (Primrec.const 0) ((Primrec.list_map Primrec.list_range
      (Primrec.const 0).to₂).comp Primrec.encode)).to_comp).of_eq fun c => ?_
    simp [PD.codeList, PD.dartList, Example.unlink]
  refine (hg.comp hcode (Computable.const ())).of_eq fun c => ?_
  rw [h]
  simp [Example.unlink]

/-- The Ackermann function is computable as a function of a diagram and two numbers, though it is
not primitive recursive. -/
theorem isComputableOnDiagrams_ack :
    IsComputableOnDiagrams fun (_ : PD) (p : ℕ × ℕ) => ack p.1 p.2 :=
  (isComputableOnDiagrams_const_iff _).2 computable₂_ack

/-- A computable function after a computable one is computable. -/
theorem IsComputableOnDiagrams.comp {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : PD → α → β} (hf : IsComputableOnDiagrams f) {h : β → γ}
    (hh : Computable h) : IsComputableOnDiagrams fun D a => h (f D a) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨fun l a => h (g l a), hh.comp₂ hg, fun D a => by simp [he]⟩

end StandardForms.JonesTail
