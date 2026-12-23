import Canon.WFoam.StrandDiagram
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for arrow diagrams on vertical strands

Examples and non-examples of families of words, computed stacks and degrees, and the
description of all diagrams with one arrow on one strand.
-/

namespace WFoamB

namespace StrandDiagramSanity

open StrandDiagram

/-- One arrow from the first to the second of two strands is a diagram. -/
theorem isValid_arrow : ArrowWord.IsValid (![[Sum.inl 0], [Sum.inr 0]] : Fin 2 → List (ℕ ⊕ ℕ)) := by
  decide

/-- Two interlaced arrows on one strand form a diagram. -/
theorem isValid_interlaced :
    ArrowWord.IsValid (![[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]] : Fin 1 → List (ℕ ⊕ ℕ)) := by
  decide

/-- An arrow with two tails and no head is not a diagram. -/
theorem not_isValid_two_tails :
    ¬ ArrowWord.IsValid (![[Sum.inl 0], [Sum.inl 0]] : Fin 2 → List (ℕ ⊕ ℕ)) := by
  decide

/-- A tail without its head is not a diagram. -/
theorem not_isValid_lone_tail :
    ¬ ArrowWord.IsValid (![[Sum.inl 0]] : Fin 1 → List (ℕ ⊕ ℕ)) := by
  decide

/-- The arrows must be numbered from `0` without gaps. -/
theorem not_isValid_gap :
    ¬ ArrowWord.IsValid (![[Sum.inl 1, Sum.inr 1]] : Fin 1 → List (ℕ ⊕ ℕ)) := by
  decide

/-- An arrow may not have two heads and two tails. -/
theorem not_isValid_doubled :
    ¬ ArrowWord.IsValid
      (![[Sum.inl 0, Sum.inr 0, Sum.inl 0, Sum.inr 0]] : Fin 1 → List (ℕ ⊕ ℕ)) := by
  decide

/-- The words of the diagram with one arrow from the first strand to the second. -/
theorem arrow_val : (arrow (0 : Fin 2) 1).1 = ![[Sum.inl 0], [Sum.inr 0]] := by
  decide

/-- The short arrow on one strand has its head above its tail. -/
theorem arrow_self_val : (arrow (0 : Fin 1) 0).1 = ![[Sum.inl 0, Sum.inr 0]] := by
  decide

/-- The two arrows between two strands are different diagrams. -/
theorem arrow_ne_arrow_swap : arrow (0 : Fin 2) 1 ≠ arrow 1 0 := by
  decide

/-- An arrow has degree one and the diagram without arrows has degree zero. -/
theorem degree_arrow : (arrow (0 : Fin 2) 1).degree = 1 ∧ (empty 2).degree = 0 := by
  decide

/-- A stack of two arrows: the second factor is on top and its arrow is renumbered. -/
theorem stack_arrow_arrow :
    (stack (arrow (0 : Fin 2) 1) (arrow 1 0)).1 =
      ![[Sum.inl 0, Sum.inr 1], [Sum.inr 0, Sum.inl 1]] := by
  decide

/-- Degrees add in a stack. -/
theorem degree_stack_arrow_arrow : (stack (arrow (0 : Fin 2) 1) (arrow 1 0)).degree = 2 := by
  decide

/-- Stacking is not commutative on diagrams. -/
theorem stack_ne_stack_swap :
    stack (arrow (0 : Fin 2) 1) (arrow 1 0) ≠ stack (arrow 1 0) (arrow 0 1) := by
  decide

/-- The diagram without arrows is a unit for stacking, on an example. -/
theorem stack_empty_arrow :
    stack (empty 2) (arrow 0 1) = arrow 0 1 ∧ stack (arrow 0 1) (empty 2) = arrow 0 1 := by
  decide

/-- Moving the tail of the second arrow immediately below, or immediately above, the tail of
the first one. -/
theorem reattach_tail :
    ((stack (arrow (0 : Fin 3) 1) (arrow 0 2)).reattach (Sum.inl 1) (Sum.inl 0) true).1 =
        ![[Sum.inl 1, Sum.inl 0], [Sum.inr 0], [Sum.inr 1]] ∧
      ((stack (arrow (0 : Fin 3) 1) (arrow 0 2)).reattach (Sum.inl 1) (Sum.inl 0) false).1 =
        ![[Sum.inl 0, Sum.inl 1], [Sum.inr 0], [Sum.inr 1]] := by
  decide

/-- Moving a head to another strand, next to a head there. -/
theorem reattach_head :
    ((stack (arrow (0 : Fin 3) 1) (arrow 0 2)).reattach (Sum.inr 0) (Sum.inr 1) true).1 =
      ![[Sum.inl 0, Sum.inl 1], [], [Sum.inr 0, Sum.inr 1]] := by
  decide

/-- Words that do not form a diagram are sent to the diagram without arrows. -/
theorem ofWord_invalid : ofWord (![[Sum.inl 0]] : Fin 1 → List (ℕ ⊕ ℕ)) = empty 1 := by
  decide

/-- Renaming the arrows of a family of words. -/
theorem rename_val :
    ArrowWord.rename (fun a => 1 - a) (![[Sum.inl 0, Sum.inr 1], [Sum.inr 0, Sum.inl 1]] :
      Fin 2 → List (ℕ ⊕ ℕ)) = ![[Sum.inl 1, Sum.inr 0], [Sum.inr 1, Sum.inl 0]] := by
  decide

/-- A diagram has twice as many ends as arrows. -/
theorem length_ends (n : ℕ) (D : StrandDiagram n) : (ArrowWord.ends D.1).length = 2 * D.degree := by
  have h : ∀ d : ℕ,
      ((List.range d).flatMap fun a => [(Sum.inl a : ℕ ⊕ ℕ), Sum.inr a]).length = 2 * d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp
      omega
  have h2 := D.2.length_eq
  rw [h] at h2
  exact h2

/-- On one strand there are exactly two diagrams with one arrow: head above tail, and tail
above head. -/
theorem degree_one_cases (D : StrandDiagram 1) (h : D.degree = 1) :
    D.1 0 = [Sum.inl 0, Sum.inr 0] ∨ D.1 0 = [Sum.inr 0, Sum.inl 0] := by
  have hv : (D.1 0).Perm [Sum.inl 0, Sum.inr 0] := by
    have h2 := D.2
    unfold ArrowWord.IsValid at h2
    have h3 : ArrowWord.degree D.1 = 1 := h
    rw [h3] at h2
    simpa [ArrowWord.ends, List.finRange_succ] using h2
  have hl := hv.length_eq
  match hw : D.1 0, hl with
  | [x, y], _ =>
    rw [hw] at hv
    have hx : x ∈ [(Sum.inl 0 : ℕ ⊕ ℕ), Sum.inr 0] := hv.subset (by simp)
    have hy : y ∈ [(Sum.inl 0 : ℕ ⊕ ℕ), Sum.inr 0] := hv.subset (by simp)
    have hnd : [x, y].Nodup := hv.nodup_iff.mpr (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

end StrandDiagramSanity

end WFoamB
