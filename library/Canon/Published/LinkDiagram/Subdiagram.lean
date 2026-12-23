/-
The plane diagram of a sublink.
-/
import Canon.Diagram.Plane

/-!
# Diagrams of sublinks

Erasing some of the components of a plane diagram of a link leaves a plane diagram, that of the
sublink of the other components.

* `Published.LinkDiagram.subdiagram D f` is the diagram of the components of `D` that are picked
  out by the injection `f` of index sets.
-/

namespace Published.LinkDiagram

open Diagram

variable {m n : ℕ}

/-- The *diagram of a sublink*: the components of the plane diagram `D` picked out by an injection
`f` of index sets, the other components being erased. The crossings are the crossings of `D`
through which two kept branches pass, and at each of them the same branch passes over as in `D`.

See more: standard textbooks
Convention: as for sublinks, the chosen components are given by an injection `f` of index sets, which also numbers them: the `j`-th component of the new diagram is the `f j`-th component of `D`, with its parameter. -/
def subdiagram (D : PlaneDiagram n) (f : Fin m ↪ Fin n) : PlaneDiagram m where
  toFun j := D (f j)
  contDiff' j := D.contDiff (f j)
  periodic' j := D.periodic (f j)
  deriv_ne_zero' j := D.deriv_ne_zero (f j)
  transversal' _ _ _ _ h hne := D.transversal h fun h' => hne ⟨f.injective h'.1, h'.2⟩
  no_triple' _ _ _ _ _ _ h h' := by
    simpa only [SameParam, f.injective.eq_iff] using D.no_triple h h'
  IsOver j s := D.IsOver (f j) s ∧ ∃ k t, D (f j) s = D (f k) t ∧ ¬ SameParam j k s t
  isOver_periodic' j t := by
    refine and_congr (D.isOver_periodic (f j) t) (exists_congr fun k => exists_congr fun u => ?_)
    rw [D.periodic (f j) t]
    refine and_congr_right fun _ => not_congr (and_congr_right fun _ => ⟨?_, ?_⟩)
    · rintro ⟨a, ha⟩
      exact ⟨a - 1, by push_cast; linarith⟩
    · rintro ⟨a, ha⟩
      exact ⟨a + 1, by push_cast; linarith⟩
  isOver_crossing' _ _ h := h.2
  isOver_xor' i j s t h hne := by
    have hx := D.isOver_xor h fun h' => hne ⟨f.injective h'.1, h'.2⟩
    have hne' : ¬ SameParam j i t s := by
      rintro ⟨rfl, a, ha⟩
      exact hne ⟨rfl, -a, by push_cast; linarith⟩
    exact ⟨fun h1 h2 => hx.1 h1.1 h2.1,
      fun h1 => ⟨hx.2 fun h2 => h1 ⟨h2, i, s, h.symm, hne'⟩, j, t, h, hne⟩⟩

end Published.LinkDiagram
