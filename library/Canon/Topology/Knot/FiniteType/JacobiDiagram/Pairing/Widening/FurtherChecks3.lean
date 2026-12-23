import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing

namespace HorizontalStrandStackSide

open JacobiDiagram (HalfEdge)

/-- The chord joining the strands `i ≠ j` at the height `t`: the diagram of
`HorizontalChordDiagram.chord` raised to the height `t`.
Catalogue: qt-def-algebra-of-horizontal-chord-diagrams. -/
def chordAt {n : ℕ} (i j : Fin n) (h : i ≠ j) (t : ℕ) :
    JacobiDiagram (.linesCircles n 0) Empty where
  ends := {.foot (.inr i) t, .foot (.inr j) t}
  pair := Equiv.swap (.foot (.inr i) t) (.foot (.inr j) t)
  pair_pair := Equiv.swap_apply_self _ _
  pair_eq_self := fun e => by
    have hne : (HalfEdge.foot (.inr i) t : HalfEdge (.linesCircles n 0) Empty) ≠
        .foot (.inr j) t := fun e => h (Sum.inr_injective (HalfEdge.foot.inj e).1)
    rw [← not_iff_not, ← ne_eq, Equiv.swap_apply_ne_self_iff]
    simp only [hne, ne_eq, not_false_eq_true, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  inner_mem := fun v k k' h => by
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self] at h

/-- The three-strand diagram with the chord `(1, 2)` at the height `0` and the chord `(0, 1)` at
the height `1`: its ends are the feet `(0, 1)`, `(1, 1)`, `(1, 0)`, `(2, 0)`.
Catalogue: qt-def-algebra-of-horizontal-chord-diagrams. -/
def stackDiagram : JacobiDiagram (.linesCircles 3 0) Empty where
  ends := {.foot (.inr (0 : Fin 3)) 1, .foot (.inr (1 : Fin 3)) 1, .foot (.inr (1 : Fin 3)) 0,
    .foot (.inr (2 : Fin 3)) 0}
  pair := fun e =>
    if e = .foot (.inr (0 : Fin 3)) 1 then .foot (.inr (1 : Fin 3)) 1
    else if e = .foot (.inr (1 : Fin 3)) 1 then .foot (.inr (0 : Fin 3)) 1
    else if e = .foot (.inr (1 : Fin 3)) 0 then .foot (.inr (2 : Fin 3)) 0
    else if e = .foot (.inr (2 : Fin 3)) 0 then .foot (.inr (1 : Fin 3)) 0
    else e
  pair_pair := fun e => by split_ifs <;> simp_all
  pair_eq_self := fun e => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all <;> decide
  inner_mem := fun v k k' h => by simp at h

/-- `stackDiagram` is horizontal: a chord diagram whose every chord joins two strands at one
height.
Catalogue: qt-def-algebra-of-horizontal-chord-diagrams. -/
theorem isHorizontal_stackDiagram : stackDiagram.IsHorizontal := by
  refine ⟨fun e he => ?_, fun k t hk => ?_⟩
  · simp only [stackDiagram, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · simp only [stackDiagram, Finset.mem_insert, Finset.mem_singleton, HalfEdge.foot.injEq] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.inr (1 : Fin 3), by decide, by simp only [stackDiagram]; decide⟩
    · exact ⟨.inr (0 : Fin 3), by decide, by simp only [stackDiagram]; decide⟩
    · exact ⟨.inr (2 : Fin 3), by decide, by simp only [stackDiagram]; decide⟩
    · exact ⟨.inr (1 : Fin 3), by decide, by simp only [stackDiagram]; decide⟩

end HorizontalStrandStackSide
