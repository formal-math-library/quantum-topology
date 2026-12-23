/-
Tests for the edges of a gluing of triangles, its loops and the boundary of chains of triangles.
-/
import Canon.Published2.TriangleGluing.Edge
import Canon.Lemmas.Links2.TriangleGluing.EdgeBoundary
import Canon.Lemmas.Links2.TriangleGluing.Examples

/-!
# Tests for the edges of a gluing of triangles

* Every edge has two sides, so there are three edges for two triangles.
* Whether a side is a loop depends on its edge only.  In the torus with one vertex every side is a
  loop, in the boundary of a tetrahedron none is, and in two triangles folded to cones the common
  side is.
* The boundary of a triangle is the sum of its three sides.  Boundaries of chains meet every vertex
  an even number of times, the sum of all triangles has boundary zero, and a chain has boundary zero
  exactly when any two triangles with a common edge have the same value.
-/

namespace Published2.TriangleGluingSanity

open TriangleGluing

section General

variable {τ : Type*} (g : TriangleGluing τ)

/-- Two sides lie on one edge exactly when they are equal or glued to each other, and no side is
glued to itself: every edge has two sides. -/
theorem edgeAt_eq_iff (s s' : τ × Fin 3) :
    (g.edgeAt s = g.edgeAt s' ↔ s' = s ∨ s' = g.partner s) ∧ g.partner s ≠ s :=
  ⟨g.edgeAt_eq_iff s s', g.partner_ne s⟩

/-- A side is identified with exactly one other side. -/
theorem existsUnique_edgeSetoid (s : τ × Fin 3) : ∃! s', s' ≠ s ∧ g.edgeSetoid s s' :=
  ⟨g.partner s, ⟨g.partner_ne s, .inr rfl⟩, fun _ h => h.2.resolve_left h.1⟩

/-- Twice the number of edges is three times the number of triangles. -/
theorem two_mul_card_edge [Finite τ] : 2 * Nat.card g.Edge = 3 * Nat.card τ :=
  g.two_mul_card_edge

/-- The ends of a side are its two corners, in either order. -/
theorem isLoop_iff (s : τ × Fin 3) :
    g.IsLoop s ↔ ∀ a b, a ≠ s.2 → b ≠ s.2 → g.vertexAt (s.1, a) = g.vertexAt (s.1, b) := by
  obtain ⟨t, i⟩ := s
  constructor
  · intro h a b ha hb
    have key : ∀ i a : Fin 3, a ≠ i → a = i + 1 ∨ a = i + 2 := by decide
    rcases key i a ha with rfl | rfl <;> rcases key i b hb with rfl | rfl
    exacts [rfl, h, h.symm, rfl]
  · exact fun h => h _ _ (by simp) (by simp)

/-- A side is a loop exactly when the side glued to it is. -/
theorem isLoop_partner_iff (s : τ × Fin 3) : g.IsLoop (g.partner s) ↔ g.IsLoop s := by
  rcases g.ends_partner s with h | h <;> rw [IsLoop, h.1, h.2]
  exacts [.rfl, eq_comm]

/-- **The boundary of a triangle is the sum of its three sides.** -/
theorem boundary_single [DecidableEq τ] [DecidableEq g.Edge] (t : τ) :
    g.boundary (Pi.single t 1) = ∑ i, Pi.single (g.edgeAt (t, i)) 1 := by
  funext e
  obtain ⟨s, rfl⟩ := g.edgeAt_surjective e
  have h1 : g.boundary (Pi.single t 1) (g.edgeAt s) =
      (Pi.single t 1 : τ → ZMod 2) s.1 + (Pi.single t 1 : τ → ZMod 2) (g.partner s).1 := rfl
  have h2 : ∀ i, (Pi.single (g.edgeAt (t, i)) 1 : g.Edge → ZMod 2) (g.edgeAt s) =
      (if s = (t, i) then 1 else 0) + if g.partner s = (t, i) then 1 else 0 := fun i => by
    have h3 := g.edgeAt_eq_iff s (t, i)
    by_cases hs : s = (t, i)
    · have h4 : g.partner s ≠ (t, i) := fun h => g.partner_ne s (h.trans hs.symm)
      rw [if_pos hs, if_neg h4, ← hs, Pi.single_eq_same, add_zero]
    · by_cases hs' : g.partner s = (t, i)
      · rw [if_neg hs, if_pos hs', ← h3.2 (.inr hs'.symm), Pi.single_eq_same, zero_add]
      · rw [if_neg hs, if_neg hs', Pi.single_eq_of_ne, add_zero]
        exact fun h => (h3.1 h).elim (fun h => hs h.symm) fun h => hs' h.symm
  have h5 : ∀ s : τ × Fin 3, ∑ i, (if s = (t, i) then (1 : ZMod 2) else 0) =
      (Pi.single t 1 : τ → ZMod 2) s.1 := fun s => by
    by_cases hs : s.1 = t
    · subst hs
      rw [Pi.single_eq_same, Finset.sum_eq_single s.2 (fun i _ hi => if_neg fun h => hi
        (congrArg Prod.snd h).symm) (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
    · rw [Pi.single_eq_of_ne hs]
      exact Finset.sum_eq_zero fun i _ => if_neg fun h => hs (congrArg Prod.fst h)
  rw [h1, Finset.sum_apply, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, h5, h5]

/-- A chain has boundary zero exactly when triangles with a common edge have the same value.  So the
sum of all triangles has boundary zero. -/
theorem boundary_eq_zero_iff (z : τ → ZMod 2) :
    g.boundary z = 0 ↔ ∀ s, z s.1 = z (g.partner s).1 := by
  constructor
  · exact fun h s => CharTwo.add_eq_zero.1 (congrFun h (g.edgeAt s))
  · refine fun h => funext fun e => ?_
    obtain ⟨s, rfl⟩ := g.edgeAt_surjective e
    exact CharTwo.add_eq_zero.2 (h s)

/-- **The boundary of a boundary is zero**: the boundary of a chain of triangles has an even number
of ends at every vertex. -/
theorem edgeBoundary_boundary [Finite τ] (z : τ → ZMod 2) : g.edgeBoundary (g.boundary z) = 0 :=
  g.edgeBoundary_boundary z

end General

section Examples

/-- Every side of the torus with one vertex is a loop. -/
theorem isLoop_torus (s : Bool × Fin 3) : torus.IsLoop s := (vertexAt_torus _ _).2 rfl

/-- No side of the boundary of a tetrahedron is a loop. -/
theorem not_isLoop_tetrahedron (s : Fin 4 × Fin 3) : ¬ tetrahedron.IsLoop s := by
  rw [IsLoop, vertexAt_tetrahedron]
  revert s
  decide

/-- In two triangles folded to cones the loops are the sides that the cones have in common. -/
theorem isLoop_cones_iff (s : Bool × Fin 3) : cones.IsLoop s ↔ s.2 = 2 := by
  rw [IsLoop, vertexAt_cones]
  revert s
  decide

/-- The two triangles folded to cones have three edges, and the boundary of each triangle is the
common side alone: the other two sides are glued to each other and cancel. -/
theorem boundary_cones [DecidableEq cones.Edge] (t : Bool) : Nat.card cones.Edge = 3 ∧
    cones.boundary (Pi.single t 1) = Pi.single (cones.edgeAt (t, 2)) 1 := by
  have h := cones.two_mul_card_edge
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  refine ⟨by omega, ?_⟩
  have h1 : cones.edgeAt (t, 0) = cones.edgeAt (t, 1) := (cones.edgeAt_eq_iff _ _).2 (.inr rfl)
  rw [boundary_single, Fin.sum_univ_three, h1, ← Pi.single_add, CharTwo.add_self_eq_zero,
    Pi.single_zero, zero_add]

end Examples

end Published2.TriangleGluingSanity
