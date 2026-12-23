/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Triangulation.OrientedSurface
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests of the oriented triangulated surfaces

Examples: the boundary of a tetrahedron, the torus with seven vertices and a triangulation of the
plane.  Non-examples: a single triangle, which has a boundary, and two triangles with the same
vertices.  Every side lies in exactly two triangles, and there is no Möbius band.
-/

namespace Published3.OrientedSurfaceSanity

/-- The vertices of a triangle are different. -/
theorem ne_of_triangle {V : Type} {T : V → V → V → Prop} (h : IsOrientedTriangulatedSurface T)
    {a b c : V} (ht : T a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  have key {a b c : V} (ht : T a b c) : a ≠ b := by
    rintro rfl
    exact h.not_swap ht ht
  exact ⟨key ht, key (h.rotate ht), key (h.rotate (h.rotate ht))⟩

/-- Every side of a triangle lies in exactly two triangles, this one and one with another third
vertex. -/
theorem exists_two_triangles {V : Type} {T : V → V → V → Prop}
    (h : IsOrientedTriangulatedSurface T) {a b c : V} (ht : T a b c) :
    ∃ d, d ≠ c ∧ ∀ e, (T a b e ∨ T b a e) ↔ e = c ∨ e = d := by
  obtain ⟨d, hd, hd'⟩ := h.existsUnique_across ht
  refine ⟨d, fun hdc => h.not_swap ht (hdc ▸ hd), fun e => ⟨?_, ?_⟩⟩
  · rintro (he | he)
    · exact Or.inl ((h.existsUnique_across hd).unique he ht)
    · exact Or.inr (hd' e he)
  · rintro (rfl | rfl)
    · exact Or.inl ht
    · exact Or.inr hd

/-- An oriented surface contains no Möbius band: five vertices with the triangles
`{v i, v (i + 1), v (i + 2)}`. -/
theorem not_moebius {V : Type} {T : V → V → V → Prop} (h : IsOrientedTriangulatedSurface T)
    {v : ZMod 5 → V} (hv : Function.Injective v) :
    ¬ ∀ i, T (v i) (v (i + 1)) (v (i + 2)) ∨ T (v (i + 1)) (v i) (v (i + 2)) := by
  intro H
  have h0 : ∀ i : ZMod 5, i + 1 + 2 ≠ i := by decide
  have h3 (i : ZMod 5) : v (i + 1 + 2) ≠ v i := fun he => h0 i (hv he)
  have h1 (i : ZMod 5) (hi : T (v i) (v (i + 1)) (v (i + 2))) :
      T (v (i + 1 + 1)) (v (i + 1)) (v (i + 1 + 2)) := by
    refine (H (i + 1)).resolve_left fun hj => h3 i ?_
    have h4 := h.rotate hi
    rw [show i + 2 = i + 1 + 1 by ring] at h4
    obtain ⟨d, hd, -⟩ := h.existsUnique_across h4
    exact (h.existsUnique_across hd).unique hj h4
  have h2 (i : ZMod 5) (hi : T (v (i + 1)) (v i) (v (i + 2))) :
      T (v (i + 1)) (v (i + 1 + 1)) (v (i + 1 + 2)) := by
    refine (H (i + 1)).resolve_right fun hj => h3 i ?_
    have h4 := h.rotate (h.rotate hi)
    rw [show i + 2 = i + 1 + 1 by ring] at h4
    obtain ⟨d, hd, -⟩ := h.existsUnique_across h4
    exact (h.existsUnique_across hd).unique hj h4
  have h5 : (0 : ZMod 5) + 1 + 1 + 1 + 1 + 1 = 0 := by decide
  rcases H 0 with h0 | h0
  · have := h1 _ (h2 _ (h1 _ (h2 _ (h1 _ h0))))
    rw [h5] at this
    exact h.not_swap h0 this
  · have := h2 _ (h1 _ (h2 _ (h1 _ (h2 _ h0))))
    rw [h5] at this
    exact h.not_swap this h0

/-- The four triangles of the boundary of a tetrahedron, seen from outside. -/
def tetrahedron (a b c : Fin 4) : Prop :=
  (a, b, c) ∈ [(0, 1, 2), (1, 2, 0), (2, 0, 1), (0, 2, 3), (2, 3, 0), (3, 0, 2), (0, 3, 1),
    (3, 1, 0), (1, 0, 3), (1, 3, 2), (3, 2, 1), (2, 1, 3)]

instance (a b c : Fin 4) : Decidable (tetrahedron a b c) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- Example: the boundary of a tetrahedron. -/
theorem isOrientedTriangulatedSurface_tetrahedron : IsOrientedTriangulatedSurface tetrahedron where
  rotate {a b c} := by revert a b c; decide
  not_swap {a b c} := by revert a b c; decide
  existsUnique_across {a b c} := by unfold ExistsUnique; revert a b c; decide

/-- The fourteen triangles of the torus with seven vertices: going round a triangle the vertices
change by `1, 2, -3` or by `3, -1, -2`. -/
def torus (a b c : ZMod 7) : Prop :=
  (b - a, c - b) ∈ [(1, 2), (2, -3), (-3, 1), (3, -1), (-1, -2), (-2, 3)]

instance (a b c : ZMod 7) : Decidable (torus a b c) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- Example: the torus with seven vertices. -/
theorem isOrientedTriangulatedSurface_torus : IsOrientedTriangulatedSurface torus where
  rotate {a b c} := by revert a b c; decide
  not_swap {a b c} := by revert a b c; decide
  existsUnique_across {a b c} := by unfold ExistsUnique; revert a b c; decide

/-- The triangles of the triangular lattice in the plane: the step from `a` to `b` has length one
for the form `s² + st + t²`, and the step from `b` to `c` is the same turned by 120 degrees. -/
def plane (a b c : ℤ × ℤ) : Prop :=
  (b.1 - a.1) ^ 2 + (b.1 - a.1) * (b.2 - a.2) + (b.2 - a.2) ^ 2 = 1 ∧
    c = (b.1 - (b.1 - a.1) - (b.2 - a.2), b.2 + (b.1 - a.1))

/-- Example: the triangular lattice, an infinite triangulation. -/
theorem isOrientedTriangulatedSurface_plane : IsOrientedTriangulatedSurface plane where
  rotate := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ _ ⟨h, rfl⟩
    exact ⟨by linear_combination h, Prod.ext_iff.2 ⟨by ring, by ring⟩⟩
  not_swap := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ _ ⟨h, rfl⟩ ⟨-, h'⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    simp only at h h1 h2
    obtain rfl : b = a := by omega
    obtain rfl : b' = a' := by omega
    simp at h
  existsUnique_across := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ _ ⟨h, rfl⟩
    exact ⟨_, ⟨by linear_combination h, rfl⟩, fun d hd => hd.2⟩

/-- Non-example: a single triangle has a boundary. -/
theorem not_isOrientedTriangulatedSurface_triangle :
    ¬ IsOrientedTriangulatedSurface fun a b c : ZMod 3 => b = a + 1 ∧ c = b + 1 := by
  intro h
  obtain ⟨d, hd, -⟩ := h.existsUnique_across (a := 0) (b := 1) (c := 2) (by decide)
  exact absurd hd.1 (by decide)

/-- Non-example: two triangles with the same vertices, glued along their boundary. -/
theorem not_isOrientedTriangulatedSurface_double :
    ¬ IsOrientedTriangulatedSurface fun a b c : ZMod 3 => a ≠ b ∧ b ≠ c ∧ c ≠ a := fun h =>
  h.not_swap (a := 0) (b := 1) (c := 2) (by decide) (by decide)

end Published3.OrientedSurfaceSanity
