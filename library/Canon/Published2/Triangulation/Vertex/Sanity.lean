/-
Tests for `Canon.Published2.Triangulation.Vertex`.
-/
import Canon.Published2.Triangulation.Vertex
import Canon.Surface.IdealTriangulation.Vertex

/-!
# Tests for the vertices of a triangulated surface

* The vertices are the ideal vertices of every ideal triangulation with these triangles and sides.
* Two corners at the same vertex are in the same cycle of the turn, and conversely when no side lies
  on the boundary.
* A single triangle has three vertices, and the turn runs around its boundary.  The sphere made of
  two triangles has three vertices with two corners each, the torus made of two triangles has one
  vertex with six corners.
-/

namespace Published2.TriangulationVertexSanity

open Triangulation

variable (Δ : CombinatorialTriangulation)

/-- For an ideal triangulation of a surface with the triangles and the sides of `Δ`, two corners lie
at the same vertex exactly when they lie at the same ideal vertex. -/
theorem vertex_eq_iff_idealTriangulation {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S Δ.Face Δ.Edge) (h : T.side = Δ.side) (p q : Δ.Face × Fin 3) :
    vertex Δ p = vertex Δ q ↔ T.vertex p.1 p.2 = T.vertex q.1 q.2 := by
  have hj : ∀ j : Fin 3, j + 1 + 2 = j := by decide
  have hj' : ∀ j : Fin 3, j = j + 2 + 1 := by decide
  have key : Δ.CornerGlued = Surface.CornerGlued T.side := by
    ext ⟨f, i⟩ ⟨g, j⟩
    rw [h]
    constructor
    · rintro ⟨f', g', i', j', hne, hs, h₁, h₂⟩
      cases h₁
      cases h₂
      exact ⟨by rwa [hj], by rwa [hj]⟩
    · rintro ⟨hne, hs⟩
      exact ⟨f, g, i, j + 2, hne, hs, rfl, Prod.ext rfl (hj' j)⟩
  change Quot.mk Δ.CornerGlued p = Quot.mk Δ.CornerGlued q ↔
    Quot.mk (Surface.CornerGlued T.side) p = Quot.mk (Surface.CornerGlued T.side) q
  rw [key]

/-- The corners of the two triangles at an edge are brought together at both ends. -/
theorem vertex_eq_of_side_eq {f g : Δ.Face} {i j : Fin 3} (h : (f, i) ≠ (g, j))
    (hs : Δ.side f i = Δ.side g j) :
    vertex Δ (f, i) = vertex Δ (g, j + 1) ∧ vertex Δ (f, i + 1) = vertex Δ (g, j) :=
  ⟨Quot.sound ⟨f, g, i, j, h, hs, rfl, rfl⟩,
    (Quot.sound ⟨g, f, j, i, h.symm, hs.symm, rfl, rfl⟩).symm⟩

/-- The turn goes across the side that begins at the corner. -/
theorem turn_apply (p : Δ.Face × Fin 3) :
    turn Δ p = ((Δ.dualPairing p).1, (Δ.dualPairing p).2 + 1) :=
  rfl

/-- The turn across a side in the interior stays at the vertex. -/
theorem vertex_turn {p : Δ.Face × Fin 3} (h : Δ.dualPairing p ≠ p) :
    vertex Δ (turn Δ p) = vertex Δ p :=
  (vertex_eq_of_side_eq Δ h.symm (side_dualPairing Δ p).symm).1.symm

/-- The turn along a side on the boundary leads to the end of this side. -/
theorem turn_of_dualPairing_eq {p : Δ.Face × Fin 3} (h : Δ.dualPairing p = p) :
    turn Δ p = (p.1, p.2 + 1) := by
  rw [turn_apply, h]

/-- Corners at the same vertex lie in the same cycle of the turn. -/
theorem sameCycle_of_vertex_eq {p q : Δ.Face × Fin 3} (h : vertex Δ p = vertex Δ q) :
    (turn Δ).SameCycle p q := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b h =>
    obtain ⟨f, g, i, j, hne, hs, rfl, rfl⟩ := h
    refine ⟨1, ?_⟩
    rw [zpow_one, turn_apply, dualPairing_eq Δ hne.symm hs.symm]
  | refl a => exact .refl _ _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- A side in the interior has another side as its partner. -/
theorem dualPairing_ne {p : Δ.Face × Fin 3} (h : Δ.IsInteriorEdge (Δ.side p.1 p.2)) :
    Δ.dualPairing p ≠ p := by
  intro h'
  have : Subsingleton {q : Δ.Face × Fin 3 // Δ.side q.1 q.2 = Δ.side p.1 p.2} := by
    have key : ∀ q : Δ.Face × Fin 3, Δ.side q.1 q.2 = Δ.side p.1 p.2 → q = p := fun q hq => by
      by_contra hne
      exact hne ((dualPairing_eq Δ hne hq).symm.trans h')
    exact ⟨fun a b => Subtype.ext ((key a a.2).trans (key b b.2).symm)⟩
  have := Finite.card_le_one_iff_subsingleton.2 this
  rw [CombinatorialTriangulation.IsInteriorEdge] at h
  omega

/-- In a surface without boundary the vertices are the cycles of the turn. -/
theorem vertex_eq_iff (hΔ : ∀ e, Δ.IsInteriorEdge e) {p q : Δ.Face × Fin 3} :
    vertex Δ p = vertex Δ q ↔ (turn Δ).SameCycle p q := by
  refine ⟨sameCycle_of_vertex_eq Δ, fun h => ?_⟩
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, vertex_turn Δ (dualPairing_ne Δ (hΔ _)), ih]

/-! ### A triangle -/

/-- One triangle with three free sides. -/
abbrev triangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- A triangle has three vertices, one at each corner. -/
theorem vertex_triangle_injective : Function.Injective (vertex triangle) := by
  let g : Vertex triangle → triangle.Face × Fin 3 := Quot.lift id (by
    rintro a b ⟨f, g, i, j, h, hs, rfl, rfl⟩
    exact absurd (Prod.ext rfl hs : (f, i) = (g, j)) h)
  exact Function.LeftInverse.injective (g := g) fun _ => rfl

/-- The turn runs around the triangle. -/
theorem turn_triangle (p : triangle.Face × Fin 3) : turn triangle p = (p.1, p.2 + 1) :=
  turn_of_dualPairing_eq _ (Prod.ext rfl (side_dualPairing triangle p))

/-! ### Two triangles -/

/-- The torus made of two triangles. -/
abbrev torus : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The turn of the torus goes to the other triangle and on by one side. -/
theorem turn_torus (p : Fin 2 × Fin 3) : turn torus p = (p.1 + 1, p.2 + 1) := by
  have : torus.dualPairing p = ((p.1 + 1, p.2) : Fin 2 × Fin 3) :=
    dualPairing_eq torus (by revert p; decide) rfl
  rw [turn_apply, this]

/-- All six corners of the torus lie at one vertex. -/
theorem vertex_torus (p q : Fin 2 × Fin 3) : vertex torus p = vertex torus q := by
  have h : ∀ e, torus.IsInteriorEdge e := fun e => by
    rw [CombinatorialTriangulation.IsInteriorEdge, Nat.card_eq_fintype_card]
    revert e
    decide
  have key : ∀ (n : ℕ) (p : Fin 2 × Fin 3), (turn torus ^ n) p = (p.1 + n • 1, p.2 + n • 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro p
      rw [pow_succ', Equiv.Perm.mul_apply, ih, turn_torus, succ_nsmul, succ_nsmul, add_assoc,
        add_assoc]
  have : ∃ n < 6, (p.1 + n • 1, p.2 + n • 1) = q := by
    revert p q
    decide
  obtain ⟨n, -, hn⟩ := this
  exact (vertex_eq_iff torus h).2 ⟨n, by rw [zpow_natCast, key, hn]⟩

/-- The sphere made of two triangles with the same boundary, seen from both sides. -/
abbrev sphere : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side f i := if f = 0 then i else -i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The sphere has three vertices, one for each corner of the first triangle. -/
theorem bijective_vertex_sphere : Function.Bijective fun i => vertex sphere (0, i) := by
  let g : Vertex sphere → Fin 3 := Quot.lift (fun p => if p.1 = 0 then p.2 else 1 - p.2) (by
    rintro a b ⟨f, g, i, j, h, hs, rfl, rfl⟩
    revert f g i j
    decide)
  refine ⟨Function.LeftInverse.injective (g := g) fun _ => rfl, ?_⟩
  rintro ⟨f, i⟩
  obtain rfl | rfl : f = 0 ∨ f = 1 := by revert f; decide
  · exact ⟨i, rfl⟩
  · refine ⟨1 - i, ?_⟩
    have := (vertex_eq_of_side_eq sphere (f := 1) (g := 0) (i := i) (j := -i) (by simp) rfl).1
    exact (this.trans (by rw [sub_eq_neg_add])).symm

end Published2.TriangulationVertexSanity
