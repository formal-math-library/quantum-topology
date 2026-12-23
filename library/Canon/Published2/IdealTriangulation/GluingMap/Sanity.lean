/-
Tests for the gluing map of an ideal triangulation.
-/
import Canon.Lemmas.Links2.IdealTriangulation.Flaps
import Canon.Lemmas.Links2.IdealTriangulation.Triangle
import Canon.Published2.IdealTriangulation.GluingMap

/-!
# Tests for the gluing map of an ideal triangulation

* The surface is the quotient of the triangles: the gluing map is a quotient map, and off the
  corners exactly those points are identified that correspond on two sides with the same label.
* So a point inside a triangle comes from one point, a point of an edge from two points, or from one
  when the edge lies on the boundary of the surface.  The corners go to the marked points.
* For a single triangle it is the identity; in a triangle with two sides glued, these two sides are
  identified with their directions reversed.
-/

namespace Published2.IdealTriangulation.GluingMapSanity

open Set Surface Topology unitInterval

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}
  (T : PuncturedIdealTriangulation S P F E)

/-- **The surface is the quotient of the triangles.** -/
theorem isQuotientMap_gluingMap : IsQuotientMap (gluingMap T) :=
  T.toHomeomorph.isQuotientMap.comp ClosedRealization.isQuotientMap_mk

/-- **The identifications.**  Off the corners, two different points of the triangles have the same
image exactly when they correspond on two different sides with the same label, with the directions
of the sides reversed. -/
theorem gluingMap_eq_iff {f g : F} {x y : stdSimplex ℝ (Fin 3)} (hx : ¬ ∃ i, x i = 1) :
    gluingMap T ⟨f, x⟩ = gluingMap T ⟨g, y⟩ ↔ (f = g ∧ x = y) ∨
      ∃ k l : Fin 3, (f, k) ≠ (g, l) ∧ T.side f k = T.side g l ∧ x (k + 2) = 0 ∧ y (l + 2) = 0 ∧
        y l = x (k + 1) ∧ y (l + 1) = x k :=
  faceMap_eq_iff hx

/-- The corners go to the marked points, and no other points do. -/
theorem gluingMap_mem_iff (f : F) (x : stdSimplex ℝ (Fin 3)) :
    gluingMap T ⟨f, x⟩ ∈ P ↔ ∃ i, x i = 1 :=
  T.faceMap_mem_iff f x

/-- A point inside a triangle is the image of no other point. -/
theorem preimage_of_pos {f : F} {x : stdSimplex ℝ (Fin 3)} (hx : ∀ i, 0 < x i) :
    gluingMap T ⁻¹' {gluingMap T ⟨f, x⟩} = {⟨f, x⟩} := by
  ext ⟨g, y⟩
  refine ⟨fun h => ?_, fun h => congrArg (gluingMap T) h⟩
  obtain ⟨rfl, rfl⟩ := eq_of_faceMap_eq hx (T := T) (Eq.symm h)
  rfl

/-- A point of an edge with a triangle on both sides is the image of exactly two points. -/
theorem ncard_preimage_of_side {p q : F × Fin 3} (hpq : p ≠ q)
    (hs : T.side p.1 p.2 = T.side q.1 q.2) {u : I} (hu : u ∈ Ioo 0 1) :
    (gluingMap T ⁻¹' {gluingMap T ⟨p.1, flap p.2 u 0⟩}).ncard = 2 := by
  have hu' := symm_mem hu
  have key : gluingMap T ⁻¹' {gluingMap T ⟨p.1, flap p.2 u 0⟩} =
      {⟨p.1, flap p.2 u 0⟩, ⟨q.1, flap q.2 (σ u) 0⟩} := by
    ext ⟨g, y⟩
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
    constructor
    · intro h
      rcases (gluingMap_eq_iff T (not_exists_eq_one_of_side (flap_zero_eq_zero_iff p.2 hu))).1
        h.symm with ⟨rfl, rfl⟩ | ⟨k, l, hne, hkl, hk, hl, h1, h2⟩
      · exact Or.inl rfl
      obtain rfl : k = p.2 := add_right_cancel ((flap_zero_eq_zero_iff _ hu _).1 hk)
      obtain rfl : q = (g, l) := by
        rcases T.side_le_two p q (g, l) hs (hs.symm.trans hkl) with h | h | h
        exacts [absurd h hpq, h, absurd h hne]
      refine Or.inr (congrArg (Sigma.mk g) (DFunLike.ext _ _ fun i => ?_))
      have ne : ∀ k : Fin 3, k ≠ k + 2 ∧ k + 1 ≠ k + 2 ∧ k + 1 ≠ k := by decide
      have cases3 : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
      obtain ⟨e1, e2, e3⟩ := ne l
      obtain ⟨e4, e5, e6⟩ := ne p.2
      rcases cases3 l i with rfl | rfl | rfl
      · rw [h1]; simp [flap_apply, e1, e5, e6]
      · rw [h2]; simp [flap_apply, e2, e3, e4]
      · rw [hl]; simp [flap_apply]
    · rintro (h | h) <;> rw [h]
      exact (faceMap_flap_zero T hpq hs u).symm
  rw [key, ncard_pair]
  intro h
  have h1 : p.1 = q.1 := congrArg Sigma.fst h
  have h2 : flap p.2 u 0 (p.2 + 2) = flap q.2 (σ u) 0 (p.2 + 2) :=
    congrArg (fun z : (_ : F) × stdSimplex ℝ (Fin 3) => z.2 (p.2 + 2)) h
  rw [(flap_zero_eq_zero_iff _ hu _).2 rfl, eq_comm, flap_zero_eq_zero_iff _ hu'] at h2
  exact hpq (Prod.ext h1 (add_right_cancel h2))

/-- For a single triangle the gluing map is the identity. -/
theorem gluingMap_triangle (x : stdSimplex ℝ (Fin 3)) : gluingMap triangle ⟨(), x⟩ = x :=
  rfl

/-- In the triangle with two sides glued, the point `u` of the side `0` is identified with the point
`1 - u` of the side `1`. -/
theorem gluingMap_fold (u : I) :
    gluingMap fold ⟨(), flap 0 u 0⟩ = gluingMap fold ⟨(), flap 1 (σ u) 0⟩ :=
  faceMap_flap_zero fold (p := ((), 0)) (q := ((), 1)) (by decide) rfl u

end Published2.IdealTriangulation.GluingMapSanity
