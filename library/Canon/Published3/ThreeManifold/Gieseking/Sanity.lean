/-
Tests for the Gieseking manifold.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.Published3.ThreeManifold.Gieseking
import Canon.TuraevViro.GluedTetrahedra.Sanity
import Canon.TuraevViro.IdealTriangulation

/-!
# Tests for the Gieseking manifold

* the two identifications of faces, vertex by vertex;
* the triangulation is ideal, and all edges of the tetrahedron are identified to one edge;
* there is one cusp, with four triangles and two vertices, so that its Euler characteristic is
  zero; the gluing maps preserve the orientation of the tetrahedron, so the manifold is not
  orientable, and its boundary is a Klein bottle and not a torus;
* another labelling of the vertices gives the gluing `012 ↔ 310`, `023 ↔ 321`.
-/

namespace Published3.GiesekingSanity

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.IndexExamples

/-- The face `012` is glued to `023`, and `013` to `123`. -/
theorem gluing :
    (∀ b, (gieseking.side (0, b)).2 = if b then 1 else 3) ∧
      (∀ b, (gieseking.side (1, b)).2 = if b then 0 else 2) ∧
      (gieseking.perm 0 0 = 0 ∧ gieseking.perm 0 1 = 2 ∧ gieseking.perm 0 2 = 3) ∧
      gieseking.perm 1 0 = 1 ∧ gieseking.perm 1 1 = 2 ∧ gieseking.perm 1 3 = 3 := by
  decide

/-- All six edges of the tetrahedron are identified to one edge. -/
def edgeEquiv : gieseking.Edge ≃ Fin 1 :=
  quotEquiv (α := Unit × TetEdge) (fun _ => 0) (fun _ _ _ => rfl)
    (fun _ => ((), ⟨{0, 1}, rfl⟩)) (fun x => ![0, 1, 2, 1, 3, 2] (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide)

/-- All four vertices of the tetrahedron are identified to one cusp. -/
def cuspEquiv : gieseking.Cusp ≃ Fin 1 :=
  quotEquiv (α := Unit × Fin 4) (fun _ => 0) (fun _ _ _ => rfl) (fun _ => ((), 0)) (fun x => x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- The vertices of the triangulation of the boundary are the two ends of the edge, which runs from
the smaller to the larger number in each edge of the tetrahedron. -/
def vertexEquiv : gieseking.CuspVertex ≃ Fin 2 :=
  quotEquiv (fun x => if x.1.2.1 < x.1.2.2 then 0 else 1)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    ![⟨((), 0, 1), by decide⟩, ⟨((), 1, 0), by decide⟩]
    (fun x => (![![0, 0, 1, 2], ![0, 0, 1, 3], ![1, 1, 0, 2], ![2, 3, 2, 0]] : Fin 4 → Fin 4 → ℕ)
      x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

/-- There are one tetrahedron, two faces, one edge and one cusp. -/
theorem counts :
    Fintype.card gieseking.Tet = 1 ∧ Fintype.card gieseking.Face = 2 ∧
      Nat.card gieseking.Edge = 1 ∧ Nat.card gieseking.Cusp = 1 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [Nat.card_congr edgeEquiv, Nat.card_fin]
  · rw [Nat.card_congr cuspEquiv, Nat.card_fin]

/-- The triangulation is ideal: the edges are directed from the smaller to the larger number, so
none is identified with itself reversed. -/
theorem isIdeal : gieseking.IsIdeal := by
  refine ⟨fun _ _ => trivial, ?_⟩
  rintro ⟨t, b, c, hbc, h⟩
  have key : ∀ x y, Relation.EqvGen gieseking.DirectedEdgeStep x y →
      (x.2.1 < x.2.2 ↔ y.2.1 < y.2.2) := fun x y h => by
    induction h with
    | rel x y h =>
      revert h x y
      unfold GluedTetrahedra.DirectedEdgeStep
      decide +kernel
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have := key _ _ h
  simp only at this
  omega

/-- The boundary has two vertices and four triangles, each edge being on two of them: its Euler
characteristic `2 - 6 + 4` is zero. -/
theorem euler_boundary :
    (Nat.card gieseking.CuspVertex : ℤ) - 3 * Nat.card (gieseking.Tet × Fin 4) / 2 +
      Nat.card (gieseking.Tet × Fin 4) = 0 := by
  rw [Nat.card_congr vertexEquiv]
  simp

/-- Both gluing maps are even, for every numbering of the vertices of the tetrahedron, while those
of an oriented triangulation are odd: the manifold is not orientable. -/
theorem not_orientable :
    (∀ (π : Equiv.Perm (Fin 4)) (f : Fin 2),
      Equiv.Perm.sign (π * gieseking.perm f * π⁻¹) = 1) ∧ ¬ gieseking.IsOrientedIdeal := by
  have h : ∀ f : Fin 2, Equiv.Perm.sign (giesekingPerm f) = 1 := by decide
  refine ⟨fun π f => ?_, fun H => ?_⟩
  · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, h, Equiv.Perm.sign_inv, mul_one,
      Int.units_mul_self]
  · exact absurd ((h 0).symm.trans (H.2 0)) (by decide)

/-- With the vertices `0, 1, 2, 3` renamed `2, 0, 3, 1` the faces are glued as in the example
`TuraevViro.GluedTetrahedraSanity.gieseking`. -/
theorem relabel : ∃ π : Equiv.Perm (Fin 4),
    (∀ f : Fin 2, GluedTetrahedraSanity.giesekingPerm f =
      π * giesekingPerm (1 - f) * π⁻¹) ∧
    ∀ (f : Fin 2) b, (GluedTetrahedraSanity.giesekingSide (f, b)).2 =
      π (giesekingSide (1 - f, b)).2 :=
  ⟨⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩, by decide, by decide⟩

end Published3.GiesekingSanity
