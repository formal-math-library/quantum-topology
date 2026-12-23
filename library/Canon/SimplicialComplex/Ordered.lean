/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Finset.Insert
import Canon.SimplicialComplex.SimplicialMap

/-!
# Ordered simplices of a complex whose simplices are ordered

A simplicial complex in the sense of Barrett and Westbury is a complex in which every simplex
carries a total order of its vertices, the order of a face being the restriction of the order of
the simplex.  Such a family of orders is one relation `<` on the vertices that is a strict total
order on every simplex (`PreAbstractSimplicialComplex.IsVertexOrder`); it need not be transitive
across simplices, so it need not come from a total order of all the vertices, although every
total order of the vertices gives one.  This is the simplicial structure used for state sums.
Edges, triangles and tetrahedra are then increasing tuples of vertices that span a face, and the
face maps `∂ᵢ` omit the `i`-th vertex.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [LT V]

/-- The relation `<` of the vertices orders the simplices of the complex `K`: on the vertices of
every simplex it is a strict total order.  With it `K` is a simplicial complex in the sense of
Barrett and Westbury.  It is stated as a `Fact`, to be found by instance resolution. -/
abbrev IsOrdered (K : PreAbstractSimplicialComplex V) : Prop :=
  Fact (K.IsVertexOrder (· < ·))

/-- A total order of all the vertices orders every simplex. -/
instance isOrdered_of_linearOrder {V : Type*} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) : K.IsOrdered :=
  ⟨fun _ _ => ⟨fun v _ => lt_irrefl v, fun _ _ _ _ _ _ => lt_trans,
    fun _ _ _ _ h => lt_or_gt_of_ne h⟩⟩

section IsOrdered

variable {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {s : Finset V} {x y z : V}

/-- In a complex whose simplices are ordered, the relation `<` orders every simplex. -/
theorem IsOrdered.isVertexOrder : K.IsVertexOrder (· < ·) :=
  Fact.out

/-- In a complex whose simplices are ordered, the order of a simplex is transitive. -/
theorem IsOrdered.lt_trans_of_mem (hs : s ∈ K.faces) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : x < y) (hyz : y < z) : x < z :=
  (IsOrdered.isVertexOrder s hs).2.1 x hx y hy z hz hxy hyz

/-- In a complex whose simplices are ordered, no vertex of a simplex is below itself. -/
theorem IsOrdered.ne_of_lt (hs : s ∈ K.faces) (hx : x ∈ s) (hxy : x < y) : x ≠ y := by
  rintro rfl
  exact (IsOrdered.isVertexOrder s hs).1 x hx hxy

/-- In a complex whose simplices are ordered, the order of a simplex is asymmetric. -/
theorem IsOrdered.not_lt_of_lt (hs : s ∈ K.faces) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) :
    ¬ y < x :=
  fun hyx => (IsOrdered.isVertexOrder s hs).1 x hx
    (IsOrdered.lt_trans_of_mem hs hx hy hx hxy hyx)

/-- In a complex whose simplices are ordered, two distinct vertices of a simplex are
comparable. -/
theorem IsOrdered.lt_or_gt_of_ne (hs : s ∈ K.faces) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    x < y ∨ y < x :=
  (IsOrdered.isVertexOrder s hs).2.2 x hx y hy hxy

end IsOrdered

variable [DecidableEq V]

/-- The ordered edges of a complex whose vertices carry a relation `<`: the pairs `x < y` that
span a face. -/
def OrdEdge (K : PreAbstractSimplicialComplex V) : Type _ :=
  {p : V × V // p.1 < p.2 ∧ {p.1, p.2} ∈ K.faces}

/-- The ordered triangles of a complex whose vertices carry a relation `<`: the triples
`x < y < z` that span a face. -/
def OrdTriangle (K : PreAbstractSimplicialComplex V) : Type _ :=
  {p : V × V × V // p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ {p.1, p.2.1, p.2.2} ∈ K.faces}

/-- The ordered tetrahedra of a complex whose vertices carry a relation `<`: the quadruples
`x < y < z < w` that span a face. -/
def OrdTetrahedron (K : PreAbstractSimplicialComplex V) : Type _ :=
  {p : V × V × V × V // p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 ∧
    {p.1, p.2.1, p.2.2.1, p.2.2.2} ∈ K.faces}

variable {K : PreAbstractSimplicialComplex V}

omit [LT V] [DecidableEq V] in
/-- A nonempty subset of a face is a face. -/
theorem mem_faces_of_subset {s t : Finset V} (hs : s ∈ K.faces) (hts : t ⊆ s)
    (ht : t.Nonempty) : t ∈ K.faces :=
  (K.isRelLowerSet_faces hs).2 hts ht

namespace OrdTriangle

/-- The edge `∂₀ (x, y, z) = (y, z)` of an ordered triangle. -/
def edge0 (t : K.OrdTriangle) : K.OrdEdge :=
  ⟨(t.1.2.1, t.1.2.2), t.2.2.1,
    mem_faces_of_subset t.2.2.2 (by intro x; simp; tauto) ⟨t.1.2.1, by simp⟩⟩

/-- The edge `∂₁ (x, y, z) = (x, z)` of an ordered triangle, in a complex whose simplices are
ordered. -/
def edge1 [K.IsOrdered] (t : K.OrdTriangle) : K.OrdEdge :=
  ⟨(t.1.1, t.1.2.2),
    IsOrdered.lt_trans_of_mem t.2.2.2 (by simp) (by simp) (by simp) t.2.1 t.2.2.1,
    mem_faces_of_subset t.2.2.2 (by intro x; simp; tauto) ⟨t.1.1, by simp⟩⟩

/-- The edge `∂₂ (x, y, z) = (x, y)` of an ordered triangle. -/
def edge2 (t : K.OrdTriangle) : K.OrdEdge :=
  ⟨(t.1.1, t.1.2.1), t.2.1,
    mem_faces_of_subset t.2.2.2 (by intro x; simp; tauto) ⟨t.1.1, by simp⟩⟩

end OrdTriangle

namespace OrdTetrahedron

/-- The face `∂₀ (x, y, z, w) = (y, z, w)` of an ordered tetrahedron. -/
def face0 (σ : K.OrdTetrahedron) : K.OrdTriangle :=
  ⟨(σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2), σ.2.2.1, σ.2.2.2.1,
    mem_faces_of_subset σ.2.2.2.2 (by intro x; simp; tauto) ⟨σ.1.2.1, by simp⟩⟩

/-- The face `∂₁ (x, y, z, w) = (x, z, w)` of an ordered tetrahedron, in a complex whose
simplices are ordered. -/
def face1 [K.IsOrdered] (σ : K.OrdTetrahedron) : K.OrdTriangle :=
  ⟨(σ.1.1, σ.1.2.2.1, σ.1.2.2.2),
    IsOrdered.lt_trans_of_mem σ.2.2.2.2 (by simp) (by simp) (by simp) σ.2.1 σ.2.2.1, σ.2.2.2.1,
    mem_faces_of_subset σ.2.2.2.2 (by intro x; simp; tauto) ⟨σ.1.1, by simp⟩⟩

/-- The face `∂₂ (x, y, z, w) = (x, y, w)` of an ordered tetrahedron, in a complex whose
simplices are ordered. -/
def face2 [K.IsOrdered] (σ : K.OrdTetrahedron) : K.OrdTriangle :=
  ⟨(σ.1.1, σ.1.2.1, σ.1.2.2.2), σ.2.1,
    IsOrdered.lt_trans_of_mem σ.2.2.2.2 (by simp) (by simp) (by simp) σ.2.2.1 σ.2.2.2.1,
    mem_faces_of_subset σ.2.2.2.2 (by intro x; simp; tauto) ⟨σ.1.1, by simp⟩⟩

/-- The face `∂₃ (x, y, z, w) = (x, y, z)` of an ordered tetrahedron. -/
def face3 (σ : K.OrdTetrahedron) : K.OrdTriangle :=
  ⟨(σ.1.1, σ.1.2.1, σ.1.2.2.1), σ.2.1, σ.2.2.1,
    mem_faces_of_subset σ.2.2.2.2 (by intro x; simp; tauto) ⟨σ.1.1, by simp⟩⟩

/-- The ordering of an ordered tetrahedron as a function on `Fin 4`. -/
def toFun (σ : K.OrdTetrahedron) : Fin 4 → V :=
  ![σ.1.1, σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2]

end OrdTetrahedron

end PreAbstractSimplicialComplex
