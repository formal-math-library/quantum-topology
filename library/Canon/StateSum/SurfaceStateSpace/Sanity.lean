/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.SurfaceSpaces
import Canon.StateSum.SurfaceStateSpace
import Canon.Topology.PiecewiseLinear.LabelledComplex
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tests for the state space of an oriented labelled simplicial surface

* The triangles.  The factor of a triangle `t` in `StateSum.surfaceStateSpace` is the state
  space of the labelled triangle `t` itself: the space `H(x, y, z)` of the labels `x`, `y`, `z`
  of `∂₀ t`, `∂₁ t`, `∂₂ t` if `t` is positive, and its dual if not
  (`surfaceStateSpace_eq_pi_triangleStateSpace`, `surfaceStateSpace_univ_empty`).  In the
  symmetric notation this space is `V(x, ŷ, z)`: the involution is applied twice.
* Dimensions.  For a surface with finitely many triangles the dimension is the product of the
  dimensions of the spaces `H(x, y, z)` of the triangles (`finrank_surfaceStateSpace`).
* One triangle.  For the surface with the one triangle `(012)` whose edges `∂₀`, `∂₁`, `∂₂` carry
  the labels `a`, `b̂`, `c`, the state space is `V(a, b, c)` if the triangle is positive and its
  dual if it is negative (`nonempty_linearEquiv_of_mem`, `nonempty_linearEquiv_of_notMem`).  With
  the labels `1`, `2`, `0` in `ZMod 3`, the dual of a label being its negative, and state spaces
  whose dimensions spell their labels, this is `V(1, 1, 0) = H(1, 2, 0)`, of dimension `120`;
  it is not the space `H(1, 2̂, 0) = H(1, 1, 0)` of dimension `110`
  (`finrank_surfaceStateSpace_triangle`, `not_nonempty_linearEquiv_triangle`).
* The dual.  With the space of finitely supported rational sequences as the state space of every
  triangle, the state space of the positive triangle is countable and that of the negative
  triangle is not (`countable_surfaceStateSpace_pos_not_neg`).
* No triangle.  The state space of a surface without triangles is the ground field
  (`nonempty_linearEquiv_of_isEmpty`).
* The orientation enters only through the increasing orderings of the triangles
  (`surfaceStateSpace_congr`).
* The boundary of the tetrahedron `+(0123)`, which is `(123) - (023) + (013) - (012)`: the
  triangles `(123)` and `(013)` contribute their spaces and `(023)`, `(012)` the dual spaces
  (`surfaceStateSpace_boundary`), and the state space has the dimension of the space of linear
  maps in which the partition function of the tetrahedron lies
  (`finrank_surfaceStateSpace_boundary`).
* The tensor product `LabelledSimplicialComplex.stateSpace` of the spaces `triangleStateSpace`
  of the signed triangles of a labelled complex: when the simplices are ordered by a total order
  of the vertices it is this state space (`nonempty_linearEquiv_stateSpace`).
* The induced maps.  With one-dimensional state spaces and the multiplications by scalars
  `c p` as the family `θ`, the map `StateSum.surfaceStateSpaceMap` of a combinatorial isomorphism
  moves the factor of a triangle `t` to the place of its image and multiplies it by `c (σ_t)` if
  `t` is positive and by `c (σ_t)⁻¹` if `t` is negative (`surfaceStateSpaceMap_lineTensor`).  The
  transposition and the rotation of the vertices of one triangle induce maps exactly for the
  labels and the orientation that they carry over, with these values
  (`surfaceStateSpaceMap_swap_triangle_iff`, `surfaceStateSpaceMap_rotate_triangle_iff`), and the
  rotation of the boundary of the tetrahedron about a vertex is computed
  (`surfaceStateSpaceMap_boundaryRotation`).  The map depends only on the isomorphism of the
  surfaces (`surfaceStateSpaceMap_eq_of_vertex`).
-/

namespace StateSum

namespace SurfaceStateSpaceSanity

open scoped TensorProduct

open PreAbstractSimplicialComplex

universe u v

section General

variable {k : Type u} [Field k] {I : Type v} [InvolutiveStar I] {V : Type*} [LinearOrder V]
  (H : I → I → I → ModuleCat.{u} k) (K : PreAbstractSimplicialComplex V) (P : Set (Fin 3 → V))
  (ℓ : K.OrdEdge → I)

open Classical in
/-- **The triangles.**  The state space of the surface is the tensor product, over its
triangles, of the state spaces of the labelled triangles: a triangle `t` whose edges `∂₀ t`,
`∂₁ t`, `∂₂ t` carry the labels `x`, `y`, `z` contributes the state space `H(x, y, z)` of the
triangle `+T(x, y, z)` if it is positive, and the dual space, the state space of `-T(x, y, z)`,
if it is not.  So the space `V(x, ŷ, z)` of the definition is `H(x, y, z)`: the involution is
applied to the label of `∂₁ t` twice. -/
theorem surfaceStateSpace_eq_pi_triangleStateSpace :
    surfaceStateSpace H K P ℓ = ⨂[k] t : K.OrdTriangle,
      triangleStateSpace H (if ![t.1.1, t.1.2.1, t.1.2.2] ∈ P then 1 else -1)
        (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) := by
  refine congrArg (fun X : K.OrdTriangle → ModuleCat.{u} k => ⨂[k] t, X t) (funext fun t => ?_)
  have hs : symmetricTriangleSpace H (ℓ t.edge0) (star (ℓ t.edge1)) (ℓ t.edge2) =
      H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) := by
    rw [symmetricTriangleSpace, star_star]
  by_cases hP : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P
  · rw [if_pos hP, if_pos hP, hs, triangleStateSpace, if_pos rfl]
  · rw [if_neg hP, if_neg hP, hs, triangleStateSpace, if_neg (by decide)]

/-- **All triangles positive, or none.**  If the orientation agrees with the order of the
vertices on every triangle, the state space of the surface is the tensor product of the state
spaces `H(x, y, z)` of all triangles, the labels `x`, `y`, `z` being those of `∂₀ t`, `∂₁ t`,
`∂₂ t`: this is the space on which the simplicial invariant of a state sum model is a trace.  If
it agrees on no triangle, the state space is the tensor product of the dual spaces. -/
theorem surfaceStateSpace_univ_empty :
    surfaceStateSpace H K Set.univ ℓ =
        (⨂[k] t : K.OrdTriangle, H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) ∧
      surfaceStateSpace H K ∅ ℓ =
        ⨂[k] t : K.OrdTriangle, Module.Dual k (H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) := by
  have hs : ∀ t : K.OrdTriangle,
      symmetricTriangleSpace H (ℓ t.edge0) (star (ℓ t.edge1)) (ℓ t.edge2) =
        H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) := fun t => by
    rw [symmetricTriangleSpace, star_star]
  constructor
  · refine congrArg (fun X : K.OrdTriangle → ModuleCat.{u} k => ⨂[k] t, X t) (funext fun t => ?_)
    rw [if_pos (Set.mem_univ _), hs]
  · change _ = ⨂[k] t : K.OrdTriangle,
      ((ModuleCat.of k (Module.Dual k (H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))) :
        ModuleCat.{u} k) : Type u)
    refine congrArg (fun X : K.OrdTriangle → ModuleCat.{u} k => ⨂[k] t, X t) (funext fun t => ?_)
    rw [if_neg (Set.notMem_empty _), hs]

/-- **Only the triangles matter.**  The set `P` of positive orderings enters only through the
increasing orderings of the triangles of the surface: two sets that contain the same of these
give the same state space. -/
theorem surfaceStateSpace_congr {P' : Set (Fin 3 → V)}
    (h : ∀ t : K.OrdTriangle, ![t.1.1, t.1.2.1, t.1.2.2] ∈ P ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P') :
    surfaceStateSpace H K P ℓ = surfaceStateSpace H K P' ℓ := by
  refine congrArg (fun X : K.OrdTriangle → ModuleCat.{u} k => ⨂[k] t, X t) (funext fun t => ?_)
  by_cases hP : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P
  · rw [if_pos hP, if_pos ((h t).1 hP)]
  · rw [if_neg hP, if_neg fun h' => hP ((h t).2 h')]

/-- **Dimensions.**  The state space of a surface with finitely many triangles has the
dimension `∏ t, dim H(x, y, z)`, the product over the triangles `t` of the dimensions of the
state spaces of the labelled triangles, whatever the orientation: a space and its dual have the
same dimension. -/
theorem finrank_surfaceStateSpace [Finite K.OrdTriangle] :
    Module.finrank k (surfaceStateSpace H K P ℓ) =
      ∏ᶠ t : K.OrdTriangle, Module.finrank k (H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) := by
  refine PiTensorProduct.finrank_eq_finprod.trans (finprod_congr fun t => ?_)
  rw [ModuleCat.finrank_ite_dual, symmetricTriangleSpace, star_star]

/-- **No triangle.**  The state space of a surface without triangles, such as a graph, is the
ground field: an empty tensor product. -/
theorem nonempty_linearEquiv_of_isEmpty [IsEmpty K.OrdTriangle] :
    Nonempty (surfaceStateSpace H K P ℓ ≃ₗ[k] k) :=
  ⟨PiTensorProduct.isEmptyEquiv _⟩

end General

section Triangle

variable {k : Type u} [Field k] {I : Type v} [InvolutiveStar I]
  (H : I → I → I → ModuleCat.{u} k) (P : Set (Fin 3 → Fin 3))
  (ℓ : (skeleton (Fin 3) 2).OrdEdge → I) {a b c : I}

/-- **One positive triangle.**  Let the surface be the triangle `(012)`, let `a`, `b̂`, `c` be
the labels of its edges `∂₀ = (12)`, `∂₁ = (02)`, `∂₂ = (01)`, and let the ordering `(0, 1, 2)`
be positive.  Then the state space is `V(a, b, c)`. -/
theorem nonempty_linearEquiv_of_mem (h0 : ℓ simplexTriangle.edge0 = a)
    (h1 : ℓ simplexTriangle.edge1 = star b) (h2 : ℓ simplexTriangle.edge2 = c)
    (hP : ![0, 1, 2] ∈ P) :
    Nonempty (surfaceStateSpace H (skeleton (Fin 3) 2) P ℓ ≃ₗ[k]
      symmetricTriangleSpace H a b c) := by
  classical
  have hP' : ![simplexTriangle.1.1, simplexTriangle.1.2.1, simplexTriangle.1.2.2] ∈ P := hP
  have hX : (if ![simplexTriangle.1.1, simplexTriangle.1.2.1, simplexTriangle.1.2.2] ∈ P then
        symmetricTriangleSpace H (ℓ simplexTriangle.edge0) (star (ℓ simplexTriangle.edge1))
          (ℓ simplexTriangle.edge2)
      else ModuleCat.of k (Module.Dual k (symmetricTriangleSpace H (ℓ simplexTriangle.edge0)
        (star (ℓ simplexTriangle.edge1)) (ℓ simplexTriangle.edge2))) : ModuleCat.{u} k) =
      symmetricTriangleSpace H a b c := by
    rw [if_pos hP', h0, h1, h2, star_star]
  exact ⟨(PiTensorProduct.subsingletonEquiv simplexTriangle).trans
    (CategoryTheory.eqToIso hX).toLinearEquiv⟩

/-- **One negative triangle.**  For the triangle `(012)` with the labels `a`, `b̂`, `c` on `∂₀`,
`∂₁`, `∂₂`, if the ordering `(0, 1, 2)` is not positive, the state space is the dual space of
`V(a, b, c)`. -/
theorem nonempty_linearEquiv_of_notMem (h0 : ℓ simplexTriangle.edge0 = a)
    (h1 : ℓ simplexTriangle.edge1 = star b) (h2 : ℓ simplexTriangle.edge2 = c)
    (hP : ![0, 1, 2] ∉ P) :
    Nonempty (surfaceStateSpace H (skeleton (Fin 3) 2) P ℓ ≃ₗ[k]
      Module.Dual k (symmetricTriangleSpace H a b c)) := by
  classical
  have hP' : ![simplexTriangle.1.1, simplexTriangle.1.2.1, simplexTriangle.1.2.2] ∉ P := hP
  have hX : (if ![simplexTriangle.1.1, simplexTriangle.1.2.1, simplexTriangle.1.2.2] ∈ P then
        symmetricTriangleSpace H (ℓ simplexTriangle.edge0) (star (ℓ simplexTriangle.edge1))
          (ℓ simplexTriangle.edge2)
      else ModuleCat.of k (Module.Dual k (symmetricTriangleSpace H (ℓ simplexTriangle.edge0)
        (star (ℓ simplexTriangle.edge1)) (ℓ simplexTriangle.edge2))) : ModuleCat.{u} k) =
      ModuleCat.of k (Module.Dual k (symmetricTriangleSpace H a b c)) := by
    rw [if_neg hP', h0, h1, h2, star_star]
  exact ⟨(PiTensorProduct.subsingletonEquiv simplexTriangle).trans
    (CategoryTheory.eqToIso hX).toLinearEquiv⟩

/-- **The dual is not the space.**  Let the state space of every labelled triangle be the space
of finitely supported rational sequences, which is countable.  The state space of the surface
with the one triangle `(012)` is countable if the triangle is positive; if it is negative the
state space is the dual space, which is not countable. -/
theorem countable_surfaceStateSpace_pos_not_neg :
    Countable (surfaceStateSpace (fun _ _ _ : I => ModuleCat.of ℚ (ℕ →₀ ℚ)) (skeleton (Fin 3) 2)
        Set.univ ℓ) ∧
      ¬ Countable (surfaceStateSpace (fun _ _ _ : I => ModuleCat.of ℚ (ℕ →₀ ℚ))
        (skeleton (Fin 3) 2) ∅ ℓ) := by
  classical
  constructor
  · refine (PiTensorProduct.subsingletonEquiv simplexTriangle).toEquiv.countable_iff.2 ?_
    rw [if_pos (Set.mem_univ _)]
    exact inferInstanceAs (Countable (ℕ →₀ ℚ))
  · refine fun h => not_countable_dual_finsupp ?_
    have h' := (PiTensorProduct.subsingletonEquiv simplexTriangle).toEquiv.countable_iff.1 h
    rwa [if_neg (Set.notMem_empty _)] at h'

end Triangle

section Values

attribute [local instance] zmodThreeStar

/-- **Values.**  Let the labels be `ZMod 3` with the dual `â = -a`, and let `H(x, y, z)` have
the dimension `100 x + 10 y + z`.  Label the edges `∂₀ = (12)`, `∂₁ = (02)`, `∂₂ = (01)` of the
triangle `(012)` by `1`, `2`, `0`.  These are `a`, `b̂`, `c` for `a = 1`, `b = 1`, `c = 0`, and
the state space `V(1, 1, 0) = H(1, 2, 0)` has the dimension `120`, for either orientation.
Applying the involution to the label of `∂₁` once would give `H(1, 1, 0)`, of dimension `110`;
reading the edges in the order `∂₂`, `∂₁`, `∂₀` would give `H(0, 2, 1)`, of dimension `21`. -/
theorem finrank_surfaceStateSpace_triangle (P : Set (Fin 3 → Fin 3)) :
    Module.finrank ℚ (surfaceStateSpace dimSpace (skeleton (Fin 3) 2) P
      ((skeleton (Fin 3) 2).edgeLabelling ![![0, 0, 2], ![0, 0, 1], ![0, 0, 0]])) = 120 := by
  rw [finrank_surfaceStateSpace, finprod_unique, finrank_dimSpace]
  decide

/-- The same triangle in the symmetric notation: its state space, for the positive orientation,
is `V(1, 1, 0)`, and not `V(1, 2, 0)`, although `2` is the label of `∂₁`. -/
theorem nonempty_linearEquiv_triangle (P : Set (Fin 3 → Fin 3)) (hP : ![0, 1, 2] ∈ P) :
    Nonempty (surfaceStateSpace dimSpace (skeleton (Fin 3) 2) P
        ((skeleton (Fin 3) 2).edgeLabelling ![![0, 0, 2], ![0, 0, 1], ![0, 0, 0]]) ≃ₗ[ℚ]
        symmetricTriangleSpace dimSpace 1 1 0) ∧
      ¬ Nonempty (surfaceStateSpace dimSpace (skeleton (Fin 3) 2) P
        ((skeleton (Fin 3) 2).edgeLabelling ![![0, 0, 2], ![0, 0, 1], ![0, 0, 0]]) ≃ₗ[ℚ]
        symmetricTriangleSpace dimSpace 1 2 0) := by
  refine ⟨nonempty_linearEquiv_of_mem dimSpace P _ rfl (by decide) rfl hP, ?_⟩
  rintro ⟨e⟩
  have h := e.finrank_eq
  rw [finrank_surfaceStateSpace_triangle, finrank_dimSpace] at h
  revert h
  decide

end Values

section Boundary

variable {k : Type u} [Field k] {I : Type v} [InvolutiveStar I]

open Classical in
/-- **The boundary of the tetrahedron.**  The boundary of `+(0123)` is
`(123) - (023) + (013) - (012)`.  With this orientation its state space is the tensor product of
the state spaces `H(x, y, z)` of the triangles `(123)` and `(013)`, opposite to the vertices `0`
and `2`, and of the dual spaces for the triangles `(023)` and `(012)`. -/
theorem surfaceStateSpace_boundary (H : I → I → I → ModuleCat.{u} k)
    (ℓ : (skeleton (Fin 4) 2).OrdEdge → I) :
    surfaceStateSpace H (skeleton (Fin 4) 2) (simplexBoundaryOrientation 3) ℓ =
      ⨂[k] t : (skeleton (Fin 4) 2).OrdTriangle,
        triangleStateSpace H (if t = boundaryTriangle 0 ∨ t = boundaryTriangle 2 then 1 else -1)
          (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) := by
  rw [surfaceStateSpace_eq_pi_triangleStateSpace]
  refine congrArg (fun X : (skeleton (Fin 4) 2).OrdTriangle → ModuleCat.{u} k => ⨂[k] t, X t)
    (funext fun t => ?_)
  obtain ⟨m, rfl⟩ := bijective_boundaryTriangle.2 t
  have hm : Even (m : ℕ) ↔ boundaryTriangle m = boundaryTriangle 0 ∨
      boundaryTriangle m = boundaryTriangle 2 := by
    rw [bijective_boundaryTriangle.1.eq_iff, bijective_boundaryTriangle.1.eq_iff]
    revert m
    decide
  simp only [boundaryTriangle_mem_iff, hm]

/-- **The partition function lies in the state space of the boundary.**  Let the edges `(ij)` of
the boundary of the tetrahedron `+(0123)` carry the labels `e i j`, and let the state spaces be
finite-dimensional.  The state space of the boundary has the dimension of the space of the linear
maps `H(e₂₃, e₀₃, e₀₂) ⊗ H(e₁₂, e₀₂, e₀₁) → H(e₂₃, e₁₃, e₁₂) ⊗ H(e₁₃, e₀₃, e₀₁)`, to which the
partition function of the tetrahedron belongs: the negative triangles `(023)`, `(012)` give the
source and the positive triangles `(123)`, `(013)` the target. -/
theorem finrank_surfaceStateSpace_boundary (H : I → I → I → ModuleCat.{u} k)
    [∀ x y z, Module.Finite k (H x y z)] (e : Fin 4 → Fin 4 → I) :
    Module.finrank k (surfaceStateSpace H (skeleton (Fin 4) 2) (simplexBoundaryOrientation 3)
        ((skeleton (Fin 4) 2).edgeLabelling e)) =
      Module.finrank k (H (e 2 3) (e 0 3) (e 0 2) ⊗[k] H (e 1 2) (e 0 2) (e 0 1) →ₗ[k]
        H (e 2 3) (e 1 3) (e 1 2) ⊗[k] H (e 1 3) (e 0 3) (e 0 1)) := by
  rw [finrank_surfaceStateSpace, finprod_ordTriangle_boundary, Module.finrank_linearMap,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct]
  change Module.finrank k (H (e 2 3) (e 1 3) (e 1 2)) *
      Module.finrank k (H (e 2 3) (e 0 3) (e 0 2)) *
      Module.finrank k (H (e 1 3) (e 0 3) (e 0 1)) *
      Module.finrank k (H (e 1 2) (e 0 2) (e 0 1)) = _
  ring

end Boundary

section Listed

variable {k : Type u} [Field k] {I : Type v} [InvolutiveStar I] {ι : Type*} [LinearOrder ι]
  (H : I → I → I → ModuleCat.{u} k)

/-- The ordered triangle of the vertices of an ordered 2-simplex of a complex whose orders come
from the total order of the vertices. -/
def ordTriangleOfSimplex (M : LabelledSimplicialComplex ι I) (hlt : ∀ v w, M.lt v w → v < w)
    (t : M.OrderedSimplex 2) : M.toPreAbstractSimplicialComplex.OrdTriangle :=
  ⟨(t.1 0, t.1 1, t.1 2), hlt _ _ (t.2.1 0 1 (by decide)), hlt _ _ (t.2.1 1 2 (by decide)), by
    obtain ⟨s, hs, hts⟩ := t.2.2
    refine (M.isRelLowerSet_faces hs).2 ?_ (Finset.insert_nonempty _ _)
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact hts _⟩

/-- The ordered 2-simplex of an ordered triangle. -/
def simplexOfOrdTriangle (M : LabelledSimplicialComplex ι I) (hlt : ∀ v w, M.lt v w → v < w)
    (p : M.toPreAbstractSimplicialComplex.OrdTriangle) : M.OrderedSimplex 2 :=
  ⟨![p.1.1, p.1.2.1, p.1.2.2], by
    have hmem : ∀ i : Fin 3, ![p.1.1, p.1.2.1, p.1.2.2] i ∈
        ({p.1.1, p.1.2.1, p.1.2.2} : Finset ι) := by
      intro i
      fin_cases i <;> simp
    have hmono : ∀ i j : Fin 3, i < j →
        ![p.1.1, p.1.2.1, p.1.2.2] i < ![p.1.1, p.1.2.1, p.1.2.2] j := by
      have h01 := p.2.1
      have h12 := p.2.2.1
      have h02 := h01.trans h12
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
    refine ⟨fun i j hij => ?_, _, p.2.2.2, hmem⟩
    rcases M.total _ p.2.2.2 _ (hmem i) _ (hmem j) (ne_of_lt (hmono i j hij)) with h | h
    · exact h
    · exact absurd (hlt _ _ h) (not_lt_of_gt (hmono i j hij))⟩

/-- The ordered 2-simplices of a complex whose orders come from the total order of the vertices
are its ordered triangles. -/
def simplexEquivOrdTriangle (M : LabelledSimplicialComplex ι I) (hlt : ∀ v w, M.lt v w → v < w) :
    M.OrderedSimplex 2 ≃ M.toPreAbstractSimplicialComplex.OrdTriangle where
  toFun := ordTriangleOfSimplex M hlt
  invFun := simplexOfOrdTriangle M hlt
  left_inv t := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv _ := rfl

open Classical in
/-- **The tensor product of the spaces of the signed triangles.**  Let `M` be a labelled complex
in the sense of `LabelledSimplicialComplex` whose orders of the simplices come from a total order
of the vertices, and let `ε` give a sign to every ordered triangle.  The tensor product
`LabelledSimplicialComplex.stateSpace` of the spaces `triangleStateSpace` of its triangles is the
state space of the surface with the same triangles and labels, the positive orderings being those
of the triangles of sign `1`. -/
theorem nonempty_linearEquiv_stateSpace (M : LabelledSimplicialComplex ι I)
    (hlt : ∀ v w, M.lt v w → v < w) (ε : M.OrderedSimplex 2 → ℤˣ) :
    Nonempty (M.stateSpace H ε ≃ₗ[k]
      surfaceStateSpace H M.toPreAbstractSimplicialComplex
        {v | ∃ t : M.OrderedSimplex 2, t.1 = v ∧ ε t = 1}
        fun e => M.label ⟨{e.1.1, e.1.2}, e.2.2, Finset.card_pair (ne_of_lt e.2.1)⟩) := by
  let e := simplexEquivOrdTriangle M hlt
  refine ⟨(PiTensorProduct.reindex k _ e).trans (PiTensorProduct.congr fun p =>
    (CategoryTheory.eqToIso ?_).toLinearEquiv)⟩
  have hs : ∀ x y z : I, symmetricTriangleSpace H x (star y) z = H x y z := fun x y z => by
    rw [symmetricTriangleSpace, star_star]
  have hmem : ![p.1.1, p.1.2.1, p.1.2.2] ∈ {v | ∃ t : M.OrderedSimplex 2, t.1 = v ∧ ε t = 1} ↔
      ε (e.symm p) = 1 := by
    constructor
    · rintro ⟨t, ht, h1⟩
      have : t = e.symm p := Subtype.ext ht
      rwa [← this]
    · exact fun h => ⟨e.symm p, rfl, h⟩
  by_cases h : ε (e.symm p) = 1
  · rw [if_pos (hmem.2 h), hs, triangleStateSpace, if_pos h]
    rfl
  · rw [if_neg (fun h' => h (hmem.1 h')), hs, triangleStateSpace, if_neg h]
    rfl

end Listed

section Functoriality

variable {k : Type u} [Field k] {I : Type v} [InvolutiveStar I] {V : Type*} [LinearOrder V]
  {V' : Type*} [LinearOrder V']

/-- A family `θ` for one-dimensional state spaces: for the permutation `p` the multiplication
by the scalar `c p`, in the coordinates of the line and of its dual. -/
noncomputable def scalarTheta (c : Equiv.Perm (Fin 3) → kˣ) (p : Equiv.Perm (Fin 3))
    (lam : Fin 3 → I) :
    symmetricTriangleSpace (fun _ _ _ : I => ModuleCat.of k k) (lam 0) (lam 1) (lam 2) ≃ₗ[k]
      orientedSpace (Equiv.Perm.sign p = 1)
        (symmetricTriangleSpace (fun _ _ _ : I => ModuleCat.of k k) (permLabels p lam 0)
          (permLabels p lam 1) (permLabels p lam 2)) :=
  (LinearEquiv.smulOfUnit (c p) : k ≃ₗ[k] k).trans (lineEquiv (Equiv.Perm.sign p = 1)).symm

open Classical in
/-- The pure tensor of the state space of a surface with one-dimensional triangle spaces whose
factor at the triangle `t` has the coordinate `w t`. -/
noncomputable def lineTensor {K : PreAbstractSimplicialComplex V} (P : Set (Fin 3 → V))
    (ℓ : K.OrdEdge → I) (w : K.OrdTriangle → k) :
    surfaceStateSpace (fun _ _ _ : I => ModuleCat.of k k) K P ℓ :=
  PiTensorProduct.tprod k fun t => (lineEquiv (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)).symm (w t)

/-- **The triangle maps in coordinates.**  Let the state spaces of two triangles for the
orientation `+(012)` be the line `k`, and let `e` be multiplication by the unit `u` in the
coordinates.  The isomorphism of the state spaces of the oriented triangles that `e` determines
is multiplication by `u` if the first triangle is positive, and multiplication by `u⁻¹` if it is
negative: on the dual space the inverse of the adjoint acts. -/
theorem lineEquiv_orientedSpaceEquiv {p p' q : Prop} [Decidable p] [Decidable p'] [Decidable q]
    (u : kˣ) (e : (ModuleCat.of k k : ModuleCat.{u} k) ≃ₗ[k] orientedSpace q (ModuleCat.of k k))
    (he : ∀ x : k, lineEquiv q (e x) = u * x) (h : p' ↔ (p ↔ q)) (x : k) :
    lineEquiv p' (orientedSpaceEquiv e h ((lineEquiv p).symm x)) =
      (if p then (u : k) else ((u⁻¹ : kˣ) : k)) * x := by
  by_cases hp : p
  · rw [show (if p then (u : k) else ((u⁻¹ : kˣ) : k)) = (u : k) from if_pos hp,
      orientedSpaceEquiv, dif_pos hp]
    have hx : (CategoryTheory.eqToIso (if_pos hp)).toLinearEquiv ((lineEquiv p).symm x) = x := by
      rw [lineEquiv_of_pos hp]
      exact LinearEquiv.apply_symm_apply _ _
    simp only [LinearEquiv.trans_apply]
    rw [hx, ← he]
    generalize e x = y
    by_cases hq : q
    · have hp' : p' := h.2 ⟨fun _ => hq, fun _ => hp⟩
      rw [lineEquiv_of_pos hp', lineEquiv_of_pos hq,
        ModuleCat.eqToIso_toLinearEquiv_trans_apply]
    · have hp' : ¬ p' := fun h' => hq ((h.1 h').1 hp)
      rw [lineEquiv_of_neg hp', lineEquiv_of_neg hq]
      simp only [LinearEquiv.trans_apply]
      rw [ModuleCat.eqToIso_toLinearEquiv_trans_apply]
  · rw [show (if p then (u : k) else ((u⁻¹ : kˣ) : k)) = ((u⁻¹ : kˣ) : k) from if_neg hp,
      orientedSpaceEquiv, dif_neg hp]
    by_cases hq : q
    · have hp' : ¬ p' := fun h' => hp ((h.1 h').2 hq)
      rw [dif_pos hq, lineEquiv_of_neg hp', lineEquiv_of_neg hp]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
        LinearEquiv.apply_symm_apply]
      rw [ModuleCat.eqToIso_toLinearEquiv_trans_apply]
      have hu : (e.trans (CategoryTheory.eqToIso (if_pos hq)).toLinearEquiv).symm (1 : k) =
          ((u⁻¹ : kˣ) : k) := by
        rw [LinearEquiv.symm_apply_eq, LinearEquiv.trans_apply, ← lineEquiv_of_pos hq, he]
        exact (Units.mul_inv u).symm
      change (LinearMap.ringLmapEquivSelf k k k).symm x
        ((e.trans (CategoryTheory.eqToIso (if_pos hq)).toLinearEquiv).symm (1 : k)) = _
      rw [hu]
      rfl
    · have hp' : p' := h.2 ⟨fun h' => absurd h' hp, fun h' => absurd h' hq⟩
      rw [dif_neg hq, lineEquiv_of_pos hp', lineEquiv_of_neg hp]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
        LinearEquiv.apply_symm_apply]
      rw [ModuleCat.eqToIso_toLinearEquiv_trans_apply]
      have hu : (e.trans (CategoryTheory.eqToIso (if_neg hq)).toLinearEquiv).symm
          (LinearMap.id : Module.Dual k k) = ((u⁻¹ : kˣ) : k) := by
        rw [LinearEquiv.symm_apply_eq]
        apply (LinearMap.ringLmapEquivSelf k k k).injective
        have h1 := he ((u⁻¹ : kˣ) : k)
        rw [lineEquiv_of_neg hq, LinearEquiv.trans_apply, Units.mul_inv] at h1
        rw [LinearEquiv.trans_apply, h1]
        rfl
      refine Eq.trans (b := (LinearMap.id : Module.Dual k k) ((Module.evalEquiv k k).symm
        ((e.trans (CategoryTheory.eqToIso (if_neg hq)).toLinearEquiv).symm.dualMap
          ((LinearMap.ringLmapEquivSelf k k k).symm x)))) rfl ?_
      rw [Module.apply_evalEquiv_symm_apply]
      change (LinearMap.ringLmapEquivSelf k k k).symm x
        ((e.trans (CategoryTheory.eqToIso (if_neg hq)).toLinearEquiv).symm LinearMap.id) = _
      rw [hu]
      rfl

/-- The type of the families `θ` of isomorphisms of the state spaces of the triangles. -/
abbrev ThetaFamily (H : I → I → I → ModuleCat.{u} k) : Type (max u v) :=
  ∀ (p : Equiv.Perm (Fin 3)) (lam : Fin 3 → I),
    symmetricTriangleSpace H (lam 0) (lam 1) (lam 2) ≃ₗ[k]
      orientedSpace (Equiv.Perm.sign p = 1) (symmetricTriangleSpace H (permLabels p lam 0)
        (permLabels p lam 1) (permLabels p lam 2))

/-- The two hypotheses of the induced map for the bijection `F` of the triangles and the
permutations `σ`: the orientation is preserved, and the labellings are respected. -/
def PreservesOrientationAndLabels {K : PreAbstractSimplicialComplex V}
    {K' : PreAbstractSimplicialComplex V'} (P : Set (Fin 3 → V)) (P' : Set (Fin 3 → V'))
    (ℓ : K.OrdEdge → I) (ℓ' : K'.OrdEdge → I) (F : K.OrdTriangle ≃ K'.OrdTriangle)
    (σ : K.OrdTriangle → Equiv.Perm (Fin 3)) : Prop :=
  (∀ t : K.OrdTriangle, ![(F t).1.1, (F t).1.2.1, (F t).1.2.2] ∈ P' ↔
    (![t.1.1, t.1.2.1, t.1.2.2] ∈ P ↔ Equiv.Perm.sign (σ t) = 1)) ∧
  ∀ t : K.OrdTriangle, ![ℓ' (F t).edge0, star (ℓ' (F t).edge1), ℓ' (F t).edge2] =
    permLabels (σ t) ![ℓ t.edge0, star (ℓ t.edge1), ℓ t.edge2]

/-- The bijection `F` of the triangles and the permutations `σ` are those of the map `f` of the
vertices: `f` takes the `i`-th vertex of every triangle `t` to the `σ t i`-th vertex of `F t`. -/
def InducedByVertexMap {K : PreAbstractSimplicialComplex V}
    {K' : PreAbstractSimplicialComplex V'} (f : V → V') (F : K.OrdTriangle ≃ K'.OrdTriangle)
    (σ : K.OrdTriangle → Equiv.Perm (Fin 3)) : Prop :=
  ∀ (t : K.OrdTriangle) (i : Fin 3), f (![t.1.1, t.1.2.1, t.1.2.2] i) =
    ![(F t).1.1, (F t).1.2.1, (F t).1.2.2] (σ t i)

open Classical in
/-- **Values of the induced map.**  Let all the state spaces of triangles be the line `k`, and
let `θ p` be the multiplication by the unit `c p`.  For a combinatorial isomorphism given by `F`
and `σ`, the induced map takes the pure tensor with the coordinates `w` to the pure tensor
whose coordinate at the triangle `F t` is the coordinate of `w` at `t` times `c (σ t)` if `t` is
positive, and times `(c (σ t))⁻¹` if `t` is negative: the factors are moved along `F`, and on
the dual spaces the inverses of the adjoints act. -/
theorem surfaceStateSpaceMap_lineTensor (c : Equiv.Perm (Fin 3) → kˣ)
    {K : PreAbstractSimplicialComplex V} {K' : PreAbstractSimplicialComplex V'}
    {P : Set (Fin 3 → V)} {P' : Set (Fin 3 → V')} {ℓ : K.OrdEdge → I} {ℓ' : K'.OrdEdge → I}
    (F : K.OrdTriangle ≃ K'.OrdTriangle) (σ : K.OrdTriangle → Equiv.Perm (Fin 3))
    (h : PreservesOrientationAndLabels P P' ℓ ℓ' F σ) (w : K.OrdTriangle → k) :
    surfaceStateSpaceMap (fun _ _ _ : I => ModuleCat.of k k) (scalarTheta c) F σ h.1 h.2
        (lineTensor P ℓ w) =
      lineTensor P' ℓ' fun t' =>
        (if ![(F.symm t').1.1, (F.symm t').1.2.1, (F.symm t').1.2.2] ∈ P then
          (c (σ (F.symm t')) : k) else (((c (σ (F.symm t')))⁻¹ : kˣ) : k)) * w (F.symm t') := by
  obtain ⟨hP, hℓ⟩ := h
  refine (PiTensorProduct.congr_reindex_congr_tprod _ F _ _).trans
    (congrArg (PiTensorProduct.tprod k) (funext fun t' => ?_))
  have key : ∀ (s : K.OrdTriangle) (t' : K'.OrdTriangle) (hs : F s = t'),
      LinearEquiv.cast (R := k) (M := fun s : K'.OrdTriangle =>
          orientedSpace (![s.1.1, s.1.2.1, s.1.2.2] ∈ P') (symmetricTriangleSpace
            (fun _ _ _ : I => ModuleCat.of k k) (ℓ' s.edge0) (star (ℓ' s.edge1)) (ℓ' s.edge2))) hs
        (orientedSpaceEquiv (p := ![s.1.1, s.1.2.1, s.1.2.2] ∈ P)
          (p' := ![(F s).1.1, (F s).1.2.1, (F s).1.2.2] ∈ P')
          ((scalarTheta c (σ s) ![ℓ s.edge0, star (ℓ s.edge1), ℓ s.edge2]).trans
            (LinearEquiv.cast (R := k)
            (M := fun lam : Fin 3 → I => orientedSpace (Equiv.Perm.sign (σ s) = 1)
              (symmetricTriangleSpace (fun _ _ _ : I => ModuleCat.of k k) (lam 0) (lam 1)
                (lam 2))) (hℓ s).symm)) (hP s)
          ((lineEquiv (![s.1.1, s.1.2.1, s.1.2.2] ∈ P)).symm (w s))) =
      (lineEquiv (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P')).symm
        ((if ![s.1.1, s.1.2.1, s.1.2.2] ∈ P then (c (σ s) : k)
          else (((c (σ s))⁻¹ : kˣ) : k)) * w s) := by
    intro s t' hs
    subst hs
    rw [LinearEquiv.eq_symm_apply]
    refine lineEquiv_orientedSpaceEquiv (c (σ s)) _ (fun x => ?_) (hP s) (w s)
    exact LinearEquiv.apply_symm_apply (lineEquiv (Equiv.Perm.sign (σ s) = 1)) _
  exact key (F.symm t') t' (F.apply_symm_apply t')

/-- The labelling of the triangle `(012)` whose edges `∂₀ = (12)`, `∂₁ = (02)`, `∂₂ = (01)`
carry the labels `x`, `y`, `z`. -/
def triangleLabelling (x y z : I) : (skeleton (Fin 3) 2).OrdEdge → I :=
  fun e => if e.1 = (1, 2) then x else if e.1 = (0, 2) then y else z

/-- The permutation `p` of the vertices of the triangle `(012)` is a combinatorial isomorphism
from the triangle with the orientation `P` and the labels `x`, `y`, `z` to the triangle with
the orientation `P'` and the labels `x'`, `y'`, `z'`, which preserves the orientation and
respects the labellings. -/
def TrianglePermIsIso (p : Equiv.Perm (Fin 3)) (P P' : Set (Fin 3 → Fin 3))
    (x y z x' y' z' : I) : Prop :=
  PreservesOrientationAndLabels P P' (triangleLabelling x y z) (triangleLabelling x' y' z')
    (Equiv.refl (skeleton (Fin 3) 2).OrdTriangle) fun _ => p

/-- The map of the state spaces induced by a permutation of the vertices of the triangle
`(012)`, for one-dimensional state spaces and the scalars `c` as the family `θ`. -/
noncomputable def triangleMap (c : Equiv.Perm (Fin 3) → kˣ) {p : Equiv.Perm (Fin 3)}
    {P P' : Set (Fin 3 → Fin 3)} {x y z x' y' z' : I}
    (h : TrianglePermIsIso p P P' x y z x' y' z') :
    surfaceStateSpace (fun _ _ _ : I => ModuleCat.of k k) (skeleton (Fin 3) 2) P
        (triangleLabelling x y z) ≃ₗ[k]
      surfaceStateSpace (fun _ _ _ : I => ModuleCat.of k k) (skeleton (Fin 3) 2) P'
        (triangleLabelling x' y' z') :=
  surfaceStateSpaceMap (fun _ _ _ : I => ModuleCat.of k k) (scalarTheta c) (Equiv.refl _)
    (fun _ => p) h.1 h.2

/-- The element with the coordinate `a` of the state space of the triangle `(012)` with the
orientation `P` and the labels `x`, `y`, `z`, for one-dimensional state spaces. -/
noncomputable def triangleTensor (P : Set (Fin 3 → Fin 3)) (x y z : I) (a : k) :
    surfaceStateSpace (fun _ _ _ : I => ModuleCat.of k k) (skeleton (Fin 3) 2) P
      (triangleLabelling x y z) :=
  lineTensor P (triangleLabelling x y z) fun _ => a

open Classical in
/-- The value of the map of the triangle: the coordinate is multiplied by the scalar of the
permutation if the triangle is positive, and by its inverse if it is negative. -/
theorem triangleMap_triangleTensor (c : Equiv.Perm (Fin 3) → kˣ) {p : Equiv.Perm (Fin 3)}
    {P P' : Set (Fin 3 → Fin 3)} {x y z x' y' z' : I}
    (h : TrianglePermIsIso p P P' x y z x' y' z') (a : k) :
    triangleMap c h (triangleTensor P x y z a) = triangleTensor P' x' y' z'
      ((if ![0, 1, 2] ∈ P then (c p : k) else (((c p)⁻¹ : kˣ) : k)) * a) := by
  refine (surfaceStateSpaceMap_lineTensor c (Equiv.refl _) _ h fun _ => a).trans ?_
  refine congrArg (lineTensor P' (triangleLabelling x' y' z')) (funext fun t => ?_)
  rw [eq_simplexTriangle t]
  rfl

open Classical in
/-- **A transposition.**  Let `f` exchange the vertices `0` and `1` of the triangle `(012)`.  It
reverses the edge `(01)` and exchanges the edges `(12)` and `(02)`, so that it respects the
labellings exactly when the second triangle carries on `∂₀`, `∂₁` the labels of `∂₁`, `∂₀` of
the first and on `∂₂` the dual of the label of `∂₂`; it preserves the orientation exactly when
the second triangle has the opposite orientation.  Exactly then the induced map is defined, and
it is the multiplication by the scalar of the transposition from a positive triangle to a
negative one, and by the inverse scalar from a negative triangle to a positive one. -/
theorem surfaceStateSpaceMap_swap_triangle_iff (c : Equiv.Perm (Fin 3) → kˣ)
    (P P' : Set (Fin 3 → Fin 3)) (x y z x' y' z' : I) :
    (∃ h : TrianglePermIsIso (Equiv.swap 0 1) P P' x y z x' y' z', ∀ a : k,
        triangleMap c h (triangleTensor P x y z a) = triangleTensor P' x' y' z'
          ((if ![0, 1, 2] ∈ P then (c (Equiv.swap 0 1) : k)
            else (((c (Equiv.swap 0 1))⁻¹ : kˣ) : k)) * a)) ↔
      ((![0, 1, 2] ∈ P' ↔ ![0, 1, 2] ∉ P) ∧ x' = y ∧ y' = x ∧ z' = star z) := by
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by decide
  constructor
  · rintro ⟨h, -⟩
    have h1 : ![0, 1, 2] ∈ P' ↔ (![0, 1, 2] ∈ P ↔ Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = 1) :=
      h.1 simplexTriangle
    have h2 : (![x', star y', z'] : Fin 3 → I) =
        permLabels (Equiv.swap 0 1) ![x, star y, z] := h.2 simplexTriangle
    rw [permLabels, if_neg hs] at h2
    refine ⟨by simpa [hs] using h1, (congrFun h2 0).trans (star_star y),
      star_injective (congrFun h2 1), congrFun h2 2⟩
  · rintro ⟨hP, rfl, rfl, rfl⟩
    have h : TrianglePermIsIso (Equiv.swap 0 1) P P' y' x' z x' y' (star z) := by
      refine ⟨fun t => ?_, fun t => ?_⟩
      · rw [eq_simplexTriangle t]
        change ![0, 1, 2] ∈ P' ↔ (![0, 1, 2] ∈ P ↔ Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = 1)
        simpa [hs] using hP
      · rw [eq_simplexTriangle t]
        change (![x', star y', star z] : Fin 3 → I) = permLabels (Equiv.swap 0 1) ![y', star x', z]
        rw [permLabels, if_neg hs]
        funext i
        fin_cases i
        · exact (star_star _).symm
        · rfl
        · rfl
    exact ⟨h, triangleMap_triangleTensor c h⟩

open Classical in
/-- **A rotation.**  Let `f` rotate the vertices of the triangle `(012)`: `0 ↦ 1 ↦ 2 ↦ 0`.  It
takes the edge `(01)` to `(12)` and reverses the two other edges, `(12) ↦ (02)` and
`(02) ↦ (01)`, so that it respects the labellings exactly when the second triangle carries on
`∂₀` the label of `∂₂` of the first, on `∂₁` the dual of the label of `∂₀` and on `∂₂` the dual of
the label of `∂₁`; it preserves the orientation exactly when the two triangles have the same
orientation.  Exactly then the induced map is defined, and it is the multiplication by the
scalar `c` of the rotation if the triangle is positive, and by `c⁻¹` if it is negative. -/
theorem surfaceStateSpaceMap_rotate_triangle_iff (c : Equiv.Perm (Fin 3) → kˣ)
    (P P' : Set (Fin 3 → Fin 3)) (x y z x' y' z' : I) :
    (∃ h : TrianglePermIsIso (finRotate 3) P P' x y z x' y' z', ∀ a : k,
        triangleMap c h (triangleTensor P x y z a) = triangleTensor P' x' y' z'
          ((if ![0, 1, 2] ∈ P then (c (finRotate 3) : k)
            else (((c (finRotate 3))⁻¹ : kˣ) : k)) * a)) ↔
      ((![0, 1, 2] ∈ P' ↔ ![0, 1, 2] ∈ P) ∧ x' = z ∧ y' = star x ∧ z' = star y) := by
  have hs : Equiv.Perm.sign (finRotate 3) = 1 := by decide
  constructor
  · rintro ⟨h, -⟩
    have h1 : ![0, 1, 2] ∈ P' ↔ (![0, 1, 2] ∈ P ↔ Equiv.Perm.sign (finRotate 3) = 1) :=
      h.1 simplexTriangle
    have h2 : (![x', star y', z'] : Fin 3 → I) = permLabels (finRotate 3) ![x, star y, z] :=
      h.2 simplexTriangle
    rw [permLabels, if_pos hs] at h2
    refine ⟨by simpa [hs] using h1, congrFun h2 0, ?_, congrFun h2 2⟩
    exact (star_star y').symm.trans (congrArg star (congrFun h2 1))
  · rintro ⟨hP, rfl, rfl, rfl⟩
    have h : TrianglePermIsIso (finRotate 3) P P' x y x' x' (star x) (star y) := by
      refine ⟨fun t => ?_, fun t => ?_⟩
      · rw [eq_simplexTriangle t]
        change ![0, 1, 2] ∈ P' ↔ (![0, 1, 2] ∈ P ↔ Equiv.Perm.sign (finRotate 3) = 1)
        simpa [hs] using hP
      · rw [eq_simplexTriangle t]
        change (![x', star (star x), star y] : Fin 3 → I) =
          permLabels (finRotate 3) ![x, star y, x']
        rw [permLabels, if_pos hs]
        funext i
        fin_cases i
        · rfl
        · exact star_star _
        · rfl
    exact ⟨h, triangleMap_triangleTensor c h⟩

/-- **The induced map depends only on the isomorphism.**  Let `f` be a map of the vertices of
`T` to the vertices of `U`.  If the bijection `F` of the triangles and the permutations `σ` are
those of `f`, which means that `f` takes the `i`-th vertex of every triangle `t` to the
`σ_t(i)`-th vertex of `F t`, and if `F'` and `σ'` are so too, then they give the same linear
isomorphism: the triangle `f(t)` and the permutation `σ_t` are determined by `f`. -/
theorem surfaceStateSpaceMap_eq_of_vertex (H : I → I → I → ModuleCat.{u} k)
    [∀ a b c, Module.Finite k (H a b c)] (θ : ThetaFamily H)
    {K : PreAbstractSimplicialComplex V} {K' : PreAbstractSimplicialComplex V'}
    {P : Set (Fin 3 → V)} {P' : Set (Fin 3 → V')} {ℓ : K.OrdEdge → I} {ℓ' : K'.OrdEdge → I}
    (f : V → V') (F F' : K.OrdTriangle ≃ K'.OrdTriangle)
    (σ σ' : K.OrdTriangle → Equiv.Perm (Fin 3))
    (hf : InducedByVertexMap f F σ) (hf' : InducedByVertexMap f F' σ')
    (h : PreservesOrientationAndLabels P P' ℓ ℓ' F σ)
    (h' : PreservesOrientationAndLabels P P' ℓ ℓ' F' σ') :
    surfaceStateSpaceMap H θ F σ h.1 h.2 = surfaceStateSpaceMap H θ F' σ' h'.1 h'.2 := by
  have mono : ∀ s : K'.OrdTriangle, StrictMono ![s.1.1, s.1.2.1, s.1.2.2] := fun s => by
    have h01 := s.2.1
    have h12 := s.2.2.1
    have h02 := h01.trans h12
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
  have one : ∀ π : Equiv.Perm (Fin 3), StrictMono π → π = 1 := by decide
  have key : ∀ t : K.OrdTriangle, σ' t = σ t ∧ F' t = F t := fun t => by
    have hπ : (σ' t).symm.trans (σ t) = 1 := by
      refine one _ fun i j hij => ?_
      have h1 := hf t ((σ' t).symm i)
      have h2 := hf t ((σ' t).symm j)
      rw [hf' t, Equiv.apply_symm_apply] at h1 h2
      exact (mono (F t)).lt_iff_lt.1 (h1 ▸ h2 ▸ (mono (F' t)) hij)
    have hσ : σ' t = σ t := by
      ext i
      have := congrArg (fun π : Equiv.Perm (Fin 3) => (π (σ' t i) : ℕ)) hπ
      simpa using this.symm
    refine ⟨hσ, ?_⟩
    have hv : ∀ i : Fin 3, ![(F' t).1.1, (F' t).1.2.1, (F' t).1.2.2] i =
        ![(F t).1.1, (F t).1.2.1, (F t).1.2.2] i := fun i => by
      have h1 := hf t ((σ t).symm i)
      rw [hf' t, hσ, Equiv.apply_symm_apply] at h1
      exact h1
    exact Subtype.ext (Prod.ext (hv 0) (Prod.ext (hv 1) (hv 2)))
  obtain rfl : F' = F := Equiv.ext fun t => (key t).2
  obtain rfl : σ' = σ := funext fun t => (key t).1
  rfl

/-- The rotation `0 ↦ 1 ↦ 2 ↦ 0` of the tetrahedron about the vertex `3` is a combinatorial
isomorphism of the boundary of the tetrahedron `+(0123)` with the labels `e x y` of the edges
to the same oriented surface with the rotated labels: it preserves the orientation and
respects the labellings, and its bijection of the triangles and its permutations are those of
the rotation of the vertices. -/
def BoundaryRotationIsIso (e : Fin 4 → Fin 4 → I) : Prop :=
  PreservesOrientationAndLabels (simplexBoundaryOrientation 3) (simplexBoundaryOrientation 3)
    ((skeleton (Fin 4) 2).edgeLabelling e) ((skeleton (Fin 4) 2).edgeLabelling (rotatedLabels e))
    boundaryRotation boundaryRotationPerm ∧
  InducedByVertexMap vertexRotation boundaryRotation boundaryRotationPerm

/-- The pure tensor of the state space of the boundary of the tetrahedron `+(0123)` with the
labels `e x y` of the edges, for one-dimensional state spaces, whose coordinate at the triangle
opposite to the vertex `m` is `w m`. -/
noncomputable def boundaryTensor (e : Fin 4 → Fin 4 → I) (w : Fin 4 → k) :
    surfaceStateSpace (fun _ _ _ : I => ModuleCat.of k k) (skeleton (Fin 4) 2)
      (simplexBoundaryOrientation 3) ((skeleton (Fin 4) 2).edgeLabelling e) :=
  lineTensor (simplexBoundaryOrientation 3) ((skeleton (Fin 4) 2).edgeLabelling e) fun t =>
    w (oppositeVertex t)

/-- **The rotation of the boundary of the tetrahedron.**  Let `T` be the boundary of the
tetrahedron `+(0123)`, with labels `e x y` on its edges, and let `f` be the rotation
`0 ↦ 1 ↦ 2 ↦ 0` about the vertex `3`.  It is a combinatorial isomorphism from `T` to the boundary
of the tetrahedron with the same orientation and the rotated labels.  On the triangles `(123)`
and `(023)`, opposite to the vertices `0` and `1`, it exchanges the first two vertices, so that
it maps a positive triangle to a negative one and a negative one to a positive one; it maps
`(013)` to `(123)` keeping the order, and it rotates the negative triangle `(012)`.  For
one-dimensional state spaces the induced map multiplies the coordinate of the triangle `(123)`
by the scalar of the transposition, that of `(023)` by its inverse, that of `(013)` by the
scalar of the identity and that of `(012)` by the inverse of the scalar of the rotation, and
moves them to the triangles `(023)`, `(013)`, `(123)` and `(012)`, opposite to the vertices `1`,
`2`, `0` and `3`. -/
theorem surfaceStateSpaceMap_boundaryRotation (c : Equiv.Perm (Fin 3) → kˣ)
    (e : Fin 4 → Fin 4 → I) :
    ∃ h : BoundaryRotationIsIso e, ∀ w : Fin 4 → k,
      surfaceStateSpaceMap (fun _ _ _ : I => ModuleCat.of k k) (scalarTheta c) boundaryRotation
          boundaryRotationPerm h.1.1 h.1.2 (boundaryTensor e w) =
        boundaryTensor (rotatedLabels e) ![c 1 * w 2, c (Equiv.swap 0 1) * w 0,
          ((c (Equiv.swap 0 1))⁻¹ : kˣ) * w 1, ((c (finRotate 3))⁻¹ : kˣ) * w 3] := by
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by decide
  have hr : Equiv.Perm.sign (finRotate 3) = 1 := by decide
  have h : BoundaryRotationIsIso e := by
    refine ⟨⟨fun t => ?_, fun t => ?_⟩, fun t i => ?_⟩
    · obtain ⟨m, rfl⟩ := bijective_boundaryTriangle.2 t
      rw [boundaryRotation_boundaryTriangle, boundaryTriangle_mem_iff, boundaryTriangle_mem_iff,
        boundaryRotationPerm, oppositeVertex_boundaryTriangle]
      fin_cases m
      · simp [vertexRotation]
      · simp [vertexRotation]
      · simp [vertexRotation]
      · simp [vertexRotation, hr]
    · obtain ⟨m, rfl⟩ := bijective_boundaryTriangle.2 t
      rw [boundaryRotation_boundaryTriangle, boundaryRotationPerm,
        oppositeVertex_boundaryTriangle]
      fin_cases m
      · change _ = permLabels (Equiv.swap 0 1) _
        rw [permLabels, if_neg hs]
        funext i
        fin_cases i <;> first | rfl | exact (star_star _).symm
      · change _ = permLabels (Equiv.swap 0 1) _
        rw [permLabels, if_neg hs]
        funext i
        fin_cases i <;> first | rfl | exact (star_star _).symm
      · change _ = permLabels 1 _
        rw [permLabels, if_pos Equiv.Perm.sign_one]
        funext i
        fin_cases i <;> rfl
      · change _ = permLabels (finRotate 3) _
        rw [permLabels, if_pos hr]
        funext i
        fin_cases i <;> first | rfl | exact (star_star _).symm | exact star_star _
    · obtain ⟨m, rfl⟩ := bijective_boundaryTriangle.2 t
      rw [boundaryRotation_boundaryTriangle, boundaryRotationPerm,
        oppositeVertex_boundaryTriangle]
      fin_cases m <;> fin_cases i <;> rfl
  refine ⟨h, fun w => ?_⟩
  refine (surfaceStateSpaceMap_lineTensor c _ _ h.1 _).trans ?_
  refine congrArg (lineTensor _ _) (funext fun t => ?_)
  obtain ⟨n, rfl⟩ := bijective_boundaryTriangle.2 t
  have hsymm : boundaryRotation.symm (boundaryTriangle n) =
      boundaryTriangle (vertexRotation.symm n) := by
    rw [Equiv.symm_apply_eq, boundaryRotation_boundaryTriangle, Equiv.apply_symm_apply]
  rw [hsymm, boundaryTriangle_mem_iff, boundaryRotationPerm, oppositeVertex_boundaryTriangle,
    oppositeVertex_boundaryTriangle]
  have h3 : ¬ Even 3 := by decide
  fin_cases n
  · simp [vertexRotation]
  · simp [vertexRotation]
  · simp [vertexRotation]
  · simp [vertexRotation, h3]

end Functoriality

end SurfaceStateSpaceSanity

end StateSum
