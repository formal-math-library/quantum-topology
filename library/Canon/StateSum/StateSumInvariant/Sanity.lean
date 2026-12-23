/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.StateSumInvariant
import Canon.StateSum.Invariant.Sanity

/-!
# Tests for the state sum invariant `C(M)` of a closed oriented simplicial 3-manifold

The scalar `StateSum.stateSumInvariant k J M P`, in which the number `K` is computed from the
chosen set `J` of simple objects, is tested on its link with the state sum of Barrett and
Westbury, on values, on the defaults and on the invariance properties.

* The link: it is the state sum `StateSum.invariant`, in which `K` is the dimension of the
  category, for every complex and every set of simple objects; and on an oriented singular
  manifold, for a set `J` with one member in each isomorphism class, it is
  `K⁻ᵛ ∑_ℓ Z(M, ℓ) ∏_e dim ℓ(e)` with `K = ∑_{a ∈ J} (dim a)²`.
* Values on closed manifolds: on the boundary of the 4-simplex, a 3-sphere with five vertices,
  it is `K⁻¹` for every finite semisimple spherical category of non-zero dimension `K`; for the
  pointed category of a finite abelian group `G` with the pivotal structure of a character with
  values `±1` this is `1 / |G|`, and `1/2` for the sign character of `ℤ/2`, where one simple
  object has dimension `-1`.  The same values hold on a second triangulation of the 3-sphere,
  with six vertices, where the dimensions `-1` of the labels of the edges do not cancel, and the
  value `K⁻¹` on a 3-sphere whose simplices are ordered by no total order of its vertices.  On
  the empty manifold the value is `1`.
* Something that fails: for the sign character of `ℤ/2` the unit object alone is not a full set
  of representatives of the simple objects, and the value computed with it is the default `0`,
  not `1/2`; the empty set of objects gives `0` even on the empty manifold.  A segment is not a
  manifold and gets `0`; so do the 3-sphere with no positively ordered tetrahedron and a
  3-sphere with a triangle that the relation `<` does not order.
* Invariance: the value does not change when the chosen simple objects are replaced by
  isomorphic ones, when the vertices are renamed, whatever the orders of the simplices before
  and after, or when the manifold is subdivided on a face.
-/

namespace StateSum

namespace StateSumInvariantSanity

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe u v w u₁ v₁

/-! ### The formula -/

section Formula

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  (J : Set {X : C // IsSimpleObject k X})

/-- **The link with the state sum of Barrett and Westbury.**  The scalar `C(M)`, in which `K` is
the sum of the squares of the dimensions of the members of `J`, is the state sum
`StateSum.invariant`, in which `K` is the dimension of the category, for every complex, every
set of orderings and every set of simple objects: where `J` has one member in each isomorphism
class the two numbers `K` agree, and elsewhere both sides are zero. -/
theorem stateSumInvariant_eq_invariant {V : Type*} [LT V] [DecidableEq V]
    (M : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) :
    stateSumInvariant k J M P = invariant k J M P := by
  unfold stateSumInvariant invariant
  split_ifs with h
  · rw [IsAdditiveSpherical.categoryDim_eq_of_existsUnique J h.2.2]
    simp only [sphericalTrace_id]
  · rfl

/-- **The source's formula.**  On an oriented singular manifold `M` with `v` vertices, and for a
set `J` of simple objects with exactly one member in each isomorphism class,
`C(M) = K⁻ᵛ ∑_ℓ Z(M, ℓ) ∏_e dim ℓ(e)`, where `K = ∑_{a ∈ J} (dim a)²`, the sum runs over the
labellings `ℓ` of the edges by members of `J`, `Z(M, ℓ)` is the simplicial invariant of the
state sum model of the category and the dimension of an object is the trace of its identity. -/
theorem stateSumInvariant_eq_finsum
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    {V : Type*} [LT V] [DecidableEq V] {M : PreAbstractSimplicialComplex V}
    {P : Set (Fin 4 → V)} (hM : M.IsSingularManifold) (hP : M.IsOrientation P) :
    stateSumInvariant k J M P =
      (∑ᶠ a : J, sphericalTrace k ((a : {X : C // IsSimpleObject k X}) : C) (𝟙 _) ^ 2)⁻¹ ^
          M.vertices.ncard *
        ∑ᶠ ℓ : M.OrdEdge → J,
          simplicialInvariant (categoryModel k C) M P
              (fun e => (ℓ e : {X : C // IsSimpleObject k X})) *
            ∏ᶠ e : M.OrdEdge,
              sphericalTrace k ((ℓ e : {X : C // IsSimpleObject k X}) : C) (𝟙 _) :=
  if_pos ⟨hM, hP, hJ⟩

end Formula

/-! ### Values on closed manifolds -/

section Pointed

attribute [local instance] Pointed.finite_hom

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- **The 3-sphere.**  For the pointed category of a finite abelian group `G` with the pivotal
structure of a character with values `±1`, a finite semisimple spherical category of dimension
`|G|`, and all its simple objects as labels, the scalar `C` of the boundary of the 4-simplex is
`1 / |G|`. -/
theorem stateSumInvariant_pointed_sphere [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
    stateSumInvariant k (Set.univ : Set {X : Pointed c // IsSimpleObject k X})
      (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) = (Nat.card G : k)⁻¹ := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  rw [stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_pointed_sphere c κ hκ h2

/-- **A second triangulation of the 3-sphere**, the stellar subdivision of the boundary of the
4-simplex on a tetrahedron, with six vertices: the scalar `C` is again `1 / |G|`. -/
theorem stateSumInvariant_pointed_stellarSphere [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
    stateSumInvariant k (Set.univ : Set {X : Pointed c // IsSimpleObject k X}) stellarSphere
      stellarSphereOrientation = (Nat.card G : k)⁻¹ := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  rw [stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_pointed_stellarSphere c κ hκ h2

end Pointed

section Sign

attribute [local instance] Pointed.finite_hom

variable (c : Bicharacter (ZMod 2) ℚ)

/-- For the pointed category of `ℤ/2` over `ℚ` with the sign character, whose two simple objects
have the dimensions `1` and `-1`, so that `K = 2`, the scalar `C` of the 3-sphere is `1/2`. -/
theorem stateSumInvariant_sign_sphere :
    letI := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
      Pointed.signCharacter_add Pointed.signCharacter_mul_self
    stateSumInvariant ℚ (Set.univ : Set {X : Pointed c // IsSimpleObject ℚ X})
      (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) = 1 / 2 := by
  let _ := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
    Pointed.signCharacter_add Pointed.signCharacter_mul_self
  rw [stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_sign_sphere c

/-- For the sign character of `ℤ/2` the scalar `C` of the subdivided 3-sphere is `1/2` as
well. -/
theorem stateSumInvariant_sign_stellarSphere :
    letI := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
      Pointed.signCharacter_add Pointed.signCharacter_mul_self
    stateSumInvariant ℚ (Set.univ : Set {X : Pointed c // IsSimpleObject ℚ X}) stellarSphere
      stellarSphereOrientation = 1 / 2 := by
  let _ := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
    Pointed.signCharacter_add Pointed.signCharacter_mul_self
  rw [stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_sign_stellarSphere c

/-- Something that fails: for the sign character of `ℤ/2` the unit object alone is not a set of
representatives of the simple objects, the simple object of degree `1` being isomorphic to no
member of it, and the scalar computed with it on the 3-sphere is the default `0`; with both
simple objects it is `1/2`. -/
theorem stateSumInvariant_sign_sphere_unit :
    letI := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
      Pointed.signCharacter_add Pointed.signCharacter_mul_self
    stateSumInvariant ℚ {(⟨𝟙_ (Pointed c), isSimpleObject_unit ℚ⟩ :
          {X : Pointed c // IsSimpleObject ℚ X})} (skeleton (Fin 5) 3)
        (simplexBoundaryOrientation 4) = 0 := by
  let _ := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
    Pointed.signCharacter_add Pointed.signCharacter_mul_self
  rw [stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_sign_sphere_unit c

/-- For the sign character of `ℤ/2` the empty set of simple objects gives the default `0` even
on the empty manifold, where every set of representatives of the simple objects gives `1`. -/
theorem stateSumInvariant_sign_bot_empty :
    letI := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
      Pointed.signCharacter_add Pointed.signCharacter_mul_self
    stateSumInvariant ℚ (∅ : Set {X : Pointed c // IsSimpleObject ℚ X})
      (⊥ : PreAbstractSimplicialComplex ℕ) ∅ = 0 := by
  let _ := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
    Pointed.signCharacter_add Pointed.signCharacter_mul_self
  rw [stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_sign_bot_empty c

end Sign

/-! ### Every category: values, defaults and invariance -/

section Structure

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  (J : Set {X : C // IsSimpleObject k X})

/-- **The 3-sphere, for every category.**  For a finite semisimple spherical category of
non-zero dimension and a set `J` of simple objects with one member in each isomorphism class,
the scalar `C` of the boundary of the 4-simplex is `K⁻¹`, where `K = ∑_{a ∈ J} (dim a)²`. -/
theorem stateSumInvariant_sphere (hC : IsFiniteSemisimpleSpherical k C)
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    stateSumInvariant k J (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) =
      (∑ᶠ a : J, sphericalTrace k ((a : {X : C // IsSimpleObject k X}) : C) (𝟙 _) ^ 2)⁻¹ := by
  simp only [sphericalTrace_id]
  rw [← IsAdditiveSpherical.categoryDim_eq_of_existsUnique J hJ, stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_sphere k J hC hJ hdim

/-- **A 3-sphere whose simplices are ordered by no total order of the vertices.**  On the join
of the boundaries of two triangles, with the relation `0 < 1 < 2 < 0` on the first triangle,
`3 < 4 < 5` on the second and the vertices of the first below those of the second, every
simplex is totally ordered but the six vertices are not.  The scalar `C` of this closed oriented
simplicial 3-manifold is `K⁻¹` as well, where `K = ∑_{a ∈ J} (dim a)²`. -/
theorem stateSumInvariant_joinSphere (hC : IsFiniteSemisimpleSpherical k C)
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    stateSumInvariant k J joinSphere joinSphereOrientation =
      (∑ᶠ a : J, sphericalTrace k ((a : {X : C // IsSimpleObject k X}) : C) (𝟙 _) ^ 2)⁻¹ := by
  simp only [sphericalTrace_id]
  rw [← IsAdditiveSpherical.categoryDim_eq_of_existsUnique J hJ, stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_joinSphere k J hC hJ hdim

/-- The default outside the domain: a relation that is not a strict total order on every
simplex.  On the six vertices `JoinVertex` the relation `<` is cyclic on `0, 1, 2`, so that it
does not order the triangle `{0, 1, 2}` of the boundary of the 4-simplex on the vertices
`0, …, 4`; this closed oriented 3-manifold carries no simplicial structure, and its scalar `C`
is `0` by convention. -/
theorem stateSumInvariant_cyclicSimplexBoundary :
    stateSumInvariant k J cyclicSimplexBoundary cyclicSimplexBoundaryOrientation = 0 := by
  rw [stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_cyclicSimplexBoundary k J

/-- The scalar `C` of the empty manifold is `1`, whatever the simple objects chosen, one from
each isomorphism class: there are no vertices, one labelling and one state. -/
theorem stateSumInvariant_bot
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    {V : Type*} [LinearOrder V] :
    stateSumInvariant k J (⊥ : PreAbstractSimplicialComplex V) ∅ = 1 :=
  (stateSumInvariant_eq_invariant k J _ _).trans (InvariantSanity.invariant_bot k J hJ)

/-- The default outside the domain: a segment, two vertices joined by an edge, is not a
3-manifold, its edge lying in no tetrahedron, and it gets the value `0`. -/
theorem stateSumInvariant_segment (P : Set (Fin 4 → Fin 2)) :
    stateSumInvariant k J (skeleton (Fin 2) 1) P = 0 :=
  (stateSumInvariant_eq_invariant k J _ _).trans (InvariantSanity.invariant_segment k J P)

/-- The default outside the domain: the empty set of orderings is not an orientation of the
boundary of the 4-simplex, which has tetrahedra, and the value is `0`. -/
theorem stateSumInvariant_sphere_empty :
    stateSumInvariant k J (skeleton (Fin 5) 3) ∅ = 0 :=
  (stateSumInvariant_eq_invariant k J _ _).trans (InvariantSanity.invariant_sphere_empty k J)

/-- **Independence of the chosen simple objects.**  The scalar `C` of a complex whose simplices
are ordered does not change when the chosen simple objects, one from each isomorphism class, are
replaced by isomorphic ones. -/
theorem stateSumInvariant_eq_of_iso (hC : IsNonDegenerate C)
    (J' : Set {X : C // IsSimpleObject k X}) [Finite J]
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hJ' : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J' ∧ Nonempty (X ≅ (a : C)))
    (e : J ≃ J') (φ : ∀ a : J, (a.1.1 : C) ≅ ((e a).1.1 : C)) {V : Type*}
    [LT V] [DecidableEq V] (M : PreAbstractSimplicialComplex V) [M.IsOrdered]
    (P : Set (Fin 4 → V)) :
    stateSumInvariant k J' M P = stateSumInvariant k J M P := by
  rw [stateSumInvariant_eq_invariant, stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_eq_of_iso k J hC J' hJ hJ' e φ M P

/-- **Independence of the orders of the simplices.**  For a finite semisimple spherical category
of non-zero dimension the scalar `C` of an oriented singular manifold whose simplices are
ordered does not change when its vertices are renamed by a map that is injective on them,
whatever the orders of the simplices of the image, which the map need not respect: it does not
depend on the simplicial structure. -/
theorem stateSumInvariant_map_of_injOn (hC : IsFiniteSemisimpleSpherical k C)
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    {V W : Type w} [LT V] [DecidableEq V] [LT W] [DecidableEq W]
    {M : PreAbstractSimplicialComplex V} [M.IsOrdered] {P : Set (Fin 4 → V)}
    (hM : M.IsSingularManifold) (hP : M.IsOrientation P) (f : V → W) [(M.map f).IsOrdered]
    (hf : Set.InjOn f M.vertices) :
    stateSumInvariant k J (M.map f) ((fun v => f ∘ v) '' P) = stateSumInvariant k J M P := by
  rw [stateSumInvariant_eq_invariant, stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_map_of_injOn k J hC hJ hdim hM hP f hf

/-- **Invariance under subdivision.**  For a finite semisimple spherical category of non-zero
dimension the scalar `C` of an oriented singular manifold whose simplices are ordered does not
change when the complex is subdivided on a face, with a new vertex and the induced orientation,
the simplices of the subdivision being ordered as well. -/
theorem stateSumInvariant_stellarSubdivision (hC : IsFiniteSemisimpleSpherical k C)
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    {V : Type w} [LT V] [DecidableEq V] {M : PreAbstractSimplicialComplex V} [M.IsOrdered]
    {P : Set (Fin 4 → V)} (hM : M.IsSingularManifold) (hP : M.IsOrientation P) {s : Finset V}
    (hs : s ∈ M.faces) {a : V} (ha : a ∉ M.vertices) [(M.stellarSubdivisionB s a).IsOrdered] :
    stateSumInvariant k J (M.stellarSubdivisionB s a) (stellarOrientation P s a) =
      stateSumInvariant k J M P := by
  rw [stateSumInvariant_eq_invariant, stateSumInvariant_eq_invariant]
  exact InvariantSanity.invariant_stellarSubdivision k J hC hJ hdim hM hP hs ha

end Structure

end StateSumInvariantSanity

end StateSum
