/-
Tests for the invariant of Barrett and Westbury of an oriented singular 3-manifold.
-/
import Canon.Lemmas.FiniteGauge.LensStateSum
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.StateSum.DijkgraafWitten
import Canon.Lemmas.StateSum.FamilyInvariance
import Canon.Lemmas.Triangulation.LensSingularManifold
import Canon.Lemmas.Triangulation.NegSigns
import Canon.SimplicialComplex.SingularManifold.Sanity
import Canon.StateSum.Invariant.Sanity
import Canon.StateSum.SingularManifoldInvariant
import Canon.TensorCat.SemisimpleSpherical.Sanity
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the state sum invariant of an oriented singular 3-manifold

The relation `StateSum.IsSingularManifoldInvariant` is tested as follows.

* The state sum is the invariant, whatever simple objects are chosen: for a finite semisimple
  spherical category of non-zero dimension, an oriented singular manifold and every set `J` of
  simple objects with one member in each isomorphism class, the relation says
  `z = StateSum.invariant k J M P`.  So the choice in the definition does not matter, an
  oriented singular manifold has exactly one invariant, and the formula and the relation agree
  wherever the source defines the state sum.
* The theorem of Barrett and Westbury, in the form of a characterisation: the scalar is the
  invariant of an oriented singular manifold exactly when it is the state sum of every
  oriented singular manifold related to it by an orientation-preserving piecewise-linear
  homeomorphism, computed with every choice of the simple objects.
* Piecewise-linear invariance: two oriented singular manifolds related by an
  orientation-preserving piecewise-linear homeomorphism have the same invariants; so a complex,
  the complex with its vertices renamed (in another total order), and its stellar subdivisions
  have the same invariants, and the set of invariants of a complex is a piecewise-linear
  invariant in the sense of `PreAbstractSimplicialComplex.IsPLInvariant`.
* The relation of piecewise-linear homeomorphism itself: the boundary of the 4-simplex and its
  stellar subdivision on a tetrahedron, with one more vertex, are related, and have the same
  invariants; complexes with different invariants are not related, as the boundary of the
  4-simplex and the empty complex.
* Values: the empty complex has the invariant `1`; the boundary of the 4-simplex, a 3-sphere,
  with its standard orientation has the invariant `K⁻¹` for every finite semisimple spherical
  category of non-zero dimension `K`, the value of Barrett and Westbury: so `1 / |G|` for the
  pointed category of a finite abelian group `G`, `1 / 2` for the sign character of `ℤ/2` over
  `ℚ`, and `1` for vector spaces; with the opposite orientation it has the same invariant, as
  exchanging two vertices reverses the orientation.
* An invariant that sees the orientation: for the graded vector spaces of the cyclic group of
  order three twisted by a 3-cocycle, a triangulated lens space with twelve vertices has the
  invariant `i / √3`, and with the opposite orientation the complex conjugate `-i / √3`; for the
  trivial cocycle it has the invariant `1`.  In general the invariant of these categories on
  an oriented triangulation is the Dijkgraaf–Witten state sum.  So this complex is not related
  to itself by an orientation-reversing piecewise-linear homeomorphism.
* Which complexes have an invariant: every oriented complex glued from tetrahedra along their
  triangles has exactly one; where there is one, the vertex links are closed surfaces, and if
  these are connected, the complex is a closed manifold exactly when its Euler number is zero.
* What has no invariant: a complex that is not a singular manifold (a single tetrahedron), a
  set of orderings that is not an orientation (the boundary of the 4-simplex with no ordering,
  or with every ordering, declared positive), a category that is not finite semisimple
  spherical (the pointed category of `ℤ`) or whose dimension is zero (the pointed category of
  `ℤ/2` in characteristic two).
-/

namespace StateSum

universe u u₁ v₁

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex

section Relation

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {V : Type} [LinearOrder V]
  {M : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} {z : k}

/-- A finite semisimple spherical category has a set of simple objects with exactly one member
in each isomorphism class of simple objects. -/
theorem exists_set_existsUnique_iso (hC : IsFiniteSemisimpleSpherical k C) :
    ∃ J : Set {X : C // IsSimpleObject k X}, ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)) := by
  obtain ⟨J₀, hJ₀s, hJ₀⟩ := SemisimpleSphericalSanity.exists_set_of_isSemisimpleSpherical k hC.1
  refine ⟨{a | (a : C) ∈ J₀}, fun X hX => ?_⟩
  obtain ⟨a, ⟨ha, hiso⟩, huniq⟩ := hJ₀ X hX
  exact ⟨⟨a, hJ₀s a ha⟩, ⟨ha, hiso⟩, fun b hb => Subtype.ext (huniq b.1 hb)⟩

/-- Property. Only finite semisimple spherical categories have manifold invariants. -/
theorem IsSingularManifoldInvariant.isFiniteSemisimpleSpherical
    (h : IsSingularManifoldInvariant k C M P z) : IsFiniteSemisimpleSpherical k C := by
  obtain ⟨-, hC, -⟩ := h
  exact hC

/-- Property. Only categories of non-zero dimension have manifold invariants. -/
theorem IsSingularManifoldInvariant.categoryDim_ne_zero [IsAdditiveSpherical k C]
    (h : IsSingularManifoldInvariant k C M P z) : IsAdditiveSpherical.categoryDim k C ≠ 0 := by
  obtain ⟨_, -, hK, -⟩ := h
  exact hK

/-- Property. Only singular manifolds have manifold invariants. -/
theorem IsSingularManifoldInvariant.isSingularManifold
    (h : IsSingularManifoldInvariant k C M P z) : M.IsSingularManifold := by
  obtain ⟨-, -, -, hM, -⟩ := h
  exact hM

/-- Property. Only an orientation of the complex gives it a manifold invariant. -/
theorem IsSingularManifoldInvariant.isOrientation
    (h : IsSingularManifoldInvariant k C M P z) : M.IsOrientation P := by
  obtain ⟨-, -, -, -, hP, -⟩ := h
  exact hP

/-- Property (the choice of the simple objects). The simple objects chosen do not matter: the
invariant of `(M, P)` is its state sum computed with any set `J` of simple objects that has
exactly one member in each isomorphism class, not only with the one of the definition. -/
theorem IsSingularManifoldInvariant.eq_invariant [IsAdditiveSpherical k C]
    (h : IsSingularManifoldInvariant k C M P z) (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C))) :
    z = invariant k J M P := by
  obtain ⟨_, hC, hK, hM, hP, J', hJ', rfl⟩ := h
  exact invariant_eq_of_orientedPLHomeomorphic hC J' J hJ' hJ hK M P M P hM hP hM hP
    (IsPLInvariant.OrientedPLHomeomorphic.refl hP hM.finite_vertices.countable)

/-- Property. The state sum of an oriented singular manifold, computed with any set `J` of
representatives of the simple objects, is its invariant. -/
theorem isSingularManifoldInvariant_invariant [IsAdditiveSpherical k C]
    (hC : IsFiniteSemisimpleSpherical k C) (hK : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (hM : M.IsSingularManifold) (hP : M.IsOrientation P)
    (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C))) :
    IsSingularManifoldInvariant k C M P (invariant k J M P) :=
  ⟨inferInstance, hC, hK, hM, hP, J, hJ, rfl⟩

/-- Property (the invariant is the state sum). For a finite semisimple spherical category of
non-zero dimension, an oriented singular manifold `(M, P)` and any set `J` of simple objects
with exactly one member in each isomorphism class, the invariant of `(M, P)` is the state sum
`StateSum.invariant` computed with `J`, and nothing else: where the source defines the state
sum, the relation and the formula are the same. -/
theorem isSingularManifoldInvariant_iff_eq_invariant [IsAdditiveSpherical k C]
    (hC : IsFiniteSemisimpleSpherical k C) (hK : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (hM : M.IsSingularManifold) (hP : M.IsOrientation P)
    (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C))) :
    IsSingularManifoldInvariant k C M P z ↔ z = invariant k J M P :=
  ⟨fun h => h.eq_invariant J hJ,
    fun h => h ▸ isSingularManifoldInvariant_invariant hC hK hM hP J hJ⟩

/-- Property (the theorem of Barrett and Westbury: the state sum is the manifold invariant).
The scalar `z` is the invariant of `(M, P)` exactly when the category is finite semisimple
spherical of non-zero dimension, `(M, P)` is an oriented singular manifold, and `z` is the
state sum of every oriented singular manifold `(N, Q)`, a complex with vertices in any total
order, that is related to `(M, P)` by an orientation-preserving piecewise-linear
homeomorphism, computed with every set `J` of simple objects that has exactly one member in
each isomorphism class.  So the invariant depends neither on `J`, nor on the order of the
vertices, nor on the triangulation of the piecewise-linear manifold. -/
theorem isSingularManifoldInvariant_iff_forall_eq_invariant [IsAdditiveSpherical k C] :
    IsSingularManifoldInvariant k C M P z ↔
      IsFiniteSemisimpleSpherical k C ∧ IsAdditiveSpherical.categoryDim k C ≠ 0 ∧
        M.IsSingularManifold ∧ M.IsOrientation P ∧
        ∀ (J : Set {X : C // IsSimpleObject k X}) (W : Type) [LinearOrder W]
          (N : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W)),
          (∀ X : C, IsSimpleObject k X →
            ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C))) →
          N.IsSingularManifold →
          IsPLInvariant.OrientedPLHomeomorphic M P N Q →
          z = invariant k J N Q := by
  constructor
  · rintro ⟨_, hC, hK, hM, hP, J, hJ, rfl⟩
    exact ⟨hC, hK, hM, hP, fun J' W _ N Q hJ' hN hPL =>
      invariant_eq_of_orientedPLHomeomorphic hC J J' hJ hJ' hK M P N Q hM hP hN hPL.2.1 hPL⟩
  · rintro ⟨hC, hK, hM, hP, hz⟩
    obtain ⟨J, hJ⟩ := exists_set_existsUnique_iso hC
    exact ⟨inferInstance, hC, hK, hM, hP, J, hJ, hz J V M P hJ hM
      (IsPLInvariant.OrientedPLHomeomorphic.refl hP hM.finite_vertices.countable)⟩

/-- Property (uniqueness). An oriented singular manifold has at most one invariant: the state
sums computed with two choices of the simple objects are equal. -/
theorem IsSingularManifoldInvariant.eq {z' : k} (h : IsSingularManifoldInvariant k C M P z)
    (h' : IsSingularManifoldInvariant k C M P z') : z = z' := by
  obtain ⟨hA, -⟩ := id h
  obtain ⟨J, hJ⟩ := exists_set_existsUnique_iso h.isFiniteSemisimpleSpherical
  rw [h.eq_invariant J hJ, h'.eq_invariant J hJ]

/-- Property (piecewise-linear invariance). An oriented singular manifold related to `(M, P)`
by an orientation-preserving piecewise-linear homeomorphism has the manifold invariant of
`(M, P)`. -/
theorem IsSingularManifoldInvariant.of_orientedPLHomeomorphic {W : Type} [LinearOrder W]
    {N : PreAbstractSimplicialComplex W} {Q : Set (Fin 4 → W)}
    (h : IsSingularManifoldInvariant k C M P z) (hN : N.IsSingularManifold)
    (hPL : IsPLInvariant.OrientedPLHomeomorphic M P N Q) :
    IsSingularManifoldInvariant k C N Q z := by
  obtain ⟨hA, hC, hK, hM, hP, J, hJ, rfl⟩ := h
  exact ⟨hA, hC, hK, hN, hPL.2.1, J, hJ,
    invariant_eq_of_orientedPLHomeomorphic hC J J hJ hJ hK M P N Q hM hP hN hPL.2.1 hPL⟩

/-- Property (the invariant tells manifolds apart). Two oriented singular manifolds with
different manifold invariants are not related by an orientation-preserving piecewise-linear
homeomorphism. -/
theorem IsSingularManifoldInvariant.not_orientedPLHomeomorphic {W : Type} [LinearOrder W]
    {N : PreAbstractSimplicialComplex W} {Q : Set (Fin 4 → W)} {z' : k}
    (h : IsSingularManifoldInvariant k C M P z) (h' : IsSingularManifoldInvariant k C N Q z')
    (hz : z ≠ z') : ¬ IsPLInvariant.OrientedPLHomeomorphic M P N Q :=
  fun hPL => hz ((h.of_orientedPLHomeomorphic h'.isSingularManifold hPL).eq h')

/-- Property (a piecewise-linear invariant). The set of manifold invariants of an oriented
complex, which is empty or has one member, is a piecewise-linear invariant of oriented
singular 3-manifolds in the sense of `PreAbstractSimplicialComplex.IsPLInvariant`. -/
theorem isPLInvariant_setOf_isSingularManifoldInvariant :
    IsPLInvariant (fun (V : Type) (_ : LinearOrder V) (M : PreAbstractSimplicialComplex V)
      (P : Set (Fin 4 → V)) => {z : k | IsSingularManifoldInvariant k C M P z}) :=
  fun _ _ _ _ _ _ _ _ hK hL hPL => Set.ext fun _ =>
    ⟨fun h => h.of_orientedPLHomeomorphic hL hPL,
      fun h => h.of_orientedPLHomeomorphic hK hPL.symm⟩

/-- Property (the order of the vertices). Renaming the vertices by a map into another totally
ordered type that is injective on them, which may change their order in any way, does not
change the manifold invariant. -/
theorem IsSingularManifoldInvariant.map {W : Type} [LinearOrder W]
    (h : IsSingularManifoldInvariant k C M P z) {f : V → W} (hf : Set.InjOn f M.vertices) :
    IsSingularManifoldInvariant k C (M.map f) ((fun v => f ∘ v) '' P) z :=
  h.of_orientedPLHomeomorphic (h.isSingularManifold.map_of_injOn hf)
    (orientedPLHomeomorphic_map h.isOrientation
      h.isSingularManifold.finite_vertices.countable hf)

/-- Property (the triangulation). A stellar subdivision on a face, with a new vertex and the
induced orientation, has the manifold invariant of the complex. -/
theorem IsSingularManifoldInvariant.stellarSubdivisionB
    (h : IsSingularManifoldInvariant k C M P z) {s : Finset V} (hs : s ∈ M.faces) {a : V}
    (ha : a ∉ M.vertices) :
    IsSingularManifoldInvariant k C (M.stellarSubdivisionB s a) (stellarOrientation P s a) z :=
  h.of_orientedPLHomeomorphic (h.isSingularManifold.stellarSubdivisionB hs ha)
    (orientedPLHomeomorphic_stellarSubdivision h.isSingularManifold h.isOrientation hs ha)

/-- Property (a related pair that is no renaming). The boundary of the 4-simplex, with five
vertices and five tetrahedra, and its stellar subdivision on a tetrahedron, with six vertices
and eight tetrahedra, are related by an orientation-preserving piecewise-linear homeomorphism,
and so they have the same manifold invariants. -/
theorem isSingularManifoldInvariant_stellarSphere_iff_sphere :
    IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3)
        (simplexBoundaryOrientation 4) stellarSphere stellarSphereOrientation ∧
      (IsSingularManifoldInvariant k C stellarSphere stellarSphereOrientation z ↔
        IsSingularManifoldInvariant k C (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) z) := by
  have hPL : IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3)
      (simplexBoundaryOrientation 4) stellarSphere stellarSphereOrientation :=
    (orientedPLHomeomorphic_map isOrientation_skeleton (Set.to_countable _)
      (Fin.castSucc_injective 5).injOn).trans
      (orientedPLHomeomorphic_stellarSubdivision
        ((isSingularManifold_skeleton (by simp)).map (Fin.castSucc_injective 5))
        (isOrientation_skeleton.map (Fin.castSucc_injective 5)) mem_faces_map_castSucc_sphere
        notMem_vertices_map_castSucc_sphere)
  exact ⟨hPL, fun h => h.of_orientedPLHomeomorphic (isSingularManifold_skeleton (by simp))
    hPL.symm, fun h => h.of_orientedPLHomeomorphic isSingularManifold_stellarSphere hPL⟩

/-- Value (the 3-sphere, for every category). For every finite semisimple spherical category of
non-zero dimension `K`, whatever the dimensions of its simple objects, the boundary of the
4-simplex with its standard orientation has the manifold invariant `K⁻¹`, and no other: the
normalisation of Barrett and Westbury on the 3-sphere. -/
theorem isSingularManifoldInvariant_sphere_iff [IsAdditiveSpherical k C]
    (hC : IsFiniteSemisimpleSpherical k C) (hK : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    IsSingularManifoldInvariant k C (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) z ↔
      z = (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
  obtain ⟨J, hJ⟩ := exists_set_existsUnique_iso hC
  rw [isSingularManifoldInvariant_iff_eq_invariant hC hK
    (isSingularManifold_skeleton (Fintype.card_fin 5)) isOrientation_skeleton J hJ,
    InvariantSanity.invariant_sphere k J hC hJ hK]

/-- Value. The empty complex has the manifold invariant `1`, the empty product, and no other,
for every finite semisimple spherical category of non-zero dimension. -/
theorem isSingularManifoldInvariant_bot_iff [IsAdditiveSpherical k C]
    (hC : IsFiniteSemisimpleSpherical k C) (hK : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    IsSingularManifoldInvariant k C (⊥ : PreAbstractSimplicialComplex V) ∅ z ↔ z = 1 := by
  have hM : (⊥ : PreAbstractSimplicialComplex V).IsSingularManifold :=
    ⟨Set.finite_empty, fun s hs => absurd hs id, fun s hs => absurd hs id,
      fun s hs => absurd hs id⟩
  have hP : (⊥ : PreAbstractSimplicialComplex V).IsOrientation ∅ :=
    isOrientation_empty_iff.2 ⟨Set.finite_empty, fun s hs => absurd hs id⟩
  obtain ⟨J, hJ⟩ := exists_set_existsUnique_iso hC
  rw [isSingularManifoldInvariant_iff_eq_invariant hC hK hM hP J hJ,
    InvariantSanity.invariant_bot k J hJ]

/-- Property (gluing tetrahedra). A complex glued from tetrahedra along their triangles, with an
orientation, has exactly one manifold invariant, for every finite semisimple spherical category
of non-zero dimension. -/
theorem existsUnique_isSingularManifoldInvariant_of_isGluedFromTetrahedra
    [IsAdditiveSpherical k C] (hC : IsFiniteSemisimpleSpherical k C)
    (hK : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (hM : SingularManifoldSanity.IsGluedFromTetrahedra M) (hP : M.IsOrientation P) :
    ∃! z, IsSingularManifoldInvariant k C M P z := by
  obtain ⟨J, hJ⟩ := exists_set_existsUnique_iso hC
  have hM' := ((SingularManifoldSanity.isGluedFromTetrahedra_iff M hP.2.2.2.1).1 hM).1
  exact ⟨_, isSingularManifoldInvariant_invariant hC hK hM' hP J hJ, fun _ h =>
    h.eq (isSingularManifoldInvariant_invariant hC hK hM' hP J hJ)⟩

/-- Property (closed manifolds). In a complex with a manifold invariant the link of each vertex is
a closed surface.  If these surfaces are connected, they are all 2-spheres, with Euler number
two, so that the complex is a closed manifold, exactly when its own Euler number is zero. -/
theorem IsSingularManifoldInvariant.link_vertex_and_euler_number
    (h : IsSingularManifoldInvariant k C M P z) :
    (∀ v, ∀ e ∈ (M.link {v}).faces, (e.card = 1 → ((M.link {v}).link e).IsCircle) ∧
        (e.card = 2 → ((M.link {v}).link e).IsTwoPoints)) ∧
      ((∀ v ∈ M.vertices, ∀ a b, a ∈ (M.link {v}).vertices → b ∈ (M.link {v}).vertices →
          Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ (M.link {v}).faces) a b) →
        (SingularManifoldSanity.eulerNumber M = 0 ↔
          ∀ v ∈ M.vertices, SingularManifoldSanity.eulerNumber (M.link {v}) = 2)) :=
  ⟨fun v e he => SingularManifoldSanity.vertex_link_surface M h.isSingularManifold v e he,
    fun hconn =>
      (SingularManifoldSanity.euler_number_eq_zero_iff M h.isSingularManifold hconn).2⟩

/-- Non-example. A complex that is not a singular manifold has no manifold invariant. -/
theorem not_isSingularManifoldInvariant_of_not_isSingularManifold
    (hM : ¬ M.IsSingularManifold) : ¬ IsSingularManifoldInvariant k C M P z :=
  fun h => hM h.isSingularManifold

/-- Non-example. A set of orderings that is not an orientation of the complex gives it no
manifold invariant. -/
theorem not_isSingularManifoldInvariant_of_not_isOrientation
    (hP : ¬ M.IsOrientation P) : ¬ IsSingularManifoldInvariant k C M P z :=
  fun h => hP h.isOrientation

/-- Non-example. A category whose dimension is zero has no manifold invariant, of any
complex. -/
theorem not_isSingularManifoldInvariant_of_categoryDim_eq_zero [IsAdditiveSpherical k C]
    (h0 : IsAdditiveSpherical.categoryDim k C = 0) : ¬ IsSingularManifoldInvariant k C M P z :=
  fun h => h.categoryDim_ne_zero h0

end Relation

section Examples

open TensorCat SemisimpleSphericalSanity

variable {V : Type} [LinearOrder V] {M : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}

/-- Non-example. A single tetrahedron with all its faces, a 3-ball, is not a singular manifold
and has no manifold invariant: its triangles lie in one tetrahedron only. -/
theorem not_isSingularManifoldInvariant_tetrahedron {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (P : Set (Fin 4 → Fin 4)) (z : k) :
    ¬ IsSingularManifoldInvariant k C (skeleton (Fin 4) 3) P z :=
  not_isSingularManifoldInvariant_of_not_isSingularManifold
    (not_isSingularManifold_skeleton_of_card_eq_four (Fintype.card_fin 4))

/-- Non-example (a complex of dimension two). A triangle with its edges and vertices has no
tetrahedron, so the empty set of orderings is an orientation of it; but it is not a singular
manifold, its edges lying in no tetrahedron, and it has no manifold invariant. -/
theorem not_isSingularManifoldInvariant_triangle {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (z : k) :
    (skeleton (Fin 3) 2).IsOrientation ∅ ∧
      ¬ IsSingularManifoldInvariant k C (skeleton (Fin 3) 2) ∅ z :=
  ⟨isOrientation_empty_iff.2 ⟨Set.toFinite _, fun s hs => lt_of_le_of_lt hs.2 (by omega)⟩,
    not_isSingularManifoldInvariant_of_not_isSingularManifold
      (not_isSingularManifold_of_card_le_three ⟨{0, 1}, ⟨by decide, by decide⟩, by decide⟩
        fun s hs => hs.2)⟩

/-- Non-example (the orientation is needed). The boundary of the 4-simplex with no ordering of
its tetrahedra declared positive is not oriented, and has no manifold invariant. -/
theorem not_isSingularManifoldInvariant_sphere_empty {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (z : k) :
    ¬ IsSingularManifoldInvariant k C (skeleton (Fin 5) 3) ∅ z :=
  not_isSingularManifoldInvariant_of_not_isOrientation fun h =>
    absurd ((isOrientation_empty_iff.1 h).2 {0, 1, 2, 3} ⟨by decide, by decide⟩) (by decide)

/-- Non-example (the orientation is needed). The boundary of the 4-simplex with every ordering
of the vertices of every tetrahedron declared positive is not oriented, and has no manifold
invariant: an orientation singles out one of the two classes of orderings. -/
theorem not_isSingularManifoldInvariant_sphere_all {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (z : k) :
    ¬ IsSingularManifoldInvariant k C (skeleton (Fin 5) 3)
      {v | Function.Injective v} z :=
  not_isSingularManifoldInvariant_of_not_isOrientation fun h => by
    have hv : Function.Injective (![0, 1, 2, 3] : Fin 4 → Fin 5) := by decide
    have hf : Finset.univ.image (![0, 1, 2, 3] : Fin 4 → Fin 5) ∈ (skeleton (Fin 5) 3).faces :=
      ⟨by decide, by decide⟩
    have := (h.2.1 _ hv hf (Equiv.swap 0 1)).1 (hv.comp (Equiv.swap 0 1).injective)
    have h1 := this.1 hv
    rw [Equiv.Perm.sign_swap (by decide)] at h1
    exact absurd h1 (by decide)

section Sphere

attribute [local instance] Pointed.finite_hom

variable {G : Type u} {k : Type v₁} [AddCommGroup G] [Field k] (c : Bicharacter G k)
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- Value (the 3-sphere). The boundary of the 4-simplex with its standard orientation has the
manifold invariant `1 / |G|`, and no other, for the pointed category of a finite abelian group
`G` whose order is not zero in the field: the value `K⁻¹` of the invariant of Barrett and
Westbury on the 3-sphere. -/
theorem isSingularManifoldInvariant_sphere_pointed_iff [Finite G] (h2 : ∀ g, κ g * κ g = 1)
    (hG : (Nat.card G : k) ≠ 0) (z : k) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    IsSingularManifoldInvariant k (Pointed c) (skeleton (Fin 5) 3)
      (simplexBoundaryOrientation 4) z ↔ z = (Nat.card G : k)⁻¹ := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  have hK : IsAdditiveSpherical.categoryDim k (Pointed c) ≠ 0 := by
    rw [InvariantSanity.categoryDim_pointed c κ hκ h2]
    exact hG
  have h0 := isSingularManifoldInvariant_invariant
    (isFiniteSemisimpleSpherical_pointed c κ hκ h2) hK
    (isSingularManifold_skeleton (Fintype.card_fin 5)) isOrientation_skeleton Set.univ
    (InvariantSanity.existsUnique_mem_univ_pointed c)
  rw [InvariantSanity.invariant_pointed_sphere c κ hκ h2] at h0
  exact ⟨fun h => h.eq h0, fun h => h ▸ h0⟩

/-- Value (the 3-sphere with the other orientation). The boundary of the 4-simplex with the
orientation opposite to the standard one has the same manifold invariant `1 / |G|`: exchanging
two vertices is a piecewise-linear homeomorphism that reverses the orientation. -/
theorem isSingularManifoldInvariant_sphere_opposite_pointed_iff [Finite G]
    (h2 : ∀ g, κ g * κ g = 1) (hG : (Nat.card G : k) ≠ 0) (z : k) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    IsSingularManifoldInvariant k (Pointed c) (skeleton (Fin 5) 3)
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} z ↔
        z = (Nat.card G : k)⁻¹ := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have h0 := ((isSingularManifoldInvariant_sphere_pointed_iff c κ hκ h2 hG _).2
    rfl).of_orientedPLHomeomorphic (isSingularManifold_skeleton (Fintype.card_fin 5))
    orientedPLHomeomorphic_skeleton_opposite
  exact ⟨fun h => h.eq h0, fun h => h ▸ h0⟩

/-- Value (the 3-sphere, a number). For the pointed category of `ℤ/2` over `ℚ` with the pivotal
structure of the sign character, whose simple objects have the dimensions `1` and `-1` and
whose dimension is `2`, the boundary of the 4-simplex has the manifold invariant `1 / 2`. -/
theorem isSingularManifoldInvariant_sphere_sign_iff (z : ℚ) :
    letI := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    IsSingularManifoldInvariant ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))
      (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) z ↔ z = 1 / 2 := by
  have h := isSingularManifoldInvariant_sphere_pointed_iff
    (Pointed.trivialBicharacter ℚ (ZMod 2)) Pointed.signCharacter Pointed.signCharacter_add
    Pointed.signCharacter_mul_self (by rw [Nat.card_zmod]; norm_num) z
  rw [Nat.card_zmod] at h
  norm_num at h ⊢
  exact h

/-- Value (a triangulation that sees the weights). For the sign character of `ℤ/2` the stellar
subdivision of the boundary of the 4-simplex on a tetrahedron has the invariant `1 / 2` too.  It
has six vertices and eight tetrahedra, and four of its vertices lie on an odd number of edges:
here the power of `K` is seen to count vertices, and the dimensions of the edge labels enter. -/
theorem isSingularManifoldInvariant_stellarSphere_sign_iff (z : ℚ) :
    letI := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    IsSingularManifoldInvariant ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))
      stellarSphere stellarSphereOrientation z ↔ z = 1 / 2 := by
  let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
    Pointed.signCharacter Pointed.signCharacter_add
  exact isSingularManifoldInvariant_stellarSphere_iff_sphere.2.trans
    (isSingularManifoldInvariant_sphere_sign_iff z)

/-- Non-example of the relation (an unrelated pair). For the pointed category of `ℤ/2` over
`ℚ` with the sign character, the boundary of the 4-simplex has the manifold invariant `1 / 2`
and the empty complex has the manifold invariant `1`; so the two complexes are not related by
an orientation-preserving piecewise-linear homeomorphism. -/
theorem not_orientedPLHomeomorphic_sphere_bot :
    letI := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    IsSingularManifoldInvariant ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))
        (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) (1 / 2) ∧
      IsSingularManifoldInvariant ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))
        (⊥ : PreAbstractSimplicialComplex (Fin 5)) ∅ 1 ∧
      ¬ IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
        (⊥ : PreAbstractSimplicialComplex (Fin 5)) ∅ := by
  let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
    Pointed.signCharacter Pointed.signCharacter_add
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter
    (c := Pointed.trivialBicharacter ℚ (ZMod 2)) Pointed.signCharacter
    Pointed.signCharacter_add Pointed.signCharacter_mul_self
  have hS := (isSingularManifoldInvariant_sphere_sign_iff (1 / 2)).2 rfl
  have hT : IsSingularManifoldInvariant ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))
      (⊥ : PreAbstractSimplicialComplex (Fin 5)) ∅ 1 :=
    (isSingularManifoldInvariant_bot_iff hS.isFiniteSemisimpleSpherical
      hS.categoryDim_ne_zero).2 rfl
  exact ⟨hS, hT, hS.not_orientedPLHomeomorphic hT (by norm_num)⟩

end Sphere

/-- Value (vector spaces). For finite-dimensional vector spaces over a field, with any pivotal
structure, every oriented singular manifold has the manifold invariant `1`, and no other: the
unit object is the only simple object up to isomorphism, and the dimension of the category is
`1`. -/
theorem isSingularManifoldInvariant_fgModuleCat_iff (K : Type u) [Field K]
    [PivotalCategoryB (FGModuleCat.{u} K)] (hM : M.IsSingularManifold) (hP : M.IsOrientation P)
    (z : K) : IsSingularManifoldInvariant K (FGModuleCat.{u} K) M P z ↔ z = 1 := by
  have := fgModuleCat_isAdditiveSpherical (K := K)
  have hK : IsAdditiveSpherical.categoryDim K (FGModuleCat.{u} K) ≠ 0 := by
    rw [categoryDim_fgModuleCat K]
    exact one_ne_zero
  have hJ : ∀ X : FGModuleCat.{u} K, IsSimpleObject K X →
      ∃! a : {X : FGModuleCat.{u} K // IsSimpleObject K X},
        a ∈ ({⟨𝟙_ _, StateSum.isSimpleObject_unit K⟩} : Set _) ∧
          Nonempty (X ≅ (a : FGModuleCat.{u} K)) := by
    intro X hX
    have := (isSimpleObject_fgModuleCat_iff_simple K X).1 hX
    exact ⟨_, ⟨rfl, fgModuleCat_simple_iso X⟩, fun a ha => ha.1⟩
  have h0 := isSingularManifoldInvariant_invariant
    (isFiniteSemisimpleSpherical_fgModuleCat K) hK hM hP _ hJ
  rw [InvariantSanity.invariant_unit K hJ hM hP, categoryDim_fgModuleCat K, inv_one,
    one_pow] at h0
  exact ⟨fun h => h.eq h0, fun h => h ▸ h0⟩

/-- Non-example. The pointed category of `ℤ/2` over the field with two elements has dimension
`2 = 0`; it has no manifold invariant, not even of the empty complex. -/
theorem not_isSingularManifoldInvariant_pointed_zmod_two (z : ZMod 2) :
    letI := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter (ZMod 2) (ZMod 2))
      (fun _ => (1 : (ZMod 2)ˣ)) (fun _ _ => (one_mul 1).symm)
    ¬ IsSingularManifoldInvariant (ZMod 2)
      (Pointed (Pointed.trivialBicharacter (ZMod 2) (ZMod 2))) M P z := by
  let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter (ZMod 2) (ZMod 2))
    (fun _ => (1 : (ZMod 2)ˣ)) (fun _ _ => (one_mul 1).symm)
  intro h
  have := h.isFiniteSemisimpleSpherical.1.1
  refine h.categoryDim_ne_zero ?_
  rw [categoryDim_pointed_eq_card _ _ _ fun _ => one_mul 1, Nat.card_zmod]
  decide

/-- Non-example (dimension zero). The graded vector spaces of the group with two elements over
the field with two elements are a finite semisimple spherical category of dimension `2 = 0`;
no complex has a manifold invariant for it, not even the empty complex. -/
theorem not_isSingularManifoldInvariant_vecG_zmod_two (z : ZMod 2) :
    IsFiniteSemisimpleSpherical (ZMod 2)
        (VecG (ZMod 2) (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) ∧
      ¬ IsSingularManifoldInvariant (ZMod 2)
        (VecG (ZMod 2) (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ))
        M P z := by
  refine ⟨VecG.isFiniteSemisimpleSpherical, fun h => h.categoryDim_ne_zero ?_⟩
  rw [VecG.additiveCategoryDim_eq_card, Nat.card_eq_fintype_card]
  decide

/-- Non-example. The pointed category of `ℤ` over `ℚ` has infinitely many simple objects; it
has no manifold invariant. -/
theorem not_isSingularManifoldInvariant_pointed_int (z : ℚ) :
    letI := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      (fun _ => (1 : ℚˣ)) (fun _ _ => (one_mul 1).symm)
    ¬ IsSingularManifoldInvariant ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) M P z := by
  let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
    (fun _ => (1 : ℚˣ)) (fun _ _ => (one_mul 1).symm)
  exact fun h => not_isFiniteSemisimpleSpherical_int.2 h.isFiniteSemisimpleSpherical

end Examples

section Chiral

open groupCohomology TriangulationB TensorCat

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type} [CommGroup G]
  [Finite G]

omit [Finite G] in
/-- In the graded vector spaces `Vec_G^ω` the objects `δ_g` are a choice of one simple object
from each isomorphism class. -/
theorem existsUnique_mem_range_single (ω : mulCocycles₃ G ℂˣ) (Y : VecG ℂ ω)
    (hY : IsSimpleObject ℂ Y) :
    ∃! a : {Y : VecG ℂ ω // IsSimpleObject ℂ Y},
      a ∈ Set.range (fun g : G =>
        (⟨VecG.single ℂ ω g, VecG.isSimpleObject_single g⟩ :
          {Y : VecG ℂ ω // IsSimpleObject ℂ Y})) ∧ Nonempty (Y ≅ (a : VecG ℂ ω)) := by
  obtain ⟨g, ⟨e⟩, hg⟩ := VecG.existsUnique_iso_single hY
  refine ⟨⟨VecG.single ℂ ω g, VecG.isSimpleObject_single g⟩, ⟨⟨g, rfl⟩, ⟨e⟩⟩, ?_⟩
  rintro a ⟨⟨h, rfl⟩, ⟨e'⟩⟩
  rw [hg h ⟨e'⟩]

/-- Value (the state sum of Dijkgraaf and Witten). Let `G` be a finite commutative group and
`ω` a 3-cocycle of `G` with values in the circle.  For the `G`-graded complex vector spaces
twisted by the 3-cocycle `(x, y, z) ↦ ω (z, y, x)⁻¹`, the invariant of an oriented triangulation
whose complex is a singular 3-manifold is the Dijkgraaf–Witten state sum
`|G|⁻ᵛ ∑_g ∏_Δ ω (g₀₁, g₁₂, g₂₃) ^ ε(Δ)` over the flat colourings, and nothing else. -/
theorem isSingularManifoldInvariant_vecG_iff (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω)
    (ω' : mulCocycles₃ G ℂˣ) (h : ω' = mulCocycles₃.reverseInv ω hω)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (o : T.Orientation 3)
    (z : ℂ) :
    IsSingularManifoldInvariant ℂ (VecG ℂ ω') T.complex.toPreAbstractSimplicialComplex
      o.positiveOrderings z ↔ z = T.dijkgraafWitten o ω := by
  subst h
  have hfin : ∀ Y Z : VecG ℂ (mulCocycles₃.reverseInv ω hω), Module.Finite ℂ (Y ⟶ Z) :=
    VecG.finite_hom
  have hdim : IsAdditiveSpherical.categoryDim ℂ (VecG ℂ (mulCocycles₃.reverseInv ω hω)) ≠ 0 := by
    rw [VecG.additiveCategoryDim_eq_card]
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hP := o.isOrientation_positiveOrderings hK
  have hinj : Function.Injective (fun g : G =>
      (⟨VecG.single ℂ (mulCocycles₃.reverseInv ω hω) g, VecG.isSimpleObject_single g⟩ :
        {Y : VecG ℂ (mulCocycles₃.reverseInv ω hω) // IsSimpleObject ℂ Y})) := fun g g' hgg =>
    VecG.single_iso_iff.1 ⟨eqToIso (congrArg Subtype.val hgg)⟩
  rw [isSingularManifoldInvariant_iff_eq_invariant VecG.isFiniteSemisimpleSpherical hdim hK hP _
    (existsUnique_mem_range_single _),
    invariant_eq_familyInvariant ℂ _ (existsUnique_mem_range_single _) hK hP,
    ← InvariantSanity.familyInvariant_comp_equiv ℂ _ (Equiv.ofInjective _ hinj)]
  exact Eq.congr_right (familyInvariant_single_eq_dijkgraafWitten ω hω hK o)

/-- Value (a lens space). For the graded vector spaces of the cyclic group of order three
twisted by the reversed inverse of the 3-cocycle `ω (a, b, c) = ζ ^ (a ⌊(b + c) / 3⌋)`,
`ζ = exp (2 π i / 3)`, the triangulated lens space with twelve vertices and `54` tetrahedra has
the manifold invariant `i / √3`, and no other: a value that is not real. -/
theorem isSingularManifoldInvariant_lens_iff (z : ℂ) :
    IsSingularManifoldInvariant ℂ
        (VecG ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
          LensThreeOne.isMulCocycle₃_cocycle))
        LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
        LensThreeOne.orientation.positiveOrderings z ↔
      z = Complex.I / (Real.sqrt 3 : ℝ) := by
  rw [isSingularManifoldInvariant_vecG_iff LensThreeOne.cocycle
    LensThreeOne.isMulCocycle₃_cocycle _ rfl LensThreeOne.isSingularManifold,
    LensThreeOne.dijkgraafWitten_cocycle_eq_I_div_sqrt]

/-- Value (the invariant sees the orientation). With the opposite orientation, the other class
of orderings of every tetrahedron, the triangulated lens space has the complex conjugate
invariant `-i / √3` for the same category. -/
theorem isSingularManifoldInvariant_lens_negSigns_iff (z : ℂ) :
    IsSingularManifoldInvariant ℂ
        (VecG ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
          LensThreeOne.isMulCocycle₃_cocycle))
        LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
        LensThreeOne.orientation.negSigns.positiveOrderings z ↔
      z = -Complex.I / (Real.sqrt 3 : ℝ) := by
  rw [isSingularManifoldInvariant_vecG_iff LensThreeOne.cocycle
    LensThreeOne.isMulCocycle₃_cocycle _ rfl LensThreeOne.isSingularManifold,
    dijkgraafWitten_negSigns, LensThreeOne.dijkgraafWitten_cocycle_eq_I_div_sqrt, map_div₀,
    Complex.conj_I, Complex.conj_ofReal]

/-- Value (the trivial cocycle). For the graded vector spaces of the cyclic group of order three
with the trivial cocycle, the triangulated lens space has the manifold invariant `1`: the
number `3` of homomorphisms from its fundamental group to the group, divided by the order `3`
of the group. -/
theorem isSingularManifoldInvariant_lens_one_iff (z : ℂ) :
    IsSingularManifoldInvariant ℂ
        (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))
        LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
        LensThreeOne.orientation.positiveOrderings z ↔ z = 1 := by
  rw [isSingularManifoldInvariant_vecG_iff 1 isMulCocycle₃_one _
    mulCocycles₃.reverseInv_one.symm LensThreeOne.isSingularManifold,
    LensThreeOne.dijkgraafWitten_one]

/-- The invariant depends on the orientation: the complex of the triangulated lens space has two
orientations with different manifold invariants, for the graded vector spaces of the cyclic
group of order three twisted by a 3-cocycle. -/
theorem exists_isSingularManifoldInvariant_ne_of_orientation :
    ∃ (P P' : Set (Fin 4 → Fin LensThreeOne.triangulation.numVertices)) (z z' : ℂ),
      IsSingularManifoldInvariant ℂ
          (VecG ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
            LensThreeOne.isMulCocycle₃_cocycle))
          LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex P z ∧
        IsSingularManifoldInvariant ℂ
          (VecG ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
            LensThreeOne.isMulCocycle₃_cocycle))
          LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex P' z' ∧ z ≠ z' := by
  refine ⟨_, _, _, _, (isSingularManifoldInvariant_lens_iff _).2 rfl,
    (isSingularManifoldInvariant_lens_negSigns_iff _).2 rfl, ?_⟩
  intro h
  have h2 := congrArg Complex.im h
  rw [Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.neg_im, Complex.I_im] at h2
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h4 : (0 : ℝ) < 1 / Real.sqrt 3 := div_pos one_pos h3
  rw [neg_div] at h2
  linarith

/-- The relation is oriented: the triangulated lens space is not related to itself with the
opposite orientation by an orientation-preserving piecewise-linear homeomorphism, since the two
have different invariants.  So no piecewise-linear homeomorphism of this complex reverses the
orientation. -/
theorem not_orientedPLHomeomorphic_lens_negSigns :
    ¬ IsPLInvariant.OrientedPLHomeomorphic
      LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
      LensThreeOne.orientation.positiveOrderings
      LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
      LensThreeOne.orientation.negSigns.positiveOrderings := by
  refine ((isSingularManifoldInvariant_lens_iff _).2 rfl).not_orientedPLHomeomorphic
    ((isSingularManifoldInvariant_lens_negSigns_iff _).2 rfl) ?_
  intro h
  have h2 := congrArg Complex.im h
  rw [Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.neg_im, Complex.I_im] at h2
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h4 : (0 : ℝ) < 1 / Real.sqrt 3 := div_pos one_pos h3
  rw [neg_div] at h2
  linarith

end Chiral

end StateSum
