/-
Tests for the state sum invariant of a closed oriented 3-manifold.
-/
import Canon.FiniteGauge.StateSum.Sanity
import Canon.Lemmas.FiniteGauge.StateSum
import Canon.Lemmas.FurtherTheory.DijkgraafWitten.LensSpace
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Triangulation.LocalClass
import Canon.Lemmas.Triangulation.NegSigns
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation
import Canon.Manifold.FundamentalCycle.Sanity
import Canon.Manifold.Orientation.Sum
import Canon.StateSum.Invariant.Sanity
import Canon.StateSum.ManifoldInvariant
import Canon.StateSum.SingularManifoldInvariant.Sanity
import Canon.TensorCat.SemisimpleSpherical.Sanity
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the state sum invariant of a closed oriented 3-manifold

The relation `StateSum.IsManifoldInvariant` and the two constructions it is built from are
tested as follows.

* The positive orderings of an oriented triangulation: the ordering `s.vertex ∘ π` of the
  vertices of a tetrahedron `s` is positive exactly when the sign of `π` is the sign of `s`; so
  the increasing order is positive exactly for the tetrahedra of sign `1`, and a transposition
  exchanges the positive and the other orderings.  The chain of an oriented triangulation has
  the sign of each simplex as its coefficient.
* The boundary of the 4-simplex, which triangulates a 3-sphere, with the signs `(-1) ^ a` on
  the tetrahedron omitting the vertex `a`: its complex is the 3-skeleton on five vertices, its
  positive orderings are the standard ones, it is an oriented singular manifold, and its state
  sum for the pointed category of a finite abelian group `G` is `1 / |G|`, the value `K⁻¹` that
  Barrett and Westbury give for the 3-sphere.
* One value: an oriented manifold has at most one invariant, and it is the state sum of each
  oriented triangulation of the manifold whose chain is a fundamental cycle, for each choice of
  representatives of the simple objects, and of each oriented singular manifold related to such
  a triangulation by an orientation-preserving piecewise-linear homeomorphism.
* The 3-sphere: an invariant of the unit sphere of `ℝ⁴`, with its standard orientation, charted
  over the half-space or not, is `K⁻¹` for every finite semisimple spherical category of
  dimension `K`: so `1 / |G|` for the pointed category of `G`, also with the opposite orientation,
  and `1 / 2` for the sign character of `ℤ/2` over `ℚ`.  For vector spaces the sphere has the
  invariant `1`, and for the `ℤ/2`-graded vector spaces the invariant `1 / 2`, and no other.
* Vector spaces: each manifold with an oriented triangulation has the invariant `1` and no other.
* Graded vector spaces, the example of the theory of Dijkgraaf and Witten: for the graded vector
  spaces of a finite commutative group twisted by a 3-cocycle, an invariant of the manifold is
  the Dijkgraaf–Witten state sum of each of its oriented triangulations, and an invariant of the
  manifold with the opposite orientation is the complex conjugate.  A triangulated closed
  manifold has exactly one invariant for every cocycle, `1 / |G|` for the 3-sphere.  For the
  trivial cocycle a connected triangulated manifold has as its only invariant the number of
  homomorphisms from the fundamental group to the group, divided by the order of the group.
* The lens space `L(4, 1)`, whose two orientations have different invariants: for a 3-cocycle of
  the cyclic group of order four an invariant is `(1 + i) / 2` for the one orientation and
  `(1 - i) / 2` for the other.
* The empty manifold of dimension three has the invariant `1` and no other, for every finite
  semisimple spherical category of non-zero dimension.
* What has no invariant: a manifold whose dimension is not three, a manifold that is not
  compact, such as Euclidean space; and no manifold has one for a category that is not finite
  semisimple spherical (the pointed category of `ℤ`, with infinitely many simple objects), or
  whose dimension is zero (the pointed category of `ℤ/2` in characteristic two).
* Diffeomorphism invariance: an orientation-preserving diffeomorphism carries the invariant of
  an oriented manifold to that of its image.
-/

namespace StateSum

universe u u₁ v₁ w

open CategoryTheory MonoidalCategory
open scoped Manifold

section PositiveOrderings

variable {X : Type w} [TopologicalSpace X] {T : TriangulationB X}

/-- The set of vertices of a simplex is the image of its increasing enumeration. -/
theorem image_vertex {d : ℕ} (s : T.Simplex d) : Finset.univ.image s.vertex = s.1 := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem _ _ _
  · intro hv
    have := (Finset.range_orderEmbOfFin s.1 s.2.2).symm ▸ (Finset.mem_coe.2 hv)
    exact this

/-- Sign convention. The ordering `s.vertex ∘ π` of the vertices of a tetrahedron `s`, got from
the increasing order by the permutation `π`, is positive exactly when the sign of `π` is the
sign of `s`. -/
theorem comp_perm_mem_positiveOrderings_iff (o : T.Orientation 3) (s : T.Simplex 3)
    (π : Equiv.Perm (Fin 4)) :
    (s.vertex ∘ π : Fin 4 → Fin T.numVertices) ∈ o.positiveOrderings ↔
      Equiv.Perm.sign π = o.sign s := by
  constructor
  · rintro ⟨s', π', h, hs'⟩
    have hss : s = s' := by
      apply Subtype.ext
      rw [← image_vertex s, ← image_vertex s']
      have h1 : Finset.univ.image (s.vertex ∘ π) = Finset.univ.image s.vertex := by
        rw [← Finset.image_image, Finset.image_univ_equiv]
      have h2 : Finset.univ.image (s'.vertex ∘ π') = Finset.univ.image s'.vertex := by
        rw [← Finset.image_image, Finset.image_univ_equiv]
      rw [← h1, ← h2, h]
    subst hss
    have hπ : π = π' := by
      ext i
      exact congrArg Fin.val (s.vertex.injective (congrFun h i))
    rw [hπ, hs']
  · intro h
    exact ⟨s, π, rfl, h⟩

/-- The increasing order of the vertices of a tetrahedron is positive exactly when the sign of
the tetrahedron is `1`. -/
theorem vertex_mem_positiveOrderings_iff (o : T.Orientation 3) (s : T.Simplex 3) :
    (s.vertex : Fin 4 → Fin T.numVertices) ∈ o.positiveOrderings ↔ o.sign s = 1 := by
  have h := comp_perm_mem_positiveOrderings_iff o s 1
  rw [Equiv.Perm.sign_one] at h
  rw [show (s.vertex : Fin 4 → Fin T.numVertices) = s.vertex ∘ (1 : Equiv.Perm (Fin 4)) from rfl,
    h, eq_comm]

/-- Exchanging two vertices in the increasing order of a tetrahedron gives a positive ordering
exactly when the sign of the tetrahedron is `-1`. -/
theorem comp_swap_mem_positiveOrderings_iff (o : T.Orientation 3) (s : T.Simplex 3)
    {i j : Fin 4} (hij : i ≠ j) :
    (s.vertex ∘ Equiv.swap i j : Fin 4 → Fin T.numVertices) ∈ o.positiveOrderings ↔
      o.sign s = -1 := by
  rw [comp_perm_mem_positiveOrderings_iff, Equiv.Perm.sign_swap hij, eq_comm]

/-- Of the orderings of the vertices of one tetrahedron, the positive ones form one class under
even permutations: this is the second law of an orientation of the complex. -/
theorem comp_perm_mem_positiveOrderings_iff_iff (o : T.Orientation 3) (s : T.Simplex 3)
    (ρ π : Equiv.Perm (Fin 4)) :
    ((s.vertex ∘ ρ) ∘ π : Fin 4 → Fin T.numVertices) ∈ o.positiveOrderings ↔
      ((s.vertex ∘ ρ : Fin 4 → Fin T.numVertices) ∈ o.positiveOrderings ↔
        Equiv.Perm.sign π = 1) := by
  rw [show ((s.vertex ∘ ρ) ∘ π : Fin 4 → Fin T.numVertices) = s.vertex ∘ (ρ * π) from rfl,
    comp_perm_mem_positiveOrderings_iff, comp_perm_mem_positiveOrderings_iff,
    Equiv.Perm.sign_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h2 | h2 <;>
    rcases Int.units_eq_one_or (o.sign s) with h3 | h3 <;>
    simp [h1, h2, h3]

/-- Two injective enumerations of the same finite set differ by a permutation. -/
theorem exists_perm_comp_eq {α : Type*} [DecidableEq α] {n : ℕ} {f g : Fin n → α}
    (hg : Function.Injective g) (h : Finset.univ.image g = Finset.univ.image f) :
    ∃ π : Equiv.Perm (Fin n), g = f ∘ π := by
  have hex : ∀ i, ∃ j, f j = g i := fun i => by
    have hi : g i ∈ Finset.univ.image f := h ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
    simpa using hi
  choose p hp using hex
  have hpinj : Function.Injective p := fun i i' hii => hg (by rw [← hp i, ← hp i', hii])
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 hpinj),
    funext fun i => (hp i).symm⟩

/-- The singular simplices of two different simplices of a triangulation are different. -/
theorem toSSet_injective {d : ℕ} : Function.Injective (fun s : T.Simplex d => s.toSSet) := by
  intro s s' h
  have h1 : s.toSingular = s'.toSingular :=
    (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk d))).symm.injective h
  exact TriangulationB.Simplex.eq_of_toSingular_eq
    (b := (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))))
    (fun i => by
      change ((Fintype.card (Fin (d + 1)) : ℝ))⁻¹ ≠ 0
      positivity)
    (congrFun (congrArg DFunLike.coe h1) _)

/-- The chain of an oriented triangulation has the sign of a simplex as the coefficient of that
simplex: `1` for the simplices whose increasing order is positive and `-1` for the others. -/
theorem singularChain_apply_toSSet {d : ℕ} (o : T.Orientation d) (s : T.Simplex d) :
    o.singularChain s.toSSet = ((o.sign s : ℤˣ) : ℤ) := by
  classical
  rw [TriangulationB.Orientation.singularChain, Finsupp.finsetSum_apply,
    Finset.sum_eq_single s]
  · rw [Finsupp.single_eq_same]
  · intro s' _ hs'
    exact Finsupp.single_eq_of_ne fun h => hs' (toSSet_injective h.symm)
  · intro hs
    exact absurd (Finset.mem_univ s) hs

end PositiveOrderings

section SimplexBoundary

open PreAbstractSimplicialComplex TriangulationB.simplexBoundaryB

/-- The complex of the triangulation of the 3-sphere by the boundary of the 4-simplex has as
faces the non-empty sets of at most four of the five vertices. -/
theorem complex_simplexBoundary :
    (TriangulationB.simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex =
      skeleton (Fin 5) 3 := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun (s : Finset (Fin 5)) => ?_)
  change s.Nonempty ∧ s ≠ Finset.univ ↔ s.Nonempty ∧ s.card ≤ 3 + 1
  refine and_congr_right fun _ => ?_
  rw [Ne, ← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  have h5 : s.card ≤ 5 := (Finset.card_le_univ s).trans (Fintype.card_fin 5).le
  omega

/-- The increasing enumeration of the vertices other than `a`, followed by a permutation `π`,
is a standard positive ordering of the boundary of the 4-simplex exactly when the sign of `π`
is `(-1) ^ a`. -/
theorem succAbove_comp_mem_simplexBoundaryOrientation_iff (a : Fin 5)
    (π : Equiv.Perm (Fin 4)) :
    (a.succAbove ∘ π : Fin 4 → Fin 5) ∈ simplexBoundaryOrientation 4 ↔
      Equiv.Perm.sign π = (-1 : ℤˣ) ^ (a : ℕ) := by
  have h : (a.succAbove : Fin 4 → Fin 5) =
      ((a.cycleRange.symm : Equiv.Perm (Fin 5)) : Fin 5 → Fin 5) ∘ Fin.succ :=
    funext fun i => by rw [Function.comp_apply, Fin.cycleRange_symm_succ]
  have h0 : (a.succAbove : Fin 4 → Fin 5) ∈ simplexBoundaryOrientation 4 ↔
      (-1 : ℤˣ) ^ (a : ℕ) = 1 := by
    rw [h, comp_succ_mem_simplexBoundaryOrientation, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  rw [comp_perm_mem_simplexBoundaryOrientation (Fin.succAbove_right_injective (p := a)), h0]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (a : ℕ)) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h2 | h2 <;> simp [h1, h2]

/-- The positive orderings of the boundary of the 4-simplex, oriented by giving the tetrahedron
that omits the vertex `a` the sign `(-1) ^ a`, are the standard positive orderings: an ordering
of four vertices is positive when, with the omitted vertex put in front, it is an even
permutation of the five vertices. -/
theorem positiveOrderings_simplexBoundary :
    (orientation 3).positiveOrderings = simplexBoundaryOrientation 4 := by
  have hfv : ∀ a : Fin 5, ((facet (n := 3) a).vertex : Fin 4 → Fin 5) = a.succAbove :=
    fun a => funext (facet_vertex a)
  refine Set.ext fun (v : Fin 4 → Fin 5) => ⟨?_, fun hv => ?_⟩
  · rintro ⟨s, π, rfl, hπ⟩
    obtain ⟨a, rfl⟩ : ∃ a, facet a = s :=
      ⟨(facetEquiv 3).symm s, by rw [← facetEquiv_apply, Equiv.apply_symm_apply]⟩
    rw [orientation_sign_facet] at hπ
    have := (succAbove_comp_mem_simplexBoundaryOrientation_iff a π).2 hπ
    rwa [← hfv a] at this
  · have hinj := injective_of_mem_simplexBoundaryOrientation hv
    have hcard : (Finset.univ.image v).card = 3 + 1 := by
      rw [Finset.card_image_of_injective _ hinj]
      rfl
    obtain ⟨a, ha⟩ := AbstractSimplicialComplex.exists_eq_erase_of_card hcard
    have himg : Finset.univ.image v = Finset.univ.image (a.succAbove : Fin 4 → Fin 5) := by
      rw [ha, ← hfv a]
      exact (image_vertex (facet (n := 3) a)).symm
    obtain ⟨π, rfl⟩ := exists_perm_comp_eq (f := (a.succAbove : Fin 4 → Fin 5)) hinj himg
    refine ⟨facet a, π, (congrArg (fun f : Fin 4 → Fin 5 => f ∘ π) (hfv a)).symm, ?_⟩
    rw [orientation_sign_facet]
    exact (succAbove_comp_mem_simplexBoundaryOrientation_iff a π).1 hv

/-- The boundary of the 4-simplex, a triangulation of the 3-sphere, is a singular manifold. -/
theorem isSingularManifold_simplexBoundary :
    (TriangulationB.simplexBoundaryB
      3).complex.toPreAbstractSimplicialComplex.IsSingularManifold := by
  rw [complex_simplexBoundary]
  exact isSingularManifold_skeleton (Fintype.card_fin 5)

/-- The positive orderings of the oriented boundary of the 4-simplex form an orientation of
its complex. -/
theorem isOrientation_simplexBoundary :
    (TriangulationB.simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.IsOrientation
      (orientation 3).positiveOrderings := by
  rw [complex_simplexBoundary, positiveOrderings_simplexBoundary]
  exact isOrientation_skeleton

end SimplexBoundary

section Relation

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {z : k}

/-- Property. A manifold that has a state sum invariant has dimension three. -/
theorem IsManifoldInvariant.finrank_eq (h : IsManifoldInvariant k C M o z) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨T, oT, hfc, -⟩ := (h z).2 rfl
  exact hfc.finrank_eq

/-- Property. A manifold that has a state sum invariant is compact: it has a finite
triangulation. -/
theorem IsManifoldInvariant.compactSpace (h : IsManifoldInvariant k C M o z) :
    CompactSpace M := by
  obtain ⟨T, -⟩ := (h z).2 rfl
  have : CompactSpace T.complex.stdRealization := inferInstance
  exact T.toHomeomorph.compactSpace

/-- Property. Only finite semisimple spherical categories have state sum invariants. -/
theorem IsManifoldInvariant.isFiniteSemisimpleSpherical (h : IsManifoldInvariant k C M o z) :
    IsFiniteSemisimpleSpherical k C := by
  obtain ⟨T, oT, -, h⟩ := (h z).2 rfl
  exact h.isFiniteSemisimpleSpherical

/-- Property. Only categories of non-zero dimension have state sum invariants. -/
theorem IsManifoldInvariant.categoryDim_ne_zero [IsAdditiveSpherical k C]
    (h : IsManifoldInvariant k C M o z) : IsAdditiveSpherical.categoryDim k C ≠ 0 := by
  obtain ⟨T, oT, -, h⟩ := (h z).2 rfl
  exact h.categoryDim_ne_zero

/-- Non-example. Euclidean 3-space, which is not compact, has no state sum invariant. -/
theorem not_isManifoldInvariant_euclideanSpace
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsManifoldInvariant k C (EuclideanSpace ℝ (Fin 3)) o z := fun h =>
  have := h.compactSpace
  not_compactSpace_iff.2 inferInstance this

/-- Non-example. A surface has no state sum invariant: the plane, or any manifold modelled on
it, has dimension two. -/
theorem not_isManifoldInvariant_of_finrank_eq_two {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M]
    (o : Manifold.Orientation (𝓡 2) M) : ¬ IsManifoldInvariant k C M o z := fun h => by
  have h3 := h.finrank_eq
  rw [finrank_euclideanSpace_fin] at h3
  omega

/-- The triangulation of an empty space: no vertices and no simplices. -/
noncomputable def emptyTriangulation (M : Type w) [TopologicalSpace M] [IsEmpty M] :
    TriangulationB M where
  numVertices := 0
  faces := ∅
  nonempty_of_mem := fun s hs => absurd hs (Set.notMem_empty s)
  down_closed := fun s hs => absurd hs (Set.notMem_empty s)
  singleton_mem := fun v => v.elim0
  toHomeomorph := @Homeomorph.empty _ _ _ _ ⟨fun x => by
    obtain ⟨x, hx⟩ := x
    simp at hx⟩ _

/-- The orientation of the triangulation of an empty space: it has no simplices to sign. -/
noncomputable def emptyOrientation (M : Type w) [TopologicalSpace M] [IsEmpty M] (d : ℕ) :
    (emptyTriangulation M).Orientation d where
  sign := fun s => absurd s.2.1 (Set.notMem_empty _)
  boundary_eq_zero := fun _ ht => absurd ht (Set.notMem_empty _)

/-- A triangulation of an empty space has no simplices. -/
theorem faces_eq_empty_of_isEmpty [IsEmpty M] (T : TriangulationB M) : T.faces = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs => ?_
  obtain ⟨v, -⟩ := T.nonempty_of_mem s hs
  exact isEmptyElim (T.toHomeomorph (T.complex.vertex v))

/-- Property (one value). An oriented manifold has at most one state sum invariant. -/
theorem IsManifoldInvariant.unique {z' : k} (h : IsManifoldInvariant k C M o z)
    (h' : IsManifoldInvariant k C M o z') : z = z' :=
  (h' z).1 ((h z).2 rfl)

/-- Property (the triangulation and the simple objects do not matter). A state sum invariant of
`(M, o)` is the state sum of every oriented triangulation of `M` whose chain is a fundamental
cycle of `(M, o)` and whose complex is an oriented singular manifold, computed with every set
`J` of simple objects that has exactly one member in each isomorphism class. -/
theorem IsManifoldInvariant.eq_invariant [IsAdditiveSpherical k C]
    (h : IsManifoldInvariant k C M o z) (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (T : TriangulationB M) (oT : T.Orientation 3)
    (hsm : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hor : T.complex.toPreAbstractSimplicialComplex.IsOrientation oT.positiveOrderings)
    (hfc : Manifold.IsFundamentalCycle o oT.singularChain) :
    z = invariant k J T.complex.toPreAbstractSimplicialComplex oT.positiveOrderings :=
  ((h _).1 ⟨T, oT, hfc, inferInstance, h.isFiniteSemisimpleSpherical, h.categoryDim_ne_zero, hsm,
    hor, J, hJ, rfl⟩).symm

/-- Property (the invariant of the complex of a triangulation). A state sum invariant of `(M, o)`
is equal to the invariant of Barrett and Westbury of every oriented singular manifold `(L, Q)`
that is related to the complex of an oriented triangulation of `(M, o)` by an
orientation-preserving piecewise-linear homeomorphism. -/
theorem IsManifoldInvariant.eq_of_isSingularManifoldInvariant {V : Type} [LinearOrder V]
    {L : PreAbstractSimplicialComplex V} {Q : Set (Fin 4 → V)} {w' : k}
    (hM : IsManifoldInvariant k C M o z) (h : IsSingularManifoldInvariant k C L Q w')
    (T : TriangulationB M) (oT : T.Orientation 3)
    (hsm : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hfc : Manifold.IsFundamentalCycle o oT.singularChain)
    (hPL : PreAbstractSimplicialComplex.IsPLInvariant.OrientedPLHomeomorphic L Q
      T.complex.toPreAbstractSimplicialComplex oT.positiveOrderings) :
    w' = z :=
  (hM w').1 ⟨T, oT, hfc, h.of_orientedPLHomeomorphic hsm hPL⟩

/-- Property (the relation in terms of the state sum). For a finite semisimple spherical category
of non-zero dimension with a set `J` of representatives of the simple objects, `z` is the state
sum invariant of `(M, o)` exactly when `(M, o)` has an oriented triangulation that is a singular
manifold and the state sum of each of these is `z`. -/
theorem isManifoldInvariant_iff_forall_invariant_eq [IsAdditiveSpherical k C]
    (hC : IsFiniteSemisimpleSpherical k C) (hK : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C))) :
    IsManifoldInvariant k C M o z ↔
      (∃ (T : TriangulationB M) (oT : T.Orientation 3),
        Manifold.IsFundamentalCycle o oT.singularChain ∧
          T.complex.toPreAbstractSimplicialComplex.IsSingularManifold ∧
          T.complex.toPreAbstractSimplicialComplex.IsOrientation oT.positiveOrderings) ∧
      ∀ (T : TriangulationB M) (oT : T.Orientation 3),
        Manifold.IsFundamentalCycle o oT.singularChain →
        T.complex.toPreAbstractSimplicialComplex.IsSingularManifold →
        T.complex.toPreAbstractSimplicialComplex.IsOrientation oT.positiveOrderings →
        invariant k J T.complex.toPreAbstractSimplicialComplex oT.positiveOrderings = z := by
  constructor
  · intro h
    obtain ⟨T, oT, hfc, _, -, -, hsm, hor, -⟩ := (h z).2 rfl
    exact ⟨⟨T, oT, hfc, hsm, hor⟩,
      fun T oT hfc hsm hor => (h.eq_invariant J hJ T oT hsm hor hfc).symm⟩
  · rintro ⟨⟨T, oT, hfc, hsm, hor⟩, hall⟩ z'
    constructor
    · rintro ⟨T', oT', hfc', h⟩
      obtain ⟨_, -, -, hsm', hor', -⟩ := id h
      rw [h.eq_invariant J hJ]
      exact hall T' oT' hfc' hsm' hor'
    · rintro rfl
      exact ⟨T, oT, hfc, inferInstance, hC, hK, hsm, hor, J, hJ, (hall T oT hfc hsm hor).symm⟩

/-- Value. The empty manifold of dimension three has the state sum invariant `1`, the empty
product, and no other, for every finite semisimple spherical category of non-zero dimension. -/
theorem isManifoldInvariant_iff_eq_one_of_isEmpty [IsEmpty M] [IsAdditiveSpherical k C]
    (hE : Module.finrank ℝ E = 3) (hC : IsFiniteSemisimpleSpherical k C)
    (hK : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    IsManifoldInvariant k C M o z ↔ z = 1 := by
  have hbot : ∀ T : TriangulationB M, T.complex.toPreAbstractSimplicialComplex = ⊥ := fun T =>
    PreAbstractSimplicialComplex.ext (faces_eq_empty_of_isEmpty T)
  have hpos : ∀ (T : TriangulationB M) (oT : T.Orientation 3), oT.positiveOrderings = ∅ :=
    fun T oT => Set.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨s, -, -, -⟩ := hp
      have hs : s.1 ∈ T.faces := s.2.1
      rw [faces_eq_empty_of_isEmpty T] at hs
      exact hs
  obtain ⟨J, hJ⟩ := exists_set_existsUnique_iso hC
  have hone : ∀ (T : TriangulationB M) (oT : T.Orientation 3),
      invariant k J T.complex.toPreAbstractSimplicialComplex oT.positiveOrderings = 1 :=
    fun T oT => by
      rw [hbot T, hpos T oT]
      exact InvariantSanity.invariant_bot k J hJ
  have h0 : (emptyOrientation M 3).singularChain = 0 :=
    Finset.sum_eq_zero fun s _ => absurd s.2.1 (Set.notMem_empty _)
  have hfc : Manifold.IsFundamentalCycle o (emptyOrientation M 3).singularChain := by
    rw [h0]
    exact ⟨hE, by simp, fun x => isEmptyElim x⟩
  rw [isManifoldInvariant_iff_forall_invariant_eq hC hK J hJ]
  constructor
  · rintro ⟨⟨T, oT, h1, h2, h3⟩, h⟩
    rw [← h T oT h1 h2 h3, hone]
  · rintro rfl
    refine ⟨⟨emptyTriangulation M, emptyOrientation M 3, hfc, ?_, ?_⟩, fun T oT _ _ _ => hone T oT⟩
    · rw [hbot]
      exact ⟨Set.finite_empty, fun s hs => absurd hs id, fun s hs => absurd hs id,
        fun s hs => absurd hs id⟩
    · rw [hbot, hpos]
      exact PreAbstractSimplicialComplex.isOrientation_empty_iff.2 ⟨Set.finite_empty,
        fun s hs => absurd hs id⟩

/-- Non-example. A category whose dimension is zero has no state sum invariant, of any
manifold. -/
theorem not_isManifoldInvariant_of_categoryDim_eq_zero [IsAdditiveSpherical k C]
    (h0 : IsAdditiveSpherical.categoryDim k C = 0) : ¬ IsManifoldInvariant k C M o z :=
  fun h => h.categoryDim_ne_zero h0

end Relation

section Examples

open TensorCat SemisimpleSphericalSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- Example. For finite-dimensional vector spaces over a field, a finite semisimple spherical
category of dimension `1`, the empty 3-manifold has the state sum invariant `1` and no
other. -/
theorem isManifoldInvariant_fgModuleCat_iff_of_isEmpty (K : Type u) [Field K]
    [PivotalCategoryB (FGModuleCat.{u} K)] [IsEmpty M] (hE : Module.finrank ℝ E = 3) (z : K) :
    IsManifoldInvariant K (FGModuleCat.{u} K) M o z ↔ z = 1 := by
  have := fgModuleCat_isAdditiveSpherical (K := K)
  refine isManifoldInvariant_iff_eq_one_of_isEmpty hE (isFiniteSemisimpleSpherical_fgModuleCat K)
    ?_
  rw [categoryDim_fgModuleCat K]
  exact one_ne_zero

/-- Example. For the pointed category of `ℤ/2` over `ℚ` with the pivotal structure of the sign
character, whose simple objects have the dimensions `1` and `-1`, the empty 3-manifold has the
state sum invariant `1` and no other. -/
theorem isManifoldInvariant_sign_iff_of_isEmpty [IsEmpty M] (hE : Module.finrank ℝ E = 3)
    (z : ℚ) :
    letI := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    IsManifoldInvariant ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) M o z ↔ z = 1 := by
  let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
    Pointed.signCharacter Pointed.signCharacter_add
  have := isFiniteSemisimpleSpherical_sign.1.1
  refine isManifoldInvariant_iff_eq_one_of_isEmpty hE isFiniteSemisimpleSpherical_sign ?_
  rw [categoryDim_sign]
  exact two_ne_zero

section Sphere

open TriangulationB.simplexBoundaryB

attribute [local instance] Pointed.finite_hom

variable {G : Type u} {k : Type v₁} [AddCommGroup G] [Field k] (c : Bicharacter G k)
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- Value (the 3-sphere). The boundary of the 4-simplex triangulates its realisation, a
3-sphere; oriented by the signs `(-1) ^ a` of the tetrahedra, its state sum for the pointed
category of a finite abelian group `G`, of dimension `K = |G|`, is `1 / |G|`: the value `K⁻¹`
of the invariant of Barrett and Westbury on the 3-sphere. -/
theorem invariant_simplexBoundary_pointed [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
    invariant k (Set.univ : Set {X : Pointed c // IsSimpleObject k X})
      (TriangulationB.simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex
      (orientation 3).positiveOrderings = (Nat.card G : k)⁻¹ := by
  rw [complex_simplexBoundary, positiveOrderings_simplexBoundary]
  exact InvariantSanity.invariant_pointed_sphere c κ hκ h2

/-- Example (a manifold triangulated by the boundary of the 4-simplex, and the orientation
convention). Take the boundary of the 4-simplex with the sign `(-1) ^ a` on the tetrahedron
that omits the vertex `a`.  Its chain has the coefficient `(-1) ^ a` at that tetrahedron, taken
in the increasing order of its vertices; and its positive orderings are the standard ones of
the boundary of the 4-simplex `(01234)`: the orderings of four vertices that, with the omitted
vertex put in front, are even permutations of the five.  So whenever a homeomorphism from that
boundary onto an oriented manifold `(M, o)` carries its chain to a fundamental cycle of
`(M, o)`, a state sum invariant of `(M, o)` is the invariant of Barrett and Westbury of the
standardly oriented boundary of the 4-simplex.  With other coefficients in the chain, or with
the other convention for the positive orderings of a tetrahedron of sign `1`, the first or the
second statement fails. -/
theorem eq_of_isManifoldInvariant_of_simplexBoundary {k : Type u} [Field k]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] :
    (∀ a : Fin 5, (orientation 3).singularChain (facet a).toSSet = (-1 : ℤ) ^ (a : ℕ)) ∧
      (orientation 3).positiveOrderings =
        PreAbstractSimplicialComplex.simplexBoundaryOrientation 4 ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
        {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I 1 M] (o : Manifold.Orientation I M)
        (e : (AbstractSimplicialComplex.simplexBoundaryB 3).stdRealization ≃ₜ M) (z z' : k),
        Manifold.IsFundamentalCycle o ((orientation 3).mapHomeomorph e).singularChain →
        IsSingularManifoldInvariant k C (PreAbstractSimplicialComplex.skeleton (Fin 5) 3)
          (PreAbstractSimplicialComplex.simplexBoundaryOrientation 4) z' →
        IsManifoldInvariant k C M o z → z = z' := by
  refine ⟨fun a => ?_, positiveOrderings_simplexBoundary, fun o e z z' hfc h hM =>
    ((hM z').1 ⟨(TriangulationB.simplexBoundaryB 3).mapHomeomorph e,
      (orientation 3).mapHomeomorph e, hfc, ?_⟩).symm⟩
  · rw [singularChain_apply_toSSet, orientation_sign_facet]
    simp
  change IsSingularManifoldInvariant k C
    (TriangulationB.simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex
    (orientation 3).positiveOrderings z'
  rw [complex_simplexBoundary, positiveOrderings_simplexBoundary]
  exact h

/-- Value (the 3-sphere, every category). For every finite semisimple spherical category of
non-zero dimension `K`, whatever the dimensions of its simple objects, a state sum invariant of
the unit sphere of `ℝ⁴` with its standard orientation is `K⁻¹`: the normalisation of Barrett and
Westbury, `1 / dim C` on the 3-sphere. -/
theorem eq_inv_categoryDim_of_isManifoldInvariant_sphere {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsAdditiveSpherical k C] {z : k}
    (h : IsManifoldInvariant k C (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) z) : z = (IsAdditiveSpherical.categoryDim k C)⁻¹ :=
  eq_of_isManifoldInvariant_of_simplexBoundary.2.2 _ (Manifold.simplexBoundaryHomeomorphSphere 3)
    z _ (Manifold.isFundamentalCycle_sphereTriangulation 3)
    ((isSingularManifoldInvariant_sphere_iff h.isFiniteSemisimpleSpherical
      h.categoryDim_ne_zero).2 rfl) h

/-- Value (the 3-sphere over the half-space). For every finite semisimple spherical category of
dimension `K`, a state sum invariant of the unit sphere of `ℝ⁴` charted over the half-space of
dimension three, the model of manifolds with boundary, with the orientation that corresponds to
its standard one, is `K⁻¹` too: the relation does not depend on the model. -/
theorem eq_inv_categoryDim_of_isManifoldInvariant_overHalfSpace_sphere {k : Type u} [Field k]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsAdditiveSpherical k C] {z : k}
    (h : IsManifoldInvariant k C
      (Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)) z) :
    z = (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
  refine ((h _).1 ⟨_, _, Manifold.isFundamentalCycle_overHalfSpace_sphereTriangulation 3, ?_⟩).symm
  change IsSingularManifoldInvariant k C
    (TriangulationB.simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex
    (orientation 3).positiveOrderings _
  rw [complex_simplexBoundary, positiveOrderings_simplexBoundary]
  exact (isSingularManifoldInvariant_sphere_iff h.isFiniteSemisimpleSpherical
    h.categoryDim_ne_zero).2 rfl

/-- Value (the 3-sphere, pointed categories). A state sum invariant of the 3-sphere for the
pointed category of a finite abelian group `G` is `1 / |G|`. -/
theorem eq_inv_card_of_isManifoldInvariant_sphere_pointed [Finite G] (h2 : ∀ g, κ g * κ g = 1)
    {z : k}
    (h : letI := Pointed.pivotalOfCharacter (b := c) κ hκ
      IsManifoldInvariant k (Pointed c) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) z) : z = (Nat.card G : k)⁻¹ := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  rw [eq_inv_categoryDim_of_isManifoldInvariant_sphere h,
    InvariantSanity.categoryDim_pointed c κ hκ h2]

/-- Value (the 3-sphere, dimensions `±1`). For the pointed category of `ℤ/2` over `ℚ` with the
pivotal structure of the sign character, whose simple objects have the dimensions `1` and `-1`
and whose dimension is `2`, a state sum invariant of the 3-sphere is `1 / 2`. -/
theorem eq_one_half_of_isManifoldInvariant_sphere_sign {z : ℚ}
    (h :
      letI := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
        Pointed.signCharacter Pointed.signCharacter_add
      IsManifoldInvariant ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) z) :
    z = 1 / 2 := by
  rw [eq_inv_card_of_isManifoldInvariant_sphere_pointed _ _ _ Pointed.signCharacter_mul_self h,
    Nat.card_zmod]
  norm_num

/-- Value (vector spaces). For finite-dimensional vector spaces over a field, with any pivotal
structure, a manifold with an oriented triangulation that is a singular manifold has the state
sum invariant `1` and no other, whatever the triangulation: the unit object is the only simple
object up to isomorphism, and the dimension of the category is `1`. -/
theorem isManifoldInvariant_fgModuleCat_iff (K : Type u) [Field K]
    [PivotalCategoryB (FGModuleCat.{u} K)] (T : TriangulationB M) (oT : T.Orientation 3)
    (hfc : Manifold.IsFundamentalCycle o oT.singularChain)
    (hsm : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hor : T.complex.toPreAbstractSimplicialComplex.IsOrientation oT.positiveOrderings) (z : K) :
    IsManifoldInvariant K (FGModuleCat.{u} K) M o z ↔ z = 1 := by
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
  have hone : ∀ (T' : TriangulationB M) (oT' : T'.Orientation 3),
      T'.complex.toPreAbstractSimplicialComplex.IsSingularManifold →
      T'.complex.toPreAbstractSimplicialComplex.IsOrientation oT'.positiveOrderings →
      invariant K
        ({⟨𝟙_ _, StateSum.isSimpleObject_unit K⟩} :
          Set {X : FGModuleCat.{u} K // IsSimpleObject K X})
        T'.complex.toPreAbstractSimplicialComplex oT'.positiveOrderings = 1 :=
    fun T' oT' h1 h2 => by
      rw [InvariantSanity.invariant_unit K hJ h1 h2, categoryDim_fgModuleCat K, inv_one, one_pow]
  rw [isManifoldInvariant_iff_forall_invariant_eq (isFiniteSemisimpleSpherical_fgModuleCat K) hK
    _ hJ]
  constructor
  · rintro ⟨-, h⟩
    rw [← h T oT hfc hsm hor, hone T oT hsm hor]
  · rintro rfl
    exact ⟨⟨T, oT, hfc, hsm, hor⟩, fun T' oT' _ => hone T' oT'⟩

/-- Example (the 3-sphere, vector spaces). For finite-dimensional vector spaces over a field,
with any pivotal structure, the 3-sphere with its standard orientation has the state sum
invariant `1` and no other. -/
theorem isManifoldInvariant_sphere_fgModuleCat (K : Type u) [Field K]
    [PivotalCategoryB (FGModuleCat.{u} K)] (z : K) :
    IsManifoldInvariant K (FGModuleCat.{u} K) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) z ↔ z = 1 :=
  isManifoldInvariant_fgModuleCat_iff K (Manifold.sphereTriangulation 3)
    (Manifold.sphereTriangulationOrientation 3) (Manifold.isFundamentalCycle_sphereTriangulation 3)
    isSingularManifold_simplexBoundary isOrientation_simplexBoundary z

end Sphere

/-- Non-example. The pointed category of `ℤ/2` over the field with two elements has dimension
`2 = 0`; it has no state sum invariant, not even of the empty manifold. -/
theorem not_isManifoldInvariant_pointed_zmod_two (z : ZMod 2) :
    letI := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter (ZMod 2) (ZMod 2))
      (fun _ => (1 : (ZMod 2)ˣ)) (fun _ _ => (one_mul 1).symm)
    ¬ IsManifoldInvariant (ZMod 2) (Pointed (Pointed.trivialBicharacter (ZMod 2) (ZMod 2)))
      M o z := by
  let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter (ZMod 2) (ZMod 2))
    (fun _ => (1 : (ZMod 2)ˣ)) (fun _ _ => (one_mul 1).symm)
  intro h
  have := h.isFiniteSemisimpleSpherical.1.1
  refine h.categoryDim_ne_zero ?_
  rw [categoryDim_pointed_eq_card _ _ _ fun _ => one_mul 1, Nat.card_zmod]
  decide

/-- Non-example. The pointed category of `ℤ` over `ℚ` has infinitely many simple objects; it
has no state sum invariant. -/
theorem not_isManifoldInvariant_pointed_int (z : ℚ) :
    letI := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      (fun _ => (1 : ℚˣ)) (fun _ _ => (one_mul 1).symm)
    ¬ IsManifoldInvariant ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) M o z := by
  let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
    (fun _ => (1 : ℚˣ)) (fun _ _ => (one_mul 1).symm)
  exact fun h => not_isFiniteSemisimpleSpherical_int.2 h.isFiniteSemisimpleSpherical

end Examples

end StateSum

namespace StateSum

universe u u₁ v₁ w

open CategoryTheory MonoidalCategory
open scoped Manifold

variable (k : Type u) [Field k]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- Orientation reversal: a state sum invariant of the manifold with the reversed orientation is
the state sum of each oriented triangulation of the manifold itself, taken with the other class
of positive orderings of each tetrahedron. -/
theorem IsManifoldInvariant.eq_invariant_negSigns {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {M : Type w}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {z : k} (h : IsManifoldInvariant k C M (-o) z) (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (T : TriangulationB M) (oT : T.Orientation 3)
    (hsm : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hor : T.complex.toPreAbstractSimplicialComplex.IsOrientation oT.negSigns.positiveOrderings)
    (hfc : Manifold.IsFundamentalCycle o oT.singularChain) :
    z = invariant k J T.complex.toPreAbstractSimplicialComplex oT.negSigns.positiveOrderings := by
  refine h.eq_invariant J hJ T oT.negSigns hsm hor ?_
  rw [TriangulationB.Orientation.singularChain_negSigns, Manifold.isFundamentalCycle_neg_iff,
    neg_neg]
  exact hfc

section OppositeSphere

open TensorCat SemisimpleSphericalSanity PreAbstractSimplicialComplex
open TriangulationB.simplexBoundaryB

attribute [local instance] Pointed.finite_hom

variable {G : Type u} {k : Type v₁} [AddCommGroup G] [Field k] (c : Bicharacter G k)
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- The positive orderings of the boundary of the 4-simplex with all signs reversed are the
orderings of its tetrahedra that are not standard. -/
theorem positiveOrderings_negSigns_simplexBoundary :
    (orientation 3).negSigns.positiveOrderings =
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} := by
  rw [← positiveOrderings_simplexBoundary]
  refine Set.ext fun (v : Fin 4 → Fin 5) => ⟨?_, ?_⟩
  · rintro ⟨s, π, rfl, hπ⟩
    refine ⟨s.vertex.injective.comp π.injective, fun hv => ?_⟩
    have hv' := (comp_perm_mem_positiveOrderings_iff (orientation 3) s π).1 hv
    rw [hv'] at hπ
    change (orientation 3).sign s = -(orientation 3).sign s at hπ
    rcases Int.units_eq_one_or ((orientation 3).sign s) with h | h <;> rw [h] at hπ <;>
      exact absurd hπ (by decide)
  · rintro ⟨hinj, hv⟩
    have hcard : (Finset.univ.image v).card = 3 + 1 := by
      rw [Finset.card_image_of_injective _ hinj]
      rfl
    obtain ⟨a, ha⟩ := AbstractSimplicialComplex.exists_eq_erase_of_card hcard
    have himg : Finset.univ.image v = Finset.univ.image ((facet (n := 3) a).vertex) := by
      rw [ha]
      exact (image_vertex (facet (n := 3) a)).symm
    obtain ⟨π, rfl⟩ := exists_perm_comp_eq (f := ((facet (n := 3) a).vertex : Fin 4 → Fin 5))
      hinj himg
    have hv' := mt (comp_perm_mem_positiveOrderings_iff (orientation 3) (facet a) π).2 hv
    refine ⟨facet a, π, rfl, ?_⟩
    change Equiv.Perm.sign π = -(orientation 3).sign (facet a)
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;>
      rcases Int.units_eq_one_or ((orientation 3).sign (facet a)) with h2 | h2 <;>
      simp_all

/-- Value (the 3-sphere with the other orientation). A state sum invariant of the 3-sphere with
the orientation opposite to the standard one is `1 / |G|` too for the pointed category of `G`:
exchanging two vertices of the boundary of the 4-simplex is a piecewise-linear homeomorphism
that reverses the orientation, so the oppositely oriented boundary triangulates the same
oriented piecewise-linear manifold as the standard one. -/
theorem eq_inv_card_of_isManifoldInvariant_neg_sphere_pointed [Finite G]
    (h2 : ∀ g, κ g * κ g = 1) {z : k}
    (h : letI := Pointed.pivotalOfCharacter (b := c) κ hκ
      IsManifoldInvariant k (Pointed c) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (-Manifold.sphereOrientation 3) z) : z = (Nat.card G : k)⁻¹ := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  have hPL : PreAbstractSimplicialComplex.IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3)
      (simplexBoundaryOrientation 4)
      (Manifold.sphereTriangulation 3).complex.toPreAbstractSimplicialComplex
      (Manifold.sphereTriangulationOrientation 3).negSigns.positiveOrderings := by
    have h := orientedPLHomeomorphic_skeleton_opposite
    rw [← positiveOrderings_negSigns_simplexBoundary] at h
    have hc : (Manifold.sphereTriangulation 3).complex.toPreAbstractSimplicialComplex =
        skeleton (Fin 5) 3 := complex_simplexBoundary
    rw [hc]
    exact h
  have hfc : Manifold.IsFundamentalCycle (-Manifold.sphereOrientation 3)
      (Manifold.sphereTriangulationOrientation 3).negSigns.singularChain := by
    rw [TriangulationB.Orientation.singularChain_negSigns, Manifold.isFundamentalCycle_neg_iff,
      neg_neg]
    exact Manifold.isFundamentalCycle_sphereTriangulation 3
  have hw := (isSingularManifoldInvariant_sphere_iff h.isFiniteSemisimpleSpherical
    h.categoryDim_ne_zero (z := (IsAdditiveSpherical.categoryDim k (Pointed c))⁻¹)).2 rfl
  rw [← h.eq_of_isSingularManifoldInvariant hw (Manifold.sphereTriangulation 3)
    (Manifold.sphereTriangulationOrientation 3).negSigns isSingularManifold_simplexBoundary hfc
    hPL, InvariantSanity.categoryDim_pointed c κ hκ h2]

end OppositeSphere

section Diffeomorphism

open scoped ContDiff

/-- Property (diffeomorphism invariance). An orientation-preserving diffeomorphism carries the
state sum invariants of an oriented manifold to those of its image: a triangulation of the one
is carried to a triangulation of the other with the same complex, and its fundamental cycle to
a fundamental cycle. -/
theorem IsManifoldInvariant.of_diffeomorph {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {M' : Type} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'} {z : k}
    (h : IsManifoldInvariant k C M o z) (ψ : M ≃ₘ^∞⟮I, I⟯ M') (hψ : o.Preserves o' ψ) :
    IsManifoldInvariant k C M' o' z := by
  refine fun z' => Iff.trans ⟨?_, ?_⟩ (h z')
  · rintro ⟨T, oT, h5, h6⟩
    refine ⟨T.mapHomeomorph ψ.symm.toHomeomorph, oT.mapHomeomorph ψ.symm.toHomeomorph, ?_, h6⟩
    rw [TriangulationB.Orientation.singularChain_mapHomeomorph]
    exact h5.push_diffeomorph ψ.symm hψ.diffeomorph_symm
  · rintro ⟨T, oT, h5, h6⟩
    refine ⟨T.mapHomeomorph ψ.toHomeomorph, oT.mapHomeomorph ψ.toHomeomorph, ?_, h6⟩
    rw [TriangulationB.Orientation.singularChain_mapHomeomorph]
    exact h5.push_diffeomorph ψ hψ

end Diffeomorphism

section DijkgraafWitten

open groupCohomology TensorCat

variable {G : Type} [CommGroup G] [Finite G] (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (o : Manifold.Orientation I M) (T : TriangulationB M) (oT : T.Orientation 3)

/-- Value (graded vector spaces: the theory of Dijkgraaf and Witten). Let `G` be a finite
commutative group and `ω` a 3-cocycle of `G` with values in the circle, and let the oriented
manifold `(M, o)` have a triangulation `T` with signs whose chain is a fundamental cycle and
whose complex is a singular 3-manifold.  Then a state sum invariant of `(M, o)` for the
`G`-graded complex vector spaces twisted by the 3-cocycle `(x, y, z) ↦ ω (z, y, x)⁻¹` is the
Dijkgraaf–Witten state sum `|G|⁻ᵛ ∑_g ∏_Δ ω (g₀₁, g₁₂, g₂₃) ^ ε(Δ)` of `T`. -/
theorem IsManifoldInvariant.eq_dijkgraafWitten {z : ℂ}
    (h : IsManifoldInvariant ℂ (VecG ℂ (mulCocycles₃.reverseInv ω hω)) M o z)
    (hfund : Manifold.IsFundamentalCycle o oT.singularChain)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) :
    z = T.dijkgraafWitten oT ω :=
  ((h _).1 ⟨T, oT, hfund, (isSingularManifoldInvariant_vecG_iff ω hω _ rfl hK oT _).2 rfl⟩).symm

/-- Value (the invariant sees the orientation). Under the same hypotheses a state sum invariant
of the manifold with the opposite orientation is the complex conjugate of the Dijkgraaf–Witten
state sum of `T`: the two differ when the state sum is not real. -/
theorem IsManifoldInvariant.eq_conj_dijkgraafWitten {z : ℂ}
    (h : IsManifoldInvariant ℂ (VecG ℂ (mulCocycles₃.reverseInv ω hω)) M (-o) z)
    (hfund : Manifold.IsFundamentalCycle o oT.singularChain)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) :
    z = starRingEnd ℂ (T.dijkgraafWitten oT ω) := by
  have h' := h.eq_dijkgraafWitten ω hω (-o) T oT.negSigns
    (by
      rw [TriangulationB.Orientation.singularChain_negSigns, Manifold.isFundamentalCycle_neg_iff,
        neg_neg]
      exact hfund) hK
  rwa [TriangulationB.dijkgraafWitten_negSigns] at h'

/-- Value (every cocycle: one value for all triangulations). Let `M` be a closed manifold with an
orientation `o` and a triangulation with signs whose chain is a fundamental cycle and whose
complex is a singular 3-manifold.  For the graded vector spaces twisted as above the
Dijkgraaf–Witten state sum of the triangulation is the state sum invariant of `(M, o)`, and
there is no other: the state sum pairs a class of the cocycle with the fundamental class, which
all such triangulations share. -/
theorem isManifoldInvariant_vecG_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I M] (o : Manifold.Orientation I M)
    (T : TriangulationB M) (oT : T.Orientation 3)
    (hfund : Manifold.IsFundamentalCycle o oT.singularChain)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (z : ℂ) :
    IsManifoldInvariant ℂ (VecG ℂ (mulCocycles₃.reverseInv ω hω)) M o z ↔
      z = T.dijkgraafWitten oT ω := by
  refine ⟨fun h => h.eq_dijkgraafWitten ω hω o T oT hfund hK, ?_⟩
  rintro rfl z'
  refine ⟨?_, fun h =>
    ⟨T, oT, hfund, (isSingularManifoldInvariant_vecG_iff ω hω _ rfl hK oT _).2 h⟩⟩
  rintro ⟨T', oT', hfund', h⟩
  obtain ⟨_, -, -, hK', -⟩ := id h
  rw [(isSingularManifoldInvariant_vecG_iff ω hω _ rfl hK' oT' _).1 h]
  exact TriangulationB.dijkgraafWitten_eq_of_isFundamentalCycle o T' T oT' oT hfund' hfund ω hω

/-- Example (the 3-sphere, every cocycle). For the graded vector spaces of a finite commutative
group `G`, twisted by any 3-cocycle, the 3-sphere has the state sum invariant `1 / |G|`, the
inverse of the dimension of the category, and no other. -/
theorem isManifoldInvariant_sphere_vecG_iff (z : ℂ) :
    IsManifoldInvariant ℂ (VecG ℂ (mulCocycles₃.reverseInv ω hω))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) z ↔
        z = (Nat.card G : ℂ)⁻¹ := by
  rw [isManifoldInvariant_vecG_iff ω hω _ (Manifold.sphereTriangulation 3)
    (Manifold.sphereTriangulationOrientation 3) (Manifold.isFundamentalCycle_sphereTriangulation 3)
    isSingularManifold_simplexBoundary z,
    TriangulationB.dijkgraafWitten_sphere.2 _ _ ω hω]

/-- Value (the trivial cocycle: counting homomorphisms, whatever the triangulation). Let `M` be
a connected 3-manifold with a base point `x`, with an orientation `o` and a triangulation with
signs whose chain is a fundamental cycle and whose complex is a singular 3-manifold.  For the
graded vector spaces of a finite commutative group `G` with the trivial cocycle, the number of
homomorphisms from the fundamental group of `M` to `G`, divided by the order of `G`, is the
state sum invariant of `(M, o)`, and there is no other. -/
theorem isManifoldInvariant_vecG_one_iff {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (T : TriangulationB M) (oT : T.Orientation 3)
    (hfund : Manifold.IsFundamentalCycle o oT.singularChain)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (x : M) (z : ℂ) :
    IsManifoldInvariant ℂ (VecG ℂ (1 : mulCocycles₃ G ℂˣ)) M o z ↔
      z = (Nat.card (FundamentalGroup M x →* G) : ℂ) / (Nat.card G : ℂ) := by
  have hval : ∀ (T' : TriangulationB M) (oT' : T'.Orientation 3) (z' : ℂ),
      T'.complex.toPreAbstractSimplicialComplex.IsSingularManifold →
      (IsSingularManifoldInvariant ℂ (VecG ℂ (1 : mulCocycles₃ G ℂˣ))
        T'.complex.toPreAbstractSimplicialComplex oT'.positiveOrderings z' ↔
        z' = (Nat.card (FundamentalGroup M x →* G) : ℂ) / (Nat.card G : ℂ)) := fun T' oT' z' h => by
    exact (isSingularManifoldInvariant_vecG_iff 1 isMulCocycle₃_one _
      mulCocycles₃.reverseInv_one.symm h oT' z').trans (Eq.congr_right
        (TriangulationB.dijkgraafWitten_one_eq_card_monoidHom_div_card (G := G) T' oT' x))
  refine ⟨fun h => ((h _).1 ⟨T, oT, hfund, (hval T oT _ hK).2 rfl⟩).symm, ?_⟩
  rintro rfl z'
  refine ⟨?_, fun h => ⟨T, oT, hfund, (hval T oT _ hK).2 h⟩⟩
  rintro ⟨T', oT', -, h⟩
  obtain ⟨_, -, -, hK', -⟩ := id h
  exact (hval T' oT' _ hK').1 h

/-- Example (a category with two simple objects). For the vector spaces graded by `ℤ/2` the
3-sphere has the state sum invariant `1 / 2`, the inverse of the dimension of the category, and
no other: one value for all its triangulations. -/
theorem isManifoldInvariant_sphere_vecG_one_iff (z : ℂ) :
    IsManifoldInvariant ℂ (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) z ↔
        z = 1 / 2 := by
  have hsc := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hx : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ∈ Metric.sphere 0 1 := by simp
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨_, hx⟩
  have hone : Nat.card (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x →*
      Multiplicative (ZMod 2)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun f g => MonoidHom.ext fun a => by
      rw [Subsingleton.elim a 1, map_one, map_one]⟩, ⟨1⟩⟩
  rw [isManifoldInvariant_vecG_one_iff _ (Manifold.sphereTriangulation 3)
    (Manifold.sphereTriangulationOrientation 3) (Manifold.isFundamentalCycle_sphereTriangulation 3)
    isSingularManifold_simplexBoundary x z, hone]
  simp

end DijkgraafWitten

section LensSpace

open TensorCat groupCohomology FiniteGauge Manifold3 FurtherTheory.LensFourOne

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

/-- Value (a lens space, whose two orientations have different invariants). Let `L(4, 1)` be the
quotient of the unit quaternions by the powers of `i`, with the orientation of the 3-sphere.  For
the graded vector spaces of the cyclic group of order four, twisted as above by the 3-cocycle
`i ^ (a * ⌊(b + c) / 4⌋)`, a state sum invariant of it is `(1 + i) / 2`, and one of it with the
opposite orientation is `(1 - i) / 2`. -/
theorem eq_of_isManifoldInvariant_lensSpace {z : ℂ} :
    (IsManifoldInvariant ℂ (VecG ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle)) Lens
      (SphereQuotient.orientation Quaternion.quarterSubgroup) z → z = (1 + Complex.I) / 2) ∧
    (IsManifoldInvariant ℂ (VecG ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle)) Lens
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) z → z = (1 - Complex.I) / 2) := by
  have hval (T : TriangulationB Lens) (oT : T.Orientation 3) (hT : Manifold.IsFundamentalCycle
      (SphereQuotient.orientation Quaternion.quarterSubgroup) oT.singularChain) :
      T.dijkgraafWitten oT cocycle = (1 + Complex.I) / 2 := by
    rw [dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ T oT isMulCocycle₃_cocycle]
    exact (isDijkgraafWittenInvariant₃_iff _).1
      (isDijkgraafWittenInvariant_twistedPartitionFunction_of_chartedSpace isMulCocycle₃_cocycle
        _ _ hT)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨T, oT, hT, _, -, -, hK, -⟩ := (h z).2 rfl
    exact (h.eq_dijkgraafWitten _ _ _ T oT hT hK).trans (hval T oT hT)
  · obtain ⟨T, oT, hT, _, -, -, hK, -⟩ := (h z).2 rfl
    have hT' : Manifold.IsFundamentalCycle (SphereQuotient.orientation Quaternion.quarterSubgroup)
        oT.negSigns.singularChain := by
      rwa [TriangulationB.Orientation.singularChain_negSigns,
        ← Manifold.isFundamentalCycle_neg_iff]
    have h' := h.eq_conj_dijkgraafWitten _ _ _ T oT.negSigns hT' hK
    rwa [hval T _ hT', map_div₀, map_add, map_one, Complex.conj_I, Complex.conj_ofNat,
      ← sub_eq_add_neg] at h'

end LensSpace

end StateSum
