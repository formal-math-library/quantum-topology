import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Stars, links, piecewise linear maps and combinatorial manifolds

A simplicial complex is here a geometric one, Mathlib's `Geometry.SimplicialComplex ℝ E`: a set of
finite affinely independent sets of points of a real vector space `E` (the faces), closed under
nonempty subsets, whose convex hulls meet in common faces. Its polyhedron `K.space` is the union
of the convex hulls of its faces. An abstract complex on an index type `ι` has its standard
realisation on the basis vectors of `ι →₀ ℝ`, Mathlib's `Geometry.SimplicialComplex.onFinsupp`.

## Main definitions

* `Geometry.SimplicialComplex.star`, `Geometry.SimplicialComplex.link`: the star and the link of
  a simplex of a complex.
* `Geometry.SimplicialComplex.IsPLMap`: piecewise linear maps on the polyhedron of a finite
  complex; `Geometry.SimplicialComplex.PLEquiv`: piecewise linear homeomorphisms.
* `Geometry.SimplicialComplex.stdSimplex`, `Geometry.SimplicialComplex.stdSimplexBoundary`: the
  standard simplex and the complex of its proper faces.
* `Geometry.SimplicialComplex.IsCombinatorialBall`,
  `Geometry.SimplicialComplex.IsCombinatorialSphere`: complexes piecewise linearly homeomorphic
  to a standard simplex, or to the boundary of one.
* `Geometry.SimplicialComplex.IsCombinatorialManifold`,
  `Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary`: finite complexes whose vertex
  links are combinatorial spheres, or spheres and balls.
-/

noncomputable section

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The link of a finite set of points `s` in the complex `K`: the subcomplex whose faces are
the faces `t` of `K` that have no vertex in `s` and for which `s ∪ t` is again a face of `K`.
For a face `s` of `K` this is the link of the simplex `s`. The link of the empty set is `K`, and
the link of a nonempty set that is no face of `K` has no faces.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.60
See more: barrett-westbury-pl-invariants p.16
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60
See more: barrett-westbury-pl-invariants p.16 -/
def link [DecidableEq E] (K : SimplicialComplex ℝ E) (s : Finset E) : SimplicialComplex ℝ E where
  faces := {t | t ∈ K.faces ∧ Disjoint s t ∧ s ∪ t ∈ K.faces}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨K.nonempty_of_mem_faces ht.1, fun u hut hu => ⟨K.down_closed ht.1 hut hu, ?_, ?_⟩⟩
    · exact Disjoint.mono_right hut ht.2.1
    · exact K.down_closed ht.2.2 (Finset.union_subset_union_right hut)
        (hu.mono Finset.subset_union_right)
  indep ht := K.indep ht.1
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1

/-- The star of a finite set of points `s` in the complex `K`: the subcomplex whose faces are the
faces `t` of `K` for which `s ∪ t` is again a face of `K`. For a face `s` these are the faces of
the simplices of `K` that contain `s`. -/
def star [DecidableEq E] (K : SimplicialComplex ℝ E) (s : Finset E) : SimplicialComplex ℝ E where
  faces := {t | t ∈ K.faces ∧ s ∪ t ∈ K.faces}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨K.nonempty_of_mem_faces ht.1, fun u hut hu => ⟨K.down_closed ht.1 hut hu, ?_⟩⟩
    exact K.down_closed ht.2 (Finset.union_subset_union_right hut)
      (hu.mono Finset.subset_union_right)
  indep ht := K.indep ht.1
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1

/-- A map `f` from the polyhedron of a complex `K` in `E` to a real vector space `F` is piecewise
linear when `K` has finitely many faces and there is a complex `T` in `E` with finitely many
faces and the same polyhedron as `K` (a subdivision of `K`) such that on the convex hull of every
face of `T` the map `f` agrees with an affine map `E → F`. A map to the polyhedron of a complex in
`F` is read with values in `F`.

Convention: linear on a simplex is read as the restriction of an affine map of the ambient spaces; on a standard realisation, whose points have coordinate sum `1`, these are the restrictions of linear maps.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
def IsPLMap (K : SimplicialComplex ℝ E) (f : K.space → F) : Prop :=
  K.faces.Finite ∧ ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = K.space ∧
    ∀ s ∈ T.faces, ∃ g : E →ᵃ[ℝ] F, ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → f x = g x

/-- A piecewise linear homeomorphism from the complex `K` in `E` to the complex `L` in `F`: a
bijection between their polyhedra such that the map and its inverse, read with values in `F` and
in `E`, are piecewise linear (`Geometry.SimplicialComplex.IsPLMap`).

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
structure PLEquiv (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F)
    extends K.space ≃ L.space where
  /-- The map is piecewise linear. -/
  isPLMap_toFun : K.IsPLMap fun x => (toFun x : F)
  /-- The inverse map is piecewise linear. -/
  isPLMap_invFun : L.IsPLMap fun y => (invFun y : E)

/-- The standard `n`-simplex: the complex in `Fin (n + 1) →₀ ℝ` whose vertices are the `n + 1`
basis vectors and whose faces are all nonempty sets of vertices. -/
def stdSimplex (n : ℕ) : SimplicialComplex ℝ (Fin (n + 1) →₀ ℝ) :=
  onFinsupp (⊤ : PreAbstractSimplicialComplex (Fin (n + 1)))

/-- The boundary of the standard `n`-simplex: the complex in `Fin (n + 1) →₀ ℝ` whose faces are
the nonempty sets of basis vectors other than the set of all `n + 1` of them, that is, the proper
faces of the standard `n`-simplex. For `n = 0` it has no faces.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.7
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
def stdSimplexBoundary (n : ℕ) : SimplicialComplex ℝ (Fin (n + 1) →₀ ℝ) :=
  onFinsupp
    { faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
        rintro rfl
        exact hs.2 (Finset.univ_subset_iff.1 hts) }

/-- The complex `K` is a combinatorial `n`-ball: there is a piecewise linear homeomorphism
(`Geometry.SimplicialComplex.PLEquiv`) from `K` to the standard `n`-simplex.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
def IsCombinatorialBall (K : SimplicialComplex ℝ E) (n : ℕ) : Prop :=
  Nonempty (PLEquiv K (stdSimplex n))

/-- The complex `K` is a combinatorial `n`-sphere: there is a piecewise linear homeomorphism
(`Geometry.SimplicialComplex.PLEquiv`) from `K` to the boundary of the standard
`(n + 1)`-simplex.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.7
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
def IsCombinatorialSphere (K : SimplicialComplex ℝ E) (n : ℕ) : Prop :=
  Nonempty (PLEquiv K (stdSimplexBoundary (n + 1)))

/-- The complex `K` is a combinatorial `n`-manifold: it has finitely many faces and the link of
each of its vertices is a combinatorial `(n - 1)`-sphere. For `n = 0` this says that the link of
each vertex has no faces, as the boundary of the standard `0`-simplex has none.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
def IsCombinatorialManifold [DecidableEq E] (K : SimplicialComplex ℝ E) (n : ℕ) : Prop :=
  K.faces.Finite ∧ ∀ v ∈ K.vertices, match n with
    | 0 => (K.link {v}).faces = ∅
    | m + 1 => (K.link {v}).IsCombinatorialSphere m

/-- The complex `K` is a combinatorial `n`-manifold with boundary: it has finitely many faces and
the link of each of its vertices is a combinatorial `(n - 1)`-sphere or a combinatorial
`(n - 1)`-ball. For `n = 0` this says that the link of each vertex has no faces.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
def IsCombinatorialManifoldWithBoundary [DecidableEq E] (K : SimplicialComplex ℝ E) (n : ℕ) :
    Prop :=
  K.faces.Finite ∧ ∀ v ∈ K.vertices, match n with
    | 0 => (K.link {v}).faces = ∅
    | m + 1 => (K.link {v}).IsCombinatorialSphere m ∨ (K.link {v}).IsCombinatorialBall m

end Geometry.SimplicialComplex
