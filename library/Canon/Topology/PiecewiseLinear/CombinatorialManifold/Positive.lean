/-
Positive charts and orientation-preserving maps of oriented combinatorial manifolds.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Canon.Topology.PiecewiseLinear.Spine
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Orientation-preserving PL maps

Whether a PL map preserves orientation is read where it is affine: the signed volumes of
`n + 1` points and of their images have the same sign.  An orientation gives signs to the
`n`-simplices alone, so the maps are also required to stay among these simplices; in a combinatorial
`n`-manifold, with or without boundary, they fill the polyhedron.

## Main definitions

* `Geometry.SimplicialComplex.Orientation.IsPositiveCube`: positively oriented PL cubes.
* `Geometry.SimplicialComplex.Orientation.IsPreservedBy`: orientation-preserving PL
  homeomorphisms.
-/

noncomputable section

namespace Geometry.SimplicialComplex.Orientation

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F] {n : ℕ}

/-- The number `c` is a signed volume of the `n + 1` points `p` for the orientation `ω`: for some
listing `u` of an `n`-simplex that contains them it is the sign of `u` times the determinant of
their barycentric coordinates in `u`. -/
def HasSignedVolume {K : SimplicialComplex ℝ E} (ω : K.Orientation n) (p : Fin (n + 1) → E)
    (c : ℝ) : Prop :=
  ∃ (u : Fin (n + 1) → E) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), K.IsOrderedFace u ∧
    (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 1) ∧ (∀ i, p i = ∑ j, M i j • u j) ∧
      c = (ω.toFun u : ℝ) * M.det

/-- The signed volume of `n + 1` points of `ℝⁿ`: the determinant of the rows `(1, p i)`. -/
def standardVolume (p : Fin (n + 1) → Fin n → ℝ) : ℝ :=
  (Matrix.of fun i => (Fin.cons 1 (p i) : Fin (n + 1) → ℝ)).det

/-- The union of the convex hulls of the `n`-simplices of `K`. -/
def simplexUnion (K : SimplicialComplex ℝ E) (n : ℕ) : Set E :=
  {x | ∃ u : Fin (n + 1) → E, K.IsOrderedFace u ∧ x ∈ convexHull ℝ (range u)}

/-- The PL embedding `g` of the cube `[-1, 1]ⁿ` in `K` is positive for the orientation `ω`: its
image is covered by finitely many `n`-simplices, and if `n + 1` points of the cube go into one of
the `n`-simplices and `g` is affine on their convex hull, then their volume in `ℝⁿ` and the signed
volume of their images are not of opposite signs.

Convention: `K` is any simplicial complex, as for `Orientation`; the cube must lie in finitely many of the `n`-simplices, which alone are oriented, as every cube in a combinatorial `n`-manifold does; elsewhere no cube is positive.

See more: standard textbooks -/
def IsPositiveCube {K : SimplicialComplex ℝ E} (ω : K.Orientation n) (g : (Fin n → ℝ) → E) :
    Prop :=
  IsPLEmbeddingOn (Icc (-1) 1) g ∧
    (∃ S : Finset (Fin (n + 1) → E), (∀ u ∈ S, K.IsOrderedFace u) ∧
      g '' Icc (-1) 1 ⊆ ⋃ u ∈ S, convexHull ℝ (range u)) ∧
    ∀ (p : Fin (n + 1) → Fin n → ℝ) (c : ℝ), (∀ i, p i ∈ Icc (-1) 1) →
      (∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), g (∑ i, w i • p i) = ∑ i, w i • g (p i)) →
        ω.HasSignedVolume (fun i => g (p i)) c → 0 ≤ standardVolume p * c

/-- The PL homeomorphism `e` from `K` to `L` carries the orientation `ω` to `ω'`: it maps the
union of the `n`-simplices onto that of `L`, and if `n + 1` points of an `n`-simplex of `K` go into
one of `L` and `e` is affine on their convex hull, then the signed volumes of the points and of
their images are not of opposite signs.

Convention: `K` and `L` are any complexes, as for `Orientation`; `e` must match the unions of their `n`-simplices, which alone are oriented and are the whole polyhedra of combinatorial `n`-manifolds.

See more: standard textbooks -/
def IsPreservedBy {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (ω : K.Orientation n)
    (ω' : L.Orientation n) (e : PLEquiv K L) : Prop :=
  (∀ x : K.space, (x : E) ∈ simplexUnion K n ↔ (e.toEquiv x : F) ∈ simplexUnion L n) ∧
  ∀ (p : Fin (n + 1) → K.space) (c c' : ℝ),
    (∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∀ x : K.space,
      (x : E) = ∑ i, w i • (p i : E) → (e.toEquiv x : F) = ∑ i, w i • (e.toEquiv (p i) : F)) →
      ω.HasSignedVolume (fun i => (p i : E)) c →
        ω'.HasSignedVolume (fun i => (e.toEquiv (p i) : F)) c' → 0 ≤ c * c'

end Geometry.SimplicialComplex.Orientation
