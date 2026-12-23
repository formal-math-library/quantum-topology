/-
Cube complexes.
-/
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Cube complexes

A cube complex is a space glued from unit cubes along their faces by isometries: it has a
characteristic map for each cube, the restriction of such a map to a face is the characteristic
map of a cube of one dimension less after an isometry of the cube, every point lies in exactly
one open cube, and the topology is the one that the cubes determine.

## Main definitions

* `CubeComplex.Cube n`: the cube `[0,1]ⁿ`.
* `CubeComplex.CubeIsometry n`: an isometry of the cube, a permutation of the coordinates followed
  by reflections of some of them.
* `CubeComplex X`: a cube complex structure on the space `X`.
* `CubeComplex.End`, `CubeComplex.IsEdgeAt`: the ends of edges, and the end of the edge that
  leaves a corner of a cube in a given direction.
-/

universe u


namespace CubeComplex

/-- The unit cube `[0,1]ⁿ`, with the product topology. -/
abbrev Cube (n : ℕ) : Type := Fin n → unitInterval

/-- A point of the cube is interior when no coordinate is `0` or `1`. In dimension `0` the one
point is interior. -/
def IsInterior {n : ℕ} (x : Cube n) : Prop :=
  ∀ i, 0 < (x i : ℝ) ∧ (x i : ℝ) < 1

/-- An isometry of the unit cube `[0,1]ⁿ`: a permutation of the coordinates and the set of the
coordinates that are then reflected. -/
@[ext]
structure CubeIsometry (n : ℕ) where
  /-- The coordinate that is copied into each coordinate. -/
  perm : Equiv.Perm (Fin n)
  /-- Whether a coordinate is reflected. -/
  flip : Fin n → Bool

/-- The action of an isometry of the cube on its points. -/
def CubeIsometry.apply {n : ℕ} (σ : CubeIsometry n) (x : Cube n) : Cube n :=
  fun i => if σ.flip i then unitInterval.symm (x (σ.perm i)) else x (σ.perm i)

/-- An end point of the interval: `1` for `true` and `0` for `false`. -/
def endPoint (b : Bool) : unitInterval :=
  if b then 1 else 0

/-- The inclusion of the face of `[0,1]ⁿ⁺¹` on which coordinate `i` has the end value named by
`b`. -/
def faceInclusion {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Cube n) : Cube (n + 1) :=
  i.insertNth (endPoint b) x

end CubeComplex

/-- A **cube complex** structure on the space `X`: for each `n` the `n`-cubes with their
characteristic maps `[0,1]ⁿ → X`, such that the restriction of a characteristic map to a face is
that of a cube of one dimension less composed with an isometry of the cube, each point of `X` is
the image of exactly one interior point of one cube, a set is closed as soon as its preimages in
all the cubes are closed, and the dimensions of the cubes are bounded. So `X` is the quotient of
the disjoint union of the cubes by isometric identifications of faces.

See more: brady-mccammond-braids-posets-orthoschemes p.4
See more: afw-3-manifold-groups p.52
Convention: curvature-free, as in Theorem 5.6 of afw p.52; the locally CAT(0) condition also imposed there is the separate predicate `IsNonpositivelyCurved`. Faces of one cube may be glued together, as in Salvetti's examples; X need not be connected; dimension is bounded. -/
structure CubeComplex (X : Type u) [TopologicalSpace X] where
  /-- The cubes of each dimension. -/
  cell : ℕ → Type u
  /-- The characteristic map of a cube. -/
  map {n : ℕ} : cell n → C(CubeComplex.Cube n, X)
  /-- A face of a cube is glued to a cube of one dimension less by an isometry. -/
  exists_face {n : ℕ} (e : cell (n + 1)) (i : Fin (n + 1)) (b : Bool) :
    ∃ (e' : cell n) (σ : CubeComplex.CubeIsometry n),
      ∀ x, map e (CubeComplex.faceInclusion i b x) = map e' (σ.apply x)
  /-- Every point lies in exactly one open cube and comes from exactly one of its points. -/
  existsUnique_interior (x : X) : ∃! p : Σ n, cell n × CubeComplex.Cube n,
    CubeComplex.IsInterior p.2.2 ∧ map p.2.1 p.2.2 = x
  /-- The topology is the one determined by the cubes. -/
  isClosed_of_preimage (s : Set X) :
    (∀ (n : ℕ) (e : cell n), IsClosed (map e ⁻¹' s)) → IsClosed s
  /-- The dimensions of the cubes are bounded. -/
  finiteDimensional : ∃ N, ∀ n, N < n → IsEmpty (cell n)

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- An end of an edge; it is also the edge oriented so as to start at this end. The end `(e, b)`
is the end of `e` with parameter `0` for `b = false` and `1` for `b = true`. -/
abbrev End : Type u := K.cell 1 × Bool

/-- The vertex at an end of an edge: the start of the oriented edge. -/
def End.origin {K : CubeComplex X} (a : K.End) : X :=
  K.map a.1 fun _ => endPoint a.2

/-- The other end of the same edge: the edge with the opposite orientation. -/
def End.reverse {K : CubeComplex X} (a : K.End) : K.End :=
  (a.1, !a.2)

/-- The corner of the cube `[0,1]ⁿ` with the end values named by `c`. -/
def corner {n : ℕ} (c : Fin n → Bool) : Cube n :=
  fun j => endPoint (c j)

/-- The end `a` is the end at the corner `c` of the side of the cube `e` in direction `i`: the
side, run through from the corner, is the edge of `a`, run through from `a`. -/
def IsEdgeAt {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) (a : K.End) : Prop :=
  ∀ t : unitInterval,
    K.map e (Function.update (corner c) i (if c i then unitInterval.symm t else t)) =
      K.map a.1 fun _ => if a.2 then unitInterval.symm t else t

/-- The ends of the sides of the cube `e` at its corner `c`: the vertices of the simplex of the
link that this corner gives. -/
def endsAt {n : ℕ} (e : K.cell n) (c : Fin n → Bool) : Set K.End :=
  {a | ∃ i, K.IsEdgeAt e c i a}

end CubeComplex
