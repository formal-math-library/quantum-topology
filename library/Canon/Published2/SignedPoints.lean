/-
Finite sets of points with signs, as oriented manifolds of dimension zero.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Euclidean

/-!
# Signed points

An oriented manifold of dimension zero is a set of points with a sign at each of them.

## Main definitions

* `Published2.SignedPoints.orientation ε`: the orientation of a manifold of dimension zero by signs.
* `Published2.SignedPoints.manifold ε`: a finite set of signed points, as a closed oriented
  manifold.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.SignedPoints

/-- The orientation of a manifold of dimension zero by a sign `ε x` at each point `x`: the tangent
space at `x` is `ℝ⁰`, and it has its standard orientation where the sign is `1` and the opposite one
where the sign is `-1`.

See more: freed-cobordism-hypothesis p.4
Convention: the standard orientation of `ℝ⁰` is that of the empty basis, `Manifold.Orientation.euclidean 0`. -/
def orientation {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X]
    [IsManifold (𝓡 0) 1 X] (ε : X → ℤˣ) : Manifold.Orientation (𝓡 0) X where
  toFun x := if ε x = 1 then (Manifold.Orientation.euclidean 0).toFun 0
    else -(Manifold.Orientation.euclidean 0).toFun 0
  locally_const x₀ := by
    have := Manifold.discreteTopology_of_chartedSpace_euclidean_zero X
    rw [nhds_discrete, Filter.eventually_pure]
    exact ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)),
      fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
      DFunLike.congr_fun (Orientation.map_refl (M := EuclideanSpace ℝ (Fin 0)) _) _⟩

/-- A **finite set of signed points** as a closed oriented manifold of dimension zero: the finite
set `X` with a sign `ε x` at each of its points, for instance a finite subset of Euclidean space.

See more: freed-cobordism-hypothesis p.4
Convention: `X` has a topology in which points are closed, and so the discrete one. -/
def manifold {X : Type} [TopologicalSpace X] [T1Space X] [Finite X] (ε : X → ℤˣ) :
    BordismB.ClosedOrientedManifold 0 :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) X := ChartedSpace.ofDiscreteTopology
  haveI : IsManifold (𝓡 0) ∞ X := IsManifold.of_discreteTopology _
  { carrier := X
    orientation := orientation ε }

end Published2.SignedPoints
