/-
Decomposing spheres of knots in the 3-sphere.
-/
import Canon.Knot.ConnectedSum
import Canon.Knot.OrientedSkeinTriple
import Canon.Knot.Sphere

/-!
# Decomposing spheres

A 2-sphere in the 3-sphere that meets a knot in two points cuts the knot into two arcs.  Closed up
by unknotted arcs on the other side of the sphere, they become two knots, of which the given knot is
the connected sum.

## Main definitions

* `Published3.IsDecomposingSphere S X Y K`: the sphere `S` decomposes the knot `K` into the knots
  `X` and `Y`.
-/

open scoped Manifold ContDiff
open Metric

namespace Published3

/-- The 2-sphere `S` in the 3-sphere is a **decomposing sphere** of the knot `K`: it decomposes `K`
into the knots `X` and `Y`, and `K` is their connected sum, formed along `S`.

Knots `k₁`, `k₂`, `k` of `ℝ³` in sum position (`Knot.IsSumPosition`) are the standard picture of a
connected sum: the plane where the first coordinate vanishes cuts `k` into two arcs, which half
circles on the other side of the plane close up to `k₁` and to `k₂`.  With the point at infinity the
plane is a sphere.  The sphere `S` decomposes `K` into `X` and `Y` if an isotopy `ψ` of the 3-sphere
takes such a picture to `S` and `K`, for some `k₁` and `k₂` isotopic to `X` and `Y`.

Original citation: Burde, Zieschang, Knots.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, 11.2.4; Purcell, Hyperbolic
Knot Theory, arXiv:2002.12652; Chmutov, Duzhin and Mostovoy, Introduction to Vassiliev Knot
Invariants, arXiv:1103.5628
See more: purcell-hyperbolic-knot-theory p.238
Convention: knots are oriented, and their parametrisations do not matter; `X` and `Y` matter up to isotopy only. -/
def IsDecomposingSphere (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (X Y K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (k₁ k₂ k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
    Knot.IsSumPosition (k₁ 0) (k₂ 0) (k 0) ∧ k₁.toSphere.IsotopicB X ∧ k₂.toSphere.IsotopicB Y ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2) ∧
    (∀ x, ψ 0 x = x) ∧ ψ 1 '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} = S ∧
    (∀ t, ψ 1 (k.toSphere 0 t) = K' 0 t) ∧ K.IsReparametrization K'

end Published3
