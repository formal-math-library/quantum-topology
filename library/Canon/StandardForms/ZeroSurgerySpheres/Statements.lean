/-
Locally flat spheres in the zero surgery on a knot.
-/
import Canon.Knot.Framing
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Manifold3.DehnSurgery
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Submanifold

/-!
# Locally flat spheres in zero surgery

* `StandardForms.ZeroSurgerySpheres.boundsBall_in_zeroSurgery_and_bicollared`: locally flat
  spheres in the zero surgery on a non-trivial knot bound balls, and locally flat spheres in
  3-manifolds without boundary are bicollared.
-/

open Metric Topology
open scoped Manifold

namespace StandardForms.ZeroSurgerySpheres

universe u v

/-- **Locally flat spheres in zero surgery.**  Let `K` be a smooth knot in the 3-sphere that is
not isotopic to the unknot and let `W` be obtained from the 3-sphere by `0`-surgery on `K`, along
a zero-framed tube `T` of `K`.  Every subset `S` of `W` which is homeomorphic to the 2-sphere and
locally flat is the boundary of a topologically embedded closed 3-ball.

Moreover, let `X` be a topological 3-manifold without boundary: a Hausdorff second countable
space with charts onto open subsets of `ℝ³`.  Every locally flat embedded 2-sphere `S` in `X`
has an open neighbourhood homeomorphic to `S² × ℝ` by a homeomorphism under which `S` is
`S² × {0}`: there is an open embedding of `S² × ℝ` into `X` carrying the zero level onto `S`.

Catalogue: qt-thm-w-std-locally-flat-spheres-in-zero-surgery
See more: ni-null-homotopic-property-r p.1
Convention: locally flat means closed with a flat chart of the ambient manifold at each point; the second clause is stated for all such manifolds, orientable or not, which includes the orientable ones. -/
theorem boundsBall_in_zeroSurgery_and_bicollared :
    (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        ¬ K.IsotopicB Knot.unknot.toSphere → ∀ (T : Knot.Tube K), T.IsZeroFramed →
        ∀ (W : Type u) [TopologicalSpace W],
          Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W →
          ∀ S : Set W, TopManifold.IsProperSubmanifold 3 2 S →
            Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
            Manifold3.BoundsBall S) ∧
      ∀ (X : Type v) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (S : Set X),
        TopManifold.IsProperSubmanifold 3 2 S →
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X,
          IsOpenEmbedding c ∧ Set.range (fun x => c (x, 0)) = S :=
  sorry

end StandardForms.ZeroSurgerySpheres
