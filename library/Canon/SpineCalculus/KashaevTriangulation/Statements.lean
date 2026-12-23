/-
Charged D-triangulations of knots in the 3-sphere with the trivial character.
-/
import Canon.Knot.TameKnot
import Canon.QuantumHyperbolic.DTriangulation

/-!
# D-triangulations of knots in the 3-sphere

The existence step under Kashaev's invariant as a quantum hyperbolic invariant: a tame knot of
the 3-sphere, with the trivial character, has a decorated charged D-triangulation.
-/

namespace SpineCalculus

/-- For a tame knot `K` of the 3-sphere and the trivial character there is a charged
D-triangulation `(T, H, b, z, c)` of the sphere whose edges in `H` pass through every vertex of
`T` and form a subset ambient isotopic to `K`.  Its cocycle is full, so the idealization of each
tetrahedron has four distinct points, hence a cross-ratio other than `0`, `1` and `∞`.

Catalogue: qt-thm-w-step-kashaev-knot-dtriangulation-exists -/
theorem exists_dTriangulation_of_isTameKnot
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : Knot.IsTameKnot K)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.AmbientIsotopic L K ∧
      Nonempty (QuantumHyperbolic.DTriangulation _ L
        (1 : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →*
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) :=
  sorry

end SpineCalculus
