/-
The parts of the series of configuration space integrals with given numbers of vertices.
-/
import Canon.Jacobi.KnotSeries

/-!
# The parts of the Chern–Simons series of a knot

The series `Z_CS(K) = Σ_Γ I(K; Γ)/#Aut Γ [Γ]` is a sum over Jacobi diagrams `Γ` on the circle.
Its part of degree `n` collects the diagrams with `2 n` vertices; it is the sum of the parts with
given numbers of trivalent vertices and of legs.

## Main definition

* `Published3.knotConfigurationPart k γ t s`: the part with `t` trivalent vertices and `s` legs.
-/

noncomputable section

namespace Published3

/-- The **part with `t` trivalent vertices and `s` legs** of the series of configuration space
integrals of a knot, given as a closed curve `γ` of period `2π`: the sum of `I(K; Γ)/#Aut Γ [Γ]`
over the isomorphism classes of these Jacobi diagrams on the circle without small loop.  It is
written as the sum over the diagrams with named vertices, divided by the number of namings.

See more: ohtsuki-problems-invariants p.59; altschuler-freidel-vassiliev-knot-invariants p.8
Convention: integrals, classes and the number of namings are those of `Jacobi.knotConfigurationSeries`; the coefficients are in a field of characteristic zero that is a real algebra, the source's being `ℝ`. -/
def knotConfigurationPart (k : Type*) [Field k] [CharZero k] [Algebra ℝ k]
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t s : ℕ) : Jacobi.ClosedSpace k :=
  (Jacobi.Diagram.circleNamingCount t s : k)⁻¹ •
    ∑ᶠ D ∈ {D : Jacobi.Diagram (Fin t) (Fin s) | D.IsLoopFree},
      algebraMap ℝ k (D.knotConfigurationIntegral γ) • D.closedClass k

end Published3

end
