/-
Real linear Cauchy-Riemann operators on domains of the plane.
-/
import Canon.FloerAnalysis.SobolevStrip

/-!
# Real linear Cauchy-Riemann operators

The coordinates of the plane are `(s, t)`.  A real linear Cauchy-Riemann operator is
`ξ ↦ ∂ξ/∂s + J ∂ξ/∂t + A ξ`, where `J` is a field of linear complex structures on the values of `ξ`
and `A` is a real linear term of order zero.  In Floer theory it is the linearised equation of a
holomorphic strip, written in a trivialisation of the tangent spaces along the strip.

## Main definition

* `Published2.CauchyRiemannType.IsRealCauchyRiemann J A D`: the bounded operator `D` from a space of
  maps of class `W^{1,p}` to `L^p` is the Cauchy-Riemann operator with the coefficients `J` and `A`.
-/

open scoped ENNReal

open FloerAnalysis MeasureTheory

namespace Published2.CauchyRiemannType

/-- Let `S` be a space of maps of class `W^{1,p}` on the plane domain `U` with values in `V`, such
as `FloerAnalysis.stripBoundarySpace F₀ F₁ p` for the strip with totally real boundary conditions.
The bounded linear map `D` from `S` to `L^p` is the *real linear Cauchy-Riemann operator* with the
complex structures `J` and the term `A` of order zero: at every point of `U` the endomorphism `J` of
`V` has square `-1`, and almost everywhere `D ξ` is `∂ξ/∂s + J ∂ξ/∂t + A ξ`, with the weak partial
derivatives of `ξ`.

Original citation: McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: standard notion (Wendl, Lectures on Symplectic Field Theory, arXiv:1612.01009, Definition 2.1 and
Exercise 2.2; Wendl, Lectures on Holomorphic Curves in Symplectic and Contact Geometry,
arXiv:1011.1690, Exercise 2.50)
See more: ozsvath-szabo-holomorphic-disks p.21
Convention: a trivial bundle over a plane domain, without the factor 1/2; for Ozsváth–Szabó the operator `D_u` in a trivialisation of the tangent spaces along `u`, where `A` collects the derivative of `J` and of the trivialisation; no weight at the ends; `S` stands for the boundary conditions. -/
def IsRealCauchyRiemann {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (ℝ × ℝ)}
    {S : Submodule ℝ (Lp (V × V × V) p (volume.restrict U))} (J A : ℝ × ℝ → V →L[ℝ] V)
    (D : S →L[ℝ] Lp V p (volume.restrict U)) : Prop :=
  S ≤ sobolevSpace V U p ∧ (∀ x ∈ U, ∀ v, J x (J x v) = -v) ∧ ∀ ξ : S,
    ⇑(D ξ) =ᵐ[volume.restrict U] fun x =>
      ((ξ : Lp (V × V × V) p (volume.restrict U)) x).2.1 +
        J x ((ξ : Lp (V × V × V) p (volume.restrict U)) x).2.2 +
          A x ((ξ : Lp (V × V × V) p (volume.restrict U)) x).1

end Published2.CauchyRiemannType
