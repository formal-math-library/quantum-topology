/-
The Clifford algebra of the spinors on the core of an object of dimension 1|1.
-/
import Canon.Lemmas.Supergeometry.Line.OverPoint
import Canon.Supergeometry.EuclideanLine.Bordism
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

/-!
# The Clifford algebra of an object of dimension `1|1`

The core of an object over the point consists of finitely many points.  The spinors on it have a
quadratic form, the boundary term in Green's formula for the Dirac operator, that vanishes on the
boundary values of harmonic spinors.  The fermionic twist gives the object the Clifford algebra of
this form.

## Main definitions

* `Supermanifold.LineObject.IsGreenForm`: the quadratic form.
* `Supermanifold.LineObject.IsCliffordAlgebra`: an algebra is the Clifford algebra of the spinors.
-/

open TopologicalSpace Topology

noncomputable section

universe u

namespace Supermanifold.LineObject

variable {S : Supermanifold.{u}}

/-- The spinors on the core of an object over the point. -/
abbrev Spinor (Y : LineObject S) : Type u :=
  Y.core.oddFunctions ⊤

/-- The quadratic form `Q` on the spinors on the core of an object over the point gives the boundary
term of Green's formula for the Dirac operator, which takes `f θ` to the derivative of `f`.  Each of
the finitely many points of the core, near which a spinor is `r θ` in a chart, contributes `ε r²`,
where the sign `ε` is that of the time on the positive side of the point. -/
def IsGreenForm (Y : LineObject S) (Q : QuadraticForm ℝ Y.Spinor) : Prop :=
  S.IsPoint ∧ ∃ _ : Fintype Y.core.space, ∀ a, ∃ ε r : Y.core.space → ℝ,
    Q a = ∑ y, ε y * r y ^ 2 ∧ ∀ y, (ε y = 1 ∨ ε y = -1) ∧
      ∃ c ∈ Y.atlas, ∃ hy : Y.incl y ∈ c.domain,
        (∀ᶠ z : c.domain in 𝓝 ⟨Y.incl y, hy⟩, z.1 ∈ Y.plus →
          0 < ε y * Y.total.evalAt z c.coords.time) ∧
        IsMultipleAt a.1 (Y.incl.pullback c.domain c.coords.odd) y (r y)

/-- The algebra `A`, with the multiplication `m` and the unit `e`, is the Clifford algebra generated
by the spinors on the core of an object over the point, which `j` maps to it, with the form that
gives the boundary term of Green's formula.  The formula on an interval, with this term, is
`Supermanifold.GreenFormTests.two_mul_integral_deriv_mul`.

See more: stolz-teichner-supersymmetric-field-theories p.57
See more: stolz-teichner-supersymmetric-field-theories p.56
See more: stolz-teichner-supersymmetric-field-theories p.48
Convention: the object is over the point, as on p.56, and the spinors are real, as p.48 allows in dimension `1|1`.  The square of a spinor is the boundary term that it has at the end of a bordism, as the source leaves the sign open. -/
def IsCliffordAlgebra (Y : LineObject S) {A : Type u} [AddCommGroup A] [Module ℝ A]
    (m : A →ₗ[ℝ] A →ₗ[ℝ] A) (e : A) (j : Y.Spinor →ₗ[ℝ] A) : Prop :=
  ∃ (Q : QuadraticForm ℝ Y.Spinor) (φ : CliffordAlgebra Q ≃ₗ[ℝ] A), Y.IsGreenForm Q ∧ φ 1 = e ∧
    (∀ x y, φ (x * y) = m (φ x) (φ y)) ∧ ∀ a, φ (.ι Q a) = j a

end Supermanifold.LineObject

end
