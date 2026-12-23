/-
The ansatz for solutions of the Kapustin–Witten equations along a straight knot in the boundary.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Instances.Matrix

/-!
# The ansatz along a knot

In the half space with coordinates `(x⁰, x¹, x², y)` the knot is the axis `x¹ = x² = y = 0`, and `ζ
= x¹ + i x²`.  The ansatz of Witten for the fields around the knot starts from a potential `Q` with
values in the Cartan subalgebra of the Lie algebra of a compact group of matrices.  The connection
and the first component of the Higgs field are derivatives of `Q`.  The other two components come
from a field `φ = Φ₁ - i Φ₂` with values in the root spaces of the simple roots, which a complex
gauge transformation by `exp (i Q)` makes holomorphic in `ζ`.  With these fields the Kapustin–Witten
equations reduce to one equation of second order for `Q`.

## Main definitions

* `Published3.knotRootField α e m Q`: the field `φ`.
* `Published3.knotConnection Q`: the connection.
* `Published3.knotHiggs φ Q`: the Higgs field.
-/

open KapustinWitten
open scoped Matrix

noncomputable section

namespace Published3

variable {ι n : Type*} [Fintype ι]

/-- The **off-diagonal component** `φ = Φ₁ - i Φ₂` **of the Higgs field** in the ansatz along a
knot: `φ = ∑ₐ ζ^(mₐ) exp (-αₐ(Q)) eₐ` with `ζ = x¹ + i x²`.  Here `Q` is the potential, the `αₐ` are
the simple roots, `eₐ` is a root vector of `αₐ`, so that `[T, eₐ] = i αₐ(T) eₐ` for `T` in the
Cartan subalgebra, and the `mₐ` are the values of the simple roots at the label of the knot.

See more: witten-fivebranes-knots p.51
See more: witten-fivebranes-knots p.50
Convention: real roots, `[T, eₐ] = i αₐ(T) eₐ`, given by linear forms on the matrices; the source has `SU(2)`, with `v = -α(Q)`; stated for any forms and matrices. -/
def knotRootField (α : ι → Matrix n n ℂ →ₗ[ℝ] ℝ) (e : ι → Matrix n n ℂ) (m : ι → ℕ)
    (Q : Coord → Matrix n n ℂ) (z : Coord) : Matrix n n ℂ :=
  ∑ a, ((⟨z 1, z 2⟩ : ℂ) ^ m a * Real.exp (-α a (Q z))) • e a

/-- The **connection** in the ansatz along a knot with the potential `Q`: `A₁ = ∂₂Q`, `A₂ = -∂₁Q`
and `A₀ = A_y = 0`.

See more: witten-fivebranes-knots p.51
Convention: the source has `SU(2)` and `A₁ + i A₂ = -(∂₁ + i ∂₂) v / 2 · diag (1, -1)`, which is this for `Q = -i v / 2 · diag (1, -1)`. -/
def knotConnection (Q : Coord → Matrix n n ℂ) (z : Coord) : Fin 4 → Matrix n n ℂ :=
  ![0, fderiv ℝ Q z (Pi.single 2 1), -fderiv ℝ Q z (Pi.single 1 1), 0]

/-- The **Higgs field** in the ansatz along a knot with the potential `Q` and the off-diagonal
component `φ`: `Φ₀ = ∂_y Q`, `Φ_y = 0`, and `Φ₁`, `Φ₂` are the skew-hermitian matrices with
`Φ₁ - i Φ₂ = φ`, so `Φ₁ = (φ - φ*) / 2` and `Φ₂ = i (φ + φ*) / 2`.

See more: witten-fivebranes-knots p.51
See more: witten-fivebranes-knots p.46
Convention: the Lie algebra of a compact group of matrices, so skew-hermitian; the source's `φ₀`, `φ₁`, `φ₂`, `φ₃` are the components along `x⁰`, `x¹`, `x²`, `y`. -/
def knotHiggs (φ Q : Coord → Matrix n n ℂ) (z : Coord) : Fin 4 → Matrix n n ℂ :=
  ![fderiv ℝ Q z (Pi.single 3 1), (1 / 2 : ℂ) • (φ z - (φ z)ᴴ), (Complex.I / 2) • (φ z + (φ z)ᴴ), 0]

end Published3

end
