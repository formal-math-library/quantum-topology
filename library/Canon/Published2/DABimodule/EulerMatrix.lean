/-
The matrix of graded Euler characteristics of a type DA bimodule.
-/
import Canon.Algebra.GradedEulerChar
import Canon.BorderedKnot.Bimodule
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The decategorification of a type DA bimodule

The tensor product with a type DA bimodule takes type D structures over the incoming algebra to type
D structures over the outgoing algebra. On Grothendieck groups this is a linear map. Its matrix in
the bases of idempotents has the graded Euler characteristics of the parts of the bimodule as its
entries.

## Main definitions

* `Published2.DABimodule.eulerMatrix X`: the matrix of a type DA bimodule.
-/

namespace Published2.DABimodule

open BorderedKnot

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- The matrix of a type DA bimodule `X` on Grothendieck groups. The entry at a state `x` of the
outgoing line and a state `y` of the incoming line is the graded Euler characteristic of the part of
`X` between the idempotents of `x` and `y`: the sum of `(-1) ^ M t ^ A` over the generators with
these states, where `M` is the Maslov and `A` the Alexander grading.

See more: standard notion (A. Manion, On the decategorification of Ozsváth and Szabó's bordered theory for knot Floer homology) -/
noncomputable def eulerMatrix (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    Matrix (IdemState m₂ k₂) (IdemState m₁ k₁) (AddMonoidAlgebra ℤ ℚ) :=
  .of fun x y => Module.gradedEulerChar (ZMod 2) fun d s =>
    {g : X.Gen // X.left g = x ∧ X.right g = y ∧ X.maslov g = d ∧ X.alexander g = s} → ZMod 2

end Published2.DABimodule
