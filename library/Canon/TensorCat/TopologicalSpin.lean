import Canon.TensorCat.Modular
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Topological spin

In a pre-modular category over the complex numbers the twist `θ_a` of a simple object `a` is a
root of unity, `θ_a = e^{2πi h_a}` with `h_a` rational.  The rational number `h_a` is determined
up to an integer; its class in `ℚ/ℤ` is the topological spin of `a`.

## Main definitions

* `TensorCat.topologicalSpin θ a`: the topological spin of `a`, an element of
  `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)`.
-/

universe v u

namespace TensorCat

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

open Classical in
/-- The topological spin `h_a` of an object `a` with respect to a twist `θ`: the class in `ℚ/ℤ`
of the rational numbers `h` with `θ_a = e^{2πi h}`, where `θ_a` is the twist of `a` as a complex
number, `TensorCat.twistScalar`.

Convention: the source's `a` is a simple object of a pre-modular category, whose twist is a scalar and a root of unity; these hypotheses are dropped, and the value is the default `0` when the twist scalar of `a` is `e^{2πi h}` for no rational `h`.

See more: rowell-wang-math-tqc p.15
See more: rowell-wang-math-tqc p.14; rowell-wang-math-tqc p.15 -/
noncomputable def topologicalSpin (θ : 𝟭 C ≅ 𝟭 C) (a : C) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  if h : ∃ q : ℚ, twistScalar ℂ θ a = Complex.exp (2 * Real.pi * Complex.I * q) then
    QuotientAddGroup.mk h.choose
  else 0

end TensorCat
