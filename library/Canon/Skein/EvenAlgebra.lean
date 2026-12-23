import Canon.Skein.CurveClass
import Canon.Surface.Even

/-!
# The even skein algebra at a complex parameter

Frohman, Kania-Bartoszynska and Lê write `K_ζ^ev(F)` for the part of the Kauffman bracket skein
algebra of a surface `F` at a non-zero complex number `ζ` that is spanned by the even simple
diagrams, and call it the even skein algebra.  It is `Skein.evenSubmodule` of
`Canon.Skein.Even` at the coefficient ring `ℂ`, as a test proves.

## Main definitions

* `Skein.evenSkeinAlgebra o ζ`: the even skein algebra `K_ζ^ev(F)`, as a complex subspace of
  the skein algebra of `F` at `ζ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The *even skein algebra* `K_ζ^ev(F)` of the oriented surface `F` at the non-zero complex
number `ζ`: the complex linear subspace of the Kauffman bracket skein algebra `K_ζ(F)` spanned
by the classes of the even simple diagrams of `F`, the simple diagrams whose intersection number
modulo two with every simple loop of `F` vanishes.

See more: fkl-unicity p.13; fkl-unicity p.13
Convention: the source's `F` is a surface of finite type; here `F` is any oriented manifold, and in a dimension other than two the same span is taken as a default. -/
def evenSkeinAlgebra [T2Space F] (o : Manifold.Orientation I F) (ζ : ℂˣ) :
    Submodule ℂ (SkeinAlgebra o ℂ ζ) :=
  Submodule.span ℂ (curveClass o ℂ ζ '' {α | Surface.IsEvenDiagram α})

end Skein
