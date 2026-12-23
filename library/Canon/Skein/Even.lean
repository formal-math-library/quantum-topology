/-
The even skein subspace of the skein algebra of a surface.
-/
import Canon.Skein.CurveClass
import Canon.Surface.Even

/-!
# Even skeins

The even skeins of an oriented surface `F` are the linear combinations, in the skein algebra of
`F`, of the classes of the even simple diagrams of `F`: the simple diagrams that meet every
simple closed curve an even number of times.

## Main definitions

* `Skein.evenSubmodule o R A`: the submodule of the skein algebra of `F` spanned by the classes
  of the even simple diagrams.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The *even skein subspace* of the skein algebra of the oriented surface `F` over `R` at `A`:
the `R`-submodule spanned by the classes `Skein.curveClass o R A α` of the even simple diagrams
`α` of `F` (`Surface.IsEvenDiagram`), each with its vertical framing.  The empty diagram is
even, so the unit of the skein algebra is an even skein.

See more: fkl-unicity p.13
Convention: the source's `F` is an oriented surface; here `F` is an oriented manifold of any dimension, and in a dimension other than two the same span is taken as a default. -/
def evenSubmodule [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule R (SkeinModule (thickenedOrientation o) R A) :=
  Submodule.span R (curveClass o R A '' {α | Surface.IsEvenDiagram α})

end Skein
