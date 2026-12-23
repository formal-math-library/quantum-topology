import Canon.Skein.Module.Relation

/-!
# The two ways to smooth a crossing

In the Kauffman skein relation the cube around a crossing is replaced either by the picture
with coefficient `A` or by the one with coefficient `A⁻¹`. A *state* of a finite set of crossings
chooses one of the two at each crossing; this file provides the type of that choice and the
ribbon it puts in the cube.

## Main declarations

* `Kauffman.Smoothing`: the choice at one crossing.
* `Kauffman.Smoothing.ribbon`: the two flat bands which the choice puts in the standard cube.
-/

namespace Kauffman

/-- A smoothing of a crossing: `zero` is the one with coefficient `A` in the skein relation,
`infty` the one with coefficient `A⁻¹`. -/
inductive Smoothing : Type
  | zero
  | infty

/-- The bands in the standard cube which replace the crossing under a given smoothing. -/
noncomputable def Smoothing.ribbon : Smoothing → Set SkeinCube
  | .zero => aSmoothingRibbon
  | .infty => bSmoothingRibbon

end Kauffman
