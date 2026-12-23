/-
A surface together with a band.
-/
import Canon.FurtherNotions.SurfaceUnion.Morphism
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.PairSphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.SumSurface

/-!
# A surface together with a band

## Main definitions

* `BordismPresentation.ModularFunctor.bandUnion S`: the surface together with the band, a sphere
  with two discs.
* `BordismPresentation.ModularFunctor.bandUnionSplit S`: it is a disjoint union of the two.
-/

open BordismB BordismB.ParametrizedSurface
open FurtherNotions (surfaceSum surfaceSumUnion)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The surface together with the band. -/
abbrev bandUnion (S : ParametrizedSurface) : ParametrizedSurface :=
  surfaceSum S pairSphere

/-- The surface together with the band is a disjoint union of the two. -/
def bandUnionSplit (S : ParametrizedSurface) : Union S pairSphere (bandUnion S) :=
  surfaceSumUnion S pairSphere

end BordismPresentation.ModularFunctor
