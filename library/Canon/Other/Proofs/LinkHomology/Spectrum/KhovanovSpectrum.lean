import Canon.Other.Proofs.LinkHomology.Spectrum.Desuspension
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovFunctor
import Canon.Other.Proofs.LinkHomology.Spectrum.Realization

/-!
# The Khovanov spectrum of a diagram

The Khovanov spectrum `X_Kh(D)`, built from a spatial refinement of the Khovanov functor, and
likewise its wedge summand in each quantum degree, built from the functor of that degree.
-/

noncomputable section

namespace Canon

namespace LinkHomology

/-- The Khovanov spectrum of Lipshitz and Sarkar of an oriented diagram `D`, in the little box
form of Lawson, Lipshitz and Sarkar: for the Khovanov functor `F` of `D` on the quantum degrees
`J`, with either pair of the ladybug matching, and a `k`-dimensional spatial refinement `r` of it,
the realisation of `r`, itself desuspended `k` times, desuspended a further `n₋` times, `n₋` the
number of negative crossings. For `J = Set.univ` this is `X_Kh(D)`, for `J = {j}` its wedge
summand `X^j_Kh(D)`. The object depends on the hypothesis only through `F`.



-/
def khovanovSpectrum {D : LinkDiagram} {J : Set ℤ} {F : BurnsideCubeFunctor D.numCrossings}
    {left : Bool} (_hF : IsKhovanovFunctor D J F left) {k : ℕ} (r : SpatialRefinement F k) :
    DesuspendedSpace where
  space := r.realization.space
  topologicalSpace := r.realization.topologicalSpace
  base := r.realization.base
  shift := r.realization.shift + D.numNegative

end LinkHomology

end Canon

end
