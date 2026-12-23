import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.SpaceSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Separation

/-!
# Links of space span one line

The hypothesis under which the pairings of the state spaces are scalars holds over any ring.
-/

noncomputable section

namespace Canon.BHMVPlanar

/-- Every link of space is a multiple of the empty link. -/
theorem spanSpace (R : Type*) [CommRing R] (A : Rˣ) : SpanSpace R A :=
  Skein.PlanarCircle.exists_mk_eq_smul_empty R A

end Canon.BHMVPlanar
