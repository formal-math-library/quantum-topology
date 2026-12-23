import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.LiftedLink
import Mathlib.Algebra.BigOperators.Fin

/-!
# The oriented writhes of a framed link in space

For a choice of directions of the components the writhe of a framed link in space is the sum of
the entries of its linking matrix, each with the two signs of its components. For a square root
`ι` of `-1` the sum of `ι` to these writhes over all choices of directions is, at `A = ι`, the
Kauffman bracket.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.WritheForm

open FrameParity

variable (L : FramedLink (𝓡 3) E3)

/-- A framed link in space as a spatial framed link. -/
def toSpatial : SpatialFramedLink where
  numComponents := L.numComponents
  curve := L.curve
  smooth := contDiff_curve L
  periodic := L.periodic_curve
  deriv_ne_zero i t := by simpa [tangent] using (independent_framing L i t).ne_zero 1
  eq_imp := L.isFramedLinkBand.injective
  framing := framing L
  isFraming i := ⟨contDiff_framing L i, periodic_framing L i, fun t c h => by
    simpa using (LinearIndependent.pair_iff.1 (independent_framing L i t) 1 (-c)
      (by rw [one_smul, neg_smul, h, tangent]; exact add_neg_cancel _)).1⟩

@[simp] lemma toSpatial_numComponents : (toSpatial L).numComponents = L.numComponents := rfl

/-- The writhe of the link with the directions `σ`: the linking matrix paired with itself by
the signs. -/
def orientedWrithe (σ : Fin L.numComponents → ℤˣ) : ℤ :=
  ∑ i, ∑ j, (σ i : ℤ) * σ j * (toSpatial L).linkingMatrix i j

/-- The sum of powers of a unit with exponents the writhes over all directions of the components. -/
def writheSum {R : Type*} [CommRing R] (ι : Rˣ) : R :=
  ∑ σ : Fin L.numComponents → ℤˣ, ((ι ^ orientedWrithe L σ : Rˣ) : R)

end Canon.Skein.WritheForm

end
