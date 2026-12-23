/-
Signed annular bands: the data of the positive and negative Dehn twists.
-/
import Canon.Published2.DehnTwist.Band

/-!
# Signed bands

A Dehn twist of a surface is given by an annular band and the direction in which the band is
turned.  The two directions give a Dehn twist and its inverse.

## Main definitions

* `Published2.DehnTwist.SignedBand I S`: an annular band in the surface `S` with a sign.
* `Published2.DehnTwist.SignedBand.twist`: the Dehn twist with these data.
* `Published2.DehnTwist.SignedBand.inverse`: the data of the inverse Dehn twist.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.DehnTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- A *signed band* in the surface `S`, the data of a Dehn twist: an annular band in `S` and a sign
`ε = ±1`, the direction in which the band is turned.

See more: paris-braid-groups-artin p.40
See more: standard textbooks
Convention: the sign `1` turns the circles of the band by increasing angles as one goes up the band; the band carries no condition of orientation. -/
structure SignedBand extends AnnularBand I S where
  /-- The direction of the twist. -/
  sign : ℤˣ

namespace SignedBand

variable {I S}

/-- The *Dehn twist* given by a signed band with sign `ε`: the twist along the band by `ε` turns,
with angle function `f`.

See more: paris-braid-groups-artin p.40
See more: standard textbooks -/
def twist (b : SignedBand I S) (f : Profile) : S ≃ₜ S :=
  b.toAnnularBand.twist f b.sign

/-- The *inverse* of a signed band, the data of the inverse Dehn twist: the same band with the
opposite sign.

See more: paris-braid-groups-artin p.40
See more: standard textbooks -/
def inverse (b : SignedBand I S) : SignedBand I S where
  toAnnularBand := b.toAnnularBand
  sign := -b.sign

end SignedBand

end Published2.DehnTwist
