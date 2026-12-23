/-
The Dehn twist along an annular band as a diffeomorphism and as a mapping class.
-/
import Canon.Published2.DehnTwist.Band

/-!
# The mapping class of a Dehn twist

Let `S` be an oriented surface with a set `P` of marked points, and let `b` be an annular band in
`S` off the marked points.  The Dehn twists along `b` are orientation-preserving diffeomorphisms of
`S` that fix the boundary and the marked points.  Their mapping classes do not depend on the angle
function.

## Main definitions

* `Published2.DehnTwist.AnnularBand.twistDiffeo`: the twist as a member of
  `Surface.diffeoGroup o P`.
* `Published2.DehnTwist.AnnularBand.twistClass`: its class in `Surface.Mod o P`.

## Main statement

* `Published2.DehnTwist.AnnularBand.mk_twistDiffeo`: the twists with all angle functions have this
  class.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Published2.DehnTwist.AnnularBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (b : AnnularBand I S) (o : Manifold.Orientation I S) {P : Set S}

/-- The *Dehn twist* by `n` turns along an annular band off the marked points `P` of an oriented
surface, as an orientation-preserving diffeomorphism of the surface that fixes the boundary
pointwise and preserves the marked points.

See more: paris-braid-groups-artin p.40
See more: standard textbooks
Convention: `n` counts the turns in the direction of the parametrisation, so that `n = 1` gives the positive twist of the second page for a band that preserves the orientation with the height first, and its inverse for one that does so with the circle first. -/
def twistDiffeo (hP : Disjoint (range b) P) (f : Profile) (n : ℤ) : Surface.diffeoGroup o P :=
  ⟨b.twist f n, b.twist_mem_diffeoGroup o hP f n⟩

/-- There is an angle function. -/
private theorem nonempty_profile : Nonempty Profile :=
  ⟨{ toFun := Surface.AnnulusTwist.profile
     contDiff := Surface.AnnulusTwist.contDiff_profile
     monotone := fun _ _ h => Real.smoothTransition.monotone (by linarith)
     eq_zero := ⟨1 / 3, by norm_num, fun _ h => Surface.AnnulusTwist.profile_of_le h⟩
     eq_one := ⟨2 / 3, by norm_num, fun _ h => Surface.AnnulusTwist.profile_of_ge h⟩ }⟩

/-- The *mapping class of the Dehn twist* by `n` turns along an annular band off the marked points
`P` of an oriented surface.  It is the class of the twist with any angle function
(`Published2.DehnTwist.AnnularBand.mk_twistDiffeo`).

See more: paris-braid-groups-artin p.40
See more: standard textbooks
Convention: `n` counts the turns in the direction of the parametrisation, so that `n = 1` gives the positive twist of the second page for a band that preserves the orientation with the height first, and its inverse for one that does so with the circle first. -/
def twistClass (hP : Disjoint (range b) P) (n : ℤ) : Surface.Mod o P :=
  QuotientGroup.mk (b.twistDiffeo o hP nonempty_profile.some n)

/-- The mapping class of the twist does not depend on the angle function. -/
theorem mk_twistDiffeo (hP : Disjoint (range b) P) (f : Profile) (n : ℤ) :
    (QuotientGroup.mk (b.twistDiffeo o hP f n) : Surface.Mod o P) = b.twistClass o hP n := by
  obtain ⟨F, hF, hFs, h0, h1⟩ := b.exists_isotopy o hP f nonempty_profile.some n
  exact Surface.Mod.mk_eq_mk_iff.2 ⟨F, hF, hFs, h0, h1⟩

end Published2.DehnTwist.AnnularBand
