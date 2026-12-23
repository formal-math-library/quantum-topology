/-
Dehn twists in the mapping class group by homeomorphisms.
-/
import Canon.Surface.Homeotopy
import Canon.Surface.PositiveDehnTwist

/-!
# Left-handed Dehn twists as classes of homeomorphisms

A smoothly embedded curve has its positive, left-handed, Dehn twist `Surface.IsPositiveDehnTwist`.
An arbitrary simple closed curve of a surface is the image of a smooth one under an
orientation-preserving homeomorphism, and conjugating the twist by that homeomorphism gives the
twist about it.

## Main definition

* `Surface.IsLeftDehnTwist o c φ`: the class `φ` in `Surface.HomeoMod o P` is a left-handed Dehn
  twist about the curve `c` off the marked points `P`.
-/

open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The mapping class `φ` of homeomorphisms of the oriented surface `S` with marked points `P` is a
**left-handed Dehn twist** about the subset `c`.  For a smooth curve `c` on a closed surface, off
finitely many marked points, it is the class of the diffeomorphism that turns an annulus around `c`
once to the left, with any annulus off `P` and any angle function
(`Surface.isLeftDehnTwist_iff_eq_twist`).  Every simple closed curve there, smooth or not, has
exactly one left-handed Dehn twist (`Surface.existsUnique_isLeftDehnTwist_of_finite`).

In general `φ` is the class of `h ∘ f ∘ h⁻¹`, where `f` is a diffeomorphism whose class in
`Mod(S, P)` is the positive Dehn twist about a smooth curve `c₀` off `P` and `h` is an
orientation-preserving homeomorphism that maps `P` onto itself and carries `c₀` onto `c`.  So `c`
misses the marked points.

See more: standard textbooks
Convention: the positive (left) twist of that page, inverse of the right `Surface.IsDehnTwist`; `P` may be empty; classes are of homeomorphisms keeping `P`, up to isotopy, so the curve may be any simple closed curve off `P`; any oriented manifold, surfaces intended; uniqueness not asked. -/
def IsLeftDehnTwist [T2Space S] (o : Manifold.Orientation I S) {P : Set S} (c : Set S)
    (φ : HomeoMod o P) : Prop :=
  ∃ (h f : homeoGroup o P) (f' : diffeoGroup o P) (c₀ : Set S),
    (f' : S ≃ₜ S) = f ∧ IsPositiveDehnTwist o P c₀ (QuotientGroup.mk f') ∧
      (h : S ≃ₜ S) '' c₀ = c ∧ (QuotientGroup.mk (h * f * h⁻¹) : HomeoMod o P) = φ

end Surface
