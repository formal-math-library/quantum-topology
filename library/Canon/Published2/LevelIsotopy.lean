/-
Isotopies of homeomorphisms as level-preserving homeomorphisms of cylinders.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Level-preserving isotopies

An isotopy between two homeomorphisms of `X` onto `Y` is a homeomorphism of the cylinder
`[0, 1] × X` onto the cylinder `[0, 1] × Y` that keeps every level and is the one homeomorphism on
the level `0` and the other on the level `1`.  So the inverses of the stages depend continuously on
the time too, which for general spaces is more than `Homeomorph.IsotopicB` asks.

## Main definitions

* `Published2.IsLevelIsotopy h`: the maps `h t`, `0 ≤ t ≤ 1`, are the stages of an isotopy.
* `Published2.LevelIsotopic f g`: the homeomorphisms `f` and `g` are isotopic.
* `Published2.LevelIsotopicRel A f g`: they are isotopic relative to the subset `A`.
-/

namespace Published2

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The maps `h t : X → Y`, one for each time `t` in `[0, 1]`, form an *isotopy*: the map
`(t, x) ↦ (t, h t x)`, which keeps every level, is a homeomorphism of the cylinder `[0, 1] × X`
onto the cylinder `[0, 1] × Y`.

See more: standard textbooks
Convention: `X` and `Y` are any topological spaces; the homeomorphism of the cylinders is given by its stages, and the interval is the first factor. -/
def IsLevelIsotopy (h : unitInterval → X → Y) : Prop :=
  IsHomeomorph fun p : unitInterval × X => (p.1, h p.1 p.2)

/-- Two homeomorphisms `f`, `g` of `X` onto `Y` are *isotopic* if an isotopy leads from `f` to `g`:
a level-preserving homeomorphism of `[0, 1] × X` onto `[0, 1] × Y` that restricts to `f` at time
`0` and to `g` at time `1`.

See more: standard textbooks -/
def LevelIsotopic (f g : X ≃ₜ Y) : Prop :=
  ∃ h : unitInterval → X → Y, IsLevelIsotopy h ∧ h 0 = f ∧ h 1 = g

/-- Two homeomorphisms `f`, `g` of `X` onto `Y` are *isotopic relative to the subset `A`* of `X` if
an isotopy leads from `f` to `g` that does not move the image of any point of `A`: all its stages
agree with `f` on `A`.

See more: standard textbooks
Convention: for `f` the identity of `X` the stages are homeomorphisms of `X` that fix every point of `A`. -/
def LevelIsotopicRel (A : Set X) (f g : X ≃ₜ Y) : Prop :=
  ∃ h : unitInterval → X → Y, IsLevelIsotopy h ∧ h 0 = f ∧ h 1 = g ∧ ∀ t, Set.EqOn (h t) f A

end Published2
