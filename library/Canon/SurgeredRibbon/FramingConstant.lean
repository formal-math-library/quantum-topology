/-
Framing-change constants, after Walker, On Witten's 3-manifold invariants.
-/
import Canon.SurgeredRibbon.Bracket
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Framing-change constants

The framing-change constants `C₊` and `C₋` are the brackets of the two extended surgered ribbon
graphs `U₊` and `U₋` that have no graph and one surgery ribbon, an unknot with framing `1`,
respectively `-1`.

The bracket is the relation `RibbonGraphB.ESRG.Rep.IsBracket` on ribbon diagrams with surgery
ribbons, so that the constants are given by a relation too.  The unknotted ribbon with framing
`1` is drawn as the closure of a vertical band with one full right-handed turn, and the
unknotted ribbon with framing `-1` as the closure of a vertical band with one full turn the
other way.

## Main definitions

* `RibbonGraphB.ESRG.IsFramingConstant.turn u V`: the vertical band of colour `V` with one full
  turn, right-handed for `u = 1` and the other way for `u = -1`.
* `RibbonGraphB.ESRG.IsFramingConstant k θ L X u f`: `f` is a value of the framing-change
  constant `C₊`, for `u = 1`, or `C₋`, for `u = -1`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace RibbonGraphB

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

namespace ESRG

/-- The expression in elementary graphs of a vertical band of colour `V`, directed upwards,
that makes one full turn: the right-handed full turn `RibbonDiagramB.twist` for `u = 1`, and
the full turn the other way, `RibbonDiagramB.twistInv`, for the other unit `u = -1` of the
integers. -/
def IsFramingConstant.turn (u : ℤˣ) (V : C) :
    RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)) :=
  if u = 1 then RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))
  else RibbonDiagramB.twistInv (FreeMonoidalCategory.of (V, true))

/-- The endomorphism `f` of the unit object is a value of the framing-change constant
`C₊ = [U₊]`, for `u = 1`, or `C₋ = [U₋]`, for `u = -1`: a value of the bracket of the extended
surgered ribbon graph `U_u` that consists of one unknotted surgery ribbon with framing `u` and
of nothing else.

Here `u` is one of the two units `1`, `-1` of the integers, and the data `k`, `θ`, `L`, `X` are
those of the bracket `RibbonGraphB.ESRG.Rep.IsBracket`: a field `k`, a `k`-linear braided
category `C` with duals, a ribbon structure `θ` (a bracket has no other), the finite set
`L` of the labels and the scalar `X`. There are

* a closed ribbon `Λ` whose figure is the one drawn by the closure of a vertical band, of any
  colour, with one full turn, right-handed for `u = 1` and the other way for `u = -1`; the
  closure of a vertical band is an unknotted ribbon with the framing of the plane, and the full
  turn adds `u` to its framing number,
* a ribbon diagram with surgery ribbons `R` whose graph is empty, with no ribbon and no coupon,
  and whose only surgery ribbon is the band of `Λ`, stripped of its colour and direction,

such that `f` is a value of the bracket of `R` for the direction of `Λ`. The bracket of a graph
without ends is an endomorphism of the unit object; for the representations of a Hopf algebra
over a field these are the scalars.

See more: standard textbooks
Convention: a relation on values, as the bracket `RibbonGraphB.ESRG.Rep.IsBracket` is; the unknot of framing `u = ±1` is the closure of a vertical band with one full turn, right-handed for `u = 1`; values lie in the commutative ring of the endomorphisms of the unit object, scalars in the source. -/
def IsFramingConstant (θ : 𝟭 C ≅ 𝟭 C) (L : Finset C) (X : k) (u : ℤˣ) (f : 𝟙_ C ⟶ 𝟙_ C) :
    Prop :=
  ∃ (V : C) (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (R : ESRG.Rep (∅ : Set C) (Boundary.empty : Boundary C) Boundary.empty),
    Λ.figure = (IsFramingConstant.turn u V).closure.figure ∧
    R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts ∧
    R.ribbons = Λ.figure.bands ∧
    Rep.IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ f

end ESRG

end RibbonGraphB
