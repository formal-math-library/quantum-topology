/-
The elementary moves between markings of surfaces, after Bakalov and Kirillov.
-/
import Canon.Surface.GraphMarking
import Canon.Surface.HomeoDehnTwist
import Canon.Surface.Primitive

/-!
# The moves of the Lego–Teichmüller game

Four kinds of moves lead from one marking of a surface to another: a Dehn twist about a cut or a
boundary circle, a half twist of one pair of pants, the exchange of the cut of a four-holed sphere,
and the exchange of meridian and longitude of a one-holed torus.  They are defined for markings by
any family of graphs, so for stars with a distinguished edge and for seams alike.

## Main definitions

* `FurtherTheory.Marking.IsTwistMove`, `FurtherTheory.Marking.IsBraidingMove`,
  `FurtherTheory.Marking.IsFusionMove`, `FurtherTheory.Marking.IsSMove`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar

noncomputable section

namespace FurtherTheory.Marking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {𝒢 : GraphFamily}

/-- The markings `M` and `M'` have the same edges, and the same distinguished edges, among the
sets which do not meet `U`. -/
def EdgesAgreeOff (U : Set S) (M M' : Marking X 𝒢) : Prop :=
  M.edges \ seamsIn M.edges U = M'.edges \ seamsIn M'.edges U ∧
    M.distinguished \ seamsIn M.distinguished U = M'.distinguished \ seamsIn M'.distinguished U

/-- The map `φ` is a chart of a piece of `M`, from the standard pair of pants, which carries the
edges `G` to the edges of `M` in the piece and `D` to the distinguished ones.  The edges `G` are
those of a graph of the family `𝒢`, but any of them may be distinguished. -/
def IsPantsChart (M : Marking X 𝒢) (G D : Set (Set ℂ)) (φ : ℂ → S) : Prop :=
  (∃ D₀, 𝒢 2 pantsHoles G D₀) ∧
    IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ ∧
    seamsIn M.edges (φ '' openHoledDisc 2 pantsHoles) = (fun s => φ '' s) '' G ∧
    seamsIn M.distinguished (φ '' openHoledDisc 2 pantsHoles) = (fun s => φ '' s) '' D

/-- A *braiding move*, the B-move: `M'` is `b⁻¹(M)` for the half twist `b` of one pair of pants,
which fixes one boundary circle and exchanges the other two.  So `M` and `M'` agree outside that
pair of pants, and a chart in which the graph of `M'` is the standard one becomes such a chart of
`M` after the half twist.  The half twist turns the two holes of the standard pair of pants
counterclockwise about each other and translates them, so their lowest points correspond.

See more: bakalov-kirillov-lego-teichmuller-game p.8
See more: bakalov-kirillov-lego-teichmuller-game p.9
Convention: p.8's figure is lost: B is M → b⁻¹(M) of p.9, b the counterclockwise half twist translating the two holes (hand fixed by T, p.13); φ is a chart of M'. The distinguished edge moves along and may be any of the three, as for the b_i of p.13. Glued in. -/
def IsBraidingMove (M M' : Marking X 𝒢) : Prop :=
  M.curves = M'.curves ∧ M.points = M'.points ∧
    ∃ G D φ, M'.IsPantsChart G D φ ∧ M.IsPantsChart G D (φ ∘ halfTwist) ∧
      EdgesAgreeOff (φ '' openHoledDisc 2 pantsHoles) M M'

/-- A *fusion move*, the A-move: it exchanges a cut `c` of `M` whose neighbouring pieces form a
four-holed sphere.  Some chart of that sphere, from the disc with holes about `-2`, `0` and `2`,
has `c` as the circle `|z + 1| = 2` around the first two holes, and the new cut as the circle
`|z - 1| = 2` around the last two.  Their marked points are the lowest ones, and the edges of `M`
and those of `M'` lie in the closed lower half plane, which determines them up to isotopy.
Outside the four-holed sphere `M` and `M'` agree.  The four-holed sphere is a component of the
surface cut along the other curves.

See more: bakalov-kirillov-lego-teichmuller-game p.16
Convention: p.16's A-move, named fusion as in the theorem, not cut removal F; its figure is lost: holes on the real axis, edges in the lower half plane, the cut goes around the first two holes, then the last two. Distinguished edges inside are free, that is, up to Z-moves. Glued in. -/
def IsFusionMove (M M' : Marking X 𝒢) : Prop :=
  ∃ c ∈ M.curves, ∃ φ : ℂ → S,
    IsPieceChart X (M.curves \ {c}) (M.points ∪ X.markedPoints) 4 {-2, 0, 2} φ ∧
    φ '' sphere (-1) 2 = c ∧ φ (-1 - 2 * Complex.I) ∈ M.points ∧
    M'.curves = insert (φ '' sphere 1 2) (M.curves \ {c}) ∧
    M'.points = insert (φ (1 - 2 * Complex.I)) (M.points \ c) ∧
    EdgesAgreeOff (φ '' openHoledDisc 4 {-2, 0, 2}) M M' ∧
    ∀ A ∈ seamsIn (M.edges ∪ M'.edges) (φ '' openHoledDisc 4 {-2, 0, 2}),
      ∃ s ⊆ holedDisc 4 {-2, 0, 2} ∩ {z | z.im ≤ 0}, A = φ '' s

variable [FiniteDimensional ℝ E] [T2Space S]

/-- A *twist move*, the T-move: `M'` is the image of `M` under the left-handed Dehn twist about a
cut of `M` or about a curve parallel to a boundary circle of the surface.  This twist is the
inverse of the one which turns a boundary circle counterclockwise.

See more: bakalov-kirillov-lego-teichmuller-game p.13
See more: bakalov-kirillov-lego-teichmuller-game p.17
Convention: the T-move M → t⁻¹(M) of pp.13, 17 as one edge given by its ends, not a path of Z, F and B moves: t turns a boundary circle counterclockwise, so is right-handed and t⁻¹ is the left twist used here. The curve is a cut of M or parallel to the boundary (T_c, T_α). -/
def IsTwistMove (M M' : Marking X 𝒢) : Prop :=
  ∃ (c : Set S) (t : homeoGroup X.orientation (∅ : Set S)),
    (c ∈ M.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d) ∧
      IsLeftDehnTwist X.orientation c (HomeoMod.mk t) ∧ IsImage (t : S ≃ₜ S) M M'

/-- An *S-move*: `M'` is `s⁻¹(M)` for `s = L_c ∘ L_b ∘ L_c`, where `L` is the left-handed Dehn
twist.  Here `c` is a cut of `M` with the same pair of pants on both sides, and `b` is the curve
which runs from one side of `c` to the other, below both in a chart in which the graph of `M` is
the standard one.  It closes up and crosses `c` once, in the marked point.

See more: bakalov-kirillov-lego-teichmuller-game p.14
Convention: p.14's figure is lost: ψ → s∘ψ is M → s⁻¹(M), s = L_c L_b L_c with L the left-handed twist, the hand fixed by T of p.13 and (ST)³ = S² of p.15. So s carries M' to M. Both holes of the chart lie over c, so the segment between their lowest points closes to b. Glued in. -/
def IsSMove (M M' : Marking X 𝒢) : Prop :=
  ∃ c ∈ M.curves, ∃ G D φ, M.IsPantsChart G D φ ∧
    φ '' sphere (-1) (1 / 2) = c ∧ φ '' sphere 1 (1 / 2) = c ∧
      ∃ tc tb : homeoGroup X.orientation (∅ : Set S),
        IsLeftDehnTwist X.orientation c (HomeoMod.mk tc) ∧
        IsLeftDehnTwist X.orientation (φ '' segment ℝ leftPoint rightPoint) (HomeoMod.mk tb) ∧
        IsImage ((tc * tb * tc : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) M' M

end FurtherTheory.Marking
