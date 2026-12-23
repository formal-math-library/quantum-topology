/-
The elementary moves between markings and the graph of the Lego–Teichmüller game.
-/
import Canon.Surface.Marking
import Canon.Surface.PlanarModel
import Canon.Surface.HomeoDehnTwist
import Canon.Surface.Primitive
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The graph of the Lego–Teichmüller game

Four kinds of elementary moves act on the standard markings of a surface: a twist about a curve
or a boundary circle, a braiding in one pair of pants, a fusion in a four-holed sphere and an
S-move in a one-holed torus.  Their graph has the standard markings up to isotopy as vertices.

## Main definitions

* `Surface.Marking.IsTwistMove`, `IsBraidingMove`, `IsFusionMove`, `IsSMove`: the moves.
* `Surface.legoGraph X`: the graph of the elementary moves.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Surface

namespace Planar

/-- The centres of the three holes of the standard four-holed sphere, the disc of radius `4`
with holes about `-2`, `0` and `2`. -/
def fourHoles : Finset ℂ :=
  {-2, 0, 2}

/-- The curve `|z + 1| = 2` of the standard four-holed sphere. -/
def fusionCurve : Set ℂ := sphere (-1) 2

/-- The lowest point of `|z + 1| = 2`. -/
def fusionPoint : ℂ := -1 - 2 * Complex.I

/-- The circle of the standard pair of pants around its hole about `a`. -/
def holeCircle (a : ℂ) : Set ℂ := sphere a (1 / 2)

/-- The seam of the standard pair of pants between its two holes; it closes up when the holes are
glued, lowest point to lowest point. -/
def longitude : Set ℂ := segment ℝ leftPoint rightPoint

/-- The mirror in the imaginary axis, which exchanges the two standard markings of the
four-holed sphere. -/
def mirror (z : ℂ) : ℂ := -starRingEnd ℂ z

/-- The seams of the standard marking of the four-holed sphere with curve `|z + 1| = 2`: in each
of its two pairs of pants, arcs in the closed lower half plane which join the lowest points. -/
def fusionSeams : Set (Set ℂ) :=
  {segment ℝ (-2 - Complex.I / 2) (-Complex.I / 2), segment ℝ (-2 - Complex.I / 2) fusionPoint,
    segment ℝ (-Complex.I / 2) fusionPoint,
    segment ℝ fusionPoint (1 - 2 * Complex.I) ∪
      segment ℝ (1 - 2 * Complex.I) (2 - Complex.I / 2),
    segment ℝ fusionPoint (-4 * Complex.I), segment ℝ (2 - Complex.I / 2) (-4 * Complex.I)}

end Planar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S}

namespace Marking

/-- A *twist move*: `M'` is the image of `M` under the left-handed Dehn twist about a curve of
`M` or about a curve parallel to a boundary circle of the surface.  This twist is the inverse of
the one which turns a boundary circle counterclockwise, so `M'` is where the move `T` of
Bakalov and Kirillov ends when it starts at `M`.  Read backwards the move is the right-handed
twist about the image curve, so the undirected graph does not depend on the hand.

See more: bakalov-kirillov-lego-teichmuller-game p.13
See more: bakalov-kirillov-lego-teichmuller-game p.17
Convention: on seam markings with no distinguished edge, the T-move M → t⁻¹(M) of pp.13, 17 as one edge given by its ends, not a path of Z, F and B moves: t turns a boundary circle counterclockwise, so is right-handed, t⁻¹ the left twist used here. The curve is a cut of M or parallel to the boundary (T_c, T_α). -/
def IsTwistMove (M M' : Marking X) : Prop :=
  ∃ (c : Set S) (h : homeoGroup X.orientation (∅ : Set S)),
    (c ∈ M.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d) ∧
      IsLeftDehnTwist X.orientation c (HomeoMod.mk h) ∧ IsImage (h : S ≃ₜ S) M M'

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A *braiding move*: `M'` is `b⁻¹(M)` for the half twist `b` of one pair of pants, which fixes
one boundary circle and exchanges the other two.  So `M` agrees with `M'` outside that pair of
pants, and in it a standard chart of `M'` followed by the half twist gives the seams of `M`.  The
triangle of standard seams stands for the graph of the standard trinion; `b` turns the two holes
counterclockwise about the middle and translates them, so their lowest points correspond.

See more: bakalov-kirillov-lego-teichmuller-game p.8
Convention: on seam markings, the seam triangle standing for m₀ with no distinguished edge (any of three, changed by Z); glued in. p.8's figure is lost: B is M → b⁻¹(M) of p.9, b the counterclockwise half twist translating holes (hand fixed by T, p.13); φ is a chart of M'. -/
def IsBraidingMove (M M' : Marking X) : Prop :=
  ∃ φ, M'.IsStandardChart φ ∧ M.curves = M'.curves ∧ M.points = M'.points ∧
    M.seams = (M'.seams \ seamsIn M'.seams (φ '' Planar.openHoledDisc 2 Planar.pantsHoles)) ∪
      (fun s => φ '' (Planar.halfTwist '' s)) '' Planar.standardSeams

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A *fusion move*, the A-move: for a curve `c` of `M` whose neighbouring pairs of pants form
a four-holed sphere, a chart of that sphere by the standard one carries the standard marking
with curve `|z + 1| = 2` to `M` there, and `M'` is `M` with this part replaced by the image of
the standard marking with curve `|z - 1| = 2`.  The four-holed sphere is a component of the
surface cut along the other curves.

See more: bakalov-kirillov-lego-teichmuller-game p.16
Convention: p.16's A-move, named fusion as in the theorem, not cut removal F; glued in, on seam markings with no distinguished edge: four-holed sphere with holes on the real axis, seams in the lower half, cut around the left or right two, exchanged by the mirror; piece circles may be glued in pairs. -/
def IsFusionMove (M M' : Marking X) : Prop :=
  ∃ c ∈ M.curves, ∃ φ : ℂ → S,
    IsPieceChart X (M.curves \ {c}) (M.points ∪ X.markedPoints) 4 Planar.fourHoles φ ∧
      φ '' Planar.fusionCurve = c ∧ φ Planar.fusionPoint ∈ M.points ∧
      seamsIn M.seams (φ '' Planar.openHoledDisc 4 Planar.fourHoles) =
        (fun s => φ '' s) '' Planar.fusionSeams ∧
      M'.curves = insert (φ '' (Planar.mirror '' Planar.fusionCurve)) (M.curves \ {c}) ∧
      M'.points = insert (φ (Planar.mirror Planar.fusionPoint)) (M.points \ c) ∧
      M'.seams = (M.seams \ seamsIn M.seams (φ '' Planar.openHoledDisc 4 Planar.fourHoles)) ∪
        (fun s => φ '' (Planar.mirror '' s)) '' Planar.fusionSeams

/-- An *S-move*: for a curve `c` of `M` with the same pair of pants on both sides, with `b` the
seam which joins the two sides of `c` and closes up to a simple closed curve through the point of
`c`, the map `s = L_c ∘ L_b ∘ L_c`, where `L` is the positive, that is left-handed, Dehn twist,
carries `M'` to `M`.  The closed seam crosses `c` once, in its distinguished point.

See more: bakalov-kirillov-lego-teichmuller-game p.14
Convention: on seam markings with no distinguished edge. p.14's figure is lost: ψ → s∘ψ is M → s⁻¹(M), s = L_c L_b L_c with L the left-handed twist, the hand fixed by T of p.13 and (ST)³ = S² of p.15. So s carries M' to M. Both holes of the chart lie over c, so the seam between their lowest points closes to b. -/
def IsSMove (M M' : Marking X) : Prop :=
  ∃ c ∈ M.curves, ∃ φ, M.IsStandardChart φ ∧
    (∀ a ∈ Planar.pantsHoles, φ '' Planar.holeCircle a = c) ∧
      ∃ tc tb h : homeoGroup X.orientation (∅ : Set S),
        IsLeftDehnTwist X.orientation c (HomeoMod.mk tc) ∧
        IsLeftDehnTwist X.orientation (φ '' Planar.longitude)
          (HomeoMod.mk tb) ∧
        HomeoMod.mk h = HomeoMod.mk (tc * tb * tc) ∧ IsImage (h : S ≃ₜ S) M' M

end Marking

omit [FiniteDimensional ℝ E] [T2Space S] in
variable (X) in
/-- The **standard markings up to isotopy**, the objects of the Lego–Teichmüller groupoid of
the e-surface in seam form: the isotopy classes of pants decompositions with seams which have a
standard representative, one whose seams in every pair of pants are a triangle coming from the
standard sphere with three holes.  So no cylinders, discs or spheres occur as pieces, which is
the case of the Lego–Teichmüller theorems.

See more: bakalov-kirillov-lego-teichmuller-game p.16
See more: bakalov-kirillov-lego-teichmuller-game p.6
Convention: maximal markings of p.16, not all M(Σ) of p.6, in the standard setting 2g−2+n > 0 with no inessential cut: all pieces trinions; in the standard form of pants with seams, three per piece pulled back from the standard trinion for ψ⁻¹(m₀), which forgets the marked edge: markings modulo Z. -/
def StandardMarkingClass : Type _ :=
  {a : MarkingClass X // ∃ M : Marking X, M.toClass = a ∧ M.IsStandard}

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The marking class underlying a standard one. -/
def StandardMarkingClass.toMarkingClass (a : StandardMarkingClass X) : MarkingClass X :=
  a.1

variable (X) in
/-- The **graph of elementary moves** of an e-surface, which generates its Lego–Teichmüller
groupoid: the vertices are the standard markings up to isotopy fixing the boundary pointwise,
and two different vertices are joined when some twist, braiding, fusion or S-move leads from a
marking in one of the classes to a marking in the other, in either direction.  Other seams than
those carried from the standard trinion are not connected by the moves.  Only the one-skeleton
of the source's complex is recorded: its two-cells, the relations, do not affect which markings
are connected, and a move and its inverse give one edge.

See more: bakalov-kirillov-lego-teichmuller-game p.17
See more: bakalov-kirillov-lego-teichmuller-game p.16
Convention: p.16's maximal 1-skeleton modulo Z, no 2-cells (connectedness ignores them), undirected: seam markings forget the marked edge, so Z is a loop, dropped; pieces are trinions, so no F; the twist T_c (p.17; a path of Z, F, B there) is one edge; A is fusion; B, S as there. -/
def legoGraph : SimpleGraph (StandardMarkingClass X) :=
  SimpleGraph.fromRel fun a b => ∃ M M' : Marking X, M.toClass = a.1 ∧ M'.toClass = b.1 ∧
    (M.IsTwistMove M' ∨ M.IsBraidingMove M' ∨ M.IsFusionMove M' ∨ M.IsSMove M')

end Surface
