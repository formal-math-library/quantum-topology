/-
Markings of surfaces by cuts and graphs with distinguished edges, after Bakalov and Kirillov.
-/
import Canon.Surface.Basic
import Canon.Surface.Curve
import Canon.Surface.GraphMarking.Triangle
import Canon.Surface.MappingClassGroup
import Canon.Surface.PieceChart
import Canon.Topology.IsotopyClasses

/-!
# Markings by graphs

A marking of a surface with a marked point on each boundary circle consists of finitely many
disjoint cuts, which leave pieces of genus zero, and of a graph that looks in each piece like a
fixed graph on a standard sphere with holes.  Bakalov and Kirillov fix the star with one leg to
each boundary circle and mark its first leg.  A triangle through the three marked points of a pair
of pants, `FurtherTheory.IsPantsTriangle`, is another choice.  So the graphs on the standard spheres
are a parameter, with the stars as its default.

## Main definitions

* `FurtherTheory.Marking X`: the markings of Bakalov and Kirillov.
* `FurtherTheory.Marking X 𝒢`: markings which look in each piece like a graph of the family `𝒢`.
* `FurtherTheory.MarkingClass X 𝒢`: markings up to isotopy.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar

noncomputable section

namespace FurtherTheory

/-- A family of graphs on spheres with holes, drawn in the plane.  `𝒢 R a G D` says that the
family has the graph with the set of edges `G`, and `D` as the set of distinguished edges, on the
disc of radius `R` with holes of radius `1/2` about the points of `a`. -/
abbrev GraphFamily : Type :=
  ℝ → Finset ℂ → Set (Set ℂ) → Set (Set ℂ) → Prop

/-- The *standard markings without cuts* of the standard spheres with at least one hole.  The
first boundary circle of the sphere is the outer one, the holes lie on the real axis, and the
lowest points are marked.  The graph is a star: segments from a vertex in the lower half plane,
below the holes, to the marked points.  Its edge to the first boundary circle is distinguished. -/
def IsStandardGraph : GraphFamily := fun R a G D =>
  (∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) ∧ (a : Set ℂ).Pairwise (fun z w => 1 < dist z w) ∧
    ∃ v : ℂ, ‖v‖ < R ∧ v.im < -1 / 2 ∧ G = segment ℝ v '' vertices R a ∧
      D = {segment ℝ v (-R * Complex.I)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A **marking** `(C, m)` of an e-surface.  Here `C` is a cut system: finitely many disjoint
simple closed curves in the interior, with a marked point on each, which leave pieces of genus
zero.  And `m` is a graph with some distinguished edges.  In every piece it is the standard
marking without cuts: an orientation-preserving chart from a standard sphere with holes, which
sends marked points to marked points, carries the standard graph and its distinguished edge to the
edges of `m` there.  A piece which is a closed sphere has no edge.

The family `𝒢` of the standard graphs is a parameter.  By default it consists of the stars with a
distinguished edge to the first boundary circle, `FurtherTheory.IsStandardGraph`.

See more: bakalov-kirillov-lego-teichmuller-game p.6
See more: bakalov-kirillov-lego-teichmuller-game p.5
Convention: the source's markings are `Marking X`, where 𝒢 is its m₀; other families 𝒢 give variants. S_{0,n} is drawn with its first circle outside, which p.4 allows; each cut has a marked point, as p.5 allows, and ends the edges there; curves need not be smooth. Up to isotopy: MarkingClass. -/
@[ext]
structure Marking (X : ESurface I S) (𝒢 : GraphFamily := IsStandardGraph) where
  /-- The cuts. -/
  curves : Set (Set S)
  /-- The marked points of the cuts. -/
  points : Set S
  /-- The edges of the graph. -/
  edges : Set (Set S)
  /-- The distinguished edges. -/
  distinguished : Set (Set S)
  /-- There are finitely many cuts. -/
  finite_curves : curves.Finite
  /-- The cuts are simple closed curves. -/
  isSimpleClosedCurve : ∀ c ∈ curves, IsSimpleClosedCurve c
  /-- The cuts are disjoint. -/
  pairwise_disjoint : curves.Pairwise Disjoint
  /-- The cuts lie in the interior. -/
  disjoint_boundary : ∀ c ∈ curves, Disjoint c (I.boundary S)
  /-- The marked points lie on the cuts. -/
  points_subset : points ⊆ ⋃₀ curves
  /-- Each cut has exactly one marked point. -/
  existsUnique_point : ∀ c ∈ curves, ∃! p, p ∈ points ∧ p ∈ c
  /-- Distinguished edges are edges. -/
  distinguished_subset : distinguished ⊆ edges
  /-- Every edge enters a piece. -/
  edge_meets : ∀ A ∈ edges, (A ∩ (I.boundary S ∪ ⋃₀ curves)ᶜ).Nonempty
  /-- Every piece is a standard sphere with holes and carries its standard graph, or it is a
  closed sphere and carries no edge.  So every piece has genus zero. -/
  exists_chart : ∀ x ∈ (I.boundary S ∪ ⋃₀ curves)ᶜ,
    (∃ R a G D, ∃ φ : ℂ → S, 𝒢 R a G D ∧
      IsPieceChart X curves (points ∪ X.markedPoints) R a φ ∧ x ∈ φ '' openHoledDisc R a ∧
      seamsIn edges (φ '' openHoledDisc R a) = (fun s => φ '' s) '' G ∧
      seamsIn distinguished (φ '' openHoledDisc R a) = (fun s => φ '' s) '' D) ∨
    IsOfType (connectedComponentIn (I.boundary S ∪ ⋃₀ curves)ᶜ x) 0 0 0 ∧
      seamsIn edges (connectedComponentIn (I.boundary S ∪ ⋃₀ curves)ᶜ x) = ∅

namespace Marking

variable {X : ESurface I S} {𝒢 : GraphFamily}

/-- The marking `M'` is the image of `M` under `h`. -/
def IsImage (h : S ≃ₜ S) (M M' : Marking X 𝒢) : Prop :=
  M'.curves = (fun c => h '' c) '' M.curves ∧ M'.points = h '' M.points ∧
    M'.edges = (fun A => h '' A) '' M.edges ∧
    M'.distinguished = (fun A => h '' A) '' M.distinguished

/-- Every marking is its image under the identity. -/
theorem isImage_one (M : Marking X 𝒢) : IsImage 1 M M := by
  simp [IsImage, Homeomorph.one_def]

/-- The inverse homeomorphism carries the image back. -/
theorem IsImage.symm {h : S ≃ₜ S} {M M' : Marking X 𝒢} (hh : IsImage h M M') :
    IsImage h⁻¹ M' M := by
  obtain ⟨hc, hp, he, hd⟩ := hh
  simp [IsImage, hc, hp, he, hd, image_image, Homeomorph.inv_def]

/-- Images compose. -/
theorem IsImage.trans {h k : S ≃ₜ S} {M M' M'' : Marking X 𝒢} (hh : IsImage h M M')
    (hk : IsImage k M' M'') : IsImage (k * h) M M'' := by
  obtain ⟨hc, hp, he, hd⟩ := hh
  obtain ⟨kc, kp, ke, kd⟩ := hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kc, hc, image_image]
    exact image_congr fun c _ => image_image k h c
  · rw [kp, hp, image_image]
    rfl
  · rw [ke, he, image_image]
    exact image_congr fun A _ => image_image k h A
  · rw [kd, hd, image_image]
    exact image_congr fun A _ => image_image k h A

variable (X 𝒢) in
/-- Two markings are isotopic when an isotopy of the surface that fixes the boundary pointwise
carries one onto the other.  This is an equivalence relation. -/
instance setoid : Setoid (Marking X 𝒢) where
  r M M' := ∃ h : Homeomorph.fixing (I.boundary S),
    h ∈ Homeomorph.isotopicToOne (Homeomorph.fixing (I.boundary S)) ∧ IsImage (h : S ≃ₜ S) M M'
  iseqv :=
    { refl := fun M => ⟨1, one_mem _, isImage_one M⟩
      symm := fun ⟨h, hh, hM⟩ => ⟨h⁻¹, inv_mem hh, hM.symm⟩
      trans := fun ⟨h, hh, hM⟩ ⟨k, hk, hN⟩ => ⟨k * h, mul_mem hk hh, hM.trans hN⟩ }

end Marking

/-- The set `M(Σ)` of all **markings up to isotopy** of an e-surface: two markings are identified
when an isotopy of the surface that fixes the boundary pointwise carries the cuts, their marked
points, the edges and the distinguished edges of the one to those of the other.

See more: bakalov-kirillov-lego-teichmuller-game p.6
Convention: isotopies fix the boundary pointwise, which gives the same classes as fixing the marked points; the family 𝒢 of standard graphs is that of `Marking`, by default the source's. -/
def MarkingClass (X : ESurface I S) (𝒢 : GraphFamily := IsStandardGraph) : Type _ :=
  Quotient (Marking.setoid X 𝒢)

end FurtherTheory
