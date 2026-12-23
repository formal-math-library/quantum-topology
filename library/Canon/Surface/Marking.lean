/-
Markings of surfaces by pants decompositions and seams, after Bakalov and Kirillov.
-/
import Canon.Surface.PieceChart
import Canon.Surface.Curve
import Canon.Topology.IsotopyClasses
import Canon.Surface.MappingClassGroup

/-!
# Markings of surfaces

A marking of a surface with a marked point on each boundary circle consists of finitely many
disjoint curves which cut the surface into pairs of pants, a point on each curve, and in each
pair of pants three arcs, the seams, which join the three chosen points of its boundary circles
pairwise.  Markings are considered up to isotopy fixing the boundary pointwise.

A pair of pants is described by a chart from the standard pair of pants in the plane, see
`Canon/Surface/PieceChart.lean`.

## Main definitions

* `Surface.Marking X`: the markings; `Surface.Marking.IsStandard`: those whose seams are in each
  pair of pants the standard ones.
* `Surface.MarkingClass X`: markings up to isotopy.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A **marking** `(C, G)` of an e-surface: a finite set `C` of disjoint simple closed curves in
the interior of the surface which cut it into pairs of pants, one point on each of these curves,
and a seam graph `G`.  The vertices of `G` are the chosen points and the marked points of the
boundary, and its edges, the seams, are arcs: those inside each pair of pants are three arcs
which meet only at their ends and join the distinguished points of its three boundary circles
pairwise.  No further condition is put on the three arcs.  This is the seam form of a maximal
marking `(C, m)` in which every piece is a trinion: the source draws in each trinion a tripod with
one distinguished edge, and three seams joining the free ends do not record that edge.  Cut
systems with cylinders, discs or spheres as pieces are not markings here.  Markings are not yet
identified up to isotopy here; that is `Surface.MarkingClass`.

See more: bakalov-kirillov-lego-teichmuller-game p.16
See more: bakalov-kirillov-lego-teichmuller-game p.6
Convention: a generalisation of p.16's maximal markings in seam form, all pieces trinions (2g-2+n > 0): three seams stand for the tripod and record no distinguished edge. The law m = ψ⁻¹(m₀) is IsStandard, under which these are maximal markings up to Z-moves; other seam triangles are allowed too. -/
@[ext]
structure Marking (X : ESurface I S) where
  /-- The curves. -/
  curves : Set (Set S)
  /-- The chosen points of the curves. -/
  points : Set S
  /-- The seams. -/
  seams : Set (Set S)
  /-- There are finitely many curves. -/
  finite_curves : curves.Finite
  /-- The curves are simple closed curves. -/
  isSimpleClosedCurve : ∀ c ∈ curves, IsSimpleClosedCurve c
  /-- The curves are disjoint. -/
  pairwise_disjoint : curves.Pairwise Disjoint
  /-- The curves lie in the interior. -/
  disjoint_boundary : ∀ c ∈ curves, Disjoint c (I.boundary S)
  /-- The points lie on the curves. -/
  points_subset : points ⊆ ⋃₀ curves
  /-- Each curve has exactly one point. -/
  existsUnique_point : ∀ c ∈ curves, ∃! p, p ∈ points ∧ p ∈ c
  /-- Every component of the surface cut along the curves is a pair of pants with three seams. -/
  exists_pants : ∀ x ∈ (I.boundary S ∪ ⋃₀ curves)ᶜ, ∃ (φ : ℂ → S) (T : Set (Set ℂ)),
    IsPieceChart X curves (points ∪ X.markedPoints) 2 Planar.pantsHoles φ ∧
      x ∈ φ '' Planar.openHoledDisc 2 Planar.pantsHoles ∧ Planar.IsPantsSeams T ∧
      seamsIn seams (φ '' Planar.openHoledDisc 2 Planar.pantsHoles) = (fun s => φ '' s) '' T
  /-- Every seam lies in a pair of pants. -/
  seam_meets : ∀ A ∈ seams, (A ∩ (I.boundary S ∪ ⋃₀ curves)ᶜ).Nonempty

namespace Marking

variable {X : ESurface I S}

/-- The map `φ` is a chart of a pair of pants of `M` in which the seams of `M` are the
standard ones. -/
def IsStandardChart (M : Marking X) (φ : ℂ → S) : Prop :=
  IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 Planar.pantsHoles φ ∧
    seamsIn M.seams (φ '' Planar.openHoledDisc 2 Planar.pantsHoles) =
      (fun s => φ '' s) '' Planar.standardSeams

/-- The marking `M` is *standard*: each of its pairs of pants carries a marking without cuts, the
preimage of the standard marking of the standard sphere with three holes.  In seam form: some
orientation-preserving chart carries the three standard seams, which bound a triangle containing
no boundary circle, onto the seams of `M`.  The tripod of the source lies in that triangle.

See more: bakalov-kirillov-lego-teichmuller-game p.6
See more: bakalov-kirillov-lego-teichmuller-game p.16
Convention: a property of seam systems, which record no distinguished edge: being ψ⁻¹(m₀) on every component, ψ onto the standard trinion (n = 3, the only case for such maximal markings). The triangle of seams stands for the tripod in it and fixes ψ up to cyclic renumbering, that is up to Z-moves. -/
def IsStandard (M : Marking X) : Prop :=
  ∀ x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ, ∃ φ, M.IsStandardChart φ ∧
    x ∈ φ '' Planar.openHoledDisc 2 Planar.pantsHoles

/-- The marking `M'` is the image of `M` under `h`. -/
def IsImage (h : S ≃ₜ S) (M M' : Marking X) : Prop :=
  M'.curves = (fun c => h '' c) '' M.curves ∧ M'.points = h '' M.points ∧
    M'.seams = (fun A => h '' A) '' M.seams

/-- Every marking is its image under the identity. -/
theorem isImage_one (M : Marking X) : IsImage 1 M M := by
  simp [IsImage, Homeomorph.one_def]

/-- The inverse homeomorphism carries the image back. -/
theorem IsImage.symm {h : S ≃ₜ S} {M M' : Marking X} (hh : IsImage h M M') :
    IsImage h⁻¹ M' M := by
  obtain ⟨hc, hp, hs⟩ := hh
  simp [IsImage, hc, hp, hs, image_image, Homeomorph.inv_def]

/-- Images compose. -/
theorem IsImage.trans {h k : S ≃ₜ S} {M M' M'' : Marking X} (hh : IsImage h M M')
    (hk : IsImage k M' M'') : IsImage (k * h) M M'' := by
  obtain ⟨hc, hp, hs⟩ := hh
  obtain ⟨kc, kp, ks⟩ := hk
  refine ⟨?_, ?_, ?_⟩
  · rw [kc, hc, image_image]
    exact image_congr fun c _ => image_image k h c
  · rw [kp, hp, image_image]
    rfl
  · rw [ks, hs, image_image]
    exact image_congr fun A _ => image_image k h A

/-- Two markings are isotopic: an isotopy of the surface fixing the boundary pointwise carries
one onto the other. -/
def Isotopic (M M' : Marking X) : Prop :=
  ∃ h : Homeomorph.fixing (I.boundary S),
    h ∈ Homeomorph.isotopicToOne (Homeomorph.fixing (I.boundary S)) ∧ IsImage (h : S ≃ₜ S) M M'

variable (X) in
/-- Isotopy is an equivalence relation on markings. -/
instance setoid : Setoid (Marking X) where
  r := Isotopic
  iseqv :=
    { refl := fun M => ⟨1, one_mem _, isImage_one M⟩
      symm := fun ⟨h, hh, hM⟩ => ⟨h⁻¹, inv_mem hh, hM.symm⟩
      trans := fun ⟨h, hh, hM⟩ ⟨k, hk, hN⟩ => ⟨k * h, mul_mem hk hh, hM.trans hN⟩ }

end Marking

/-- The **markings up to isotopy** of an e-surface, a marking being a decomposition into pairs of
pants with a point on each curve and three seams in each pair of pants: two markings are
identified when an isotopy of the surface that fixes the boundary pointwise carries the curves,
their points and the seams of one onto those of the other.

See more: bakalov-kirillov-lego-teichmuller-game p.16
See more: bakalov-kirillov-lego-teichmuller-game p.6
Convention: a generalisation of p.16's maximal markings up to isotopy, each boundary point fixed: seam form records no distinguished edge, so Z-moves become identities, and seam triangles off the standard one occur too; StandardMarkingClass gives the maximal markings up to Z-moves back. -/
def MarkingClass (X : ESurface I S) : Type _ :=
  Quotient (Marking.setoid X)

/-- The class of a marking: its image among the markings up to isotopy.

See more: standard textbooks -/
def Marking.toClass {X : ESurface I S} (M : Marking X) : MarkingClass X :=
  Quotient.mk (Marking.setoid X) M

end Surface
