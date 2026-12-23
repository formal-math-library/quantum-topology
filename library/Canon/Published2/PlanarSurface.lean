/-
The disc and the annulus with marked points, and the pair of pants.
-/
import Canon.Skein.GeneralizedMarkedSurface
import Canon.TopologicalFour.Immersion.ClosedDisc
import Canon.Lemmas.Surface.AnnulusModel
import Canon.Lemmas.Surface.PantsSurface

/-!
# Three planar surfaces with marked points

The simplest surfaces with marked points are domains of the plane bounded by one, two or three
circles, with the orientation of the plane.

## Main definitions

* `Published2.PlanarSurface.markedDisc M`: the closed unit disc with a finite set `M` of marked
  points; with `m` points on the boundary it is the `m`-gon.
* `Published2.PlanarSurface.markedAnnulus`: the annulus with two opposite marked points on its outer
  boundary circle.
* `Published2.PlanarSurface.pairOfPants`: the pair of pants with a marked point on each of its three
  boundary circles.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace Published2.PlanarSurface

/-- The **disc with marked points**: the closed unit disc of the plane, with the orientation of the
plane, and a finite set `M` of marked points, on the boundary or inside.  With `m` marked points on
the unit circle and none inside it is the `m`-gon, with one more marked point inside it is the
once-punctured `m`-gon.

See more: fomin-shapiro-thurston-triangulated-surfaces p.5 -/
def markedDisc (M : Finset TopologicalFour.ClosedDisc) :
    Skein.GeneralizedMarkedSurface TopologicalFour.ClosedDisc where
  orientation := TopologicalFour.ClosedDisc.orientation
  marked := M
  compactSpace := inferInstance
  connectedSpace := by
    have h : TopologicalFour.unitCircleDomain.carrier = Metric.closedBall 0 1 := by
      ext z
      rw [TopologicalFour.mem_carrier_unitCircleDomain, mem_closedBall_zero_iff]
    exact isConnected_iff_connectedSpace.1
      (h ▸ (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)

/-- The **annulus with two marked points on one boundary circle**: the annulus `1 ≤ |z| ≤ 2` of the
plane, with the orientation of the plane, and the two opposite points `2` and `-2` of its outer
boundary circle as marked points.  The inner boundary circle has no marked point.

See more: le-roots-of-unity p.8
See more: le-roots-of-unity p.4
Convention: the two marked points, which the source puts anywhere on the outer circle, are `2` and `-2`. -/
def markedAnnulus : Skein.GeneralizedMarkedSurface AnnulusModel.Annulus where
  orientation := AnnulusModel.annulus.orientation
  marked := {⟨2, AnnulusModel.mem_carrier.2 (by simp)⟩, ⟨-2, AnnulusModel.mem_carrier.2 (by simp)⟩}
  compactSpace := AnnulusModel.annulus.compactSpace (by simp [AnnulusModel.annulus])
  connectedSpace := by
    have h : AnnulusModel.annulus.carrier =
        (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Icc 1 2 ×ˢ univ) := by
      ext z
      rw [AnnulusModel.mem_carrier]
      constructor
      · intro hz
        exact ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
        simpa [abs_of_pos (zero_lt_one.trans_le hr.1)] using hr
    refine isConnected_iff_connectedSpace.1 (h ▸ ?_)
    exact ((isConnected_Icc one_le_two).prod isConnected_univ).image _ (by fun_prop)

/-- The **pair of pants**: the closed disc of radius `2` about `0` without the open discs of radius
`1/2` about `-1` and `1`, a compact surface of genus zero with three boundary circles, with the
orientation of the plane and the lowest point of each boundary circle as its marked point.

See more: bakalov-kirillov-lego-teichmuller-game p.4
Convention: a sphere with three open discs removed, as the source takes it; one of the discs is the outside of the circle of radius `2`, and the marked points lie in the lower half-plane. -/
def pairOfPants : ESurface (𝓡∂ 2) PantsModel.Pants where
  orientation := PantsModel.pants.orientation
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := PantsModel.pants.compactSpace (by simp [PantsModel.pants])
  markedPoints := {p | (p : ℂ) ∈ Planar.vertices 2 Planar.pantsHoles}
  markedPoints_subset p hp := by
    rw [PantsModel.boundary_eq]
    exact PantsModel.vertices_subset hp
  existsUnique_markedPoint := PantsModel.existsUnique_vertex

end Published2.PlanarSurface
