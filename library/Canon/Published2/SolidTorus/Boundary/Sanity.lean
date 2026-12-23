/-
Tests for the boundary torus of the solid torus, its longitudes and its meridians.
-/
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Published2.Slope
import Canon.Published2.SolidTori.Meridian
import Canon.Published2.SolidTorus.Boundary
import Canon.Topology.TorusMeridianLongitude

/-!
# Tests for the boundary torus of the solid torus

* The map `boundaryMap` is a closed embedding onto the boundary of the solid torus as a
  three-dimensional manifold, and the boundary torus of every tube of a knot is read through it.
* A meridian is not null-homotopic on the boundary torus, but it bounds a disc in the solid torus.
* A longitude is not null-homotopic in the solid torus: it is homotopic to the core circle.
* A longitude and a meridian meet in exactly one point; through `(1, 1)` they are the two curves
  `torusMeridianLongitude` of the standard torus and the slopes of `Manifold3.IsDehnSurgeryAlong`.
-/

namespace Published2.SolidTorus.BoundarySanity

open Metric Set Topology

/-! ### The boundary torus -/

/-- The boundary torus is the boundary of the solid torus, as a manifold of dimension three. -/
theorem range_boundaryMap :
    range boundaryMap = TopManifold.boundary 3 (Circle × closedBall (0 : ℂ) 1) := by
  rw [← TopManifold.preimage_boundary (Homeomorph.prodComm Circle (closedBall (0 : ℂ) 1)),
    TopManifold.boundary_solidTorus]
  ext ⟨z, w⟩
  constructor
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact Circle.norm_coe p.2
  · exact fun hw => ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), rfl⟩

/-- The boundary torus is embedded. -/
theorem isClosedEmbedding_boundaryMap : IsClosedEmbedding boundaryMap :=
  boundaryMap.continuous.isClosedEmbedding fun p q h =>
    Prod.ext (show (boundaryMap p).1 = (boundaryMap q).1 from congrArg Prod.fst h)
      (Circle.ext (show ((boundaryMap p).2 : ℂ) = (boundaryMap q).2 from
        congrArg (fun r => (r.2 : ℂ)) h))

/-- The core circle does not meet the boundary torus. -/
theorem core_notMem (z : Circle) :
    ((z, ⟨0, by simp⟩) : Circle × closedBall (0 : ℂ) 1) ∉ range boundaryMap := by
  rintro ⟨p, hp⟩
  exact Circle.coe_ne_zero p.2 (congrArg (fun q => (q.2 : ℂ)) hp)

/-- The boundary torus of a tube of a knot is the image of the boundary torus of the solid
torus. -/
theorem boundaryTorus_eq {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (h : Knot.IsTube K ν) (p : Circle × Circle) :
    (h.boundaryTorus p : M) = ν (boundaryMap p) :=
  rfl

/-! ### Meridians -/

/-- A meridian bounds a disc in the solid torus. -/
theorem exists_disc_meridian (z : Circle) : ∃ d : C(closedBall (0 : ℂ) 1,
    Circle × closedBall (0 : ℂ) 1), IsEmbedding d ∧ (∀ w, (d w).1 = z) ∧
      ∀ u, d (Circle.toClosedBall u) = boundaryMap (meridian z u) :=
  ⟨⟨fun w => (z, w), by fun_prop⟩, isEmbedding_prodMkRight z, fun _ => rfl, fun _ => rfl⟩

/-- So a meridian is null-homotopic in the solid torus. -/
theorem nullhomotopic_meridian (z : Circle) : (boundaryMap.comp (meridian z)).Nullhomotopic := by
  obtain ⟨d, -, -, hd⟩ := exists_disc_meridian z
  have := Circle.nullhomotopic_of_extends_closedBall d
  rwa [show d.comp Circle.toClosedBall = boundaryMap.comp (meridian z) from ContinuousMap.ext hd]
    at this

/-- A meridian is not null-homotopic on the boundary torus. -/
theorem not_nullhomotopic_meridian (z : Circle) : ¬ (meridian z).Nullhomotopic := fun h =>
  Circle.not_nullhomotopic_id (h.comp_right ContinuousMap.snd)

/-! ### Longitudes -/

/-- A longitude is homotopic in the solid torus to the core circle. -/
theorem homotopic_longitude (u : Circle) : (boundaryMap.comp (longitude u)).Homotopic
    ⟨fun z => (z, ⟨0, by simp⟩), by fun_prop⟩ := by
  have hn (t : unitInterval) : ‖((unitInterval.symm t : ℝ) : ℂ) * u‖ ≤ 1 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (unitInterval.nonneg _)]
    exact unitInterval.le_one _
  exact ⟨{
    toFun p := (p.2, ⟨((unitInterval.symm p.1 : ℝ) : ℂ) * u, mem_closedBall_zero_iff.2 (hn p.1)⟩)
    continuous_toFun := by fun_prop
    map_zero_left z := Prod.ext rfl (Subtype.ext (by
      simp [boundaryMap, Knot.torusInclusion, longitude]))
    map_one_left z := Prod.ext rfl (Subtype.ext (by simp)) }⟩

/-- A longitude is not null-homotopic in the solid torus. -/
theorem not_nullhomotopic_longitude (u : Circle) :
    ¬ (boundaryMap.comp (longitude u)).Nullhomotopic := fun h =>
  Circle.not_nullhomotopic_id (h.comp_right ContinuousMap.fst)

/-- A longitude and a meridian meet in exactly one point. -/
theorem range_longitude_inter_range_meridian (z u : Circle) :
    range (longitude u) ∩ range (meridian z) = {(z, u)} := by
  ext p
  constructor
  · rintro ⟨⟨a, rfl⟩, b, hb⟩
    exact Prod.ext (congrArg Prod.fst hb).symm rfl
  · rintro rfl
    exact ⟨⟨z, rfl⟩, u, rfl⟩

/-! ### The neighbouring notions -/

/-- The longitude and the meridian through `(1, 1)` are the two coordinate curves of the standard
torus.  The standard torus has its meridian first, as the boundary of `D² × S¹`; on the boundary of
`S¹ × D²` the first curve is the longitude. -/
theorem torusMeridianLongitude_eq : torusMeridianLongitude = (longitude 1, meridian 1) :=
  rfl

/-- The meridian over `1` is the meridian of the solid torus `D² × S¹`, the factors exchanged. -/
theorem solidTorusMeridian_eq (u : Circle) :
    Manifold3.solidTorusMeridian u = (boundaryMap (meridian 1 u)).swap :=
  rfl

/-- The meridian slope of the solid torus `D² × S¹` is the slope of the meridian over `1`, the
factors exchanged. -/
theorem slopeMeridian_eq (h : Surface.IsEssentialCurve (range fun u => (meridian 1 u).swap)) :
    Slope.meridian = Slope.ofCurve _ h :=
  rfl

/-- The slope `1 / 0` is the meridian, and the slope `0 / 1` is the longitude. -/
theorem slope_eq (u : Circle) :
    Manifold3.IsDehnSurgeryAlong.slope 1 0 u = boundaryMap (meridian 1 u) ∧
      Manifold3.IsDehnSurgeryAlong.slope 0 1 u = boundaryMap (longitude 1 u) := by
  constructor <;> refine Prod.ext ?_ (Subtype.ext ?_) <;>
    simp [Manifold3.IsDehnSurgeryAlong.slope, boundaryMap, Knot.torusInclusion, meridian, longitude]

/-- The meridian of a member of a family of disjoint solid tori is the image of the meridian of
the solid torus. -/
theorem meridian_eq {X ι : Type*} [TopologicalSpace X] {ν : ι → Circle × closedBall (0 : ℂ) 1 → X}
    (h : SolidTori.IsDisjointFamily ν) (i : ι) (z u : Circle) :
    (SolidTori.meridian h i z u : X) = ν i (boundaryMap (meridian z u)) :=
  rfl

end Published2.SolidTorus.BoundarySanity
