/-
The closed disc without two interior points: a surface with boundary whose fundamental group is
not commutative.
-/
import Canon.Lemmas.Surface.PointPush.ClosedSurface
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# The closed disc without two points

The closed unit disc, read in the complex plane as the closed disc of radius `1` about `1/2`,
contains the points `0` and `1` in its interior.  Without them it is a surface with one boundary
circle and two punctures, an open subset of the closed disc, and it lies in the plane without
`0` and `1`.  The two loops of the plane around `0` and around `1` run inside it, so their
classes do not commute there either.

## Main statements

* `Surface.PointPush.twicePuncturedDisc`: the closed disc without the two points, as an open
  subset of `Manifold.ClosedBall 2`; `Surface.PointPush.discBase` is its centre, an interior
  point (`Surface.PointPush.isInteriorPoint_discBase`).
* `Surface.PointPush.discLoopZero`, `Surface.PointPush.discLoopOne`: the loops at the centre
  around the two punctures.
* `Surface.PointPush.not_commute_discLoop`: their classes do not commute, so
  `Surface.PointPush.fromPath_discLoopZero_notMem_center`: the class of the first is not central.
* `Surface.PointPush.not_commute_commutator_discLoop`: the commutator of the two classes does
  not commute with the first, so it is not central either.
-/

open scoped Manifold ContDiff

namespace Surface.PointPush

open Manifold

/-- The coordinate on the closed unit disc that reads it as the closed disc of radius `1` about
the point `1/2` of the complex plane. -/
noncomputable def discCoord (x : ClosedBall 2) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm x.val + 1 / 2

/-- The coordinate on the closed disc is continuous. -/
theorem continuous_discCoord : Continuous discCoord :=
  (Complex.orthonormalBasisOneI.repr.symm.continuous.comp ClosedBall.continuous_val).add
    continuous_const

/-- The point of the closed disc with a given coordinate at distance at most `1` from `1/2`. -/
noncomputable def discPoint (z : ℂ) (hz : ‖z - 1 / 2‖ ≤ 1) : ClosedBall 2 :=
  ClosedBall.mk (Complex.orthonormalBasisOneI.repr (z - 1 / 2)) (by
    rw [LinearIsometryEquiv.norm_map]
    exact hz)

/-- The point with coordinate `z` has coordinate `z`. -/
theorem discCoord_discPoint (z : ℂ) (hz : ‖z - 1 / 2‖ ≤ 1) : discCoord (discPoint z hz) = z := by
  unfold discCoord discPoint
  rw [ClosedBall.val_mk, LinearIsometryEquiv.symm_apply_apply, sub_add_cancel]

/-- Equal coordinates give equal points. -/
theorem discPoint_congr {z w : ℂ} (h : z = w) (hz : ‖z - 1 / 2‖ ≤ 1) (hw : ‖w - 1 / 2‖ ≤ 1) :
    discPoint z hz = discPoint w hw := by
  subst h
  rfl

/-- The point `1/2` is at distance at most `1` from itself. -/
theorem norm_half_sub_half_le : ‖(1 / 2 : ℂ) - 1 / 2‖ ≤ 1 := by
  rw [sub_self, norm_zero]
  exact zero_le_one

/-- The closed disc without its points of coordinates `0` and `1`: a surface with one boundary
circle and two punctures. -/
def twicePuncturedDisc : TopologicalSpace.Opens (ClosedBall 2) :=
  ⟨discCoord ⁻¹' (twicePuncturedPlane : Set ℂ),
    twicePuncturedPlane.isOpen.preimage continuous_discCoord⟩

/-- The inclusion of the closed disc without two points in the plane without two points. -/
noncomputable def discToPants : C(↥twicePuncturedDisc, ↥twicePuncturedPlane) where
  toFun x := ⟨discCoord x.1, x.2⟩
  continuous_toFun := (continuous_discCoord.comp continuous_subtype_val).subtype_mk _

/-- The centre of the closed disc, a point of the closed disc without two points. -/
noncomputable def discBase : ↥twicePuncturedDisc :=
  ⟨discPoint (1 / 2) norm_half_sub_half_le, by
    show discCoord (discPoint (1 / 2) norm_half_sub_half_le) ∈ twicePuncturedPlane
    rw [discCoord_discPoint]
    exact pantsBase.2⟩

/-- The inclusion sends the centre of the disc to the point `1/2` of the plane. -/
theorem discToPants_discBase : discToPants discBase = pantsBase :=
  Subtype.ext (discCoord_discPoint (1 / 2) norm_half_sub_half_le)

/-- The centre is an interior point of the closed disc without two points. -/
theorem isInteriorPoint_discBase : (𝓡∂ 2).IsInteriorPoint discBase := by
  rw [ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val, ClosedBall.isInteriorPoint_iff]
  show ‖(discPoint (1 / 2) norm_half_sub_half_le).val‖ < 1
  unfold discPoint
  rw [ClosedBall.val_mk, LinearIsometryEquiv.norm_map, sub_self, norm_zero]
  exact one_pos

/-- A loop at `1/2` in the plane without `0` and `1` that stays within distance `1` of `1/2`, as
a loop at the centre of the closed disc without two points. -/
noncomputable def discLoop (p : Path pantsBase pantsBase) (hp : ∀ t, ‖(p t : ℂ) - 1 / 2‖ ≤ 1) :
    Path discBase discBase where
  toFun t := ⟨discPoint (p t : ℂ) (hp t), by
    show discCoord (discPoint (p t : ℂ) (hp t)) ∈ twicePuncturedPlane
    rw [discCoord_discPoint]
    exact (p t).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ClosedBall.isEmbedding_val.continuous_iff.2 ?_) _
    exact Complex.orthonormalBasisOneI.repr.continuous.comp
      ((continuous_subtype_val.comp p.continuous).sub continuous_const)
  source' :=
    Subtype.ext (discPoint_congr (by rw [p.source]; rfl) (hp 0) norm_half_sub_half_le)
  target' :=
    Subtype.ext (discPoint_congr (by rw [p.target]; rfl) (hp 1) norm_half_sub_half_le)

/-- The inclusion sends the loop of the disc back to the loop of the plane. -/
theorem discToPants_discLoop (p : Path pantsBase pantsBase) (hp : ∀ t, ‖(p t : ℂ) - 1 / 2‖ ≤ 1)
    (t : unitInterval) : discToPants (discLoop p hp t) = p t :=
  Subtype.ext (discCoord_discPoint (p t : ℂ) (hp t))

/-- The homomorphism of fundamental groups induced by the inclusion sends the class of the loop
of the disc to the class of the loop of the plane. -/
theorem mapOfEq_discToPants_discLoop (p : Path pantsBase pantsBase)
    (hp : ∀ t, ‖(p t : ℂ) - 1 / 2‖ ≤ 1) :
    FundamentalGroup.mapOfEq discToPants discToPants_discBase
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (discLoop p hp))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
  rw [FundamentalGroup.mapOfEq_apply]
  have e : ((discLoop p hp).map discToPants.continuous).cast discToPants_discBase.symm
      discToPants_discBase.symm = p := by
    ext t
    exact congrArg Subtype.val (discToPants_discLoop p hp t)
  exact congrArg Path.Homotopic.Quotient.mk e

/-- The loop of the plane around `0` stays within distance `1` of `1/2`. -/
theorem norm_pantsLoopZero_sub_le (t : unitInterval) : ‖(pantsLoopZero t : ℂ) - 1 / 2‖ ≤ 1 := by
  have h1 : ‖(1 / 2 : ℂ) * (Circle.loop 0 1 t : ℂ)‖ = 1 / 2 := by
    rw [norm_mul, Circle.norm_coe]
    norm_num
  calc ‖(pantsLoopZero t : ℂ) - 1 / 2‖
      ≤ ‖(1 / 2 : ℂ) * (Circle.loop 0 1 t : ℂ)‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
    _ = 1 := by
      rw [h1]
      norm_num

/-- The loop of the plane around `1` stays within distance `1` of `1/2`. -/
theorem norm_pantsLoopOne_sub_le (t : unitInterval) : ‖(pantsLoopOne t : ℂ) - 1 / 2‖ ≤ 1 := by
  have h1 : ‖(1 / 2 : ℂ) * (Circle.loop Real.pi 1 t : ℂ)‖ = 1 / 2 := by
    rw [norm_mul, Circle.norm_coe]
    norm_num
  have e : (pantsLoopOne t : ℂ) - 1 / 2 =
      (1 / 2 : ℂ) * (Circle.loop Real.pi 1 t : ℂ) + 1 / 2 := by
    show 1 + (1 / 2 : ℂ) * (Circle.loop Real.pi 1 t : ℂ) - 1 / 2 = _
    ring
  calc ‖(pantsLoopOne t : ℂ) - 1 / 2‖
      = ‖(1 / 2 : ℂ) * (Circle.loop Real.pi 1 t : ℂ) + 1 / 2‖ := by rw [e]
    _ ≤ ‖(1 / 2 : ℂ) * (Circle.loop Real.pi 1 t : ℂ)‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
    _ = 1 := by
      rw [h1]
      norm_num

/-- The loop at the centre of the closed disc without two points that runs once around the
first puncture. -/
noncomputable def discLoopZero : Path discBase discBase :=
  discLoop pantsLoopZero norm_pantsLoopZero_sub_le

/-- The loop at the centre of the closed disc without two points that runs once around the
second puncture. -/
noncomputable def discLoopOne : Path discBase discBase :=
  discLoop pantsLoopOne norm_pantsLoopOne_sub_le

/-- The classes of the loops around the two punctures do not commute in the fundamental group
of the closed disc without two points: their images in the fundamental group of the plane
without two points do not. -/
theorem not_commute_discLoop :
    ¬ Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopZero))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopOne)) := by
  intro h
  have h2 := h.map (FundamentalGroup.mapOfEq discToPants discToPants_discBase)
  rw [discLoopZero, discLoopOne, mapOfEq_discToPants_discLoop, mapOfEq_discToPants_discLoop]
    at h2
  exact not_commute_pantsLoop h2

/-- The class of the loop around the first puncture is not in the centre of the fundamental
group of the closed disc without two points. -/
theorem fromPath_discLoopZero_notMem_center :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopZero) ∉
      Subgroup.center (FundamentalGroup ↥twicePuncturedDisc discBase) := fun h =>
  not_commute_discLoop (Subgroup.mem_center_iff.1 h _).symm

/-- In the fundamental group of the closed disc without two points, the commutator of the
classes of the loops around the two punctures does not commute with the class of the loop
around the first puncture; in particular the commutator is not central. -/
theorem not_commute_commutator_discLoop :
    ¬ Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopZero) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopOne) *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopZero))⁻¹ *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopOne))⁻¹)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopZero)) := by
  intro h
  have h2 := h.map (FundamentalGroup.mapOfEq discToPants discToPants_discBase)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, discLoopZero, discLoopOne,
    mapOfEq_discToPants_discLoop, mapOfEq_discToPants_discLoop] at h2
  exact not_commute_commutator_pantsLoop h2

end Surface.PointPush
