import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.BoxChart
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.CylinderMove
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.NestRows
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitEvaluation

/-!
# The drawing of the moved cylinder

The identity cylinder of a sphere, laid out as a shell and moved onto the ball of radius five
without the small ball about `(-5/2, 0, 0)`, shows in the cube of the box vertical strands; below
and above the cube it goes straight on at the places of the left hole and of the large sphere.

## Main definitions

* `Canon.RoundPants.cylinderPicture`: the moved cylinder in space.
* `Canon.RoundPants.cylinderMarks`: its marked points, from left to right in the drawing.

## Main results

* `Canon.RoundPants.isDrawing_cylinder`;
* `Canon.RoundPants.isStraightRow_cylinder_heads`, `Canon.RoundPants.isStraightRow_cylinder_feet`;
* `Canon.RoundPants.cylinder_column_eq`, `Canon.RoundPants.mem_ribbons_cylinder_ends`.
-/

noncomputable section

open Set Function Filter Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (RibbonPicture RibbonPoint SpacePicture IsDrawing IsStraightRow IsFramedLeft closedBox
  columnBox coord)
open Skein.RibbonExamples (framedPoint)
open Skein.RibbonTangle (IsEnd)
open DecoratedSurface (gradingSphere gradingColour gradingSlots)
open UnrolledWeightModule (unitEnds unitPlainDiagram)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (r : ℕ) [r.AtLeastTwo] (l : ℤ)

/-- The identity cylinder of a sphere as a shell, moved onto the region of the pants. -/
def cylinderPicture :
    SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  (RibbonPicture.ofGraph (gradingSphere r l).identityCylinder.graph).map
    fun q : (gradingSphere r l).identityCylinder.Carrier ↦ cylinderMove (shellMap 0 q)

/-- The present marked points of the cylinder, from left to right in the drawing. -/
def cylinderMarks : List (Fin 3) := (gradingSlots l).reverse

variable {r l} in
theorem mem_cylinderMarks {m : Fin 3} : m ∈ cylinderMarks l ↔ (m = 1 → l ≠ 0) := by
  rw [cylinderMarks, List.mem_reverse, mem_gradingSlots]

/-- The ends of the moved cylinder. -/
theorem map_markTip_cylinder : (cylinderMarks l).map (markTip r l) = unitEnds r l := by
  rw [unitEnds, lineEnds_degreeIndices]
  by_cases h : l = 0 <;> simp [cylinderMarks, gradingSlots, markTip, gradingColour, h]

/-! ### The radii -/

/-- The distance from the origin after the radial scaling of the move. -/
def cylinderRadius (ρ : ℝ) : ℝ := cylinderStretch (ρ ^ 2) * ρ

theorem exists_deriv_cylinderRadius (ρ : ℝ) : ∃ b, 0 < b ∧ HasDerivAt cylinderRadius b ρ :=
  exists_pos_deriv_scale contDiff_cylinderStretch cylinderStretch_pos monotone_cylinderStretch ρ

theorem strictMono_cylinderRadius : StrictMono cylinderRadius :=
  strictMono_of_hasDerivAt_pos (fun ρ ↦ (exists_deriv_cylinderRadius ρ).choose_spec.2)
    fun ρ ↦ (exists_deriv_cylinderRadius ρ).choose_spec.1

theorem cylinderRadius_ends : cylinderRadius (1 / 4) = 1 / 8 ∧ cylinderRadius 1 = 5 := by
  constructor
  · rw [cylinderRadius, cylinderStretch_of_le (by norm_num)]
    norm_num
  · rw [cylinderRadius, cylinderStretch_of_ge (by norm_num)]
    norm_num

theorem cylinderRadius_mem {ρ : ℝ} (h : ρ ∈ Icc (1 / 4 : ℝ) 1) :
    cylinderRadius ρ ∈ Icc (1 / 8 : ℝ) 5 :=
  ⟨cylinderRadius_ends.1 ▸ strictMono_cylinderRadius.monotone h.1,
    cylinderRadius_ends.2 ▸ strictMono_cylinderRadius.monotone h.2⟩

theorem exists_cylinderRadius_eq {g : ℝ} (h : g ∈ Icc (1 / 8 : ℝ) 5) :
    ∃ ρ ∈ Icc (1 / 4 : ℝ) 1, cylinderRadius ρ = g :=
  intermediate_value_Icc (by norm_num) (continuous_iff_continuousAt.2 fun ρ ↦
    (exists_deriv_cylinderRadius ρ).choose_spec.2.continuousAt).continuousOn
    (by rwa [cylinderRadius_ends.1, cylinderRadius_ends.2])

/-- A radius stays one up to the shift. -/
theorem cylinderMove_smul_markDir (ρ : ℝ) (m : Fin 3) :
    cylinderMove (ρ • markDir m) = cylinderSlide (cylinderRadius ρ • markDir m) := by
  rw [cylinderMove_apply, norm_smul, norm_markDir, mul_one, Real.norm_eq_abs, sq_abs, smul_smul,
    cylinderRadius]

/-- Near the small sphere the moved radii are radii about the centre of the left hole, near the
large sphere radii about the origin. -/
theorem cylinderMove_spoke {m : Fin 3} {ρ : ℝ} (hρ : 0 ≤ ρ) {n : EuclideanSpace ℝ (Fin 3)}
    (h : n = nestCentre 0 ∧ cylinderRadius ρ < 13 / 50 ∨
      n = 0 ∧ 1 < cylinderRadius ρ * ![3 / 5, 1, 3 / 5] m) :
    cylinderMove (ρ • markDir m) = n + cylinderRadius ρ • markDir m ∧
      ∃ b : ℝ, 0 < b ∧
        fderiv ℝ cylinderMove (ρ • markDir m) (markDir m) = b • markDir m ∧
        fderiv ℝ cylinderMove (ρ • markDir m) (ρ • markVector m) =
          cylinderRadius ρ • markVector m := by
  have hF : Continuous fun w : E3 ↦ cylinderStretch (‖w‖ ^ 2) • w :=
    (contDiff_cylinderStretch.continuous.comp (continuous_norm.pow 2)).smul continuous_id
  have e : cylinderStretch (‖ρ • markDir m‖ ^ 2) • ρ • markDir m =
      cylinderRadius ρ • markDir m := by
    rw [norm_smul, norm_markDir, mul_one, Real.norm_eq_abs, sq_abs, smul_smul, cylinderRadius]
  have hev : ∀ᶠ w in 𝓝 (ρ • markDir m),
      cylinderMove (0 + w) = n + cylinderStretch (‖w‖ ^ 2) • w := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · filter_upwards [(isOpen_lt hF.norm continuous_const).mem_nhds
        (show ‖cylinderStretch (‖ρ • markDir m‖ ^ 2) • ρ • markDir m‖ < 13 / 50 by
          rwa [e, norm_smul, norm_markDir, mul_one, Real.norm_of_nonneg
            (show 0 ≤ cylinderRadius ρ from mul_nonneg (cylinderStretch_pos _).le hρ)])] with w hw
      rw [zero_add, cylinderMove_apply, cylinderSlide_of_norm_le (le_of_lt hw), add_comm]
      rfl
    · filter_upwards [(isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hF)).mem_nhds
        (show (1 : ℝ) < (cylinderStretch (‖ρ • markDir m‖ ^ 2) • ρ • markDir m) 2 by
          rw [e]; simpa [markDir] using h)] with w hw
      have hw' : 1 < (cylinderStretch (‖w‖ ^ 2) • w) 2 := hw
      rw [zero_add, zero_add, cylinderMove_apply, cylinderSlide_of_off_axis (by nlinarith)]
  obtain ⟨b, hb, hb'⟩ := exists_deriv_cylinderRadius ρ
  obtain ⟨e1, e2, e3⟩ := spoke_of_radial contDiff_cylinderStretch m hb' hev
    (cylinderMove.contMDiff.contDiff.differentiable (by simp) _)
  simp only [zero_add] at e1 e2 e3
  exact ⟨e1, b, hb, e2, e3⟩

/-! ### The strands in the drawing -/

/-- The point of the strand of a marked point at a height of the drawing. -/
def cylinderStrand (m : Fin 3) (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  boxView (cylinderSlide ((preHeight y / ![3 / 5, 1, 3 / 5] m) • markDir m))

theorem continuous_cylinderStrand (m : Fin 3) : Continuous (cylinderStrand m) := by
  refine contDiff_boxView.continuous.comp (contDiff_cylinderSlide.continuous.comp ?_)
  unfold preHeight
  fun_prop

theorem cylinderStrand_one (m : Fin 3) (y : ℝ) :
    cylinderStrand m y 1 = y ∧ cylinderStrand m y 2 = 0 := by
  obtain rfl | rfl | rfl := fin_three m <;>
    simp [cylinderStrand, boxView, cylinderSlide_one, cylinderSlide_two, markDir, preHeight] <;>
    ring

/-- A moved radius is on its strand. -/
theorem boxView_cylinderMove_markDir (ρ : ℝ) (m : Fin 3) :
    boxView (cylinderMove (ρ • markDir m)) =
      cylinderStrand m (viewY (cylinderRadius ρ * ![3 / 5, 1, 3 / 5] m)) := by
  have hne : (![3 / 5, 1, 3 / 5] : Fin 3 → ℝ) m ≠ 0 := by
    obtain rfl | rfl | rfl := fin_three m <;> simp
  rw [cylinderStrand, preHeight_viewY, mul_div_cancel_right₀ _ hne, cylinderMove_smul_markDir]

theorem planePoint_markSlope (m : Fin 3) (z : ℝ) :
    (z / ![3 / 5, 1, 3 / 5] m) • markDir m = planePoint (markSlope m * z) z := by
  obtain rfl | rfl | rfl := fin_three m <;>
    simp [markDir, markSlope, smul_planePoint, planePoint_inj] <;> ring

/-- At every height above the bottom the strands are in the order of the marked points from right
to left, and they keep away from the sides. -/
theorem cylinderStrand_zero {y : ℝ} (hy : preHeight y ∈ Ioc (0 : ℝ) (2901 / 1000)) :
    (∀ m, |cylinderStrand m y 0| < 1) ∧
      ∀ m m', m < m' → cylinderStrand m' y 0 < cylinderStrand m y 0 := by
  obtain ⟨hz0, hz1⟩ := hy
  set z := preHeight y
  have e : ∀ m, cylinderStrand m y 0 =
      -(20 / 79) * (cylinderSlide (planePoint (markSlope m * z) z) 0 -
        boxLean (cylinderSlide (planePoint (markSlope m * z) z) 0) z) := fun m ↦ by
    simp [cylinderStrand, boxView, planePoint_markSlope, cylinderSlide_two, z]
  refine ⟨fun m ↦ ?_, fun m m' h ↦ ?_⟩
  · obtain ⟨hs1, hs2⟩ : -(4 / 3) * z ≤ markSlope m * z ∧ markSlope m * z ≤ 4 / 3 * z := by
      obtain rfl | rfl | rfl := fin_three m <;> simp [markSlope] <;> linarith
    have hb := abs_le.1 (abs_boxLean_le (cylinderSlide (planePoint (markSlope m * z) z) 0) z)
    obtain ⟨h1, h2⟩ := cylinderSlide_zero_mem (planePoint (markSlope m * z) z)
    rw [planePoint_zero] at h1 h2
    rw [e, abs_lt]
    rcases le_or_gt 1 z with hz | hz
    · rw [cylinderSlide_of_off_axis (by rw [planePoint_one, planePoint_two]; nlinarith),
        planePoint_zero] at hb ⊢
      constructor <;> linarith
    · constructor <;> linarith
  · have hlt : markSlope m * z < markSlope m' * z := by
      refine mul_lt_mul_of_pos_right ?_ hz0
      obtain rfl | rfl | rfl := fin_three m <;> obtain rfl | rfl | rfl := fin_three m' <;>
        simp [markSlope] at h ⊢
    have := strictMono_sub_boxLean z (strictMono_cylinderSlide 0 z hlt)
    simp only [planePoint] at e
    simp only at this
    rw [e, e]
    linarith

theorem cylinderStrand_mem_box {m : Fin 3} {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    cylinderStrand m y ∈ closedBox := by
  obtain ⟨hy1, hy2⟩ := hy
  have h := (cylinderStrand_zero (y := y)
    ⟨by simp only [preHeight]; linarith, by simp only [preHeight]; linarith⟩).1 m
  intro i
  obtain rfl | rfl | rfl := fin_three i
  · exact h.le
  · rw [(cylinderStrand_one m y).1]
    exact abs_le.2 ⟨hy1, hy2⟩
  · rw [(cylinderStrand_one m y).2]
    simp

/-! ### The ribbons in the drawing -/

/-- The decorated point in the drawing of a moved radius. -/
def cylinderPoint (m : Fin 3) (ρ a : ℝ) :
    RibbonPoint (UnrolledWeightModule r) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (framedPoint (boxView (cylinderMove (ρ • markDir m)))
      (fderiv ℝ (boxView ∘ cylinderMove) (ρ • markDir m) (ρ • markVector m)),
    framedPoint (boxView (cylinderMove (ρ • markDir m)))
      ((a * markSign m) • fderiv ℝ (boxView ∘ cylinderMove) (ρ • markDir m) (markDir m)),
    gradingColour r l m)

theorem coupons_cylinderPicture : (cylinderPicture r l).coupons = ∅ := by
  simp [cylinderPicture, RibbonPicture.map, RibbonPicture.ofGraph, RibbonPicture.coupons]

theorem direction_proj_cylinder {d} (hd : d ∈ (cylinderPicture r l).ribbons) :
    d.direction.proj = d.framed.proj := by
  obtain ⟨d', hd', rfl⟩ := hd
  exact congrArg (fun q : (gradingSphere r l).identityCylinder.Carrier ↦
    cylinderMove (shellMap 0 q)) (RibbonPicture.proj_direction_ofGraph _ d' hd')

/-- The cylinder in the drawing is that of the shell seen after the move. -/
private theorem map_map_shell
    (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) (UnitSphere 2 × Icc (0 : ℝ) 1)) :
    (((RibbonPicture.ofGraph T).map fun q ↦ cylinderMove (shellMap 0 q) :
        SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).map boxView :
        SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) =
      (((RibbonPicture.ofGraph T).map (shellMap 0) : SpacePicture _ _).map
        (boxView ∘ cylinderMove)) := by
  have h1 := (contMDiff_shellMap 0).mdifferentiable (by simp)
  have h2 := cylinderMove.mdifferentiable (by simp)
  have h3 := contDiff_boxView.contMDiff.mdifferentiable (n := ∞) (by simp)
  show (((RibbonPicture.ofGraph T).map (cylinderMove ∘ shellMap 0) : SpacePicture _ _).map boxView :
    SpacePicture _ _) = _
  rw [RibbonPicture.map_map _ (h2.comp h1) h3, RibbonPicture.map_map _ h1 (h3.comp h2)]
  rfl

/-- The ribbons of the moved cylinder in the drawing are the points of its radii. -/
theorem mem_ribbons_viewedCylinder {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} :
    d ∈ ((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).ribbons ↔
      ∃ m : Fin 3, (m = 1 → l ≠ 0) ∧ ∃ ρ ∈ Icc (1 / 4 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
        d = cylinderPoint r l m ρ a := by
  have e0 : planePoint 0 0 = (0 : E3) := by
    ext i
    fin_cases i <;> simp [planePoint]
  have hT : ∀ x v : E3, tangentMap (𝓡 3) (𝓡 3) (boxView ∘ cylinderMove) (framedPoint x v) =
      framedPoint (boxView (cylinderMove x)) (fderiv ℝ (boxView ∘ cylinderMove) x v) :=
    fun x v ↦ by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (boxView ∘ cylinderMove) x v = _
    rw [mfderiv_eq_fderiv]
    rfl
  have hd : ∀ m t, ∃ b, 0 < b ∧ deriv (fun t ↦ shellRadius (shellTime m t) • markDir m) t =
      (b * markSign m) • markDir m := fun m t ↦ by
    obtain ⟨b, hb, e⟩ := exists_bandSpeed_shell false 0 0 0 m t
    refine ⟨b, hb, Eq.trans ?_ e⟩
    exact (deriv_const_add (planePoint (-holeCentre false) 0)).symm
  have hmap : ((cylinderPicture r l).map boxView : SpacePicture _ _) = _ :=
    map_map_shell r (gradingSphere r l).identityCylinder.graph
  rw [hmap]
  constructor
  · rintro ⟨d', hd', rfl⟩
    obtain ⟨m, hm, t, ht, a, ha, rfl⟩ := (mem_ribbons_shell r l 0).1 hd'
    obtain ⟨b, hb, e⟩ := hd m t
    refine ⟨m, mem_gradingSlots.1 hm, shellRadius (shellTime m t),
      shellRadius_mem (shellTime_mem (m := m) ht).1, a * b, mul_pos ha hb, ?_⟩
    simp only [RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour, e0, zero_add, hT, e,
      cylinderPoint, map_smul, smul_smul, mul_assoc]
  · rintro ⟨m, hm, ρ, hρ, a, ha, rfl⟩
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one
      contDiff_shellRadius.continuous.continuousOn
      (show ρ ∈ Icc (shellRadius 0) (shellRadius 1) by
        rwa [shellRadius_ends.1, shellRadius_ends.2])
    have hi : shellTime m (shellTime m u) = u := by
      obtain rfl | rfl | rfl := fin_three m <;> simp [shellTime]
    obtain ⟨b, hb, e⟩ := hd m (shellTime m u)
    refine ⟨_, (mem_ribbons_shell r l 0).2 ⟨m, mem_gradingSlots.2 hm, shellTime m u,
      (shellTime_mem (m := m) hu).1, a / b, div_pos ha hb, rfl⟩, ?_⟩
    simp only [RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour, e0, zero_add, hT, e,
      hi, cylinderPoint, map_smul, smul_smul]
    rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']

/-- In the drawing every point of the cylinder is framed to the left and has the direction of its
mark. -/
theorem cylinderPoint_left {m : Fin 3} {ρ a : ℝ} (hρ : ρ ∈ Icc (1 / 4 : ℝ) 1) (ha : 0 < a) :
    IsFramedLeft (cylinderPoint r l m ρ a) ∧ IsEnd (cylinderPoint r l m ρ a) (markTip r l m) := by
  have hdet : 0 < LinearMap.det (fderiv ℝ cylinderMove (ρ • markDir m)).toLinearMap := by
    have h := (preservesOrientation_self_iff_det_pos _ _).1
      (isOrientationPreserving_cylinderMove (ρ • markDir m))
    rwa [differential, mfderiv_eq_fderiv] at h
  have h0 : (ρ • markDir m) 1 = 0 ∧ markDir m 1 = 0 ∧ (ρ • markVector m) 1 = 0 := by
    simp [markDir, markVector]
  have hd := cylinderMove.contMDiff.contDiff.differentiable (n := ∞) (by simp)
  obtain ⟨hplane, D, hD, hcross⟩ := fderiv_boxView_comp_plane hd hdet
    (fun w ↦ (exists_pos_cylinderMove w).imp fun a h ↦ ⟨h.1, h.2.1⟩) h0.1
  set L := fderiv ℝ (boxView ∘ cylinderMove) (ρ • markDir m)
  refine ⟨⟨hplane _ h0.2.2, ?_⟩, rfl, ?_⟩
  · show 0 < ((a * markSign m) • L (markDir m)) 0 * L (ρ • markVector m) 1 -
      ((a * markSign m) • L (markDir m)) 1 * L (ρ • markVector m) 0
    have h := hcross (markDir m) (ρ • markVector m) h0.2.1 h0.2.2
    have hp : 0 < markSign m * (markDir m 0 * (ρ • markVector m) 2 -
        markDir m 2 * (ρ • markVector m) 0) := by
      obtain rfl | rfl | rfl := fin_three m <;> simp [markSign, markDir, markVector] <;>
        linarith [hρ.1]
    simp only [PiLp.smul_apply, smul_eq_mul] at h hp ⊢
    calc (0 : ℝ) < _ := mul_pos (mul_pos ha hD) hp
      _ = _ := by linear_combination (-(a * markSign m)) * h
  · obtain ⟨b, hb, hb'⟩ := exists_deriv_cylinderRadius ρ
    have hl : HasDerivAt (fun s : ℝ ↦ boxView (cylinderMove (s • markDir m)) 1)
        (L (markDir m) 1) ρ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt ρ
        (((contDiff_boxView.differentiable (by simp)).comp hd _).hasFDerivAt.comp_hasDerivAt ρ
          ((hasDerivAt_id' ρ).smul_const (markDir m) |>.congr_deriv (one_smul ℝ _)))
    have e : L (markDir m) 1 = -(50 / 69) * (b * ![3 / 5, 1, 3 / 5] m) := by
      refine hl.unique ((((hb'.mul_const (![3 / 5, 1, 3 / 5] m)).const_sub (38 / 25)).const_mul
        (50 / 69 : ℝ)).congr_deriv (by ring) |>.congr_of_eventuallyEq (.of_forall fun s ↦ ?_))
      show boxView (cylinderMove (s • markDir m)) 1 = _
      rw [boxView_cylinderMove_markDir, (cylinderStrand_one _ _).1, viewY]
    show bif ![true, true, false] m then 0 < ((a * markSign m) • L (markDir m)) 1
      else ((a * markSign m) • L (markDir m)) 1 < 0
    rw [PiLp.smul_apply, smul_eq_mul, e]
    have := mul_pos ha hb
    obtain rfl | rfl | rfl := fin_three m <;> simp [markSign] <;> nlinarith

/-- Where the move keeps radii, a moved radius is a radius in the drawing. -/
theorem exists_cylinderPoint_eq_spoke {m : Fin 3} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {n : EuclideanSpace ℝ (Fin 3)}
    (h : n = nestCentre 0 ∧ cylinderRadius ρ < 13 / 50 ∨
      n = 0 ∧ 1 < cylinderRadius ρ * ![3 / 5, 1, 3 / 5] m) :
    ∃ b, 0 < b ∧
      ∀ a, cylinderPoint r l m ρ a = spokePoint r n l m (cylinderRadius ρ) (a * b) := by
  obtain ⟨e, b, hb, hD, hV⟩ := cylinderMove_spoke hρ h
  refine ⟨b, hb, fun a ↦ ?_⟩
  have hc : ∀ u, fderiv ℝ (boxView ∘ cylinderMove) (ρ • markDir m) u =
      fderiv ℝ boxView (cylinderMove (ρ • markDir m))
        (fderiv ℝ cylinderMove (ρ • markDir m) u) := fun u ↦ by
    rw [fderiv_comp _ (contDiff_boxView.differentiable (by simp) _)
      (cylinderMove.contMDiff.contDiff.differentiable (by simp) _)]
    rfl
  rw [cylinderPoint, spokePoint, hc, hc, hD, hV, e]
  simp only [map_smul, smul_smul]
  ring_nf

/-- A point of the cylinder is in the cube exactly if its height is in the range of the box. -/
theorem cylinderPoint_mem_closedBox {m : Fin 3} {ρ : ℝ} :
    boxView (cylinderMove (ρ • markDir m)) ∈ closedBox ↔
      cylinderRadius ρ * ![3 / 5, 1, 3 / 5] m ∈ Icc (7 / 50 : ℝ) (29 / 10) := by
  rw [boxView_cylinderMove_markDir]
  refine ⟨fun h ↦ ?_, fun h ↦ cylinderStrand_mem_box (viewY_mem_iff.2 h)⟩
  have := h 1
  rw [(cylinderStrand_one _ _).1] at this
  exact viewY_mem_iff.1 (abs_le.1 this)

/-- In a region that meets the cube at most near its bottom and top the moved cylinder consists of
the radii about the centre of the left hole and about the origin. -/
theorem mem_ribbons_cylinder_ends {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ v ∈ U, v ∉ closedBox ∨ preHeight (v 1) ∉ Ioo (29 / 200 : ℝ) (579 / 200))
    {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} :
    d ∈ (((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).restrict U).ribbons ↔
      d.framed.proj ∈ U ∧ ∃ m : Fin 3, (m = 1 → l ≠ 0) ∧ ∃ g a : ℝ, 0 < a ∧
        ((1 / 8 ≤ g ∧ g * ![3 / 5, 1, 3 / 5] m ≤ 29 / 200 ∧
            d = spokePoint r (nestCentre 0) l m g a) ∨
          (g ≤ 5 ∧ 579 / 200 ≤ g * ![3 / 5, 1, 3 / 5] m ∧ d = spokePoint r 0 l m g a)) := by
  have hmd : ∀ m : Fin 3, (![3 / 5, 1, 3 / 5] : Fin 3 → ℝ) m ∈ Icc (3 / 5 : ℝ) 1 := fun m ↦ by
    obtain rfl | rfl | rfl := fin_three m <;> simp <;> norm_num
  constructor
  · rintro ⟨hd, hin⟩
    obtain ⟨m, hm, ρ, hρ, a, ha, rfl⟩ := (mem_ribbons_viewedCylinder r l).1 hd
    have hz : cylinderRadius ρ * ![3 / 5, 1, 3 / 5] m ∉ Ioo (29 / 200 : ℝ) (579 / 200) := fun h ↦ by
      rcases hU _ hin with h' | h'
      · exact h' (cylinderPoint_mem_closedBox.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
      · refine h' ?_
        show preHeight (boxView (cylinderMove (ρ • markDir m)) 1) ∈ _
        rw [boxView_cylinderMove_markDir, (cylinderStrand_one _ _).1, preHeight_viewY]
        exact h
    obtain ⟨hg0, hg1⟩ := cylinderRadius_mem hρ
    refine ⟨hin, m, hm, cylinderRadius ρ, ?_⟩
    rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
    · obtain ⟨b, hb, e⟩ := exists_cylinderPoint_eq_spoke r l (m := m) (ρ := ρ)
        (n := nestCentre 0) (by linarith [hρ.1]) (.inl ⟨rfl, by nlinarith [(hmd m).1]⟩)
      exact ⟨a * b, mul_pos ha hb, .inl ⟨hg0, h, e a⟩⟩
    · obtain ⟨b, hb, e⟩ := exists_cylinderPoint_eq_spoke r l (m := m) (ρ := ρ) (n := 0)
        (by linarith [hρ.1]) (.inr ⟨rfl, by linarith⟩)
      exact ⟨a * b, mul_pos ha hb, .inr ⟨hg1, h, e a⟩⟩
  · rintro ⟨hin, m, hm, g, a, ha, h⟩
    refine ⟨?_, hin⟩
    obtain ⟨hm0, hm1⟩ := hmd m
    rcases h with ⟨h0, h1, rfl⟩ | ⟨h0, h1, rfl⟩
    · obtain ⟨ρ, hρ, rfl⟩ := exists_cylinderRadius_eq (g := g) ⟨h0, by nlinarith⟩
      obtain ⟨b, hb, e⟩ := exists_cylinderPoint_eq_spoke r l (m := m) (ρ := ρ)
        (n := nestCentre 0) (by linarith [hρ.1]) (.inl ⟨rfl, by nlinarith⟩)
      exact (mem_ribbons_viewedCylinder r l).2 ⟨m, hm, ρ, hρ, _, div_pos ha hb,
        by rw [e, div_mul_cancel₀ _ hb.ne']⟩
    · obtain ⟨ρ, hρ, rfl⟩ := exists_cylinderRadius_eq (g := g) ⟨by nlinarith, h0⟩
      obtain ⟨b, hb, e⟩ := exists_cylinderPoint_eq_spoke r l (m := m) (ρ := ρ)
        (n := 0) (by linarith [hρ.1]) (.inr ⟨rfl, by linarith⟩)
      exact (mem_ribbons_viewedCylinder r l).2 ⟨m, hm, ρ, hρ, _, div_pos ha hb,
        by rw [e, div_mul_cancel₀ _ hb.ne']⟩

/-! ### The drawing -/

/-- In the cube the picture consists of one arc for each present mark. -/
theorem isOfArcs_cylinder : (((cylinderPicture r l).map boxView : SpacePicture
    (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).restrict
      closedBox).IsOfArcs := by
  have hmd : ∀ m : Fin 3, (![3 / 5, 1, 3 / 5] : Fin 3 → ℝ) m ∈ Icc (3 / 5 : ℝ) 1 := fun m ↦ by
    obtain rfl | rfl | rfl := fin_three m <;> simp <;> norm_num
  have hends : ∀ m : Fin 3, ∃ p q : ℝ, 1 / 4 ≤ p ∧ p < q ∧ q ≤ 1 ∧
      cylinderRadius p * ![3 / 5, 1, 3 / 5] m = 7 / 50 ∧
      cylinderRadius q * ![3 / 5, 1, 3 / 5] m = 29 / 10 := fun m ↦ by
    obtain ⟨h0, h1⟩ := hmd m
    have hp : (0 : ℝ) < ![3 / 5, 1, 3 / 5] m := by linarith
    obtain ⟨p, hp', ep⟩ := exists_cylinderRadius_eq (g := 7 / 50 / ![3 / 5, 1, 3 / 5] m)
      ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith)⟩
    obtain ⟨q, hq', eq⟩ := exists_cylinderRadius_eq (g := 29 / 10 / ![3 / 5, 1, 3 / 5] m)
      ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith)⟩
    exact ⟨p, q, hp'.1, strictMono_cylinderRadius.lt_iff_lt.1 (by
      rw [ep, eq]; exact (div_lt_div_iff_of_pos_right hp).2 (by norm_num)), hq'.2,
      by rw [ep, div_mul_cancel₀ _ hp.ne'], by rw [eq, div_mul_cancel₀ _ hp.ne']⟩
  choose lo hi hlo hlt hhi elo ehi using hends
  have hbox : ∀ m ρ, boxView (cylinderMove (ρ • markDir m)) ∈ closedBox ↔
      ρ ∈ Icc (lo m) (hi m) := fun m ρ ↦ by
    have hp : (0 : ℝ) < ![3 / 5, 1, 3 / 5] m := by linarith [(hmd m).1]
    rw [cylinderPoint_mem_closedBox, ← elo m, ← ehi m, mem_Icc, mem_Icc,
      mul_le_mul_iff_left₀ hp, mul_le_mul_iff_left₀ hp, strictMono_cylinderRadius.le_iff_le,
      strictMono_cylinderRadius.le_iff_le]
  -- the distance at a parameter of the arc
  set R : Fin 3 → ℝ → ℝ := fun m u ↦
    (lo m + hi m) / 2 + markSign m * (hi m - lo m) * (u - 1 / 2) with hR
  have hRmem : ∀ m, ∀ u ∈ Icc (0 : ℝ) 1, R m u ∈ Icc (lo m) (hi m) := fun m u hu ↦ by
    have := hlt m
    obtain rfl | rfl | rfl := fin_three m <;> simp [hR, markSign] <;> constructor <;>
      nlinarith [hu.1, hu.2]
  have hψ : ContDiff ℝ ∞ (boxView ∘ cylinderMove) :=
    contDiff_boxView.comp cylinderMove.contMDiff.contDiff
  set b : {m : Fin 3 // m = 1 → l ≠ 0} → ℝ → TangentBundle (𝓡 3) E3 := fun m u ↦
    framedPoint (boxView (cylinderMove (R m.1 u • markDir m.1)))
      (fderiv ℝ (boxView ∘ cylinderMove) (R m.1 u • markDir m.1) (R m.1 u • markVector m.1))
    with hb
  have hv : ∀ m, ∀ u ∈ Icc (0 : ℝ) 1,
      ((tangentMapWithin 𝓘(ℝ) (𝓡 3) (fun v ↦ (b m v).proj) (Icc 0 1) ⟨u, (1 : ℝ)⟩).2 : E3) =
        (markSign m.1 * (hi m.1 - lo m.1)) •
          fderiv ℝ (boxView ∘ cylinderMove) (R m.1 u • markDir m.1) (markDir m.1) := fun m u hu ↦ by
    refine Skein.RibbonExamples.velocityWithin_eq _ ?_ hu
    have h : HasDerivAt (R m.1) (markSign m.1 * (hi m.1 - lo m.1)) u :=
      (((hasDerivAt_id' u).sub_const _).const_mul _).const_add _ |>.congr_deriv (mul_one _)
    exact ((hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (h.smul_const (markDir m.1))).congr_deriv (map_smul _ _ _)
  refine RibbonPicture.isOfArcs_of_finite (b := b)
    (x := fun m : {m : Fin 3 // m = 1 → l ≠ 0} ↦ gradingColour r l m.1) (fun m ↦ ?_)
    (fun m m' u hu v hv' e ↦ ?_) (Set.ext fun d ↦ ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩)
  · have h : ContDiff ℝ ∞ (R m.1) := by simp only [hR]; fun_prop
    exact (Skein.RibbonExamples.contMDiff_framedPoint (hψ.comp (h.smul contDiff_const))
      (((hψ.fderiv_right (by simp)).comp (h.smul contDiff_const)).clm_apply
        (h.smul contDiff_const))).contMDiffOn
  · have h : R m.1 u • markDir m.1 = R m'.1 v • markDir m'.1 :=
      cylinderMove.injective (bijective_boxView.1 e)
    have hpos : ∀ m, ∀ u ∈ Icc (0 : ℝ) 1, 0 < R m u := fun m u hu ↦ by
      linarith [(hRmem m u hu).1, hlo m]
    have hR' : R m.1 u = R m'.1 v := by
      simpa [norm_smul, norm_markDir, abs_of_pos (hpos _ _ hu), abs_of_pos (hpos _ _ hv')] using
        congrArg norm h
    rw [hR'] at h
    have hm : m.1 = m'.1 := by
      have h' := congrArg (fun w : E3 ↦ w 0) (smul_right_injective E3 (hpos _ _ hv').ne' h)
      obtain e1 | e1 | e1 := fin_three m.1 <;> obtain e2 | e2 | e2 := fin_three m'.1 <;>
        simp [e1, e2, markDir] at h' ⊢ <;> linarith
    obtain rfl : m = m' := Subtype.ext hm
    simp only [hb, hR']
  · obtain ⟨hd, hin⟩ := hd
    obtain ⟨m, hm, ρ, -, a, ha, rfl⟩ := (mem_ribbons_viewedCylinder r l).1 hd
    obtain ⟨hρ0, hρ1⟩ := (hbox m ρ).1 hin
    have hw := sub_pos.2 (hlt m)
    obtain ⟨u, hu, eu⟩ : ∃ u ∈ Icc (0 : ℝ) 1, R m u = ρ := by
      refine ⟨1 / 2 + markSign m * ((ρ - (lo m + hi m) / 2) / (hi m - lo m)), ?_, ?_⟩
      · have h1 : -(1 / 2) ≤ (ρ - (lo m + hi m) / 2) / (hi m - lo m) ∧
            (ρ - (lo m + hi m) / 2) / (hi m - lo m) ≤ 1 / 2 :=
          ⟨(le_div_iff₀ hw).2 (by linarith), (div_le_iff₀ hw).2 (by linarith)⟩
        obtain rfl | rfl | rfl := fin_three m <;> simp [markSign] <;> constructor <;>
          linarith [h1.1, h1.2]
      · obtain rfl | rfl | rfl := fin_three m <;> simp [hR, markSign] <;> field_simp <;> ring
    refine mem_iUnion.2 ⟨⟨m, hm⟩, u, hu, a / (hi m - lo m), div_pos ha hw, ?_⟩
    rw [hv ⟨m, hm⟩ u hu]
    simp only [hb, cylinderPoint, eu]
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext
      (congrArg (fun x ↦ boxView (cylinderMove (x • markDir m))) eu.symm) (heq_of_eq ?_)) rfl)
    exact (congrArg (· • fderiv ℝ (boxView ∘ cylinderMove) (ρ • markDir m) (markDir m))
      (by field_simp)).trans (smul_smul (a / (hi m - lo m)) (markSign m * (hi m - lo m)) _).symm
  · obtain ⟨m, u, hu, a, ha, rfl⟩ := mem_iUnion.1 hd
    have hmem := hRmem m.1 u hu
    have hw := sub_pos.2 (hlt m.1)
    refine ⟨(mem_ribbons_viewedCylinder r l).2 ⟨m.1, m.2, R m.1 u,
      ⟨(hlo m.1).trans hmem.1, hmem.2.trans (hhi m.1)⟩, a * (hi m.1 - lo m.1), mul_pos ha hw, ?_⟩,
      (hbox _ _).2 hmem⟩
    rw [hv m u hu]
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    exact (smul_smul a (markSign m.1 * (hi m.1 - lo m.1)) _).trans (congrArg
      (· • fderiv ℝ (boxView ∘ cylinderMove) (R m.1 u • markDir m.1) (markDir m.1)) (by ring))

/-- In the cube the moved cylinder is a drawing of vertical strands. -/
theorem isDrawing_cylinder {δ : ℝ} (hδ : 0 ≤ δ) :
    IsDrawing ((((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).restrict
          (columnBox (-(1 + δ)) (1 + δ))).restrict closedBox) (unitPlainDiagram r l) := by
  have hsub : closedBox ⊆ columnBox (-(1 + δ)) (1 + δ) := fun z h ↦ ⟨h 0, h 2,
    by linarith [(abs_le.1 (h 1)).1], by linarith [(abs_le.1 (h 1)).2]⟩
  rw [RibbonPicture.restrict_restrict _ hsub]
  set V := ((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)))
  have hc : V.coupons = ∅ := by
    simp [V, RibbonPicture.map, RibbonPicture.coupons, coupons_cylinderPicture r l]
  have hpre : ∀ y ∈ Icc (-1 : ℝ) 1, preHeight y ∈ Icc (7 / 50 : ℝ) (29 / 10) := fun y hy ↦ by
    simp only [preHeight]; constructor <;> linarith [hy.1, hy.2]
  have hset : ∀ z, z ∈ (V.restrict closedBox).ribbonSet ↔
      ∃ m ∈ cylinderMarks l, z ∈ cylinderStrand m '' Icc (-1) 1 := fun z ↦ by
    constructor
    · rintro ⟨d, ⟨hd, hin⟩, rfl⟩
      obtain ⟨m, hm, ρ, -, a, -, rfl⟩ := (mem_ribbons_viewedCylinder r l).1 hd
      exact ⟨m, mem_cylinderMarks.2 hm, _, viewY_mem_iff.2 (cylinderPoint_mem_closedBox.1 hin),
        (boxView_cylinderMove_markDir ρ m).symm⟩
    · rintro ⟨m, hm, y, hy, rfl⟩
      obtain ⟨hm0, hm1⟩ : (3 / 5 : ℝ) ≤ (![3 / 5, 1, 3 / 5] : Fin 3 → ℝ) m ∧
          (![3 / 5, 1, 3 / 5] : Fin 3 → ℝ) m ≤ 1 := by
        obtain rfl | rfl | rfl := fin_three m <;> simp <;> norm_num
      obtain ⟨h0, h1⟩ := hpre y hy
      obtain ⟨ρ, hρ, eρ⟩ := exists_cylinderRadius_eq (g := preHeight y / ![3 / 5, 1, 3 / 5] m)
        ⟨(le_div_iff₀ (by linarith)).2 (by linarith), (div_le_iff₀ (by linarith)).2 (by linarith)⟩
      have e : boxView (cylinderMove (ρ • markDir m)) = cylinderStrand m y := by
        rw [boxView_cylinderMove_markDir, eρ, div_mul_cancel₀ _ (by linarith), viewY_preHeight]
      exact ⟨_, ⟨(mem_ribbons_viewedCylinder r l).2
        ⟨m, mem_cylinderMarks.1 hm, ρ, hρ, 1, one_pos, rfl⟩,
          show boxView (cylinderMove (ρ • markDir m)) ∈ closedBox from
            e ▸ cylinderStrand_mem_box hy⟩, e⟩
  have hord : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ m m', m < m' →
      cylinderStrand m' y 0 < cylinderStrand m y 0 := fun y hy ↦
    (cylinderStrand_zero ⟨by linarith [(hpre y hy).1], by linarith [(hpre y hy).2]⟩).2
  refine ⟨?_, ?_, isOfArcs_cylinder r l⟩
  · rintro z (hz | hz)
    · obtain ⟨m, -, y, hy, rfl⟩ := (hset z).1 hz
      obtain ⟨hy1, hy2⟩ := hpre y hy
      refine ⟨(cylinderStrand_zero ⟨by linarith, by linarith⟩).1 m,
        cylinderStrand_mem_box hy 1, ?_⟩
      rw [(cylinderStrand_one m y).2, abs_zero]
      exact one_pos
    · obtain ⟨c, ⟨hc', -⟩, -⟩ := mem_iUnion₂.1 hz
      rw [hc] at hc'
      exact hc'.elim
  · show Skein.IsVertical ((V.restrict closedBox).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1})
      (unitEnds r l) (-1) 1
    rw [show (V.restrict closedBox).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1} = V.restrict closedBox from
      Prod.ext (Set.ext fun d ↦ ⟨And.left, fun h ↦ ⟨h, abs_le.1 (h.2 1)⟩⟩)
        (by simp [RibbonPicture.restrict, RibbonPicture.coupons, hc])]
    set L := (cylinderMarks l).map fun m ↦ (markTip r l m, cylinderStrand m) with hL
    rw [show unitEnds r l = L.map Prod.fst by
      rw [hL, List.map_map, ← map_markTip_cylinder r l]; rfl]
    refine Skein.RibbonTangle.isVertical_of_list L
      (by simp [RibbonPicture.restrict, RibbonPicture.coupons, hc]) (fun f hf ↦ ?_)
      (fun f hf y _ ↦ ?_) (Set.ext fun z ↦ (hset z).trans ?_) (fun d hd ↦ ?_)
      (fun f hf d hd y hy e ↦ ?_) ?_
    · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hf
      exact (continuous_cylinderStrand m).continuousOn
    · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hf
      exact (cylinderStrand_one m y).1
    · simp [hL]
    · obtain ⟨m, -, ρ, hρ, a, ha, rfl⟩ := (mem_ribbons_viewedCylinder r l).1 hd.1
      exact (cylinderPoint_left r l hρ ha).1
    · obtain ⟨m', -, rfl⟩ := List.mem_map.1 hf
      obtain ⟨m, -, ρ, hρ, a, ha, rfl⟩ := (mem_ribbons_viewedCylinder r l).1 hd.1
      change boxView (cylinderMove (ρ • markDir m)) = cylinderStrand m' y at e
      rw [boxView_cylinderMove_markDir] at e
      have ey := congrArg (fun w : E3 ↦ w 1) e
      simp only [(cylinderStrand_one _ _).1] at ey
      rw [ey] at e
      obtain rfl : m = m' := by
        rcases lt_trichotomy m m' with h | h | h
        · exact absurd (congrArg (fun w : E3 ↦ w 0) e)
            (hord y (Ioo_subset_Icc_self hy) _ _ h).ne'
        · exact h
        · exact absurd (congrArg (fun w : E3 ↦ w 0) e)
            (hord y (Ioo_subset_Icc_self hy) _ _ h).ne
      exact (cylinderPoint_left r l hρ ha).2
    · refine List.pairwise_map.2 (List.Pairwise.imp (R := fun i j : Fin 3 ↦ j < i)
        (fun h y hy ↦ hord y hy _ _ h) ?_)
      by_cases h : l = 0 <;> simp [cylinderMarks, gradingSlots, h]

/-- A part of the column in which the radii stand upright is a straight row. -/
private theorem isStraightRow_cylinder_of_upright {place : Fin 3 → ℝ} {n : E3} {A B lo hi : ℝ}
    (hsub : A ≤ lo ∧ hi ≤ B)
    (hmono : (cylinderMarks l).Pairwise fun i j ↦ place i < place j)
    (habs : ∀ m, |place m| < 1)
    (hnear : ∀ m g, viewY (g * ![3 / 5, 1, 3 / 5] m) ∈ Icc lo hi → g ∈ Icc (1 / 8 : ℝ) 5 ∧
      (n = nestCentre 0 ∧ g < 13 / 50 ∨ n = 0 ∧ 1 < g * ![3 / 5, 1, 3 / 5] m) ∧
      boxView (n + g • markDir m) = !₂[place m, viewY (g * ![3 / 5, 1, 3 / 5] m), 0] ∧
      fderiv ℝ boxView (n + g • markDir m) (markDir m) =
        !₂[0, -(50 / 69) * ![3 / 5, 1, 3 / 5] m, 0]) :
    IsStraightRow (((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).restrict (columnBox A B)) (unitEnds r l)
      (rowPlace r (cylinderMarks l) place (map_markTip_cylinder r l)) lo hi := by
  refine isStraightRow_of_marks (map_markTip_cylinder r l) hmono (fun m _ ↦ habs m)
    (by simp [RibbonPicture.restrict, RibbonPicture.map, RibbonPicture.coupons,
      coupons_cylinderPicture r l]) (fun m hm y hy ↦ ?_) fun d hd hU ↦ ?_
  · have hne : (![3 / 5, 1, 3 / 5] : Fin 3 → ℝ) m ≠ 0 := by
      obtain rfl | rfl | rfl := fin_three m <;> simp
    have hgz : preHeight y / ![3 / 5, 1, 3 / 5] m * ![3 / 5, 1, 3 / 5] m = preHeight y :=
      div_mul_cancel₀ _ hne
    obtain ⟨hg, hn, hb, hD⟩ := hnear m (preHeight y / ![3 / 5, 1, 3 / 5] m)
      (by rwa [hgz, viewY_preHeight])
    obtain ⟨ρ, hρ, eρ⟩ := exists_cylinderRadius_eq hg
    rw [← eρ] at hn hb hD hgz
    obtain ⟨b, hb0, e⟩ := exists_cylinderPoint_eq_spoke r l (by linarith [hρ.1]) hn
    have hp := (spokePoint_upright r (d := l) (mul_pos one_pos hb0) hb hD).1
    rw [← e 1, hgz, viewY_preHeight] at hp
    refine ⟨_, ⟨(mem_ribbons_viewedCylinder r l).2
      ⟨m, mem_cylinderMarks.1 hm, ρ, hρ, 1, one_pos, rfl⟩, ?_⟩, hp⟩
    rw [hp]
    exact ⟨by simpa using (habs m).le, by simp, by
      simpa using And.intro (hsub.1.trans hy.1) (hy.2.trans hsub.2)⟩
  · obtain ⟨m, hm, ρ, hρ, a, ha, rfl⟩ := (mem_ribbons_viewedCylinder r l).1 hd.1
    have h1 : cylinderStrand m (viewY (cylinderRadius ρ * ![3 / 5, 1, 3 / 5] m)) 1 ∈ Icc lo hi :=
      boxView_cylinderMove_markDir ρ m ▸ hU.2.2
    rw [(cylinderStrand_one _ _).1] at h1
    obtain ⟨-, hn, hb, hD⟩ := hnear m _ h1
    obtain ⟨b, hb0, e⟩ := exists_cylinderPoint_eq_spoke r l (by linarith [hρ.1]) hn
    obtain ⟨hleft, hend⟩ := cylinderPoint_left r l (m := m) hρ ha
    obtain ⟨p1, -, p3, p4⟩ := spokePoint_upright r (d := l) (mul_pos ha hb0) hb hD
    rw [← e a] at p1 p3 p4
    exact ⟨m, mem_cylinderMarks.2 hm, by rw [p1]; simp, by rw [p1]; simp, hleft, hend, p3, p4⟩

variable {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4000)

include hδ hδ' in
/-- Below the cube the heads stand upright. -/
theorem isStraightRow_cylinder_heads :
    IsStraightRow (((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).restrict (columnBox (-(1 + δ)) (1 + δ)))
      (unitEnds r l) (rowPlace r (cylinderMarks l) headPlace (map_markTip_cylinder r l))
      (-(1 + δ)) (-1) := by
  refine isStraightRow_cylinder_of_upright r l (n := 0) ⟨le_rfl, by linarith⟩ ?_ (fun m ↦ ?_)
    fun m g hg ↦ ?_
  · by_cases h : l = 0 <;> simp [cylinderMarks, gradingSlots, headPlace, markSlope, h]
  · obtain rfl | rfl | rfl := fin_three m <;> simp [headPlace, markSlope] <;> norm_num
  · obtain ⟨h0, h1⟩ := hg
    simp only [viewY] at h0 h1
    have hz : |g * ![3 / 5, 1, 3 / 5] m - 29 / 10| < 1 / 2000 := by
      rw [abs_lt]; constructor <;> linarith
    obtain ⟨hz0, hz1⟩ := abs_lt.1 hz
    refine ⟨?_, .inr ⟨rfl, by linarith⟩, boxView_head m hz.le, fderiv_boxView_radius <| by
      filter_upwards [(isOpen_lt (continuous_abs.comp ((continuous_id.mul continuous_const).sub
        continuous_const)) continuous_const).mem_nhds hz] with g' hg'
      exact boxView_head m (le_of_lt hg')⟩
    obtain rfl | rfl | rfl := fin_three m <;> simp at hz0 hz1 <;> constructor <;> linarith

include hδ hδ' in
/-- Above the cube the feet stand upright at the places of the left hole. -/
theorem isStraightRow_cylinder_feet :
    IsStraightRow (((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).restrict (columnBox (-(1 + δ)) (1 + δ)))
      (unitEnds r l)
      (rowPlace r (cylinderMarks l) (fun m ↦ footPlace (0, m)) (map_markTip_cylinder r l))
      1 (1 + δ) := by
  refine isStraightRow_cylinder_of_upright r l (n := nestCentre 0) ⟨by linarith, le_rfl⟩ ?_
    (fun m ↦ ?_) fun m g hg ↦ ?_
  · by_cases h : l = 0 <;>
      simp [cylinderMarks, gradingSlots, footPlace, markSlope, nestCentres, h]
  · obtain rfl | rfl | rfl := fin_three m <;> simp [footPlace, markSlope, nestCentres] <;> norm_num
  · obtain ⟨h0, h1⟩ := hg
    simp only [viewY] at h0 h1
    have hz : |g * ![3 / 5, 1, 3 / 5] m - 7 / 50| < 1 / 2000 := by
      rw [abs_lt]; constructor <;> linarith
    obtain ⟨hz0, hz1⟩ := abs_lt.1 hz
    refine ⟨?_, .inl ⟨rfl, ?_⟩, boxView_foot 0 m hz.le, fderiv_boxView_radius <| by
      filter_upwards [(isOpen_lt (continuous_abs.comp ((continuous_id.mul continuous_const).sub
        continuous_const)) continuous_const).mem_nhds hz] with g' hg'
      exact boxView_foot 0 m (le_of_lt hg')⟩ <;>
    obtain rfl | rfl | rfl := fin_three m <;> simp at hz0 hz1 <;>
      first | linarith | (constructor <;> linarith)

omit hδ hδ' in
/-- A chart that inverts the view of the box near the column carries the picture in the column
back to the moved cylinder. -/
theorem cylinder_column_eq {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : Differentiable ℝ φ)
    (hg : ∀ w ∈ columnBox (-(1 + δ)) (1 + δ), boxView ∘ φ =ᶠ[𝓝 w] id) :
    (cylinderPicture r l).restrict (φ '' columnBox (-(1 + δ)) (1 + δ)) =
      (((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).restrict
          (columnBox (-(1 + δ)) (1 + δ))).map φ :=
  restrict_image_column_eq hφ hg (fun d ↦ direction_proj_cylinder r l) fun c hc ↦ by
    rw [coupons_cylinderPicture] at hc
    exact hc.elim

end Canon.RoundPants

end
