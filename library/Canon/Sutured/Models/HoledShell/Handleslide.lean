/-
A handleslide between diagrams of the holed shell.
-/
import Canon.Lemmas.Manifold3.PantsDegree
import Canon.Lemmas.Topology.CircleWinding
import Canon.Sutured.DiagramMove
import Canon.Sutured.Models.HoledShell.Diagram

/-!
# A handleslide on the holed shell

The diagrams of the holed shell with the round lower circles `|w| = 1/4` and `|w| = 3` have the
other lower circle `|w - 1| = 1/4` and the upper circles in common.  These three round circles
bound the disc of radius `3` with two holes, so each diagram is a handleslide of the other.

## Main results

* `Sutured.HoledShell.isHandleslide_diagram`, `Sutured.HoledShell.isAdmissibleMove_diagram`.
* `Sutured.HoledShell.not_isIsotopy_diagram`: it is no isotopy, the circle sliding past the hole.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Sutured.HoledShell

open Shell (graphCircle)

theorem abs_neg_log_four : 21 / 20 ≤ |(-Real.log 4)| ∧ |(-Real.log 4)| ≤ 3 / 2 := by
  rw [abs_neg, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat,
    abs_of_pos (by linarith [Real.log_two_gt_d9])]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem abs_log_three : 21 / 20 ≤ |Real.log 3| ∧ |Real.log 3| ≤ 3 / 2 := by
  rw [abs_of_pos (Real.log_pos (by norm_num))]
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

/-- The diagram with the small round circle. -/
def smallDiagram : BalancedDiagram sutures := diagram (-Real.log 4) abs_neg_log_four

/-- The diagram with the big round circle. -/
def bigDiagram : BalancedDiagram sutures := diagram (Real.log 3) abs_log_three

theorem range_round (e : ℝ) : range (graphCircle 0 e) = Metric.sphere 0 (Real.exp e) := by
  ext w
  rw [Shell.range_graphCircle, mem_sphere_zero_iff_norm]
  refine ⟨fun ⟨hw, h⟩ => ?_, fun h => ?_⟩
  · rw [← Real.exp_log (norm_pos_iff.2 hw)]
    exact congrArg Real.exp (by simpa [Shell.logRadius] using h)
  · have hw : w ≠ 0 := norm_pos_iff.1 (h ▸ Real.exp_pos e)
    exact ⟨hw, by simp [Shell.logRadius, h]⟩

/-- The lower circles in the plane. -/
theorem range_circleMap_lower (b : ℝ) :
    range (circleMap (lowerTwist b) 0) = Metric.sphere 0 (Real.exp b) ∧
      range (circleMap (lowerTwist b) 1) = Metric.sphere 1 (1 / 4) := by
  refine ⟨range_round b, ?_⟩
  ext w
  have h : w ∈ range (circleMap (lowerTwist b) 1) ↔
      4 * (w - 1) ∈ range (graphCircle 0 0) := by
    refine exists_congr fun u => ⟨fun e => ?_, fun e => ?_⟩
    · rw [← e]
      simp [circleMap, lowerTwist, Complex.real_smul]
    · simp [circleMap, lowerTwist, Complex.real_smul, e]
  rw [h, range_round, mem_sphere_zero_iff_norm, Real.exp_zero, mem_sphere_iff_norm, norm_mul]
  norm_num
  constructor <;> intro h <;> linarith

theorem discWithHoles_subset : Manifold3.discWithHoles 2 ⊆ holedPlane := fun z hz => by
  obtain ⟨-, h0, h1⟩ := Manifold3.mem_discWithHoles_two_iff.1 hz
  exact ⟨fun h => by simp [h] at h0; linarith, by linarith⟩

/-- The pair of pants in the surface. -/
def pants : C(Manifold3.discWithHoles 2, HoledShell) :=
  ⟨fun z => inclusion ⟨z, discWithHoles_subset z.2⟩,
    contMDiff_inclusion.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

/-- A circle of the plane in the pair of pants, as a circle of a diagram. -/
theorem pants_image {T : Twist} (h : ∀ i u, circleMap T i u ∈ holedPlane) (i : Fin 2)
    {c : ℂ} {r : ℝ} (hc : range (circleMap T i) = Metric.sphere c r)
    (hsub : Metric.sphere c r ⊆ Manifold3.discWithHoles 2) :
    pants '' {z | ‖(z : ℂ) - c‖ = r} = range (inclusion ∘ planeCircle h i) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨u, hu⟩ := hc.symm ▸ (mem_sphere_iff_norm.2 hz : (z : ℂ) ∈ Metric.sphere c r)
    exact ⟨u, congrArg inclusion (Subtype.ext hu)⟩
  · rintro ⟨u, rfl⟩
    have hu : circleMap T i u ∈ Metric.sphere c r := hc ▸ mem_range_self u
    exact ⟨⟨_, hsub hu⟩, mem_sphere_iff_norm.1 hu, rfl⟩

/-- The big diagram is a handleslide of the small one. -/
theorem isHandleslide_diagram : BalancedDiagram.IsHandleslide smallDiagram bigDiagram := by
  have hb := abs_neg_log_four
  have hb' := abs_log_three
  obtain ⟨h0, h1⟩ := range_circleMap_lower (-Real.log 4)
  obtain ⟨h0', h1'⟩ := range_circleMap_lower (Real.log 3)
  rw [Real.exp_neg, Real.exp_log (by norm_num)] at h0
  rw [Real.exp_log (by norm_num)] at h0'
  have hl : ∀ i u, circleMap (lowerTwist (-Real.log 4)) i u ∈ holedPlane := fun i u =>
    (circleMap_mem_holedPlane (isModest_round hb) i u).1
  have hl' : ∀ i u, circleMap (lowerTwist (Real.log 3)) i u ∈ holedPlane := fun i u =>
    (circleMap_mem_holedPlane (isModest_round hb') i u).1
  have hsame : range (inclusion ∘ planeCircle hl' 1) = range (inclusion ∘ planeCircle hl 1) := by
    have hs : ∀ z ∈ Metric.sphere (1 : ℂ) (1 / 4), z ∈ Manifold3.discWithHoles 2 := fun z hz => by
      rw [mem_sphere_iff_norm] at hz
      have h2 := norm_sub_norm_le z 1
      have h3 := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one] at h2 h3
      rw [norm_sub_rev] at h3
      exact Manifold3.mem_discWithHoles_two_iff.2 ⟨by linarith, by linarith, hz.ge⟩
    rw [← pants_image hl' 1 h1' hs, ← pants_image hl 1 h1 hs]
  have key : ∀ l : Fin 2, l ≠ 0 → l = 1 := by decide
  refine ⟨rfl, rfl, Or.inl ⟨⟨(1 : Fin 2), (0 : Fin 2), Fin.zero_ne_one.symm, fun l hl0 => ?_, pants, ?_, ?_, ?_, ?_⟩,
    fun i => rfl⟩⟩
  · obtain rfl : l = (1 : Fin 2) := key l hl0
    exact hsame
  · exact isEmbedding_inclusion.comp
      (Topology.IsEmbedding.inclusion discWithHoles_subset)
  · rintro _ ⟨z, rfl⟩
    exact ⟨mem_range_self _, notMem_empty _⟩
  · exact fun l h h' => absurd (key l h') h
  · have hpos : ∀ z : ℂ, ‖z‖ = 3 ∨ ‖z‖ = 1 / 4 → z ∈ Manifold3.discWithHoles 2 := fun z hz => by
      have h2 := norm_sub_norm_le z 1
      have h3 := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one] at h2 h3
      rw [norm_sub_rev] at h3
      rcases hz with hz | hz <;>
        exact Manifold3.mem_discWithHoles_two_iff.2 ⟨by linarith, by linarith, by linarith⟩
    have e3 : pants '' {z | ‖(z : ℂ)‖ = 3} = range (inclusion ∘ planeCircle hl' 0) := by
      rw [← pants_image hl' 0 h0' fun z hz => hpos z (Or.inl (mem_sphere_zero_iff_norm.1 hz))]
      simp only [sub_zero]
    have e0 : pants '' {z | ‖(z : ℂ)‖ = 1 / 4} = range (inclusion ∘ planeCircle hl 0) := by
      rw [← pants_image hl 0 (by rw [h0]; norm_num) fun z hz =>
        hpos z (Or.inr (mem_sphere_zero_iff_norm.1 hz))]
      simp only [sub_zero]
    have e1 : pants '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = range (inclusion ∘ planeCircle hl 1) :=
      pants_image hl 1 h1 fun z hz => by
        rw [mem_sphere_iff_norm] at hz
        have h2 := norm_sub_norm_le z 1
        have h3 := norm_sub_norm_le (1 : ℂ) z
        rw [norm_one] at h2 h3
        rw [norm_sub_rev] at h3
        exact Manifold3.mem_discWithHoles_two_iff.2 ⟨by linarith, by linarith, hz.ge⟩
    rw [e3, e0, e1]
    show ({range (inclusion ∘ planeCircle hl' 0), range (inclusion ∘ planeCircle hl 0),
        range (inclusion ∘ planeCircle hl 1)} : Set (Set HoledShell)) =
      {range (inclusion ∘ planeCircle hl 1), range (inclusion ∘ planeCircle hl 0),
        range (inclusion ∘ planeCircle hl' 0)}
    ext s
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto

/-- Both being admissible, the two diagrams are one admissible move apart. -/
theorem isAdmissibleMove_diagram :
    BalancedDiagram.IsAdmissibleMove smallDiagram bigDiagram :=
  ⟨isAdmissible_diagram _, isAdmissible_diagram _, Or.inr (Or.inl isHandleslide_diagram)⟩

/-- Any two lower circles of the two diagrams with the index `0` differ. -/
theorem range_lowerInM_zero_ne :
    range (smallDiagram.lowerInM (0 : Fin 2)) ≠ range (bigDiagram.lowerInM (0 : Fin 2)) := by
  intro h
  obtain ⟨u, hu⟩ := h ▸ mem_range_self (1 : Circle)
  have h' : (circleMap (lowerTwist (Real.log 3)) 0 u) = circleMap (lowerTwist (-Real.log 4)) 0 1 :=
    congrArg Subtype.val (isEmbedding_inclusion.injective hu)
  have := congrArg norm h'
  simp [circleMap, lowerTwist, Shell.norm_graphCircle, Real.exp_log, Real.exp_neg] at this
  norm_num at this

/-- The translation that moves `1` to the origin, faded out at the distance `3`, negated. -/
def unwind (w : ℂ) : ℂ := (min 1 (max 0 (3 - ‖w‖)) : ℝ) - w

theorem unwind_ne_zero {w : ℂ} (hw : w ≠ 1) : unwind w ≠ 0 := fun h => by
  set c : ℝ := min 1 (max 0 (3 - ‖w‖)) with hc
  have hwc : w = (c : ℂ) := (sub_eq_zero.1 h).symm
  have h0 : 0 ≤ c := le_min zero_le_one (le_max_left _ _)
  have h1 : c ≤ 1 := min_le_left _ _
  rw [hwc, Complex.norm_real, Real.norm_of_nonneg h0,
    min_eq_left ((show (1 : ℝ) ≤ 3 - c by linarith).trans (le_max_right _ _))] at hc
  exact hw (by rw [hwc, hc, Complex.ofReal_one])

/-- The handleslide is no isotopy: one circle winds around the hole, the other does not. -/
theorem not_isIsotopy_diagram : ¬ BalancedDiagram.IsIsotopy smallDiagram bigDiagram := by
  rintro ⟨_, -, ⟨F, hF, h0, h1, ht⟩, -⟩
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  set F' := F (0 : Fin 2)
  have hmem : ∀ p, F' p ∈ range inclusion := fun p =>
    (((ht p.1).1 (0 : Fin 2)).2 ⟨p.2, rfl⟩).1
  set f : unitInterval × Circle → Plane := fun p =>
    isEmbedding_inclusion.toHomeomorph.symm ⟨F' p, hmem p⟩
  have hfc : Continuous f := isEmbedding_inclusion.toHomeomorph.symm.continuous.comp
    ((hF (0 : Fin 2)).subtype_mk hmem)
  have hfF : ∀ p, inclusion (f p) = F' p := fun p =>
    congrArg Subtype.val (isEmbedding_inclusion.toHomeomorph.apply_symm_apply ⟨F' p, hmem p⟩)
  have hends : ∀ (t : unitInterval) {b : ℝ} (hl : ∀ i u, circleMap (lowerTwist b) i u ∈ holedPlane),
      (range fun u => F' (t, u)) = range (inclusion ∘ planeCircle hl 0) →
        (range fun u => (f (t, u) : ℂ)) = Metric.sphere 0 (Real.exp b) := fun t b hl h => by
    rw [← (range_circleMap_lower b).1]
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := h ▸ (mem_range_self u : F' (t, u) ∈ range fun u => F' (t, u))
      exact ⟨v, congrArg Subtype.val (isEmbedding_inclusion.injective
        (hv.trans (hfF (t, u)).symm))⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨u, hu⟩ := h.symm ▸ (mem_range_self v :
        (inclusion ∘ planeCircle hl 0) v ∈ range (inclusion ∘ planeCircle hl 0))
      exact ⟨u, congrArg Subtype.val (isEmbedding_inclusion.injective ((hfF (t, u)).trans hu))⟩
  have hsmall := hends 0 (fun i u => (circleMap_mem_holedPlane (isModest_round abs_neg_log_four) i u).1)
    (h0 (0 : Fin 2))
  have hbig := hends 1 (fun i u => (circleMap_mem_holedPlane (isModest_round abs_log_three) i u).1)
    (h1 (0 : Fin 2))
  rw [Real.exp_neg, Real.exp_log (by norm_num)] at hsmall
  rw [Real.exp_log (by norm_num)] at hbig
  have hsm : ∀ u, ‖(f (0, u) : ℂ)‖ = 4⁻¹ := fun u =>
    mem_sphere_zero_iff_norm.1 (hsmall.subset (mem_range_self u))
  have hbg : ∀ u, unwind (f (1, u)) = -(f (1, u) : ℂ) := fun u => by
    simp [unwind, mem_sphere_zero_iff_norm.1 (hbig.subset (mem_range_self u))]
  refine Circle.false_of_homotopy_punctured (G := fun p => unwind (f p)) (a := 0) (b := 1)
    (R := 3) ?_ (fun p => unwind_ne_zero fun h => ?_) (fun u => ?_) (by norm_num)
    (fun u v huv => ((ht 1).1 (0 : Fin 2)).1.injective ?_) ?_
  · exact ((Complex.continuous_ofReal.comp (continuous_const.min (continuous_const.max
      (continuous_const.sub continuous_norm)))).sub continuous_id).comp
        (continuous_subtype_val.comp hfc)
  · have := (f p).2.2
    norm_num [h] at this
  · have hre := (Complex.re_le_norm (f (0, u) : ℂ)).trans_eq (hsm u)
    simp [unwind, hsm u]
    norm_num
    exact ⟨by linarith, Or.inr (by linarith)⟩
  · simp only [hbg, neg_inj] at huv
    show F' (1, u) = F' (1, v)
    rw [← hfF, ← hfF, Subtype.ext huv]
  · ext w
    simp only [hbg, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl⟩
      rw [norm_neg]
      exact mem_sphere_zero_iff_norm.1 (hbig.subset (mem_range_self u))
    · intro hw
      obtain ⟨u, hu⟩ := hbig.symm.subset
        (mem_sphere_zero_iff_norm.2 ((norm_neg w).trans hw) : -w ∈ Metric.sphere (0 : ℂ) 3)
      exact ⟨u, by rw [show (f (1, u) : ℂ) = -w from hu, neg_neg]⟩

/-- Each lower circle crosses the upper circle with the same index. -/
theorem nonempty_inter_circles {b : ℝ} (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) (i : Fin 2) :
    (range ((diagram b hb).lowerInM i) ∩ range ((diagram b hb).upperInM i)).Nonempty := by
  set c := -b / 2
  have hc : c ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_neg, abs_two]
    linarith [hb.2]
  have hu : (⟨c, Real.sqrt (1 - c ^ 2)⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm]
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (sub_nonneg.2 hc), add_sub_cancel,
      Real.sqrt_one]
  obtain ⟨u, h⟩ : ∃ u : Circle, circleMap upperTwist i u = circleMap (lowerTwist b) i u := by
    fin_cases i
    · refine ⟨⟨_, hu⟩, ?_⟩
      simp [circleMap, upperTwist, lowerTwist, graphCircle, c]
      left
      congr 1
      ring
    · refine ⟨⟨Complex.I, by simp [Submonoid.unitSphere]⟩, ?_⟩
      simp [circleMap, upperTwist, lowerTwist, graphCircle]
  exact ⟨_, ⟨u, rfl⟩, u, congrArg inclusion (Subtype.ext h)⟩

end Sutured.HoledShell
