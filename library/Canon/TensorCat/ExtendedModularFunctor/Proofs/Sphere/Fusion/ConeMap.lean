/-
Maps of the ball given in the cube over the face.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CylinderCut.Charts
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.DrawnBall
import Canon.DGGPR.Proofs.Spanning.Neck.SphereCut

/-!
# Maps given in the cube

The cone over the plane in front puts coordinates `(x, y, z)` on the front half of space, the
height `z` being the distance from the centre.  A map of these coordinates which is the identity
over the complement of a compact set of the plane and keeps the small heights gives a map of the
ball.

## Main definitions

* `BordismPresentation.ModularFunctor.cubeSpace`, `spaceCube`: the coordinates.
* `BordismPresentation.ModularFunctor.coneMap f`: the map of space given by `f`.

## Main results

* `BordismPresentation.ModularFunctor.continuousOn_coneMap`, `injOn_coneMap`,
  `mem_image_coneMap_iff`.
-/

open scoped ContDiff Topology
open Set Filter Function RibbonGraphB
open DGGPR DGGPR.Spanning

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The cube in space, the top face to the sphere in front. -/
def cubeSpace (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ballCone true (turnSpace p)

/-- The coordinates of a point of space in front. -/
def spaceCube (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.2.2 / v.2.1 + 1 / 2, v.1 / -v.2.1 + 1 / 2, √(sqRadius v))

theorem contDiff_cubeSpace : ContDiff ℝ ∞ cubeSpace :=
  (contDiff_ballCone true).comp contDiff_turnSpace

/-- The cube in coordinates. -/
theorem cubeSpace_apply (p : ℝ × ℝ × ℝ) :
    cubeSpace p = ((p.2.2 * planeScale (turnSpace p)) * (p.2.1 - 1 / 2),
      -(p.2.2 * planeScale (turnSpace p)), (p.2.2 * planeScale (turnSpace p)) * (1 / 2 - p.1)) := by
  simp [cubeSpace, ballCone, turnSpace, coneTime]
  refine Or.inl ?_
  ring

theorem sqRadius_cubeSpace (p : ℝ × ℝ × ℝ) : sqRadius (cubeSpace p) = p.2.2 ^ 2 :=
  sqSum_ballCone true (turnSpace p)

theorem cubeSpace_front {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) : (cubeSpace p).2.1 < 0 := by
  rw [cubeSpace_apply]
  exact neg_lt_zero.2 (mul_pos hp (planeScale_pos _))

theorem spaceCube_cubeSpace {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) : spaceCube (cubeSpace p) = p := by
  have hs := (mul_pos hp (planeScale_pos (turnSpace p))).ne'
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (cubeSpace p).2.2 / (cubeSpace p).2.1 + 1 / 2 = p.1
    rw [cubeSpace_apply, div_neg, mul_div_cancel_left₀ _ hs]
    ring
  · show (cubeSpace p).1 / -(cubeSpace p).2.1 + 1 / 2 = p.2.1
    rw [cubeSpace_apply, neg_neg, mul_div_cancel_left₀ _ hs]
    ring
  · show √(sqRadius (cubeSpace p)) = p.2.2
    rw [sqRadius_cubeSpace, Real.sqrt_sq hp.le]

theorem spaceCube_height_pos {v : ℝ × ℝ × ℝ} (hv : v.2.1 < 0) : 0 < (spaceCube v).2.2 := by
  refine Real.sqrt_pos.2 ?_
  unfold sqRadius
  nlinarith [sq_nonneg v.1, sq_nonneg v.2.2, mul_pos_of_neg_of_neg hv hv]

theorem spaceCube_height_le_one_iff {v : ℝ × ℝ × ℝ} :
    (spaceCube v).2.2 ≤ 1 ↔ v ∈ spaceBall 1 := by
  show √(sqRadius v) ≤ 1 ↔ sqRadius v ≤ 1 ^ 2
  rw [Real.sqrt_le_one, one_pow]

theorem cubeSpace_spaceCube {v : ℝ × ℝ × ℝ} (hv : v.2.1 < 0) : cubeSpace (spaceCube v) = v := by
  set d := -v.2.1 with hd
  have hd0 : 0 < d := neg_pos.2 hv
  have hscale : planeScale (turnSpace (spaceCube v)) * √(sqRadius v) = d := by
    have e : (1 : ℝ) + ((turnSpace (spaceCube v)).1 - 1 / 2) ^ 2 +
        ((turnSpace (spaceCube v)).2.1 - 1 / 2) ^ 2 = sqRadius v / d ^ 2 := by
      simp only [turnSpace, spaceCube, sqRadius, hd]
      have hne : v.2.1 ≠ 0 := hv.ne
      field_simp
      ring
    rw [planeScale, e, Real.sqrt_div (sqRadius_nonneg v), Real.sqrt_sq hd0.le, inv_div,
      div_mul_cancel₀]
    exact (Real.sqrt_pos.2 (by unfold sqRadius; nlinarith [sq_nonneg v.1, sq_nonneg v.2.2])).ne'
  rw [cubeSpace_apply, show (spaceCube v).2.2 = √(sqRadius v) from rfl, mul_comm _ (planeScale _),
    hscale]
  have hne : v.2.1 ≠ 0 := hv.ne
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [spaceCube, hd] <;> field_simp

theorem contDiffAt_spaceCube {v : ℝ × ℝ × ℝ} (hv : v.2.1 < 0) : ContDiffAt ℝ ∞ spaceCube v := by
  have h0 : sqRadius v ≠ 0 :=
    (by unfold sqRadius; nlinarith [sq_nonneg v.1, sq_nonneg v.2.2] : 0 < sqRadius v).ne'
  refine ((contDiffAt_snd.snd.div contDiffAt_snd.fst hv.ne).add contDiffAt_const).prodMk
    (((contDiffAt_fst.div contDiffAt_snd.fst.neg (neg_ne_zero.2 hv.ne)).add
      contDiffAt_const).prodMk (ContDiffAt.sqrt ?_ h0))
  unfold sqRadius
  fun_prop

theorem isOpen_front : IsOpen {v : ℝ × ℝ × ℝ | v.2.1 < 0} :=
  isOpen_lt (continuous_fst.comp continuous_snd) continuous_const

/-- The heights of the ball in front. -/
def cubeSlice : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧ p.2.2 ≤ 1}

theorem cubeSpace_mem_spaceBall {p : ℝ × ℝ × ℝ} (hp : p ∈ cubeSlice) :
    cubeSpace p ∈ spaceBall 1 := by
  show sqRadius _ ≤ 1 ^ 2
  rw [sqRadius_cubeSpace]
  exact pow_le_pow_left₀ hp.1.le hp.2 2

/-- **The map of space given in the cube.** -/
def coneMap (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if v.2.1 < 0 then cubeSpace (f (spaceCube v)) else v

variable {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

theorem coneMap_of_front {v : ℝ × ℝ × ℝ} (hv : v.2.1 < 0) :
    coneMap f v = cubeSpace (f (spaceCube v)) :=
  if_pos hv

theorem coneMap_of_not_front {v : ℝ × ℝ × ℝ} (hv : ¬v.2.1 < 0) : coneMap f v = v :=
  if_neg hv

theorem coneMap_cubeSpace {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) :
    coneMap f (cubeSpace p) = cubeSpace (f p) := by
  rw [coneMap_of_front (cubeSpace_front hp), spaceCube_cubeSpace hp]

/-- Where `f` is the identity so is the map. -/
theorem coneMap_eq_self {v : ℝ × ℝ × ℝ} (h : v.2.1 < 0 → f (spaceCube v) = spaceCube v) :
    coneMap f v = v := by
  by_cases hv : v.2.1 < 0
  · rw [coneMap_of_front hv, h hv, cubeSpace_spaceCube hv]
  · exact coneMap_of_not_front hv

/-- **Continuity** of the map. -/
theorem continuousOn_coneMap (hf : ContinuousOn f cubeSlice) {R : ℝ}
    (hout : ∀ p ∈ cubeSlice, R ≤ |p.1 - 1 / 2| + |p.2.1 - 1 / 2| → f p = p) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ p ∈ cubeSlice, p.2.2 ≤ c → (f p).2.2 = p.2.2) :
    ContinuousOn (coneMap f) (spaceBall 1) := by
  intro v hv
  by_cases hfront : v.2.1 < 0
  · have hs : spaceCube v ∈ cubeSlice :=
      ⟨spaceCube_height_pos hfront, spaceCube_height_le_one_iff.2 hv⟩
    have h1 : ContinuousWithinAt spaceCube (spaceBall 1 ∩ {w | w.2.1 < 0}) v :=
      (contDiffAt_spaceCube hfront).continuousAt.continuousWithinAt
    have h2 : ContinuousWithinAt (fun w => cubeSpace (f (spaceCube w)))
        (spaceBall 1 ∩ {w | w.2.1 < 0}) v :=
      contDiff_cubeSpace.continuous.continuousAt.comp_continuousWithinAt
        ((hf _ hs).comp h1 fun w hw =>
          ⟨spaceCube_height_pos hw.2, spaceCube_height_le_one_iff.2 hw.1⟩)
    exact (continuousWithinAt_inter (isOpen_front.mem_nhds hfront)).1
      (h2.congr (fun w hw => coneMap_of_front hw.2) (coneMap_of_front hfront))
  rcases eq_or_ne v 0 with rfl | hv0
  · -- near the centre the distance from it is kept
    have hsq : ∀ᶠ w in 𝓝[spaceBall 1] (0 : ℝ × ℝ × ℝ),
        sqRadius (coneMap f w) = sqRadius w := by
      have hlt : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), sqRadius w < c ^ 2 :=
        (isOpen_lt (by unfold sqRadius; fun_prop) continuous_const).mem_nhds
          (show sqRadius 0 < c ^ 2 by simp [sqRadius]; positivity)
      filter_upwards [hlt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw'
      by_cases h : w.2.1 < 0
      · have hle : (spaceCube w).2.2 ≤ c := Real.sqrt_le_iff.2 ⟨hc.le, hw.le⟩
        rw [coneMap_of_front h, sqRadius_cubeSpace,
          hlow _ ⟨spaceCube_height_pos h, spaceCube_height_le_one_iff.2 hw'⟩ hle]
        exact Real.sq_sqrt (sqRadius_nonneg w)
      · rw [coneMap_of_not_front h]
    rw [ContinuousWithinAt, coneMap_of_not_front hfront, tendsto_zero_iff_norm_tendsto_zero]
    have hb : ∀ w : ℝ × ℝ × ℝ, ‖w‖ ≤ √(sqRadius w) := fun w => by
      simp only [Prod.norm_def, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, max_le_iff]
      unfold sqRadius
      refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩ <;>
        nlinarith [sq_nonneg w.1, sq_nonneg w.2.1, sq_nonneg w.2.2]
    refine squeeze_zero' (Eventually.of_forall fun w => norm_nonneg _)
      (hsq.mono fun w hw => (hb _).trans (le_of_eq (congrArg Real.sqrt hw))) ?_
    have hc' : Continuous fun w : ℝ × ℝ × ℝ => √(sqRadius w) := by
      unfold sqRadius
      fun_prop
    simpa [sqRadius] using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
  -- near the plane behind the face nothing moves
  have hev : ∀ᶠ w in 𝓝[spaceBall 1] v, coneMap f w = w := by
    have hopen : ∀ᶠ w in 𝓝 v, 0 < w.2.1 ∨ (R + 1) * |w.2.1| < |w.1| + |w.2.2| := by
      rcases (not_lt.1 hfront).eq_or_lt with h | h
      · have hpos : (R + 1) * |v.2.1| < |v.1| + |v.2.2| := by
          rw [← h, abs_zero, mul_zero]
          by_contra hle
          refine hv0 (Prod.ext ?_ (Prod.ext h.symm ?_)) <;>
            [exact abs_eq_zero.1 (by linarith [abs_nonneg v.1, abs_nonneg v.2.2]);
              exact abs_eq_zero.1 (by linarith [abs_nonneg v.1, abs_nonneg v.2.2])]
        have ho : IsOpen {w : ℝ × ℝ × ℝ | (R + 1) * |w.2.1| < |w.1| + |w.2.2|} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        exact eventually_of_mem (ho.mem_nhds hpos) fun w hw => Or.inr hw
      · have ho : IsOpen {w : ℝ × ℝ × ℝ | 0 < w.2.1} :=
          isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
        exact eventually_of_mem (ho.mem_nhds h) fun w hw => Or.inl hw
    filter_upwards [hopen.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw'
    refine coneMap_eq_self fun h => hout _
      ⟨spaceCube_height_pos h, spaceCube_height_le_one_iff.2 hw'⟩ ?_
    rcases hw with hw | hw
    · exact absurd h (not_lt.2 hw.le)
    · have e : |(spaceCube w).1 - 1 / 2| + |(spaceCube w).2.1 - 1 / 2| =
          (|w.2.2| + |w.1|) / |w.2.1| := by
        simp [spaceCube, abs_div, add_div]
      rw [e, le_div_iff₀ (abs_pos.2 h.ne)]
      nlinarith [abs_nonneg w.2.1]
  exact (continuousWithinAt_id.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hv) :)

/-- **Injectivity** of the map. -/
theorem injOn_coneMap (hf : InjOn f cubeSlice) (hpos : ∀ p ∈ cubeSlice, 0 < (f p).2.2) :
    InjOn (coneMap f) (spaceBall 1) := by
  intro v hv w hw h
  have hmem : ∀ {u : ℝ × ℝ × ℝ}, u ∈ spaceBall 1 → u.2.1 < 0 → spaceCube u ∈ cubeSlice :=
    fun hu hf => ⟨spaceCube_height_pos hf, spaceCube_height_le_one_iff.2 hu⟩
  by_cases hvf : v.2.1 < 0 <;> by_cases hwf : w.2.1 < 0
  · rw [coneMap_of_front hvf, coneMap_of_front hwf] at h
    have h' := congrArg spaceCube h
    rw [spaceCube_cubeSpace (hpos _ (hmem hv hvf)), spaceCube_cubeSpace (hpos _ (hmem hw hwf))]
      at h'
    rw [← cubeSpace_spaceCube hvf, hf (hmem hv hvf) (hmem hw hwf) h', cubeSpace_spaceCube hwf]
  · rw [coneMap_of_front hvf, coneMap_of_not_front hwf] at h
    exact absurd (h ▸ cubeSpace_front (hpos _ (hmem hv hvf))) hwf
  · rw [coneMap_of_not_front hvf, coneMap_of_front hwf] at h
    exact absurd (h ▸ cubeSpace_front (hpos _ (hmem hw hwf))) hvf
  · rwa [coneMap_of_not_front hvf, coneMap_of_not_front hwf] at h

/-- **The image** of the ball under the map. -/
theorem mem_image_coneMap_iff (hpos : ∀ p ∈ cubeSlice, 0 < (f p).2.2) {v : ℝ × ℝ × ℝ} :
    v ∈ coneMap f '' spaceBall 1 ↔
      (¬v.2.1 < 0 ∧ v ∈ spaceBall 1) ∨ v.2.1 < 0 ∧ spaceCube v ∈ f '' cubeSlice := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    by_cases h : w.2.1 < 0
    · have hs : spaceCube w ∈ cubeSlice :=
        ⟨spaceCube_height_pos h, spaceCube_height_le_one_iff.2 hw⟩
      rw [coneMap_of_front h]
      exact Or.inr ⟨cubeSpace_front (hpos _ hs), _, hs, (spaceCube_cubeSpace (hpos _ hs)).symm⟩
    · rw [coneMap_of_not_front h]
      exact Or.inl ⟨h, hw⟩
  · rintro (⟨h, hv⟩ | ⟨h, p, hp, e⟩)
    · exact ⟨v, hv, coneMap_of_not_front h⟩
    · exact ⟨cubeSpace p, cubeSpace_mem_spaceBall hp,
        by rw [coneMap_cubeSpace hp.1, e, cubeSpace_spaceCube h]⟩

end BordismPresentation.ModularFunctor

end
