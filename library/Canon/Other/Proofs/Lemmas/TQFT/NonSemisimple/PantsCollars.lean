import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsCobordism

/-!
# The collars of the round pants are adapted

Within the collars the arcs of the round pants are straight along radii, with fields the distance
from the centre times the signed vectors of the marked points, and the coupon is far away. So the
incoming and the outgoing collar of the round pants are adapted.

## Main results

* `Canon.RoundPants.hasAdaptedCollar_cobordism`,
  `Canon.RoundPants.hasAdaptedInCollar_cobordism`.
-/

noncomputable section

open Set Function Module Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open SphereCurves (sphere₂)
open DecoratedSurface (gradingSphere gradingPoint)
open Bordism (endTime)
open RadialCollar (radius)

/-- The rate at which the distance from the centre changes along an arc that leaves a sphere at a
place, the spheres in the order left, right, large. -/
def endRate : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, 5 / 4, 3], ![3, 5 / 4, 1 / 2], ![-1 / 2, -5 / 4, -1 / 2]]

/-- The centre of a sphere, the spheres in the order left, right, large. -/
abbrev boundingCentre (s : Fin 3) : EuclideanSpace ℝ (Fin 3) := planePoint (![-2, 2, 0] s) 0

/-- Near its end on a sphere an arc runs along a radius, with the vector of the place as field. -/
theorem straight_end (δ : ℝ) (s j : Fin 3) {t : ℝ} (h : endTime (sphereEnd (s, j)).2 t < 3 / 10) :
    core δ (sphereEnd (s, j)).1 t = boundingCentre s +
        (![1, 1, 4] s + endRate s j * endTime (sphereEnd (s, j)).2 t) •
          ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)) ∧
      speed δ (sphereEnd (s, j)).1 t =
        ((if (sphereEnd (s, j)).2 = 0 then (1 : ℝ) else -1) * endRate s j) •
          ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)) ∧
      field δ (sphereEnd (s, j)).1 t =
        ((![1, 1, 4] s + endRate s j * endTime (sphereEnd (s, j)).2 t) *
            if ![true, true, false] j then (1 : ℝ) else -1) •
          sphereIncl (gradingPoint j).proj (gradingPoint j).2 := by
  obtain ⟨hy, hu⟩ := gradingPoint_plane j
  simp only [hu]
  simp only [hy]
  have hadd : ∀ a b c : ℝ, planePoint a 0 + planePoint b c = planePoint (a + b) c := fun a b c ↦ by
    ext m; fin_cases m <;> simp [planePoint]
  have hs : ∀ c x z : ℝ,
      @HSMul.hSMul ℝ (EuclideanSpace ℝ (Fin (2 + 1))) (EuclideanSpace ℝ (Fin (2 + 1))) _ c
        (planePoint x z) = planePoint (c * x) (c * z) := smul_planePoint
  simp only [boundingCentre, core, field, speed, planeFraming_planePoint, hs, hadd, planePoint_inj]
  obtain rfl | rfl | rfl := fin_three s <;> obtain rfl | rfl | rfl := fin_three j <;>
    simp [sphereEnd, endTime] at h ⊢ <;>
    first
    | (have h' : t ≤ 3 / 10 := h.le
       simp [coreX, coreZ, speedX, speedZ, bandScale, endRate, bend, step_of_le h',
         deriv_step_of_mem (Or.inl h), squareHalf]
       norm_num
       constructorm* _ ∧ _ <;> linarith)
    | (have h' : 7 / 10 ≤ t := by linarith
       simp [coreX, coreZ, speedX, speedZ, bandScale, endRate, bend, step_of_ge h',
         deriv_step_of_mem (Or.inr (show 7 / 10 < t by linarith)), squareHalf]
       norm_num
       constructorm* _ ∧ _ <;> linarith)

/-- In the collar of the left sphere an arc is near its end there. -/
theorem exists_end_left {δ : ℝ} (hδ : δ ∈ Icc 0 portOffset) {i : Fin 6} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : (coreX δ i t + 2) ^ 2 + coreZ i t ^ 2 < 676 / 625) :
    ∃ j, (sphereEnd (0, j)).1 = i ∧ endTime (sphereEnd (0, j)).2 t < 3 / 10 := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨c1, c2⟩, c3, c4⟩, d1, d3, d4⟩ :=
    core_bounds δ ht
  obtain ⟨⟨e1, e2⟩, f1, f3, ⟨e3, e4⟩, -⟩ := leg_bounds hδ ht
  have := squareHalf_pos
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i
  · refine ⟨0, rfl, ?_⟩
    show 1 - t < 3 / 10
    by_contra hc
    have hs := (step_mem t).2
    simp [coreX, coreZ] at h
    nlinarith
  · refine ⟨2, rfl, ?_⟩
    show t < 3 / 10
    by_contra hc
    simp [coreX] at h
    nlinarith [sq_nonneg (coreZ 1 t)]
  · nlinarith
  · nlinarith
  · refine ⟨1, rfl, ?_⟩
    show 1 - t < 3 / 10
    by_contra hc
    simp [coreZ, squareHalf] at h
    nlinarith [sq_nonneg (coreX δ 4 t + 2)]
  · nlinarith [hδ.1]

/-- In the collar of the right sphere an arc is near its end there. -/
theorem exists_end_right {δ : ℝ} (hδ : δ ∈ Icc 0 portOffset) {i : Fin 6} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : (coreX δ i t - 2) ^ 2 + coreZ i t ^ 2 < 676 / 625) :
    ∃ j, (sphereEnd (1, j)).1 = i ∧ endTime (sphereEnd (1, j)).2 t < 3 / 10 := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨c1, c2⟩, c3, c4⟩, d1, d3, d4⟩ :=
    core_bounds δ ht
  obtain ⟨⟨e1, e2⟩, f1, f3, ⟨e3, e4⟩, -⟩ := leg_bounds hδ ht
  have := squareHalf_pos
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i
  · nlinarith
  · refine ⟨0, rfl, ?_⟩
    show 1 - t < 3 / 10
    by_contra hc
    simp [coreX] at h
    nlinarith [sq_nonneg (coreZ 1 t)]
  · refine ⟨2, rfl, ?_⟩
    show t < 3 / 10
    by_contra hc
    have hs := (step_mem t).1
    simp [coreX, coreZ] at h
    nlinarith
  · nlinarith
  · nlinarith [hδ.1]
  · refine ⟨1, rfl, ?_⟩
    show 1 - t < 3 / 10
    by_contra hc
    simp [coreZ, squareHalf] at h
    nlinarith [sq_nonneg (coreX δ 5 t - 2)]

/-- In the collar of the large sphere an arc is near its end there. -/
theorem exists_end_large {δ : ℝ} (hδ : δ ∈ Icc 0 portOffset) {i : Fin 6} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : 961 / 64 < coreX δ i t ^ 2 + coreZ i t ^ 2) :
    ∃ j, (sphereEnd (2, j)).1 = i ∧ endTime (sphereEnd (2, j)).2 t < 3 / 10 := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨c1, c2⟩, c3, c4⟩, d1, d3, d4⟩ :=
    core_bounds δ ht
  obtain ⟨⟨e1, e2⟩, f1, f3, ⟨e3, e4⟩, -⟩ := leg_bounds hδ ht
  have := squareHalf_pos
  have := hδ.1
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i
  · refine ⟨0, rfl, ?_⟩
    show t < 3 / 10
    by_contra hc
    have hs := (step_mem t).1
    simp [coreX, coreZ] at h a1 a2 a3 a4
    nlinarith
  · nlinarith
  · refine ⟨2, rfl, ?_⟩
    show 1 - t < 3 / 10
    by_contra hc
    have hs := (step_mem t).2
    simp [coreX, coreZ] at h c1 c2 c3 c4
    nlinarith
  · refine ⟨1, rfl, ?_⟩
    show t < 3 / 10
    by_contra hc
    simp [coreX, coreZ, squareHalf] at h
    nlinarith [ht.2]
  all_goals nlinarith [squareHalf_le]

theorem lt_radius_large (u : ℝ) : 31 / 8 < radius (-1 / 4) 4 u := by
  have h := RadialCollar.lt_radius (σ := -1 / 4) (a := 4) (by norm_num) (by norm_num) u
  linarith [le_exp_neg_thirtySecond]

theorem radius_small_lt (u : ℝ) : radius (1 / 4) 1 u < 26 / 25 := by
  have h := RadialCollar.radius_lt (σ := 1 / 4) one_pos (by norm_num) u
  linarith [exp_thirtySecond_lt]

theorem radius_sphere_pos (s : Fin 3) (u : ℝ) :
    0 < radius (![1 / 4, 1 / 4, -1 / 4] s) (![1, 1, 4] s) u :=
  RadialCollar.radius_pos (by obtain rfl | rfl | rfl := fin_three s <;> simp) u

/-- In the collar of a sphere an arc is near its end there. -/
theorem exists_end {δ : ℝ} (hδ : δ ∈ Icc 0 portOffset) (s : Fin 3) {i : Fin 6} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {y : UnitSphere 2} {u : ℝ}
    (h : core δ i t = boundingCentre s +
      radius (![1 / 4, 1 / 4, -1 / 4] s) (![1, 1, 4] s) u • (y : EuclideanSpace ℝ (Fin 3))) :
    ∃ j, (sphereEnd (s, j)).1 = i ∧ endTime (sphereEnd (s, j)).2 t < 3 / 10 := by
  have hn := congrArg (fun v ↦ ‖v - boundingCentre s‖ ^ 2) h
  simp only [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
    sq_abs] at hn
  rw [show core δ i t - boundingCentre s = planePoint (coreX δ i t - ![-2, 2, 0] s) (coreZ i t) by
    ext m; fin_cases m <;> simp [core, planePoint], norm_sq_planePoint] at hn
  have hr := radius_sphere_pos s u
  obtain rfl | rfl | rfl := fin_three s <;> simp at hn hr
  · refine exists_end_left hδ ht ?_
    have := radius_small_lt u
    simp at this
    nlinarith
  · refine exists_end_right hδ ht ?_
    have := radius_small_lt u
    simp at this
    nlinarith
  · refine exists_end_large hδ ht ?_
    have := lt_radius_large u
    nlinarith

theorem endRate_mul_pos (s j : Fin 3) (u : ℝ) :
    0 < endRate s j / deriv (radius (![1 / 4, 1 / 4, -1 / 4] s) (![1, 1, 4] s)) u := by
  rw [RadialCollar.deriv_radius]
  have he := Real.exp_pos (![(1 / 4 : ℝ), 1 / 4, -1 / 4] s * collarProfile u / 4)
  have hp := deriv_collarProfile_pos u
  obtain rfl | rfl | rfl := fin_three s <;> obtain rfl | rfl | rfl := fin_three j <;>
    simp [endRate] at he ⊢ <;>
    first
    | positivity
    | (refine div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by norm_num) ?_)
       positivity)

/-- Each distance in the collar of a sphere is taken near the end of each arc that starts there. -/
theorem exists_endTime (δ : ℝ) (s j : Fin 3) {u : ℝ} (hu : 0 ≤ u) :
    ∃ t ∈ Icc (0 : ℝ) 1, core δ (sphereEnd (s, j)).1 t = boundingCentre s +
      radius (![1 / 4, 1 / 4, -1 / 4] s) (![1, 1, 4] s) u •
        ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)) := by
  set e := (radius (![1 / 4, 1 / 4, -1 / 4] s) (![1, 1, 4] s) u - ![1, 1, 4] s) / endRate s j
    with he
  have hne : endRate s j ≠ 0 := by
    obtain rfl | rfl | rfl := fin_three s <;> obtain rfl | rfl | rfl := fin_three j <;>
      simp [endRate]
  have hb : 0 ≤ e ∧ e < 3 / 10 := by
    have h1 := radius_small_lt u
    have h2 := lt_radius_large u
    have h3 := (RadialCollar.le_radius_iff (σ := 1 / 4) (s := u) one_pos (by norm_num)).2 hu
    have h4 := (RadialCollar.radius_le_iff (σ := -1 / 4) (a := 4) (s := u) (by norm_num)
      (by norm_num)).2 hu
    rw [he]
    obtain rfl | rfl | rfl := fin_three s <;> obtain rfl | rfl | rfl := fin_three j <;>
      simp [endRate] at h1 h2 h3 h4 ⊢ <;>
      (norm_num at h1 h2 h3 h4 ⊢; constructor <;> linarith)
  have ht : endTime (sphereEnd (s, j)).2 e ∈ Icc (0 : ℝ) 1 :=
    Bordism.endTime_mem ⟨hb.1, by linarith⟩
  refine ⟨_, ht, ?_⟩
  have h := (straight_end δ s j (t := endTime (sphereEnd (s, j)).2 e)
    (by rw [Bordism.endTime_endTime]; exact hb.2)).1
  rw [Bordism.endTime_endTime, he, mul_div_cancel₀ _ hne, add_sub_cancel] at h
  exact h

/-- The differential of a collar that reads as a radial one. -/
theorem differential_val_collar {f : UnitSphere 2 × EuclideanHalfSpace 1 → domain.Space}
    {c : EuclideanSpace ℝ (Fin 3)} {σ a : ℝ} (ha : 0 < a) (hσ : σ ≠ 0)
    (hv : ∀ p, domain.val (f p) = RadialCollar.halfCollar c σ a p)
    (p : UnitSphere 2 × EuclideanHalfSpace 1)
    (hf : MDifferentiableAt (collarModel 2) (collarModel 2) f p)
    (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (𝓡 3) domain.val (f p)
      (differential (collarModel 2) (collarModel 2) f p (v, w)) =
        (w 0 * deriv (radius σ a) (halfLineCoord p.2)) • (p.1 : EuclideanSpace ℝ (Fin 3)) +
          radius σ a (halfLineCoord p.2) • sphereIncl p.1 v := by
  have h := mfderiv_comp p ((domain.contMDiff_val (f p)).mdifferentiableAt (by simp)) hf
  rw [show domain.val ∘ f = RadialCollar.halfCollar c σ a from funext hv] at h
  refine (DFunLike.congr_fun h (v, w)).symm.trans ?_
  exact (RadialCollar.differential_halfCollar ha hσ p (v, w)).trans
    (RadialCollar.differential_collarMap _ v _)

/-- The differential of the incoming collar at a point of the left sphere. -/
theorem differential_val_inCollar_inl (y : UnitSphere 2) (z : EuclideanHalfSpace 1)
    (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (𝓡 3) domain.val (inCollar (Sum.inl y, z))
      (differential (collarModel 2) (collarModel 2) inCollar (Sum.inl y, z) (v, w)) =
        (w 0 * deriv (radius (1 / 4) 1) (halfLineCoord z)) • (y : EuclideanSpace ℝ (Fin 3)) +
          radius (1 / 4) 1 (halfLineCoord z) • sphereIncl y v := by
  have hi := (mdifferentiableAt_inl (I := 𝓡 2) (M' := UnitSphere 2) y).hasMFDerivAt.prodMap
    (p := (y, z)) (hasMFDerivAt_id (I := 𝓡∂ 1) z)
  have hc := (mdifferentiable_inCollar (Sum.inl y, z)).hasMFDerivAt.comp (y, z) hi
  rw [mfderiv_sumInl (q := y) (p := Sum.inl y)] at hc
  refine Eq.trans ?_ (differential_val_collar (f := inCollar ∘ Prod.map Sum.inl id) one_pos
    (by norm_num) val_collar_left (y, z) hc.mdifferentiableAt v w)
  refine congrArg _ ((DFunLike.congr_fun hc.mfderiv (v, w)).trans ?_).symm
  rw [mfderiv_id]
  rfl

/-- The differential of the incoming collar at a point of the right sphere. -/
theorem differential_val_inCollar_inr (y : UnitSphere 2) (z : EuclideanHalfSpace 1)
    (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (𝓡 3) domain.val (inCollar (Sum.inr y, z))
      (differential (collarModel 2) (collarModel 2) inCollar (Sum.inr y, z) (v, w)) =
        (w 0 * deriv (radius (1 / 4) 1) (halfLineCoord z)) • (y : EuclideanSpace ℝ (Fin 3)) +
          radius (1 / 4) 1 (halfLineCoord z) • sphereIncl y v := by
  have hi := (mdifferentiableAt_inr (I := 𝓡 2) (M := UnitSphere 2) y).hasMFDerivAt.prodMap
    (p := (y, z)) (hasMFDerivAt_id (I := 𝓡∂ 1) z)
  have hc := (mdifferentiable_inCollar (Sum.inr y, z)).hasMFDerivAt.comp (y, z) hi
  rw [mfderiv_sumInr (q' := y)] at hc
  refine Eq.trans ?_ (differential_val_collar (f := inCollar ∘ Prod.map Sum.inr id) one_pos
    (by norm_num) val_collar_right (y, z) hc.mdifferentiableAt v w)
  refine congrArg _ ((DFunLike.congr_fun hc.mfderiv (v, w)).trans ?_).symm
  rw [mfderiv_id]
  rfl

variable (k l : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The arcs that end at the marked points are present. -/
theorem mem_slots_pointSite (x) : (sphereEnd (pointSite k l r x)).1 ∈ slots k l := by
  have h := endOf_mem k l r (.inr ((endEquiv k l r).symm x))
  simpa [endOf] using h

/-- An arc that has an end on a sphere ends there at a marked point. -/
theorem exists_free_end {i : Fin (slots k l).length} {s j : Fin 3}
    (h : (sphereEnd (s, j)).1 = slot k l i) :
    ∃ x, pointSite k l r x = (s, j) ∧
      endpoint k l r (i, (sphereEnd (s, j)).2) = Sum.inr ((endEquiv k l r).symm x) := by
  have hne : ∀ p, sphereEnd p ≠ (3, 1) ∧ sphereEnd p ≠ (4, 0) ∧ sphereEnd p ≠ (5, 0) := by decide
  cases he : endpoint k l r (i, (sphereEnd (s, j)).2) with
  | inl c =>
    exfalso
    obtain ⟨h1, h2, h3⟩ := hne (s, j)
    rcases endpoint_eq_inl k l r he with ⟨hi, hb⟩ | ⟨hi | hi, hb⟩
    · exact h1 (Prod.ext (h.trans hi) hb)
    · exact h2 (Prod.ext (h.trans hi) hb)
    · exact h3 (Prod.ext (h.trans hi) hb)
  | inr e =>
    refine ⟨endEquiv k l r e, ?_, by rw [Equiv.symm_apply_apply]⟩
    have hinj : Function.Injective sphereEnd := by decide
    exact hinj (((endpoint_eq_iff k l r).1 he).trans (Prod.ext h.symm rfl))

/-- In the collar of a sphere the strands are radii, ending at the marked points, with the vectors
of the points as fields. -/
theorem collar_strand (s : Fin 3) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {f : X × EuclideanHalfSpace 1 → domain.Space} {p : X} {y : UnitSphere 2}
    {z : EuclideanHalfSpace 1}
    (hv : domain.val (f (p, z)) = boundingCentre s +
      radius (![1 / 4, 1 / 4, -1 / 4] s) (![1, 1, 4] s) (halfLineCoord z) •
        (y : EuclideanSpace ℝ (Fin 3)))
    (hd : ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
      differential (collarModel 2) (𝓡 3) domain.val (f (p, z))
        (differential (collarModel 2) (collarModel 2) f (p, z) (v, w)) =
          (w 0 * deriv (radius (![1 / 4, 1 / 4, -1 / 4] s) (![1, 1, 4] s)) (halfLineCoord z)) •
              (y : EuclideanSpace ℝ (Fin 3)) +
            radius (![1 / 4, 1 / 4, -1 / 4] s) (![1, 1, 4] s) (halfLineCoord z) • sphereIncl y v)
    {i : Fin (slots k l).length} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (graph k l r).curve (Sum.inr i) t = f (p, z)) :
    ∃ j, (sphereEnd (s, j)).1 = slot k l i ∧ y = (gradingPoint j).proj ∧
      (∃ w : EuclideanSpace ℝ (Fin 1),
        (graph k l r).velocity (Sum.inr i) t =
          differential (collarModel 2) (collarModel 2) f (p, z)
            ((0 : EuclideanSpace ℝ (Fin 2)), w) ∧
        0 < (if (sphereEnd (s, j)).2 = 0 then (1 : ℝ) else -1) * w 0) ∧
      (((graph k l r).band (Sum.inr i) t).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        differential (collarModel 2) (collarModel 2) f (p, z)
          ((if ![true, true, false] j then (1 : ℝ) else -1) • (gradingPoint j).2, 0) := by
  change (band (offset k l) (slot k l i) t).proj = f (p, z) at h
  have hval : core (offset k l) (slot k l i) t = _ :=
    (val_band (offset_mem k l) ht).symm.trans ((congrArg domain.val h).trans hv)
  obtain ⟨j, hj, he⟩ := exists_end (offset_mem k l) s ht hval
  obtain ⟨hc, hspeed, hfield⟩ := straight_end (offset k l) s j he
  rw [hj] at hc hspeed hfield
  set u := halfLineCoord z
  set ρ := ![1, 1, 4] s + endRate s j * endTime (sphereEnd (s, j)).2 t with hρ
  have heq := add_left_cancel (hc.symm.trans hval)
  have hr := radius_sphere_pos s u
  have hρ0 : 0 < ρ := by
    have := (Bordism.endTime_mem (b := (sphereEnd (s, j)).2) ht).1
    rw [hρ]
    obtain rfl | rfl | rfl := fin_three s <;> obtain rfl | rfl | rfl := fin_three j <;>
      simp [endRate] at he this ⊢ <;> linarith
  have hρr : ρ = radius (![1 / 4, 1 / 4, -1 / 4] s) (![1, 1, 4] s) u := by
    have := congrArg (‖·‖) heq
    rwa [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ0, abs_of_pos hr] at this
  rw [hρr] at heq hfield
  have hy : y = (gradingPoint j).proj :=
    Subtype.ext (smul_right_injective _ hr.ne' heq).symm
  subst hy
  set d := deriv (radius (![1 / 4, 1 / 4, -1 / 4] s) (![1, 1, 4] s)) u with hd'
  have hκ := endRate_mul_pos s j u
  rw [← hd'] at hκ
  have hd0 : d ≠ 0 := fun e ↦ by simp [e] at hκ
  have hb := congrArg (fun q ↦ differential (collarModel 2) (𝓡 3) domain.val q) h
  refine ⟨j, hj, rfl, ⟨WithLp.toLp 2 fun _ ↦
    (if (sphereEnd (s, j)).2 = 0 then (1 : ℝ) else -1) * (endRate s j / d), ?_, ?_⟩, ?_⟩
  · refine (domain.bijective_differential_val (f (p, z))).1 ?_
    refine ((congrArg (fun q ↦ differential (collarModel 2) (𝓡 3) domain.val q _) h).symm.trans
      ((differential_val_velocity (offset_mem k l) ht).trans hspeed)).trans ?_
    refine Eq.trans ?_ (hd _ _).symm
    rw [map_zero, smul_zero, add_zero]
    congr 1
    show _ = _ * (endRate s j / d) * d
    rw [mul_assoc, div_mul_cancel₀ _ hd0]
  · show 0 < _ * (_ * (endRate s j / d))
    split_ifs <;> linarith
  · refine (domain.bijective_differential_val (f (p, z))).1 ?_
    refine ((congrArg (fun q ↦ differential (collarModel 2) (𝓡 3) domain.val q _) h).symm.trans
      ((differential_val_band (offset_mem k l) ht).trans hfield)).trans ?_
    refine Eq.trans ?_ (hd _ _).symm
    rw [show ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 from rfl, zero_mul, zero_smul, zero_add]
    erw [map_smul, smul_smul]

/-- The square stays out of the collars. -/
theorem couponPoint_ne_collar (s : Fin 3) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1)
    (y : UnitSphere 2) (u : ℝ) :
    couponPoint q ≠ boundingCentre s +
      radius (![1 / 4, 1 / 4, -1 / 4] s) (![1, 1, 4] s) u • (y : EuclideanSpace ℝ (Fin 3)) := by
  intro h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := couponPoint_bounds hq
  have hn := congrArg (fun v ↦ ‖v - boundingCentre s‖ ^ 2) h
  simp only [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
    sq_abs] at hn
  rw [show couponPoint q - boundingCentre s =
      planePoint (couponPoint q 0 - ![-2, 2, 0] s) (couponPoint q 2) by
    ext m; fin_cases m <;> simp [couponPoint, planePoint], norm_sq_planePoint] at hn
  have hr := radius_sphere_pos s u
  have := squareHalf_le
  have h5 := radius_small_lt u
  have h6 := lt_radius_large u
  obtain rfl | rfl | rfl := fin_three s <;> simp at hn hr h5 h6 <;> nlinarith

/-- The outgoing collar of the round pants is adapted. -/
theorem hasAdaptedCollar_cobordism : (cobordism k l r).HasAdaptedCollar := by
  have hv : ∀ p : UnitSphere 2 × EuclideanHalfSpace 1, domain.val (outCollar p) = boundingCentre 2 +
      radius (![1 / 4, 1 / 4, -1 / 4] (2 : Fin 3)) (![1, 1, 4] (2 : Fin 3)) (halfLineCoord p.2) •
        (p.1 : EuclideanSpace ℝ (Fin 3)) := fun p ↦ by
    refine (val_collar_out p).trans ?_
    ext m; fin_cases m <;>
      simp [RadialCollar.halfCollar, RadialCollar.collarMap, planePoint]
  have key := fun (y : UnitSphere 2) (z : EuclideanHalfSpace 1) (i : Fin (slots k l).length)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (h : (graph k l r).curve (Sum.inr i) t = outCollar (y, z)) ↦
    collar_strand k l r 2 (f := outCollar) (hv (y, z)) (fun v w ↦
      differential_val_collar (σ := -1 / 4) (a := 4) (by norm_num) (by norm_num) val_collar_out
        (y, z) (isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _) v w) ht h
  refine ⟨⟨isOpenEmbedding_outCollar, isLocalDiffeomorph_outCollar,
    isOrientationReversing_outCollar, fun _ ↦ rfl, subset_rfl, fun q z ↦ ?_, ?_,
    fun a ↦ a.elim0, ?_⟩, ?_⟩
  · obtain ⟨t, ht, h⟩ := exists_endTime (offset k l) 2
      ((DecoratedSurface.gradingSlots (k + l)).get q) (halfLineCoord_nonneg z)
    exact (mem_image k l r).2
      (Or.inl ⟨_, mem_slots_pointSite k l r (.inr q), t, ht, h.trans (hv (_, z)).symm⟩)
  · rintro c q hq ⟨⟨y, z⟩, h⟩
    exact couponPoint_ne_collar 2 hq y _
      ((val_coupon q).symm.trans ((congrArg domain.val h).symm.trans (hv (y, z))))
  · rintro (e | i) t ht ⟨⟨y, z⟩, h⟩
    · exact e.elim0
    obtain ⟨j, hj, hy, ⟨w, hw, hw0⟩, -⟩ := key y z _ t ht h.symm
    obtain ⟨x, hx, he⟩ := exists_free_end k l r hj
    rcases x with q | q
    · obtain ⟨q | q, rfl⟩ := finSumFinEquiv.surjective q <;> rw [pointSite_inl] at hx
      · exact absurd (congrArg Prod.fst hx) (show (0 : Fin 3) ≠ 2 by decide)
      · exact absurd (congrArg Prod.fst hx) (show (1 : Fin 3) ≠ 2 by decide)
    obtain rfl : (DecoratedSurface.gradingSlots (k + l)).get q = j := congrArg Prod.snd hx
    have hm := isMarkedEnd_endEquiv k l r i _ _ he
    rw [Equiv.apply_symm_apply] at hm
    have hp : y = ((target k l r).point q).proj := hy
    subst hp
    refine ⟨q, z, w, h.symm, hm.1.1, hw, ?_⟩
    show 0 < (if (target k l r).sign q then (1 : ℝ) else -1) * w 0
    rw [← hm.2]
    simpa using hw0
  · rintro (e | i) t ht q z h
    · exact e.elim0
    obtain ⟨j, -, hy, -, hb⟩ := key _ z _ t ht h
    obtain rfl : (DecoratedSurface.gradingSlots (k + l)).get q = j :=
      DecoratedSurface.gradingPoint_injective hy
    exact hb

/-- The incoming collar of the round pants is adapted. -/
theorem hasAdaptedInCollar_cobordism : (cobordism k l r).HasAdaptedInCollar := by
  have hv₀ : ∀ (y : UnitSphere 2) (z : EuclideanHalfSpace 1),
      domain.val (inCollar (Sum.inl y, z)) = boundingCentre 0 +
        radius (![1 / 4, 1 / 4, -1 / 4] (0 : Fin 3)) (![1, 1, 4] (0 : Fin 3)) (halfLineCoord z) •
          (y : EuclideanSpace ℝ (Fin 3)) := fun y z ↦ (val_collar_left (y, z)).trans rfl
  have hv₁ : ∀ (y : UnitSphere 2) (z : EuclideanHalfSpace 1),
      domain.val (inCollar (Sum.inr y, z)) = boundingCentre 1 +
        radius (![1 / 4, 1 / 4, -1 / 4] (1 : Fin 3)) (![1, 1, 4] (1 : Fin 3)) (halfLineCoord z) •
          (y : EuclideanSpace ℝ (Fin 3)) := fun y z ↦ (val_collar_right (y, z)).trans rfl
  have key₀ := fun (y : UnitSphere 2) (z : EuclideanHalfSpace 1) (i : Fin (slots k l).length)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (h : (graph k l r).curve (Sum.inr i) t = inCollar (Sum.inl y, z)) ↦
    collar_strand k l r 0 (f := inCollar) (p := Sum.inl y) (hv₀ y z)
      (differential_val_inCollar_inl y z) ht h
  have key₁ := fun (y : UnitSphere 2) (z : EuclideanHalfSpace 1) (i : Fin (slots k l).length)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (h : (graph k l r).curve (Sum.inr i) t = inCollar (Sum.inr y, z)) ↦
    collar_strand k l r 1 (f := inCollar) (p := Sum.inr y) (hv₁ y z)
      (differential_val_inCollar_inr y z) ht h
  have hstart : ∀ (b : Fin 2) (c : Bool) (w : ℝ), decide (b = 1) = c →
      0 < (if b = 0 then (1 : ℝ) else -1) * w → 0 < (if (!c) then (1 : ℝ) else -1) * w := by
    intro b c w e hw
    subst e
    fin_cases b <;> simpa using hw
  refine ⟨⟨isOpenEmbedding_inCollar, isLocalDiffeomorph_inCollar,
    (cobordism k l r).bordism.reverse.isOrientationReversing_outCollar, fun _ ↦ rfl, subset_rfl,
    fun q z ↦ ?_, ?_, fun a ↦ a.elim0, ?_⟩, ?_⟩
  · change inCollar (((source k l r).point q).proj, z) ∈ (graph k l r).image
    obtain ⟨q | q, rfl⟩ := finSumFinEquiv.surjective q
    · obtain ⟨t, ht, h⟩ := exists_endTime (offset k l) 0
        ((DecoratedSurface.gradingSlots k).get q) (halfLineCoord_nonneg z)
      have hs := mem_slots_pointSite k l r (.inl (finSumFinEquiv (.inl q)))
      rw [pointSite_inl] at hs
      rw [show ((source k l r).point (finSumFinEquiv (.inl q))).proj = Sum.inl _ from
        congrArg Bundle.TotalSpace.proj (DecoratedSurface.disjointUnion_point_inl q)]
      exact (mem_image k l r).2 (Or.inl ⟨_, hs, t, ht, h.trans (hv₀ _ z).symm⟩)
    · obtain ⟨t, ht, h⟩ := exists_endTime (offset k l) 1
        ((DecoratedSurface.gradingSlots l).get q) (halfLineCoord_nonneg z)
      have hs := mem_slots_pointSite k l r (.inl (finSumFinEquiv (.inr q)))
      rw [pointSite_inl] at hs
      rw [show ((source k l r).point (finSumFinEquiv (.inr q))).proj = Sum.inr _ from
        congrArg Bundle.TotalSpace.proj (DecoratedSurface.disjointUnion_point_inr q)]
      exact (mem_image k l r).2 (Or.inl ⟨_, hs, t, ht, h.trans (hv₁ _ z).symm⟩)
  · rintro c q hq ⟨⟨y | y, z⟩, h⟩
    · exact couponPoint_ne_collar 0 hq y _
        ((val_coupon q).symm.trans ((congrArg domain.val h).symm.trans (hv₀ y z)))
    · exact couponPoint_ne_collar 1 hq y _
        ((val_coupon q).symm.trans ((congrArg domain.val h).symm.trans (hv₁ y z)))
  · rintro (e | i) t ht ⟨⟨y | y, z⟩, h⟩
    · exact e.elim0
    · exact e.elim0
    · obtain ⟨j, hj, hy, ⟨w, hw, hw0⟩, -⟩ := key₀ y z _ t ht h.symm
      obtain ⟨x, hx, he⟩ := exists_free_end k l r hj
      rcases x with a | a
      swap
      · exact absurd (congrArg Prod.fst hx) (show (2 : Fin 3) ≠ 0 by decide)
      obtain ⟨q | q, rfl⟩ := finSumFinEquiv.surjective a <;> rw [pointSite_inl] at hx
      swap
      · exact absurd (congrArg Prod.fst hx) (show (1 : Fin 3) ≠ 0 by decide)
      obtain rfl : (DecoratedSurface.gradingSlots k).get q = j := congrArg Prod.snd hx
      have hm := isMarkedEnd_endEquiv k l r i _ _ he
      rw [Equiv.apply_symm_apply] at hm
      have hp : ((source k l r).point (finSumFinEquiv (.inl q))).proj = Sum.inl y :=
        (congrArg Bundle.TotalSpace.proj (DecoratedSurface.disjointUnion_point_inl q)).trans
          (congrArg Sum.inl hy.symm)
      refine ⟨finSumFinEquiv (.inl q), z, w, ?_, hm.1.1, ?_, hstart _ _ _ hm.2 hw0⟩
      · show _ = inCollar (((source k l r).point (finSumFinEquiv (.inl q))).proj, z)
        rw [hp]
        exact h.symm
      · show _ = differential (collarModel 2) (collarModel 2) inCollar
          (((source k l r).point (finSumFinEquiv (.inl q))).proj, z) _
        rw [hp]
        exact hw
    · obtain ⟨j, hj, hy, ⟨w, hw, hw0⟩, -⟩ := key₁ y z _ t ht h.symm
      obtain ⟨x, hx, he⟩ := exists_free_end k l r hj
      rcases x with a | a
      swap
      · exact absurd (congrArg Prod.fst hx) (show (2 : Fin 3) ≠ 1 by decide)
      obtain ⟨q | q, rfl⟩ := finSumFinEquiv.surjective a <;> rw [pointSite_inl] at hx
      · exact absurd (congrArg Prod.fst hx) (show (0 : Fin 3) ≠ 1 by decide)
      obtain rfl : (DecoratedSurface.gradingSlots l).get q = j := congrArg Prod.snd hx
      have hm := isMarkedEnd_endEquiv k l r i _ _ he
      rw [Equiv.apply_symm_apply] at hm
      have hp : ((source k l r).point (finSumFinEquiv (.inr q))).proj = Sum.inr y :=
        (congrArg Bundle.TotalSpace.proj (DecoratedSurface.disjointUnion_point_inr q)).trans
          (congrArg Sum.inr hy.symm)
      refine ⟨finSumFinEquiv (.inr q), z, w, ?_, hm.1.1, ?_, hstart _ _ _ hm.2 hw0⟩
      · show _ = inCollar (((source k l r).point (finSumFinEquiv (.inr q))).proj, z)
        rw [hp]
        exact h.symm
      · show _ = differential (collarModel 2) (collarModel 2) inCollar
          (((source k l r).point (finSumFinEquiv (.inr q))).proj, z) _
        rw [hp]
        exact hw
  · rintro (e | i) t ht q z h
    · exact e.elim0
    change (graph k l r).curve (Sum.inr i) t = inCollar (((source k l r).point q).proj, z) at h
    show _ = differential (collarModel 2) (collarModel 2) inCollar
      (((source k l r).point q).proj, z)
        ((if (source k l r).sign q then (1 : ℝ) else -1) • ((source k l r).point q).2, 0)
    obtain ⟨q | q, rfl⟩ := finSumFinEquiv.surjective q <;>
      rw [DecoratedSurface.disjointUnion_sign]
    · rw [DecoratedSurface.disjointUnion_point_inl] at h ⊢
      obtain ⟨j, -, hy, -, hb⟩ := key₀ _ z _ t ht h
      obtain rfl : (DecoratedSurface.gradingSlots k).get q = j :=
        DecoratedSurface.gradingPoint_injective hy
      exact hb
    · rw [DecoratedSurface.disjointUnion_point_inr] at h ⊢
      obtain ⟨j, -, hy, -, hb⟩ := key₁ _ z _ t ht h
      obtain rfl : (DecoratedSurface.gradingSlots l).get q = j :=
        DecoratedSurface.gradingPoint_injective hy
      exact hb

end Canon.RoundPants
