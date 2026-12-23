import Canon.Skein.Bracelet.Basic
import Mathlib.Algebra.Field.Periodic

namespace CurveDiagram

open Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D : CurveDiagram I S P)

/-- The converse direction, for every picture: if `e` is an embedding of the closed disc whose
image meets the marks exactly in `e '' Q` and the diagram exactly in `e '' A`, then `D` is the
picture `A` in the chart `e`.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem isPictureIn_of_inter_range_eq {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ}
    (he : IsEmbedding e) (hP : ↑P ∩ range e = e '' {z | ↑z ∈ Q})
    (hD : D.support ∩ range e = e '' {z | ↑z ∈ A}) : D.IsPictureIn e Q A := by
  refine ⟨he, hP, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    have hm : e z ∈ D.support ∩ range e := ⟨hx, z, rfl⟩
    rw [hD] at hm
    obtain ⟨w, hw, hwz⟩ := hm
    obtain rfl := he.injective hwz
    exact ⟨w, ⟨hz, hw⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hzA⟩, rfl⟩
    have hm : e z ∈ D.support ∩ range e := hD ▸ ⟨z, hzA, rfl⟩
    exact ⟨hm.1, z, hz, rfl⟩

/-- A chart of `IsPictureIn` shrinks to one met exactly in the picture, when the marks `Q` and the
picture `A` are unchanged in the closed disc by the radial shrink `z ↦ z (5 - 2‖z‖) / 4`: then
there is an embedding `e'` of the closed disc whose image meets the marks exactly in `e' '' Q` and
the diagram exactly in `e' '' A`.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem exists_inter_range_eq_of_isPictureIn_radial {e : Metric.closedBall (0 : ℂ) 1 → S}
    {Q A : Set ℂ} (h : D.IsPictureIn e Q A)
    (hQ : ∀ z : ℂ, ‖z‖ ≤ 1 → (z * ((5 - 2 * ‖z‖) / 4 : ℝ) ∈ Q ↔ z ∈ Q))
    (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → (z * ((5 - 2 * ‖z‖) / 4 : ℝ) ∈ A ↔ z ∈ A)) :
    ∃ e' : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧
      ↑P ∩ range e' = e' '' {z | ↑z ∈ Q} ∧ D.support ∩ range e' = e' '' {z | ↑z ∈ A} := by
  obtain ⟨he, hP, hD⟩ := h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ → ℂ, ∀ z, ψ z = z * ((5 - 2 * ‖z‖) / 4 : ℝ) := ⟨_, fun _ ↦ rfl⟩
  have hnorm : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖ψ z‖ = ‖z‖ * ((5 - 2 * ‖z‖) / 4) := by
    intro z hz
    rw [hψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hlt : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖ψ z‖ < 1 := by
    intro z hz
    rw [hnorm z hz]
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 5 / 4)]
  have hinj : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ψ z = ψ w → z = w := by
    intro z w hz hw hzw
    have hn : ‖z‖ = ‖w‖ := by
      have h1 := congrArg norm hzw
      rw [hnorm z hz, hnorm w hw] at h1
      have h2 : (‖z‖ - ‖w‖) * (5 - 2 * ‖z‖ - 2 * ‖w‖) = 0 := by linear_combination 4 * h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith
    rw [hψ, hψ, hn] at hzw
    have hr : (((5 - 2 * ‖w‖) / 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (ne_of_gt (by linarith))
    exact mul_right_cancel₀ hr hzw
  have hψc : Continuous ψ := by
    have hψe : ψ = fun z : ℂ ↦ z * ((5 - 2 * ‖z‖) / 4 : ℝ) := funext hψ
    rw [hψe]
    fun_prop
  let f : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := fun z ↦
    ⟨ψ z, mem_closedBall_zero_iff.2 (hlt z (mem_closedBall_zero_iff.1 z.2)).le⟩
  have hfc : Continuous f := (hψc.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := fun z w hzw ↦ Subtype.ext
    (hinj z w (mem_closedBall_zero_iff.1 z.2) (mem_closedBall_zero_iff.1 w.2)
      (congrArg Subtype.val hzw))
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hf : IsClosedEmbedding f := hfc.isClosedEmbedding hfi
  refine ⟨e ∘ f, he.comp hf.isEmbedding, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hxP, z, rfl⟩
      have hzn := mem_closedBall_zero_iff.1 z.2
      have hm : e (f z) ∈ (P : Set S) ∩ range e := ⟨hxP, f z, rfl⟩
      rw [hP] at hm
      obtain ⟨w, hw, hwz⟩ := hm
      obtain rfl := he.injective hwz
      refine ⟨z, ?_, rfl⟩
      have hw' : ψ z ∈ Q := hw
      rw [hψ] at hw'
      exact (hQ z hzn).1 hw'
    · rintro ⟨z, hz, rfl⟩
      have hzn := mem_closedBall_zero_iff.1 z.2
      have hψQ : ψ z ∈ Q := by
        rw [hψ]
        exact (hQ z hzn).2 hz
      have hm : e (f z) ∈ e '' {w | ↑w ∈ Q} := ⟨f z, hψQ, rfl⟩
      rw [← hP] at hm
      exact ⟨hm.1, z, rfl⟩
  · ext x
    constructor
    · rintro ⟨hxD, z, rfl⟩
      have hzn := mem_closedBall_zero_iff.1 z.2
      have hm : e (f z) ∈ D.support ∩ e '' {w | ‖(w : ℂ)‖ < 1} := ⟨hxD, f z, hlt z hzn, rfl⟩
      rw [hD] at hm
      obtain ⟨w, ⟨-, hw⟩, hwz⟩ := hm
      obtain rfl := he.injective hwz
      refine ⟨z, ?_, rfl⟩
      have hw' : ψ z ∈ A := hw
      rw [hψ] at hw'
      exact (hA z hzn).1 hw'
    · rintro ⟨z, hz, rfl⟩
      have hzn := mem_closedBall_zero_iff.1 z.2
      have hψA : ψ z ∈ A := by
        rw [hψ]
        exact (hA z hzn).2 hz
      have hm : e (f z) ∈ e '' {w | ‖(w : ℂ)‖ < 1 ∧ ↑w ∈ A} := ⟨f z, ⟨hlt z hzn, hψA⟩, rfl⟩
      rw [← hD] at hm
      exact ⟨hm.1, z, rfl⟩

/-- The crossing of (C): `D` is the standard crossing in some chart, marks none, if and only if
in some embedded closed disc with no mark `D` meets the whole closed disc exactly in the two
diameters.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem exists_isPictureIn_crossPicture_iff :
    (∃ e, D.IsPictureIn e ∅ crossPicture) ↔
      ∃ e' : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧
        ↑P ∩ range e' = e' '' {z | ↑z ∈ (∅ : Set ℂ)} ∧
          D.support ∩ range e' = e' '' {z | ↑z ∈ crossPicture} := by
  constructor
  · rintro ⟨e, h⟩
    refine D.exists_inter_range_eq_of_isPictureIn_radial h (fun _ _ ↦ Iff.rfl) fun z hz ↦ ?_
    have hr : (5 - 2 * ‖z‖) / 4 ≠ 0 := ne_of_gt (by linarith)
    simp only [crossPicture, mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_add, mul_eq_zero, hr, or_false]
  · rintro ⟨e, he, hP, hD⟩
    exact ⟨e, D.isPictureIn_of_inter_range_eq he hP hD⟩

/-- The radial shrink keeps the circle of radius `1/2` and nothing else of the closed disc on it.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem mul_radial_mem_circlePicture_iff (z : ℂ) (hz : ‖z‖ ≤ 1) :
    z * ((5 - 2 * ‖z‖) / 4 : ℝ) ∈ circlePicture ↔ z ∈ circlePicture := by
  simp only [circlePicture, mem_ofPred_eq]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  constructor
  · intro h
    have h2 : (2 * ‖z‖ - 1) * (‖z‖ - 2) = 0 := by linear_combination (-4) * h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith
  · intro h
    rw [h]
    norm_num

/-- The trivial circle of (U): `D` is the circle picture in some chart with no mark if and only if
in some embedded closed disc with no mark `D` meets the whole closed disc exactly in the circle.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem exists_isPictureIn_circlePicture_empty_iff :
    (∃ e, D.IsPictureIn e ∅ circlePicture) ↔
      ∃ e' : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧
        ↑P ∩ range e' = e' '' {z | ↑z ∈ (∅ : Set ℂ)} ∧
          D.support ∩ range e' = e' '' {z | ↑z ∈ circlePicture} := by
  constructor
  · rintro ⟨e, h⟩
    exact D.exists_inter_range_eq_of_isPictureIn_radial h (fun _ _ ↦ Iff.rfl)
      mul_radial_mem_circlePicture_iff
  · rintro ⟨e, he, hP, hD⟩
    exact ⟨e, D.isPictureIn_of_inter_range_eq he hP hD⟩

/-- The loop round a puncture of (P): `D` is the circle picture in some chart whose only mark is
the centre if and only if in some embedded closed disc whose only mark is the centre `D` meets the
whole closed disc exactly in the circle.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem exists_isPictureIn_circlePicture_zero_iff :
    (∃ e, D.IsPictureIn e {0} circlePicture) ↔
      ∃ e' : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧
        ↑P ∩ range e' = e' '' {z | ↑z ∈ ({0} : Set ℂ)} ∧
          D.support ∩ range e' = e' '' {z | ↑z ∈ circlePicture} := by
  constructor
  · rintro ⟨e, h⟩
    refine D.exists_inter_range_eq_of_isPictureIn_radial h (fun z hz ↦ ?_)
      mul_radial_mem_circlePicture_iff
    have hr : (5 - 2 * ‖z‖) / 4 ≠ 0 := ne_of_gt (by linarith)
    simp only [mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero, hr, or_false]
  · rintro ⟨e, he, hP, hD⟩
    exact ⟨e, D.isPictureIn_of_inter_range_eq he hP hD⟩

/-- The image of a diagram is compact: each arc is the image of `[0, 1]`, each loop the image of
one period.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem isCompact_support : IsCompact D.support := by
  refine isCompact_iUnion fun c ↦ ?_
  rcases c with i | j
  · exact isCompact_Icc.image_of_continuousOn (D.contMDiffOn (.inl i)).continuousOn
  · have hc : ContinuousOn (D.path (.inr j)) (Icc 0 (0 + 1)) :=
      (D.contMDiffOn (.inr j)).continuousOn.mono (subset_univ _)
    have h := isCompact_Icc.image_of_continuousOn hc
    rwa [Function.Periodic.image_Icc (D.periodic j) one_pos 0, ← image_univ] at h

/-- The monogon of (M), on a Hausdorff surface: if `D` is the monogon picture in a chart whose only
mark is the rim point `e 1`, then there is an embedding `e'` of the closed disc whose image meets
the marks exactly in `e' 1` and the diagram exactly in the monogon.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem exists_inter_range_eq_of_isPictureIn_monogonPicture [T2Space S]
    {e : Metric.closedBall (0 : ℂ) 1 → S} (h : D.IsPictureIn e {1} monogonPicture) :
    ∃ e' : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧
      ↑P ∩ range e' = e' '' {z | ↑z ∈ ({1} : Set ℂ)} ∧
        D.support ∩ range e' = e' '' {z | ↑z ∈ monogonPicture} := by
  obtain ⟨he, hP, hD⟩ := h
  have h2 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
  have hm1 : (1 : ℂ) ∈ monogonPicture := by
    show ‖(1 : ℂ) - 2⁻¹‖ = 2⁻¹
    rw [show (1 : ℂ) - 2⁻¹ = 2⁻¹ by norm_num, h2]
  have ht : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - 2⁻¹‖ ≤ 3 / 2 := by
    intro z hz
    have := norm_sub_le z 2⁻¹
    linarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ → ℂ,
      ∀ z, ψ z = 2⁻¹ + (z - 2⁻¹) * ((9 - 2 * ‖z - 2⁻¹‖) / 8 : ℝ) := ⟨_, fun _ ↦ rfl⟩
  have hnorm : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖ψ z - 2⁻¹‖ = ‖z - 2⁻¹‖ * ((9 - 2 * ‖z - 2⁻¹‖) / 8) := by
    intro z hz
    have := ht z hz
    rw [hψ, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hinj : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ψ z = ψ w → z = w := by
    intro z w hz hw hzw
    have hz' := ht z hz
    have hw' := ht w hw
    have hn : ‖z - 2⁻¹‖ = ‖w - 2⁻¹‖ := by
      have h1 := congrArg (fun x ↦ ‖x - 2⁻¹‖) hzw
      rw [hnorm z hz, hnorm w hw] at h1
      have h3 : (‖z - 2⁻¹‖ - ‖w - 2⁻¹‖) * (9 - 2 * ‖z - 2⁻¹‖ - 2 * ‖w - 2⁻¹‖) = 0 := by
        linear_combination 8 * h1
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · linarith
    rw [hψ, hψ, hn] at hzw
    have hr : (((9 - 2 * ‖w - 2⁻¹‖) / 8 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (ne_of_gt (by linarith))
    exact sub_left_inj.1 (mul_right_cancel₀ hr (add_left_cancel hzw))
  have hψ1 : ψ 1 = 1 := by
    have h1 : (1 : ℂ) - 2⁻¹ = 2⁻¹ := by norm_num
    rw [hψ, h1, h2]
    push_cast
    norm_num
  have hmono : ∀ z : ℂ, ‖z‖ ≤ 1 → (ψ z ∈ monogonPicture ↔ z ∈ monogonPicture) := by
    intro z hz
    have hz' := ht z hz
    show ‖ψ z - 2⁻¹‖ = 2⁻¹ ↔ ‖z - 2⁻¹‖ = 2⁻¹
    rw [hnorm z hz]
    constructor
    · intro h
      have h3 : (2 * ‖z - 2⁻¹‖ - 1) * (‖z - 2⁻¹‖ - 4) = 0 := by linear_combination (-8) * h
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · linarith
    · intro h
      rw [h]
      norm_num
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ‖z - 2⁻¹‖ = 2⁻¹ → z = 1 := by
    intro z h1 hz
    have h3 : Complex.normSq (z - 2⁻¹) = 4⁻¹ := by
      rw [← Complex.sq_norm, hz]
      norm_num
    have h4 : Complex.normSq z = 1 := by
      rw [← Complex.sq_norm, h1, one_pow]
    rw [Complex.normSq_apply] at h3 h4
    simp only [Complex.sub_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
      div_self_mul_self', Complex.sub_im, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div,
      sub_zero] at h3
    apply Complex.ext <;> simp only [Complex.one_re, Complex.one_im] <;> nlinarith
  have hlt : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → ‖ψ z‖ < 1 := by
    intro z hz hz1
    have hz' := ht z hz
    have ht0 := norm_nonneg (z - 2⁻¹)
    rcases lt_or_ge ‖z - 2⁻¹‖ 2⁻¹ with hlt | hge
    · have h5 : ‖ψ z‖ ≤ ‖(2⁻¹ : ℂ)‖ + ‖ψ z - 2⁻¹‖ := by
        have := norm_add_le (2⁻¹ : ℂ) (ψ z - 2⁻¹)
        rwa [add_sub_cancel] at this
      rw [hnorm z hz, h2] at h5
      nlinarith
    · have hlam : ψ z = 2⁻¹ * ((1 - (9 - 2 * ‖z - 2⁻¹‖) / 8 : ℝ) : ℂ) +
          z * ((9 - 2 * ‖z - 2⁻¹‖) / 8 : ℝ) := by
        rw [hψ]
        push_cast
        ring
      have h5 : ‖ψ z‖ ≤ 2⁻¹ * (1 - (9 - 2 * ‖z - 2⁻¹‖) / 8) +
          ‖z‖ * ((9 - 2 * ‖z - 2⁻¹‖) / 8) := by
        rw [hlam]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, h2, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      rcases lt_or_eq_of_le hz with hz2 | hz2
      · nlinarith
      · have hne : ‖z - 2⁻¹‖ ≠ 2⁻¹ := fun h ↦ hz1 (hcirc z hz2 h)
        have hgt : 2⁻¹ < ‖z - 2⁻¹‖ := lt_of_le_of_ne hge (Ne.symm hne)
        rw [hz2] at h5
        nlinarith
  have hψc : Continuous ψ := by
    have hψe : ψ = fun z : ℂ ↦ 2⁻¹ + (z - 2⁻¹) * ((9 - 2 * ‖z - 2⁻¹‖) / 8 : ℝ) := funext hψ
    rw [hψe]
    fun_prop
  have hle : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖ψ z‖ ≤ 1 := by
    intro z hz
    by_cases hz1 : z = 1
    · rw [hz1, hψ1, norm_one]
    · exact (hlt z hz hz1).le
  let f : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := fun z ↦
    ⟨ψ z, mem_closedBall_zero_iff.2 (hle z (mem_closedBall_zero_iff.1 z.2))⟩
  have hfc : Continuous f := (hψc.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := fun z w hzw ↦ Subtype.ext
    (hinj z w (mem_closedBall_zero_iff.1 z.2) (mem_closedBall_zero_iff.1 w.2)
      (congrArg Subtype.val hzw))
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hf : IsClosedEmbedding f := hfc.isClosedEmbedding hfi
  have hone : ∀ z : Metric.closedBall (0 : ℂ) 1, ψ z = 1 → (z : ℂ) = 1 := fun z hz ↦
    hinj z 1 (mem_closedBall_zero_iff.1 z.2) (by rw [norm_one]) (hz.trans hψ1.symm)
  have hmark : ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = 1 → e z ∈ D.support := by
    intro z hz
    have hcl : IsClosed D.support := D.isCompact_support.isClosed
    have hne : ∀ s : ℝ, (1 : ℂ) - s * Complex.I ≠ 0 := by
      intro s hs
      have := congrArg Complex.re hs
      simp at this
    have hnsq : ∀ s : ℝ, ‖(1 : ℂ) - s * Complex.I‖ ^ 2 = 1 + s ^ 2 := by
      intro s
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have hwle : ∀ s : ℝ, ‖((1 : ℂ) - s * Complex.I)⁻¹‖ ≤ 1 := by
      intro s
      rw [norm_inv]
      apply inv_le_one_of_one_le₀
      nlinarith [hnsq s, norm_nonneg ((1 : ℂ) - s * Complex.I), sq_nonneg s]
    let g : ℝ → Metric.closedBall (0 : ℂ) 1 := fun s ↦
      ⟨((1 : ℂ) - s * Complex.I)⁻¹, mem_closedBall_zero_iff.2 (hwle s)⟩
    have hgc : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      exact Continuous.inv₀ (by fun_prop) hne
    have hg0 : g 0 = z := Subtype.ext (by simp [g, hz])
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), e (g s) ∈ D.support := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 0 := hs
      have hs2 : 0 < s ^ 2 := lt_of_le_of_ne (sq_nonneg s) (Ne.symm (pow_ne_zero 2 hs'))
      have hlt1 : ‖((1 : ℂ) - s * Complex.I)⁻¹‖ < 1 := by
        rw [norm_inv]
        apply inv_lt_one_of_one_lt₀
        nlinarith [hnsq s, norm_nonneg ((1 : ℂ) - s * Complex.I)]
      have hmon : ((1 : ℂ) - s * Complex.I)⁻¹ ∈ monogonPicture := by
        show ‖((1 : ℂ) - s * Complex.I)⁻¹ - 2⁻¹‖ = 2⁻¹
        have h5 : ((1 : ℂ) - s * Complex.I)⁻¹ - 2⁻¹ =
            (1 + s * Complex.I) / (2 * (1 - s * Complex.I)) := by
          field_simp [hne s]
          ring
        have h6 : ‖(1 : ℂ) + s * Complex.I‖ = ‖(1 : ℂ) - s * Complex.I‖ := by
          have h7 : ‖(1 : ℂ) + s * Complex.I‖ ^ 2 = 1 + s ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp
            ring
          exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
            (h7.trans (hnsq s).symm)
        have h8 : ‖(1 : ℂ) - s * Complex.I‖ ≠ 0 := norm_ne_zero_iff.2 (hne s)
        rw [h5, norm_div, norm_mul, h6, Complex.norm_ofNat, div_mul_eq_div_div_swap,
          div_self h8, one_div]
      have hm : e (g s) ∈ e '' {w | ‖(w : ℂ)‖ < 1 ∧ ↑w ∈ monogonPicture} :=
        ⟨g s, ⟨hlt1, hmon⟩, rfl⟩
      rw [← hD] at hm
      exact hm.1
    have htend : Filter.Tendsto (fun s ↦ e (g s)) (𝓝[≠] (0 : ℝ)) (𝓝 (e z)) := by
      rw [← hg0]
      exact ((he.continuous.comp hgc).tendsto 0).mono_left nhdsWithin_le_nhds
    exact hcl.mem_of_tendsto htend hev
  refine ⟨e ∘ f, he.comp hf.isEmbedding, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hxP, z, rfl⟩
      have hm : e (f z) ∈ (P : Set S) ∩ range e := ⟨hxP, f z, rfl⟩
      rw [hP] at hm
      obtain ⟨w, hw, hwz⟩ := hm
      obtain rfl := he.injective hwz
      exact ⟨z, hone z hw, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hψQ : ψ z ∈ ({1} : Set ℂ) := by
        rw [show (z : ℂ) = 1 from hz, hψ1]
        exact mem_singleton 1
      have hm : e (f z) ∈ e '' {w | ↑w ∈ ({1} : Set ℂ)} := ⟨f z, hψQ, rfl⟩
      rw [← hP] at hm
      exact ⟨hm.1, z, rfl⟩
  · ext x
    constructor
    · rintro ⟨hxD, z, rfl⟩
      have hzn := mem_closedBall_zero_iff.1 z.2
      by_cases hz1 : (z : ℂ) = 1
      · exact ⟨z, by show (z : ℂ) ∈ monogonPicture; rw [hz1]; exact hm1, rfl⟩
      have hm : e (f z) ∈ D.support ∩ e '' {w | ‖(w : ℂ)‖ < 1} :=
        ⟨hxD, f z, hlt z hzn hz1, rfl⟩
      rw [hD] at hm
      obtain ⟨w, ⟨-, hw⟩, hwz⟩ := hm
      obtain rfl := he.injective hwz
      refine ⟨z, ?_, rfl⟩
      exact (hmono z hzn).1 hw
    · rintro ⟨z, hz, rfl⟩
      have hzn := mem_closedBall_zero_iff.1 z.2
      by_cases hz1 : (z : ℂ) = 1
      · refine ⟨?_, z, rfl⟩
        have hfz : f z = z := Subtype.ext (by show ψ z = z; rw [hz1, hψ1])
        show e (f z) ∈ D.support
        rw [hfz]
        exact hmark z hz1
      have hψA : ψ z ∈ monogonPicture := (hmono z hzn).2 hz
      have hm : e (f z) ∈ e '' {w | ‖(w : ℂ)‖ < 1 ∧ ↑w ∈ monogonPicture} :=
        ⟨f z, ⟨hlt z hzn hz1, hψA⟩, rfl⟩
      rw [← hD] at hm
      exact ⟨hm.1, z, rfl⟩

/-- The monogon of (M), on a Hausdorff surface: `D` is the monogon picture in some chart whose only
mark is the rim point `1` if and only if in some embedded closed disc whose only mark is that rim
point `D` meets the whole closed disc exactly in the monogon.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem exists_isPictureIn_monogonPicture_iff [T2Space S] :
    (∃ e, D.IsPictureIn e {1} monogonPicture) ↔
      ∃ e' : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧
        ↑P ∩ range e' = e' '' {z | ↑z ∈ ({1} : Set ℂ)} ∧
          D.support ∩ range e' = e' '' {z | ↑z ∈ monogonPicture} := by
  constructor
  · rintro ⟨e, h⟩
    exact D.exists_inter_range_eq_of_isPictureIn_monogonPicture h
  · rintro ⟨e, he, hP, hD⟩
    exact ⟨e, D.isPictureIn_of_inter_range_eq he hP hD⟩

end CurveDiagram
