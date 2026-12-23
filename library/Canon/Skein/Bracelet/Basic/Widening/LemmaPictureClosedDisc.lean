import Canon.Skein.Bracelet.Basic
import Mathlib.Algebra.Field.Periodic

namespace PictureClosedDisc

open Set Topology CurveDiagram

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
    refine exists_inter_range_eq_of_isPictureIn_radial D h (fun _ _ ↦ Iff.rfl) fun z hz ↦ ?_
    have hr : (5 - 2 * ‖z‖) / 4 ≠ 0 := ne_of_gt (by linarith)
    simp only [crossPicture, mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_add, mul_eq_zero, hr, or_false]
  · rintro ⟨e, he, hP, hD⟩
    exact ⟨e, isPictureIn_of_inter_range_eq D he hP hD⟩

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
    exact exists_inter_range_eq_of_isPictureIn_radial D h (fun _ _ ↦ Iff.rfl)
      mul_radial_mem_circlePicture_iff
  · rintro ⟨e, he, hP, hD⟩
    exact ⟨e, isPictureIn_of_inter_range_eq D he hP hD⟩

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
    refine exists_inter_range_eq_of_isPictureIn_radial D h (fun z hz ↦ ?_)
      mul_radial_mem_circlePicture_iff
    have hr : (5 - 2 * ‖z‖) / 4 ≠ 0 := ne_of_gt (by linarith)
    simp only [mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero, hr, or_false]
  · rintro ⟨e, he, hP, hD⟩
    exact ⟨e, isPictureIn_of_inter_range_eq D he hP hD⟩

/-- For the three pictures at the centre, on any charted space: when
`(Q, A)` is the crossing with no mark, the circle with no mark, or the circle round the mark `0`,
`D` is the picture `A` in the open disc of some topological chart `e` if and only if some
topological embedding `e'` of the closed disc meets the marks exactly in `e' '' Q` and `D`
exactly in `e' '' A`. No separation axiom on `S` is used.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem exists_isPictureIn_iff_closed_center (Q A : Set ℂ)
    (hQA : (Q = ∅ ∧ A = crossPicture) ∨ (Q = ∅ ∧ A = circlePicture) ∨
      (Q = {0} ∧ A = circlePicture)) :
    (∃ e, D.IsPictureIn e Q A) ↔
      ∃ e' : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧
        ↑P ∩ range e' = e' '' {z | ↑z ∈ Q} ∧ D.support ∩ range e' = e' '' {z | ↑z ∈ A} := by
  rcases hQA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact exists_isPictureIn_crossPicture_iff D
  · exact exists_isPictureIn_circlePicture_empty_iff D
  · exact exists_isPictureIn_circlePicture_zero_iff D

end PictureClosedDisc

