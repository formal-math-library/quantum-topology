import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.ConcentricCircles
import Canon.Skein.Bracelet.Basic.Widening.AngleLift

open Set Topology CurveDiagram
open scoped Real Manifold ContDiff

noncomputable section

namespace BraceletNested

/-- Each circle of `loopsDiagram r` is the rim of a round disc without marked points, so it is a
reducible component, also when other circles lie in this disc. -/
theorem isReducibleComponent_loopsDiagram {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hinj : Function.Injective r) (c : Fin 0 ⊕ Fin n) :
    (loopsDiagram r hr hinj).IsReducibleComponent c := by
  rcases c with i | j
  · exact i.elim0
  refine ⟨cross_loopsDiagram hr hinj ▸ disjoint_empty _, fun z ↦ (r j : ℂ) * (z : ℂ),
    (Homeomorph.mulLeft₀ (r j : ℂ) (Complex.ofReal_ne_zero.2 (hr j).ne')).isEmbedding.comp
      IsEmbedding.subtypeVal, ?_, by simp⟩
  ext x
  constructor
  · rintro ⟨s, -, rfl⟩
    have hs : ‖Complex.exp (2 * π * Complex.I * (s : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    exact ⟨⟨_, mem_closedBall_zero_iff.2 hs.le⟩, hs, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs⟩ := exists_loopFun_eq (r := r j) (z := (r j : ℂ) * z) (by
      rw [norm_mul, show ‖(z : ℂ)‖ = 1 from hz, Complex.norm_real, Real.norm_of_nonneg (hr j).le,
        mul_one])
    exact ⟨s, mem_univ _, hs⟩

/-- All `n` circles of `loopsDiagram r` are reducible components. -/
theorem reducibleCount_loopsDiagram {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hinj : Function.Injective r) : (loopsDiagram r hr hinj).reducibleCount = n :=
  (Nat.card_congr (Equiv.subtypeUnivEquiv (isReducibleComponent_loopsDiagram hr hinj))).trans
    (by simp)

/-- The standard chart: the inclusion of the closed unit disc into `ℂ`.
See more: ours. Catalogue: qt-def-complexity-of-a-diagram-irreducible-diagram. -/
def unitChart : Metric.closedBall (0 : ℂ) 1 → ℂ := Subtype.val

/-- The chart `z ↦ 4z` of the closed disc of radius `4`.
See more: ours. Catalogue: qt-def-complexity-of-a-diagram-irreducible-diagram. -/
def fourChart : Metric.closedBall (0 : ℂ) 1 → ℂ := fun z ↦ 4 * (z : ℂ)

/-- With no marks, the marks condition of a picture holds at any chart with `Q = ∅`.
See more: ours. Catalogue: qt-def-complexity-of-a-diagram-irreducible-diagram. -/
theorem marks_empty (e : Metric.closedBall (0 : ℂ) 1 → ℂ) :
    (↑(∅ : Finset ℂ) : Set ℂ) ∩ range e = e '' {z | ↑z ∈ (∅ : Set ℂ)} := by
  simp

/-- `nestedCircles` is the (U) picture in the standard chart: the inner circle.
See more: ours. Catalogue: qt-def-complexity-of-a-diagram-irreducible-diagram. -/
theorem isPictureIn_nestedCircles : nestedCircles.IsPictureIn unitChart ∅ circlePicture := by
  refine ⟨IsEmbedding.subtypeVal, marks_empty _, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_support_nestedCircles, unitChart]
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    show ‖(z : ℂ)‖ = 2⁻¹
    rcases hx with hx | hx
    · exact hx
    · rw [hx] at hz; norm_num at hz
  · rintro ⟨z, ⟨hz, hc⟩, rfl⟩
    exact ⟨Or.inl hc, z, hz, rfl⟩

/-- `outerCircle` misses the open unit disc: the empty picture in the standard chart.
See more: ours. Catalogue: qt-def-complexity-of-a-diagram-irreducible-diagram. -/
theorem isPictureIn_outerCircle_unit : outerCircle.IsPictureIn unitChart ∅ ∅ := by
  refine ⟨IsEmbedding.subtypeVal, marks_empty _, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_support_outerCircle, unitChart,
    mem_empty_iff_false, and_false, false_and, exists_false, iff_false, not_and]
  rintro hx ⟨z, hz, rfl⟩
  rw [hx] at hz
  norm_num at hz

/-- Removing the inner circle of `nestedCircles` in the standard chart is a (U) replacement with
result `outerCircle`.
See more: ours. Catalogue: qt-def-complexity-of-a-diagram-irreducible-diagram. -/
theorem replaces_nestedCircles :
    nestedCircles.Replaces unitChart ∅ circlePicture ∅ outerCircle := by
  refine ⟨isPictureIn_nestedCircles, isPictureIn_outerCircle_unit, ?_⟩
  ext x
  simp only [mem_sdiff, mem_union, mem_image, mem_ofPred_eq, mem_support_nestedCircles,
    mem_support_outerCircle, unitChart, Finset.coe_empty, mem_empty_iff_false, or_false]
  constructor
  · rintro ⟨hx | hx, hn⟩
    · refine absurd ⟨⟨x, ?_⟩, ?_, rfl⟩ hn
      · rw [mem_closedBall_zero_iff, hx]; norm_num
      · show ‖x‖ < 1
        rw [hx]; norm_num
    · exact ⟨hx, hn⟩
  · rintro ⟨hx, hn⟩
    exact ⟨Or.inr hx, hn⟩

/-- The chart `z ↦ 4z` is an embedding.
See more: ours. Catalogue: qt-def-complexity-of-a-diagram-irreducible-diagram. -/
theorem isEmbedding_fourChart : IsEmbedding fourChart :=
  (Homeomorph.mulLeft₀ (4 : ℂ) (by norm_num)).isEmbedding.comp IsEmbedding.subtypeVal

/-- `outerCircle` is the (U) picture in the chart `z ↦ 4z`.
See more: ours. Catalogue: qt-def-complexity-of-a-diagram-irreducible-diagram. -/
theorem isPictureIn_outerCircle_four : outerCircle.IsPictureIn fourChart ∅ circlePicture := by
  refine ⟨isEmbedding_fourChart, marks_empty _, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_support_outerCircle, fourChart]
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    show ‖(z : ℂ)‖ = 2⁻¹
    rw [norm_mul] at hx
    norm_num at hx
    linarith
  · rintro ⟨z, ⟨hz, hc⟩, rfl⟩
    have hc' : ‖(z : ℂ)‖ = 2⁻¹ := hc
    refine ⟨?_, z, hz, rfl⟩
    rw [norm_mul, hc']
    norm_num

/-- Both nested circles are reducible: the outer one bounds a disc without marked points, and the
inner circle in this disc does not count. -/
theorem reducibleCount_nestedCircles : nestedCircles.reducibleCount = 2 :=
  reducibleCount_loopsDiagram _ _

/-- `r(outerCircle) = 1`.
See more: ours. Catalogue: qt-def-complexity-of-a-diagram-irreducible-diagram. -/
theorem reducibleCount_outerCircle : outerCircle.reducibleCount = 1 :=
  reducibleCount_loopsDiagram _ _

end BraceletNested

end
