import Canon.TemperleyLieb.SmoothDiagram
import Canon.TemperleyLieb.Diagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for Temperley–Lieb diagrams of embedded curves

The chosen points are computed; strands, a cup with a cap, and round circles are embedded
diagrams; the two diagrams on two strands without circles are different; circles are counted and
discarded; there is no diagram from one point to none.
-/

namespace TemperleyLieb.SmoothDiagramSanity

open Set
open scoped ContDiff Real

/-! ### The chosen points -/

theorem endPoints_one : endPoints 1 = {1 / 2} := by
  ext x
  simp [endPoints]
  norm_num

theorem endPoints_two : endPoints 2 = {1 / 3, 2 / 3} := by
  ext x
  simp [endPoints, Fin.exists_fin_two, eq_comm]
  norm_num

theorem endPoints_zero : endPoints 0 = ∅ := by simp [endPoints]

theorem injective_endPoints (m : ℕ) :
    Function.Injective fun j : Fin m => ((j : ℝ) + 1) / (m + 1) := fun i j h => by
  have h1 := (div_left_inj' (by positivity : (m : ℝ) + 1 ≠ 0)).1 h
  exact Fin.ext (by exact_mod_cast add_right_cancel h1)

/-- There are exactly `m` chosen points, all in the open interval. -/
theorem ncard_endPoints (m : ℕ) : (endPoints m).ncard = m ∧ endPoints m ⊆ Ioo 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [endPoints, ← image_univ, ncard_image_of_injective _ (injective_endPoints m), ncard_univ,
      Nat.card_fin]
  · rintro _ ⟨j, rfl⟩
    have hj : (j : ℝ) + 1 < m + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
    exact ⟨by positivity, (div_lt_one (by positivity)).2 hj⟩

/-- The source is the bottom edge. -/
theorem diagramBoundary_two_zero : diagramBoundary 2 0 = {(1 / 3, 0), (2 / 3, 0)} := by
  ext ⟨x, y⟩
  simp [diagramBoundary, endPoints_two, endPoints_zero]
  tauto

/-! ### Curves -/

noncomputable def strand (x : ℝ) (t : ℝ) : ℝ × ℝ := (x, t)

noncomputable def cup (t : ℝ) : ℝ × ℝ := (1 / 2 - Real.cos (π * t) / 6, Real.sin (π * t) / 6)

noncomputable def cap (t : ℝ) : ℝ × ℝ := (1 / 2 - Real.cos (π * t) / 6, 1 - Real.sin (π * t) / 6)

noncomputable def roundCircle (r : ℝ) (t : ℝ) : ℝ × ℝ :=
  (1 / 4 + r * Real.cos (2 * π * t), 1 / 2 + r * Real.sin (2 * π * t))

theorem contDiff_strand (x : ℝ) : ContDiff ℝ ∞ (strand x) := contDiff_const.prodMk contDiff_id

theorem deriv_strand_ne (x t : ℝ) : deriv (strand x) t ≠ 0 := by
  rw [show strand x = fun t => (x, id t) from rfl,
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).deriv]
  simp

theorem cos_sin_ne (θ : ℝ) : ¬ (Real.cos θ = 0 ∧ Real.sin θ = 0) := fun ⟨a, b⟩ => by
  simpa [a, b] using Real.cos_sq_add_sin_sq θ

theorem contDiff_cup : ContDiff ℝ ∞ cup := by unfold cup; fun_prop

theorem contDiff_cap : ContDiff ℝ ∞ cap := by unfold cap; fun_prop

theorem contDiff_roundCircle (r : ℝ) : ContDiff ℝ ∞ (roundCircle r) := by
  unfold roundCircle; fun_prop

theorem hasDerivAt_cos_mul (k t : ℝ) :
    HasDerivAt (fun t => Real.cos (k * t)) (-Real.sin (k * t) * k) t :=
  (hasDerivAt_const_mul k).cos

theorem hasDerivAt_sin_mul (k t : ℝ) :
    HasDerivAt (fun t => Real.sin (k * t)) (Real.cos (k * t) * k) t :=
  (hasDerivAt_const_mul k).sin

theorem deriv_cup_ne (t : ℝ) : deriv cup t ≠ 0 := by
  unfold cup
  rw [HasDerivAt.deriv ((((hasDerivAt_cos_mul π t).div_const 6).const_sub (1 / 2)).prodMk
    ((hasDerivAt_sin_mul π t).div_const 6))]
  intro h
  simp [Prod.ext_iff, Real.pi_ne_zero] at h
  exact cos_sin_ne _ ⟨h.2, h.1⟩

theorem deriv_cap_ne (t : ℝ) : deriv cap t ≠ 0 := by
  unfold cap
  rw [HasDerivAt.deriv ((((hasDerivAt_cos_mul π t).div_const 6).const_sub (1 / 2)).prodMk
    (((hasDerivAt_sin_mul π t).div_const 6).const_sub 1))]
  intro h
  simp [Prod.ext_iff, Real.pi_ne_zero] at h
  exact cos_sin_ne _ ⟨h.2, h.1⟩

theorem deriv_roundCircle_ne {r : ℝ} (hr : r ≠ 0) (t : ℝ) : deriv (roundCircle r) t ≠ 0 := by
  unfold roundCircle
  rw [HasDerivAt.deriv ((((hasDerivAt_cos_mul (2 * π) t).const_mul r).const_add (1 / 4)).prodMk
    (((hasDerivAt_sin_mul (2 * π) t).const_mul r).const_add (1 / 2)))]
  intro h
  simp [Prod.ext_iff, Real.pi_ne_zero, hr] at h
  exact cos_sin_ne _ ⟨h.2, h.1⟩

theorem pi_mul_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : π * t ∈ Icc (0 : ℝ) π :=
  ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩

theorem cup_inj {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : Real.cos (π * s) = Real.cos (π * t)) : s = t :=
  mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (pi_mul_mem hs) (pi_mul_mem ht) h)

theorem cup_snd_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (cup t).2 ∈ Icc (0 : ℝ) (1 / 6) := by
  have h0 := Real.sin_nonneg_of_nonneg_of_le_pi (pi_mul_mem ht).1 (pi_mul_mem ht).2
  have h1 := Real.sin_le_one (π * t)
  exact ⟨by simp only [cup]; linarith, by simp only [cup]; linarith⟩

theorem cap_snd_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (cap t).2 ∈ Icc (5 / 6 : ℝ) 1 := by
  have := cup_snd_mem ht
  simp only [cup, cap, mem_Icc] at *
  constructor <;> linarith

theorem cup_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    cup t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ cap t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have h0 : 0 < Real.sin (π * t) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
  have h1 := Real.sin_le_one (π * t)
  have h2 := Real.cos_le_one (π * t)
  have h3 := Real.neg_one_le_cos (π * t)
  simp only [cup, cap, mem_prod, mem_Ioo]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem roundCircle_inj {r : ℝ} (hr : r ≠ 0) {s t : ℝ} (h : roundCircle r s = roundCircle r t) :
    ∃ k : ℤ, t = s + k := by
  simp [roundCircle, Prod.ext_iff, hr] at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h.1.symm h.2.symm)
  exact ⟨k, by nlinarith [Real.pi_pos]⟩

theorem roundCircle_mem {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 4) (t : ℝ) :
    roundCircle r t ∈ Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1 := by
  have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * π * t)) h0.le
  have hc' := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2 * π * t)) h0.le
  have hs := mul_le_mul_of_nonneg_left (Real.sin_le_one (2 * π * t)) h0.le
  have hs' := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (2 * π * t)) h0.le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [roundCircle] <;> linarith

theorem periodic_roundCircle (r : ℝ) : Function.Periodic (roundCircle r) 1 := fun t => by
  simp [roundCircle, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! ### Examples -/

/-- The empty 1-manifold is the diagram from none to none. -/
theorem isParametrisation_empty : IsParametrisation 0 0
    (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) :=
  ⟨fun i => i.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0,
    by simp [diagramBoundary, endPoints_zero]⟩

/-- A round circle of radius less than `1/4` is a diagram from none to none. -/
theorem isParametrisation_roundCircle {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 4) :
    IsParametrisation 0 0 (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) (fun _ : Fin 1 => roundCircle r) := by
  refine ⟨fun i => i.elim0, fun _ => ⟨contDiff_roundCircle r, periodic_roundCircle r,
    deriv_roundCircle_ne h0.ne', fun t => ?_⟩, fun i => i.elim0, fun j j' s t h =>
    ⟨Subsingleton.elim _ _, roundCircle_inj h0.ne' h⟩, fun i => i.elim0,
    by simp [diagramBoundary, endPoints_zero]⟩
  obtain ⟨⟨a, b⟩, hy⟩ := roundCircle_mem h0 h1 t
  exact ⟨⟨a, b.trans (by norm_num)⟩, hy⟩

/-- The vertical strand through the middle is a diagram from one point to one point. -/
theorem isParametrisation_strand : IsParametrisation 1 1
    (fun _ : Fin 1 => strand (1 / 2)) (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) := by
  refine ⟨fun _ => ⟨contDiff_strand _, fun t _ => deriv_strand_ne _ t,
    fun t ht => ⟨by norm_num [strand], ht⟩⟩, fun j => j.elim0,
    fun i i' s _ t _ h => ⟨Subsingleton.elim _ _, congrArg Prod.snd h⟩, fun j => j.elim0,
    fun _ j => j.elim0, ?_⟩
  ext ⟨x, y⟩
  simp [diagramBoundary, endPoints_one, strand]
  tauto

/-- The strand with a round circle on its left. -/
theorem isParametrisation_strand_circle : IsParametrisation 1 1
    (fun _ : Fin 1 => strand (1 / 2)) (fun _ : Fin 1 => roundCircle (1 / 8)) := by
  refine ⟨isParametrisation_strand.1, (fun j => ⟨contDiff_roundCircle _, periodic_roundCircle _,
    deriv_roundCircle_ne (by norm_num), fun t => ?_⟩), isParametrisation_strand.2.2.1,
    fun j j' s t h => ⟨Subsingleton.elim _ _, roundCircle_inj (by norm_num) h⟩,
    fun i j s _ t h => ?_, isParametrisation_strand.2.2.2.2.2⟩
  · obtain ⟨⟨a, b⟩, hy⟩ := roundCircle_mem (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) t
    exact ⟨⟨a, b.trans (by norm_num)⟩, hy⟩
  · exact (roundCircle_mem (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) t).1.2.ne
      (congrArg Prod.fst h).symm

/-- Two vertical strands form a diagram from two points to two. -/
theorem isParametrisation_twoStrands : IsParametrisation 2 2
    ![strand (1 / 3), strand (2 / 3)] (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) := by
  refine ⟨fun i => ?_, fun j => j.elim0, fun i i' s _ t _ h => ?_, fun j => j.elim0,
    fun _ j => j.elim0, ?_⟩
  · fin_cases i <;> exact ⟨contDiff_strand _, fun t _ => deriv_strand_ne _ t,
      fun t ht => ⟨by norm_num [strand], ht⟩⟩
  · fin_cases i <;> fin_cases i' <;> simp [strand] at h ⊢ <;> first | exact h | (norm_num at h)
  · ext ⟨x, y⟩
    simp [diagramBoundary, endPoints_two, strand, Fin.exists_fin_two]
    tauto

/-- A cup below a cap forms a diagram from two points to two. -/
theorem isParametrisation_cupCap : IsParametrisation 2 2
    ![cup, cap] (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) := by
  refine ⟨fun i => ?_, fun j => j.elim0, fun i i' s hs t ht h => ?_, fun j => j.elim0,
    fun _ j => j.elim0, ?_⟩
  · fin_cases i
    · exact ⟨contDiff_cup, fun t _ => deriv_cup_ne t, fun t ht => (cup_mem ht).1⟩
    · exact ⟨contDiff_cap, fun t _ => deriv_cap_ne t, fun t ht => (cup_mem ht).2⟩
  · fin_cases i <;> fin_cases i' <;> simp at h ⊢
    · exact cup_inj hs ht (by have := congrArg Prod.fst h; simp [cup] at this; linarith)
    · have := congrArg Prod.snd h; linarith [(cup_snd_mem hs).2, (cap_snd_mem ht).1]
    · have := congrArg Prod.snd h; linarith [(cup_snd_mem ht).2, (cap_snd_mem hs).1]
    · exact cup_inj hs ht (by have := congrArg Prod.fst h; simp [cap] at this; linarith)
  · ext ⟨x, y⟩
    simp [diagramBoundary, endPoints_two, cup, cap, Fin.exists_fin_two]
    norm_num
    tauto

noncomputable def emptyDiagram : SmoothDiagram 0 0 :=
  .mk _ ⟨0, 0, _, _, isParametrisation_empty, rfl⟩

noncomputable def circleDiagram (r : ℝ) (h0 : 0 < r) (h1 : r < 1 / 4) : SmoothDiagram 0 0 :=
  .mk _ ⟨0, 1, _, _, isParametrisation_roundCircle h0 h1, rfl⟩

noncomputable def strandDiagram : SmoothDiagram 1 1 :=
  .mk _ ⟨1, 0, _, _, isParametrisation_strand, rfl⟩

noncomputable def strandCircleDiagram : SmoothDiagram 1 1 :=
  .mk _ ⟨1, 1, _, _, isParametrisation_strand_circle, rfl⟩

noncomputable def twoStrands : SmoothDiagram 2 2 :=
  .mk _ ⟨2, 0, _, _, isParametrisation_twoStrands, rfl⟩

noncomputable def cupCap : SmoothDiagram 2 2 :=
  .mk _ ⟨2, 0, _, _, isParametrisation_cupCap, rfl⟩

theorem numCircles_values {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 4) :
    emptyDiagram.numCircles = 0 ∧ (circleDiagram r h0 h1).numCircles = 1 ∧
      strandDiagram.numCircles = 0 ∧ strandCircleDiagram.numCircles = 1 :=
  ⟨isParametrisation_empty.ncard_circleComponents,
    (isParametrisation_roundCircle h0 h1).ncard_circleComponents,
    isParametrisation_strand.ncard_circleComponents,
    isParametrisation_strand_circle.ncard_circleComponents⟩

/-- A strand is no circle. -/
theorem numCircles_strandDiagram : strandDiagram.numCircles = 0 :=
  isParametrisation_strand.ncard_circleComponents

/-- Discarding the circles leaves the empty diagram of a circle and the strand of a strand with a
circle beside it. -/
theorem withoutCircles_values {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 4) :
    (circleDiagram r h0 h1).withoutCircles = emptyDiagram ∧
      strandCircleDiagram.withoutCircles = strandDiagram :=
  ⟨congrArg (Quot.mk _) (Subtype.ext (isParametrisation_roundCircle h0 h1).arcPart_picture),
    congrArg (Quot.mk _) (Subtype.ext isParametrisation_strand_circle.arcPart_picture)⟩

/-- The circle is a diagram different from the empty one, and a strand with a circle from the
strand. -/
theorem circleDiagram_ne {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 4) :
    circleDiagram r h0 h1 ≠ emptyDiagram ∧ strandCircleDiagram ≠ strandDiagram := by
  obtain ⟨e, c, s, sc⟩ := numCircles_values h0 h1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, e] at c; simp at c
  · rw [h, s] at sc; simp at sc

/-- Round circles of different radii are isotopic, so they are one diagram. -/
theorem circleDiagram_eq {r r' : ℝ} (h0 : 0 < r) (h1 : r < 1 / 4) (h0' : 0 < r')
    (h1' : r' < 1 / 4) : circleDiagram r h0 h1 = circleDiagram r' h0' h1' := by
  refine Quot.sound ⟨0, 1, Fin.elim0, fun _ p => roundCircle (r + p.1 * (r' - r)) p.2,
    fun i => i.elim0, fun _ => ?_, fun s hs => ?_, ?_, ?_⟩
  · unfold roundCircle; fun_prop
  · have h : IsParametrisation 0 0 (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ)
        (fun _ : Fin 1 => roundCircle (r + s * (r' - r))) := by
      obtain ⟨hs0, hs1⟩ := hs
      rcases le_total r r' with hr | hr <;> refine isParametrisation_roundCircle ?_ ?_ <;>
        nlinarith [mul_le_mul_of_nonneg_left hr hs0, mul_le_mul_of_nonneg_left hr (sub_nonneg.2 hs1)]
    convert h using 2
  all_goals
    show picture _ _ = picture _ _
    congr 1
    · exact funext fun i => i.elim0
    · funext j t; simp

/-- Discarding circles leaves none, and doing it again changes nothing. -/
theorem withoutCircles_spec {m n : ℕ} (D : SmoothDiagram m n) :
    D.withoutCircles.numCircles = 0 ∧ D.withoutCircles.withoutCircles = D.withoutCircles := by
  induction D using Quot.ind with
  | mk C =>
    obtain ⟨C, a, c, arc, circle, h, rfl⟩ := C
    refine ⟨?_, congrArg (Quot.mk _) (Subtype.ext ?_)⟩
    · show (circleComponents m n (arcPart m n (picture arc circle))).ncard = 0
      rw [h.arcPart_picture, h.arcsOnly.ncard_circleComponents]
    · show arcPart m n (arcPart m n (picture arc circle)) = arcPart m n (picture arc circle)
      rw [h.arcPart_picture, h.arcsOnly.arcPart_picture]

/-- A non-example: no diagram runs from one point to none. -/
theorem not_isEmbeddedDiagram_one_zero (C : Set (ℝ × ℝ)) : ¬ IsEmbeddedDiagram 1 0 C := by
  rintro ⟨a, c, arc, circle, h, -⟩
  obtain rfl | ha := Nat.eq_zero_or_pos a
  · have := h.2.2.2.2.2
    simp [diagramBoundary, endPoints_one, endPoints_zero] at this
  · have hmem : ∀ t ∈ ({0, 1} : Set ℝ), arc ⟨0, ha⟩ t ∈ diagramBoundary 1 0 := fun t ht =>
      h.2.2.2.2.2 ▸ mem_iUnion.2 ⟨⟨0, ha⟩, by rcases ht with rfl | rfl <;> simp⟩
    have h0 := hmem 0 (by simp)
    have h1 := hmem 1 (by simp)
    simp [diagramBoundary, endPoints_one, endPoints_zero] at h0 h1
    exact zero_ne_one (h.2.2.1 ⟨0, ha⟩ ⟨0, ha⟩ 0 (by simp) 1 (by simp) (h0.trans h1.symm)).2

theorem finite_diagramBoundary (m n : ℕ) : (diagramBoundary m n).Finite :=
  ((finite_range _).prod (finite_singleton _)).union ((finite_range _).prod (finite_singleton _))

/-- The ends stay in place under an isotopy. -/
theorem isIsotopic_end_const {m n a c : ℕ} {H : Fin a → ℝ × ℝ → ℝ × ℝ}
    {G : Fin c → ℝ × ℝ → ℝ × ℝ} (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hp : ∀ s ∈ Icc (0 : ℝ) 1,
      IsParametrisation m n (fun i t => H i (s, t)) (fun j t => G j (s, t)))
    (i : Fin a) {t : ℝ} (ht : t = 0 ∨ t = 1) : H i (0, t) = H i (1, t) := by
  have hsub : (fun s => H i (s, t)) '' Icc 0 1 ⊆ diagramBoundary m n := by
    rintro _ ⟨s, hs, rfl⟩
    refine (hp s hs).2.2.2.2.2 ▸ mem_iUnion.2 ⟨i, ?_⟩
    rcases ht with rfl | rfl <;> simp
  exact (finite_diagramBoundary m n).countable.isTotallyDisconnected _ hsub
    (isPreconnected_Icc.image _
      ((hH i).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
    ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩

theorem mem_picture_of_arc {a c : ℕ} (arc : Fin a → ℝ → ℝ × ℝ) (circle : Fin c → ℝ → ℝ × ℝ)
    (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : arc i t ∈ picture arc circle :=
  Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)

/-- The component of a point of an arc is that arc. -/
theorem connectedComponentIn_arc {m n a c : ℕ} {arc : Fin a → ℝ → ℝ × ℝ}
    {circle : Fin c → ℝ → ℝ × ℝ} (h : IsParametrisation m n arc circle) (i : Fin a) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn (picture arc circle) (arc i s) ⊆ arc i '' Icc 0 1 := by
  set rest : Set (ℝ × ℝ) :=
    (⋃ i' ∈ ({i}ᶜ : Set (Fin a)), arc i' '' Icc 0 1) ∪ ⋃ j, range (circle j)
  have hrest : IsClosed rest :=
    (((toFinite _).isCompact_biUnion fun i' _ => isCompact_Icc.image (h.1 i').1.continuous).union
      (isCompact_iUnion h.isCompact_range)).isClosed
  have hmeet : arc i '' Icc 0 1 ∩ rest = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨t, ht, rfl⟩, hz | hz⟩
    · obtain ⟨i', hi', t', ht', he⟩ := mem_iUnion₂.1 hz
      exact hi' (h.2.2.1 i' i t' ht' t ht he).1
    · obtain ⟨j, u, he⟩ := mem_iUnion.1 hz
      exact h.2.2.2.2.1 i j t ht u he.symm
  have hcover : connectedComponentIn (picture arc circle) (arc i s) ⊆
      arc i '' Icc 0 1 ∪ rest := by
    intro z hz
    rcases connectedComponentIn_subset _ _ hz with hz | hz
    · obtain ⟨i', hi'⟩ := mem_iUnion.1 hz
      rcases eq_or_ne i' i with rfl | hne
      · exact Or.inl hi'
      · exact Or.inr (Or.inl (mem_biUnion hne hi'))
    · exact Or.inr (Or.inr hz)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (isCompact_Icc.image (h.1 i).1.continuous).isClosed hrest hcover
    (by rw [hmeet, inter_empty]) with h' | h'
  · exact h'
  · have hmem : arc i s ∈ arc i '' Icc 0 1 ∩ rest :=
      ⟨⟨s, hs, rfl⟩, h' (mem_connectedComponentIn (mem_picture_of_arc arc circle i hs))⟩
    rw [hmeet] at hmem
    exact hmem.elim

/-- Two boundary points lie in one component just when an arc ends at both. -/
theorem mem_component_iff {m n a c : ℕ} {arc : Fin a → ℝ → ℝ × ℝ}
    {circle : Fin c → ℝ → ℝ × ℝ} (h : IsParametrisation m n arc circle) {p q : ℝ × ℝ}
    (hp : p ∈ diagramBoundary m n) (hq : q ∈ diagramBoundary m n) :
    q ∈ connectedComponentIn (picture arc circle) p ↔
      ∃ i, p ∈ ({arc i 0, arc i 1} : Set (ℝ × ℝ)) ∧ q ∈ ({arc i 0, arc i 1} : Set (ℝ × ℝ)) := by
  have hend : ∀ {x : ℝ × ℝ} {i : Fin a}, x ∈ ({arc i 0, arc i 1} : Set (ℝ × ℝ)) →
      ∃ t ∈ Icc (0 : ℝ) 1, (t = 0 ∨ t = 1) ∧ arc i t = x := by
    rintro x i (rfl | rfl)
    exacts [⟨0, by simp, Or.inl rfl, rfl⟩, ⟨1, by simp, Or.inr rfl, rfl⟩]
  constructor
  · intro hpq
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h.2.2.2.2.2.symm ▸ hp)
    obtain ⟨s, hs, -, rfl⟩ := hend hi
    obtain ⟨u, hu, rfl⟩ := connectedComponentIn_arc h i hs hpq
    obtain ⟨i', hi'⟩ := mem_iUnion.1 (h.2.2.2.2.2.symm ▸ hq)
    obtain ⟨u', hu', h01, he⟩ := hend hi'
    obtain ⟨rfl, rfl⟩ := h.2.2.1 i' i u' hu' u hu he
    exact ⟨i', hi, hi'⟩
  · rintro ⟨i, hpi, hqi⟩
    obtain ⟨s, hs, -, rfl⟩ := hend hpi
    obtain ⟨t, ht, -, rfl⟩ := hend hqi
    exact (isPreconnected_Icc.image _ (h.1 i).1.continuous.continuousOn).subset_connectedComponentIn
      ⟨s, hs, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact mem_picture_of_arc arc circle i hu) ⟨t, ht, rfl⟩

/-- Whether two boundary points are joined depends on the diagram alone. -/
def joins {m n : ℕ} (p q : ℝ × ℝ) (hp : p ∈ diagramBoundary m n) (hq : q ∈ diagramBoundary m n)
    (D : SmoothDiagram m n) : Prop :=
  Quot.lift (fun C => q ∈ connectedComponentIn C.1 p) (fun C C' h => by
    obtain ⟨a, c, H, G, hH, -, hpar, h0, h1⟩ := h
    show (q ∈ connectedComponentIn C.1 p) = (q ∈ connectedComponentIn C'.1 p)
    rw [← h0, ← h1, mem_component_iff (hpar 0 (by simp)) hp hq,
      mem_component_iff (hpar 1 (by simp)) hp hq]
    simp only [isIsotopic_end_const hH hpar _ (Or.inl rfl),
      isIsotopic_end_const hH hpar _ (Or.inr rfl)]) D

/-- On two strands the cup below the cap and the two strands are different diagrams. -/
theorem cupCap_ne_twoStrands : cupCap ≠ twoStrands := by
  intro e
  have hp : ((1 / 3, 0) : ℝ × ℝ) ∈ diagramBoundary 2 2 := Or.inl ⟨by simp [endPoints_two], rfl⟩
  have hq : ((2 / 3, 0) : ℝ × ℝ) ∈ diagramBoundary 2 2 := Or.inl ⟨by simp [endPoints_two], rfl⟩
  have h1 : joins _ _ hp hq cupCap := (mem_component_iff isParametrisation_cupCap hp hq).2
    ⟨0, by norm_num [cup], by norm_num [cup]⟩
  rw [e] at h1
  obtain ⟨i, hi, hi'⟩ := (mem_component_iff isParametrisation_twoStrands hp hq).1 h1
  revert hi hi'
  fin_cases i <;> norm_num [strand]

/-- The chosen point that a point of a combinatorial diagram on two points a side stands for. -/
noncomputable def pairPoint : Fin 2 ⊕ Fin 2 → ℝ × ℝ :=
  Sum.elim (fun j => (((j : ℕ) + 1) / 3, 0)) fun j => (((j : ℕ) + 1) / 3, 1)

theorem pairPoint_mem (x : Fin 2 ⊕ Fin 2) : pairPoint x ∈ diagramBoundary 2 2 := by
  rcases x with j | j <;> fin_cases j <;>
    simp [pairPoint, diagramBoundary, endPoints_two] <;> norm_num

/-- The two strands join the points that the identity pairing of combinatorial Temperley–Lieb
diagrams joins, and the cup below the cap those that its generator pairing joins. -/
theorem joins_eq_pairing (x y : Fin 2 ⊕ Fin 2) :
    (joins _ _ (pairPoint_mem x) (pairPoint_mem y) twoStrands ↔
        y = x ∨ y = TemperleyLiebB.idPartner 2 x) ∧
      (joins _ _ (pairPoint_mem x) (pairPoint_mem y) cupCap ↔
        y = x ∨ y = TemperleyLiebB.cupCapPartner (n := 2) 0 Nat.one_lt_two x) := by
  refine ⟨(mem_component_iff isParametrisation_twoStrands (pairPoint_mem x) (pairPoint_mem y)).trans
    ?_, (mem_component_iff isParametrisation_cupCap (pairPoint_mem x) (pairPoint_mem y)).trans ?_⟩
  all_goals
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [pairPoint, Fin.exists_fin_two, strand, cup, cap, TemperleyLiebB.idPartner,
        TemperleyLiebB.cupCapPartner] <;> norm_num

end TemperleyLieb.SmoothDiagramSanity
