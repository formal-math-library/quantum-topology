import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Angles
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.CrossingData
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.PlanePiece
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Squeeze

/-!
# The map of a plumbing at a crossing

In the box round the meeting point of the two axes the map is the chart of the crossing, with
angles a quarter of the coordinates; along each axis it is the tube of one of the strands. These
pieces fit together to a smooth map near the core, injective on it and preserving orientations.
-/

noncomputable section

open Bundle Function Module Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Plumbing

open Torus

/-- The point of space over two angles and a height in the box. -/
def planeBox (q : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (4 * q.1.1) • EuclideanSpace.single 0 1 + (4 * q.1.2) • EuclideanSpace.single 1 1 +
    (8 * (q.2 - 1 / 2)) • vertical

lemma planeBox_apply (q : (ℝ × ℝ) × ℝ) : planeBox q 0 = 4 * q.1.1 ∧ planeBox q 1 = 4 * q.1.2 ∧
    planeBox q 2 = 8 * (q.2 - 1 / 2) := by
  simp [planeBox, vertical]

lemma contDiff_planeBox : ContDiff ℝ ∞ planeBox :=
  (((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).smul contDiff_const).add
    ((contDiff_const.mul (contDiff_snd.comp contDiff_fst)).smul contDiff_const)).add
    ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).smul contDiff_const)

lemma hasFDerivAt_planeBox (q : (ℝ × ℝ) × ℝ) :
    ∃ A : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3), HasFDerivAt planeBox A q ∧
      ∀ a b c : ℝ, A ((a, b), c) = (4 * a) • EuclideanSpace.single 0 1 +
        (4 * b) • EuclideanSpace.single 1 1 + (8 * c) • vertical := by
  refine ⟨_, ((((hasFDerivAt_fst.comp q hasFDerivAt_fst).const_mul 4).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (((hasFDerivAt_snd.comp q hasFDerivAt_fst).const_mul 4).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (((hasFDerivAt_snd.sub_const (1 / 2)).const_mul 8).smul_const vertical), fun a b c => ?_⟩
  simp

/-- Angles in `(-π, π]` and the height. -/
def boxCoord (x : Torus × openUnitInterval) : (ℝ × ℝ) × ℝ :=
  ((angle x.1.1, angle x.1.2), (x.2 : ℝ))

/-- The first angle in `(0, 2π]`, the second in `(-π, π]`, and the height. -/
def overCoord (x : Torus × openUnitInterval) : (ℝ × ℝ) × ℝ :=
  ((angle' x.1.1, angle x.1.2), (x.2 : ℝ))

/-- The first angle in `(-π, π]`, the second in `(0, 2π]`, and the height. -/
def underCoord (x : Torus × openUnitInterval) : (ℝ × ℝ) × ℝ :=
  ((angle x.1.1, angle' x.1.2), (x.2 : ℝ))

/-- The box round the meeting point of the axes, a little enlarged. -/
def boxRegion (δ : ℝ) : Set (Torus × openUnitInterval) :=
  {x | |angle x.1.1| < 1 / 4 + δ ∧ |angle x.1.2| < 1 / 4 + δ}

/-- A neighbourhood of the longitude outside the box. -/
def overRegion (δ : ℝ) : Set (Torus × openUnitInterval) :=
  {x | angle' x.1.1 ∈ Ioo (1 / 4 - δ) (2 * π - 1 / 4 + δ) ∧ |angle x.1.2| < δ ∧
    |(x.2 : ℝ) - 1 / 2| < δ / 2}

/-- A neighbourhood of the meridian outside the box. -/
def underRegion (δ : ℝ) : Set (Torus × openUnitInterval) :=
  {x | angle' x.1.2 ∈ Ioo (1 / 4 - δ) (2 * π - 1 / 4 + δ) ∧ |angle x.1.1| < δ ∧
    |(x.2 : ℝ) - 1 / 2| < δ / 2}

lemma isOpen_boxRegion {δ : ℝ} (hδ : δ ≤ 1 / 16) : IsOpen (boxRegion δ) := by
  have h : IsOpen (angle ⁻¹' {a | |a| < 1 / 4 + δ}) := isOpen_angle_preimage
    (isOpen_lt continuous_abs continuous_const) fun e => by
      have := two_le_pi
      simp only [mem_ofPred_eq, abs_of_pos pi_pos] at e
      linarith
  exact (h.preimage (continuous_fst.comp continuous_fst)).inter
    (h.preimage (continuous_snd.comp continuous_fst))

lemma isOpen_sideRegion {δ : ℝ} (hδ : δ ≤ 1 / 16) :
    IsOpen (overRegion δ) ∧ IsOpen (underRegion δ) := by
  have h := two_le_pi
  have ha : IsOpen (angle ⁻¹' {a | |a| < δ}) := isOpen_angle_preimage
    (isOpen_lt continuous_abs continuous_const) fun e => by
      simp only [mem_ofPred_eq, abs_of_pos pi_pos] at e
      linarith
  have hb : IsOpen (angle' ⁻¹' Ioo (1 / 4 - δ) (2 * π - 1 / 4 + δ)) :=
    isOpen_angle'_preimage isOpen_Ioo fun e => by linarith [e.2]
  have hc : IsOpen {x : Torus × openUnitInterval | |(x.2 : ℝ) - 1 / 2| < δ / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  exact ⟨(hb.preimage (continuous_fst.comp continuous_fst)).inter
      ((ha.preimage (continuous_snd.comp continuous_fst)).inter hc),
    (hb.preimage (continuous_snd.comp continuous_fst)).inter
      ((ha.preimage (continuous_fst.comp continuous_fst)).inter hc)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {hE : finrank ℝ E = 3} {L : FramedLink I M}
  {F : EuclideanSpace ℝ (Fin 3) → M}

namespace CrossingData

variable (D : CrossingData hE o L F)

/-- The tube of the upper component over angles and heights. -/
def overFormula (q : (ℝ × ℝ) × ℝ) : M :=
  D.over.tube (D.overParam q.1.1, ![8 * (q.2 - 1 / 2), -(4 * q.1.2)])

/-- The tube of the lower component over angles and heights. -/
def underFormula (q : (ℝ × ℝ) × ℝ) : M :=
  D.under.tube (D.underParam q.1.2, ![8 * (q.2 - 1 / 2), 4 * q.1.1])

/-- The map of the plumbing. -/
def plumb (x : Torus × openUnitInterval) : M :=
  if |angle x.1.1| < 1 / 4 + D.margin ∧ |angle x.1.2| < 1 / 4 + D.margin then F
      (planeBox (boxCoord x))
  else if |angle x.1.2| < |angle x.1.1| then D.overFormula (overCoord x)
  else D.underFormula (underCoord x)

lemma contMDiff_overFormula : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I ∞ D.overFormula := by
  refine D.over.contMDiff_tube.comp (ContDiff.contMDiff ?_)
  exact (D.isCircuit_over.contDiff.comp (contDiff_fst.comp contDiff_fst)).prodMk
    (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)

lemma contMDiff_underFormula : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I ∞ D.underFormula := by
  refine D.under.contMDiff_tube.comp (ContDiff.contMDiff ?_)
  exact (D.isCircuit_under.contDiff.comp (contDiff_snd.comp contDiff_fst)).prodMk
    (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)

lemma plumb_eq_box {x : Torus × openUnitInterval} (hx : x ∈ boxRegion D.margin) :
    D.plumb x = F (planeBox (boxCoord x)) := if_pos hx

lemma norm_pair_lt {a b r : ℝ} (ha : |a| < r) (hb : |b| < r) : ‖(![a, b] : Fin 2 → ℝ)‖ < r :=
  (pi_norm_lt_iff ((abs_nonneg a).trans_lt ha)).2 fun i => by fin_cases i <;> simpa

lemma angle_cases {z : Circle} {δ : ℝ} (h : angle' z ∈ Ioo (1 / 4 - δ) (2 * π - 1 / 4 + δ))
    (hδ : δ ≤ 1 / 16) :
    1 / 4 - δ < |angle z| ∧
      (0 < angle z ∧ angle' z = angle z ∨ angle z < 0 ∧ angle' z = angle z + 2 * π) := by
  rcases lt_trichotomy (angle z) 0 with hz | hz | hz
  · rw [angle'_of_neg hz] at h ⊢
    exact ⟨by rw [abs_of_neg hz]; linarith [h.2], .inr ⟨hz, rfl⟩⟩
  · have he : z = 1 := by rw [← exp_angle z, hz, Circle.exp_zero]
    rw [he, angle'_one] at h
    linarith [h.2]
  · rw [angle'_of_pos hz] at h ⊢
    exact ⟨by rw [abs_of_pos hz]; exact h.1, .inl ⟨hz, rfl⟩⟩

lemma plumb_eq_over {x : Torus × openUnitInterval} (hx : x ∈ overRegion D.margin) :
    D.plumb x = D.overFormula (overCoord x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hδ := D.margin_le
  obtain ⟨hlo, hcase⟩ := angle_cases h1 hδ
  by_cases hb : |angle x.1.1| < 1 / 4 + D.margin ∧ |angle x.1.2| < 1 / 4 + D.margin
  · rw [plumb, if_pos hb]
    set a := angle x.1.1
    set w : Fin 2 → ℝ := ![8 * ((x.2 : ℝ) - 1 / 2), -(4 * angle x.1.2)]
    have hw : ‖w‖ < D.over.radius :=
      (norm_pair_lt (r := 4 * D.margin) (by rw [abs_mul]; norm_num; linarith)
        (by rw [abs_neg, abs_mul]; norm_num; linarith)).trans_le D.margin_le_over
    have hx4 : 4 * a ∈ Icc (-2 : ℝ) 2 := by
      have := abs_lt.1 hb.1
      constructor <;> linarith
    have hbend : bend ((4 * a) ^ 2) = 0 := bend_eq_zero (by nlinarith [sq_abs a, abs_nonneg a])
    have hline : besideLine overLine (-EuclideanSpace.single 1 1) (4 * a) w =
        planeBox (boxCoord x) := by
      simp only [besideLine, overLine, hbend, planeBox, boxCoord, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_smul, add_zero, smul_neg, neg_smul, neg_neg]
      abel
    rw [← hline, ← D.over.tube_param _ hx4 w hw]
    simp only [overFormula, overCoord]
    rcases hcase with ⟨ha, he⟩ | ⟨ha, he⟩
    · rw [he, D.isCircuit_over.eq_start _ (abs_le.2 ⟨by linarith [abs_of_pos ha, hlo],
        by linarith [abs_of_pos ha, hb.1]⟩)]
    · rw [he, D.isCircuit_over.eq_end _ (abs_le.2 ⟨by linarith [abs_of_neg ha, hb.1],
        by linarith [abs_of_neg ha, hlo]⟩), D.over.periodic_tube, add_sub_cancel_right]
  · rw [plumb, if_neg hb, if_pos (by linarith)]

lemma plumb_eq_under {x : Torus × openUnitInterval} (hx : x ∈ underRegion D.margin) :
    D.plumb x = D.underFormula (underCoord x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hδ := D.margin_le
  obtain ⟨hlo, hcase⟩ := angle_cases h1 hδ
  by_cases hb : |angle x.1.1| < 1 / 4 + D.margin ∧ |angle x.1.2| < 1 / 4 + D.margin
  · rw [plumb, if_pos hb]
    set a := angle x.1.2
    set w : Fin 2 → ℝ := ![8 * ((x.2 : ℝ) - 1 / 2), 4 * angle x.1.1]
    have hw : ‖w‖ < D.under.radius :=
      (norm_pair_lt (r := 4 * D.margin) (by rw [abs_mul]; norm_num; linarith)
        (by rw [abs_mul]; norm_num; linarith)).trans_le D.margin_le_under
    have hx4 : 4 * a ∈ Icc (-2 : ℝ) 2 := by
      have := abs_lt.1 hb.2
      constructor <;> linarith
    have hline : besideLine underLine (EuclideanSpace.single 0 1) (4 * a) w =
        planeBox (boxCoord x) := by
      simp only [besideLine, underLine, planeBox, boxCoord, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, a]
      abel
    rw [← hline, ← D.under.tube_param _ hx4 w hw]
    simp only [underFormula, underCoord]
    rcases hcase with ⟨ha, he⟩ | ⟨ha, he⟩
    · rw [he, D.isCircuit_under.eq_start _ (abs_le.2 ⟨by linarith [abs_of_pos ha, hlo],
        by linarith [abs_of_pos ha, hb.2]⟩)]
    · rw [he, D.isCircuit_under.eq_end _ (abs_le.2 ⟨by linarith [abs_of_neg ha, hb.2],
        by linarith [abs_of_neg ha, hlo]⟩), D.under.periodic_tube, add_sub_cancel_right]
  · rw [plumb, if_neg hb, if_neg (by linarith)]

/-- The open set where the plumbing map is given by its formulas. -/
def domain : Set (Torus × openUnitInterval) :=
  boxRegion D.margin ∪ overRegion D.margin ∪ underRegion D.margin

lemma isOpen_domain : IsOpen D.domain :=
  ((isOpen_boxRegion D.margin_le).union (isOpen_sideRegion D.margin_le).1).union
    (isOpen_sideRegion D.margin_le).2

lemma contMDiffOn_plumb (hF : ContMDiff (𝓡 3) I ∞ F) :
    ContMDiffOn torusModel I ∞ D.plumb D.domain := by
  have hδ := D.margin_le
  have hπ := two_le_pi
  have hh : ContMDiff torusModel 𝓘(ℝ) ∞ fun y : Torus × openUnitInterval => (y.2 : ℝ) :=
    contMDiff_subtype_val.comp contMDiff_snd
  have hfst : ContMDiff torusModel (𝓡 1) ∞ fun y : Torus × openUnitInterval => y.1.1 :=
    contMDiff_fst.comp contMDiff_fst
  have hsnd : ContMDiff torusModel (𝓡 1) ∞ fun y : Torus × openUnitInterval => y.1.2 :=
    contMDiff_snd.comp contMDiff_fst
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases hx with (hx | hx) | hx
  · refine ContMDiffAt.congr_of_eventuallyEq (f := fun y => F (planeBox (boxCoord y))) ?_ ?_
    · refine hF.contMDiffAt.comp x (contDiff_planeBox.contMDiff.contMDiffAt.comp x ?_)
      refine (ContMDiffAt.prodMk_space ?_ ?_).prodMk_space hh.contMDiffAt
      · exact (contMDiffAt_angle (by linarith [(abs_lt.1 hx.1).2])).comp x hfst.contMDiffAt
      · exact (contMDiffAt_angle (by linarith [(abs_lt.1 hx.2).2])).comp x hsnd.contMDiffAt
    · filter_upwards [(isOpen_boxRegion hδ).mem_nhds hx] with y hy using D.plumb_eq_box hy
  · refine ContMDiffAt.congr_of_eventuallyEq (f := fun y => D.overFormula (overCoord y)) ?_ ?_
    · refine D.contMDiff_overFormula.contMDiffAt.comp x ?_
      refine (ContMDiffAt.prodMk_space ?_ ?_).prodMk_space hh.contMDiffAt
      · exact (contMDiffAt_angle' (by linarith [hx.1.2])).comp x hfst.contMDiffAt
      · exact (contMDiffAt_angle (by linarith [(abs_lt.1 hx.2.1).2])).comp x hsnd.contMDiffAt
    · filter_upwards [(isOpen_sideRegion hδ).1.mem_nhds hx] with y hy using D.plumb_eq_over hy
  · refine ContMDiffAt.congr_of_eventuallyEq (f := fun y => D.underFormula (underCoord y)) ?_ ?_
    · refine D.contMDiff_underFormula.contMDiffAt.comp x ?_
      refine (ContMDiffAt.prodMk_space ?_ ?_).prodMk_space hh.contMDiffAt
      · exact (contMDiffAt_angle (by linarith [(abs_lt.1 hx.2.1).2])).comp x hfst.contMDiffAt
      · exact (contMDiffAt_angle' (by linarith [hx.1.2])).comp x hsnd.contMDiffAt
    · filter_upwards [(isOpen_sideRegion hδ).2.mem_nhds hx] with y hy using D.plumb_eq_under hy

/-- In coordinates of the box the plumbing map is the chart. -/
lemma eventuallyEq_box {p : (ℝ × ℝ) × openUnitInterval} (h1 : |p.1.1| ≤ 1 / 4)
    (h2 : |p.1.2| ≤ 1 / 4) :
    D.plumb ∘ angleCover =ᶠ[𝓝 p] (fun q => F (planeBox q)) ∘ planeInclusion := by
  have hδ := D.margin_pos
  have hδ' := D.margin_le
  have hπ := two_le_pi
  have ho : IsOpen {q : (ℝ × ℝ) × openUnitInterval |
      |q.1.1| < 1 / 4 + D.margin ∧ |q.1.2| < 1 / 4 + D.margin} :=
    (isOpen_lt (continuous_fst.comp continuous_fst).abs continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_fst).abs continuous_const)
  filter_upwards [ho.mem_nhds (show p ∈ _ from ⟨by linarith, by linarith⟩)] with q ⟨hq1, hq2⟩
  have e1 : angle (angleCover q).1.1 = q.1.1 := by
    simp [angleCover, angleMap, angle_exp (show |q.1.1| < π by linarith)]
  have e2 : angle (angleCover q).1.2 = q.1.2 := by
    simp [angleCover, angleMap, angle_exp (show |q.1.2| < π by linarith)]
  rw [comp_apply, D.plumb_eq_box (show angleCover q ∈ boxRegion D.margin from
    ⟨by rwa [e1], by rwa [e2]⟩), boxCoord, e1, e2]
  rfl

/-- In coordinates along the longitude the plumbing map is the tube of the upper component. -/
lemma eventuallyEq_over {θ : ℝ} (hθ : θ ∈ Icc (1 / 4) (2 * π - 1 / 4)) :
    D.plumb ∘ angleCover =ᶠ[𝓝 ((θ, 0), middleHeight)] D.overFormula ∘ planeInclusion := by
  have hδ := D.margin_pos
  have hδ' := D.margin_le
  have hπ := two_le_pi
  have ho : IsOpen {q : (ℝ × ℝ) × openUnitInterval | q.1.1 ∈ Ioo (1 / 4 - D.margin)
      (2 * π - 1 / 4 + D.margin) ∧ |q.1.2| < D.margin ∧ |(q.2 : ℝ) - 1 / 2| < D.margin / 2} :=
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
        ((isOpen_lt (continuous_snd.comp continuous_fst).abs continuous_const).inter
      (isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).abs
        continuous_const))
  filter_upwards [ho.mem_nhds (show ((θ, 0), middleHeight) ∈ _ from
    ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, by simpa using hδ, by
      simpa [middleHeight] using hδ⟩)] with q ⟨hq1, hq2, hq3⟩
  have e1 : angle' (angleCover q).1.1 = q.1.1 := by
    simp [angleCover, angleMap, angle'_exp (show q.1.1 ∈ Ioo 0 (2 * π) from
      ⟨by linarith [hq1.1], by linarith [hq1.2]⟩)]
  have e2 : angle (angleCover q).1.2 = q.1.2 := by
    simp [angleCover, angleMap, angle_exp (show |q.1.2| < π by linarith)]
  rw [comp_apply, D.plumb_eq_over (show angleCover q ∈ overRegion D.margin from
    ⟨by rw [e1]; exact hq1, by rwa [e2], hq3⟩), overCoord, e1, e2]
  rfl

/-- In coordinates along the meridian the plumbing map is the tube of the lower component. -/
lemma eventuallyEq_under {θ : ℝ} (hθ : θ ∈ Icc (1 / 4) (2 * π - 1 / 4)) :
    D.plumb ∘ angleCover =ᶠ[𝓝 ((0, θ), middleHeight)] D.underFormula ∘ planeInclusion := by
  have hδ := D.margin_pos
  have hδ' := D.margin_le
  have hπ := two_le_pi
  have ho : IsOpen {q : (ℝ × ℝ) × openUnitInterval | q.1.2 ∈ Ioo (1 / 4 - D.margin)
      (2 * π - 1 / 4 + D.margin) ∧ |q.1.1| < D.margin ∧ |(q.2 : ℝ) - 1 / 2| < D.margin / 2} :=
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)).inter
        ((isOpen_lt (continuous_fst.comp continuous_fst).abs continuous_const).inter
      (isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).abs
        continuous_const))
  filter_upwards [ho.mem_nhds (show ((0, θ), middleHeight) ∈ _ from
    ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, by simpa using hδ, by
      simpa [middleHeight] using hδ⟩)] with q ⟨hq1, hq2, hq3⟩
  have e1 : angle (angleCover q).1.1 = q.1.1 := by
    simp [angleCover, angleMap, angle_exp (show |q.1.1| < π by linarith)]
  have e2 : angle' (angleCover q).1.2 = q.1.2 := by
    simp [angleCover, angleMap, angle'_exp (show q.1.2 ∈ Ioo 0 (2 * π) from
      ⟨by linarith [hq1.1], by linarith [hq1.2]⟩)]
  rw [comp_apply, D.plumb_eq_under (show angleCover q ∈ underRegion D.margin from
    ⟨by rw [e2]; exact hq1, by rwa [e1], hq3⟩), underCoord, e1, e2]
  rfl

/-- The map of the plumbing on the thickened punctured torus. -/
def map (x : punctured × openUnitInterval) : M := D.plumb (puncturedInclusion x)

lemma core_subset_domain :
    core (cos (1 / 4)) (1 / 8) ⊆ puncturedInclusion ⁻¹' D.domain := by
  have hδ := D.margin_pos
  have hδ' := D.margin_le
  have hπ := two_le_pi
  have hside : ∀ z : Circle, 1 / 4 < |angle z| →
      angle' z ∈ Ioo (1 / 4 - D.margin) (2 * π - 1 / 4 + D.margin) := fun z hz => by
    have hm := angle_mem z
    rcases lt_trichotomy (angle z) 0 with h | h | h
    · rw [angle'_of_neg h]
      rw [abs_of_neg h] at hz
      constructor <;> linarith [hm.1]
    · rw [h, abs_zero] at hz
      linarith
    · rw [angle'_of_pos h]
      rw [abs_of_pos h] at hz
      constructor <;> linarith [hm.2]
  intro x hx
  have hbox : |angle (x.1 : Torus).1| ≤ 1 / 4 → |angle (x.1 : Torus).2| ≤ 1 / 4 →
      puncturedInclusion x ∈ D.domain := fun h1 h2 => .inl (.inl
    ⟨show |angle (x.1 : Torus).1| < _ by linarith, show |angle (x.1 : Torus).2| < _ by linarith⟩)
  rcases hx with ⟨hax, hh⟩ | ⟨⟨h1, h2⟩, -⟩
  · have hh' : (x.2 : ℝ) = 1 / 2 := by rw [mem_singleton_iff.1 hh]; norm_num [middleHeight]
    rcases hax with h | h
    · have h0 : angle (x.1 : Torus).1 = 0 := by rw [h, angle_one]
      rcases le_or_gt |angle (x.1 : Torus).2| (1 / 4) with hc | hc
      · exact hbox (by rw [h0]; norm_num) hc
      · exact .inr ⟨hside _ hc, show |angle (x.1 : Torus).1| < _ by rw [h0, abs_zero]; exact hδ,
          show |(x.2 : ℝ) - 1 / 2| < _ by rw [hh', sub_self, abs_zero]; linarith⟩
    · have h0 : angle (x.1 : Torus).2 = 0 := by rw [h, angle_one]
      rcases le_or_gt |angle (x.1 : Torus).1| (1 / 4) with hc | hc
      · exact hbox hc (by rw [h0]; norm_num)
      · exact .inl (.inr ⟨hside _ hc, show |angle (x.1 : Torus).2| < _ by
          rw [h0, abs_zero]; exact hδ,
          show |(x.2 : ℝ) - 1 / 2| < _ by rw [hh', sub_self, abs_zero]; linarith⟩)
  · exact hbox ((cos_le_re_iff ⟨by norm_num, by linarith⟩).1 h1)
      ((cos_le_re_iff ⟨by norm_num, by linarith⟩).1 h2)

lemma contMDiffOn_map (hF : ContMDiff (𝓡 3) I ∞ F) :
    ContMDiffOn torusModel I ∞ D.map (puncturedInclusion ⁻¹' D.domain) :=
  (D.contMDiffOn_plumb hF).comp contMDiff_puncturedInclusion.contMDiffOn fun _ hx => hx

/-- Every point of the core is in the box or on an axis outside it. -/
lemma core_cases {x : punctured × openUnitInterval} (hx : x ∈ core (cos (1 / 4)) (1 / 8)) :
    (∃ p : (ℝ × ℝ) × openUnitInterval, puncturedInclusion x = angleCover p ∧ |p.1.1| ≤ 1 / 4 ∧
      |p.1.2| ≤ 1 / 4 ∧ |(p.2 : ℝ) - 1 / 2| ≤ 1 / 8) ∨
    (∃ θ ∈ Ioo (1 / 4 : ℝ) (2 * π - 1 / 4),
      puncturedInclusion x = angleCover ((θ, 0), middleHeight)) ∨
    ∃ θ ∈ Ioo (1 / 4 : ℝ) (2 * π - 1 / 4),
      puncturedInclusion x = angleCover ((0, θ), middleHeight) := by
  have hπ := two_le_pi
  have hx' : puncturedInclusion x =
      angleCover ((angle (x.1 : Torus).1, angle (x.1 : Torus).2), x.2) := by
    simp [puncturedInclusion, angleCover, angleMap, exp_angle]
    rfl
  have hside : ∀ z : Circle, 1 / 4 < |angle z| → angle' z ∈ Ioo (1 / 4) (2 * π - 1 / 4) :=
    fun z hz => by
      have hm := angle_mem z
      rcases lt_trichotomy (angle z) 0 with h | h | h
      · rw [angle'_of_neg h]
        rw [abs_of_neg h] at hz
        constructor <;> linarith [hm.1]
      · rw [h, abs_zero] at hz
        linarith
      · rw [angle'_of_pos h]
        rw [abs_of_pos h] at hz
        constructor <;> linarith [hm.2]
  rcases hx with ⟨hax, hh⟩ | ⟨⟨h1, h2⟩, h3⟩
  · have hh' : x.2 = middleHeight := hh
    have hmid : |(x.2 : ℝ) - 1 / 2| ≤ 1 / 8 := by rw [hh']; norm_num [middleHeight]
    rcases hax with h | h
    · have h0 : angle (x.1 : Torus).1 = 0 := by rw [h, angle_one]
      rcases le_or_gt |angle (x.1 : Torus).2| (1 / 4) with hc | hc
      · exact .inl ⟨_, hx', by rw [h0]; norm_num, hc, hmid⟩
      · refine .inr (.inr ⟨_, hside _ hc, Prod.ext ?_ hh'⟩)
        simp [puncturedInclusion, angleCover, angleMap, exp_angle', h, Prod.ext_iff]
    · have h0 : angle (x.1 : Torus).2 = 0 := by rw [h, angle_one]
      rcases le_or_gt |angle (x.1 : Torus).1| (1 / 4) with hc | hc
      · exact .inl ⟨_, hx', hc, by rw [h0]; norm_num, hmid⟩
      · refine .inr (.inl ⟨_, hside _ hc, Prod.ext ?_ hh'⟩)
        simp [puncturedInclusion, angleCover, angleMap, exp_angle', h, Prod.ext_iff]
  · exact .inl ⟨_, hx', (cos_le_re_iff ⟨by norm_num, by linarith⟩).1 h1,
      (cos_le_re_iff ⟨by norm_num, by linarith⟩).1 h2, h3⟩

/-- The frame of a formula along a tube. -/
lemma differential_formula_tube {P : ℝ → EuclideanSpace ℝ (Fin 3)}
    {d : EuclideanSpace ℝ (Fin 3)} (S : Strand hE o L F P d) {g : (ℝ × ℝ) × ℝ → ℝ × (Fin 2 → ℝ)}
    {A : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × (Fin 2 → ℝ)} {q : (ℝ × ℝ) × ℝ} (hA : HasFDerivAt g A q)
    {t : ℝ} (ht : g q = (t, 0)) (v : (ℝ × ℝ) × ℝ) :
    differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) I (S.tube ∘ g) q v =
      (A v).1 • S.velocity t +
        differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => S.tube (t, w)) 0 (A v).2 := by
  rw [← S.differential_tube_apply, differential,
    ((S.contMDiff_tube.mdifferentiableAt (by simp)).hasMFDerivAt.comp q hA.hasMFDerivAt).mfderiv,
    ← ht]
  rfl

/-- The derivative of the tube of the upper component along the longitude. -/
lemma differential_overFormula (θ a b c : ℝ) :
    differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) I D.overFormula (planeInclusion ((θ, 0), middleHeight))
        ((a, b), c) = (deriv D.overParam θ * a) • D.over.velocity (D.overParam θ) +
      differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => D.over.tube (D.overParam θ, w)) 0
        ![8 * c, -(4 * b)] := by
  set q : (ℝ × ℝ) × ℝ := planeInclusion ((θ, 0), middleHeight) with hq
  have hτ := (D.isCircuit_over.contDiff.differentiable (by simp) θ).hasDerivAt
  have hA : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ =>
      (D.overParam q.1.1, (![8 * (q.2 - 1 / 2), -(4 * q.1.2)] : Fin 2 → ℝ)))
      ((deriv D.overParam θ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod (ContinuousLinearMap.pi
        ![(8 : ℝ) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ, -((4 : ℝ) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))])) q := by
    refine (hτ.comp_hasFDerivAt q (hasFDerivAt_fst.comp q hasFDerivAt_fst)).prodMk
      (hasFDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const (1 / 2)).const_mul (8 : ℝ)
    · exact (((hasFDerivAt_snd (p := q.1)).comp q hasFDerivAt_fst).const_mul (4 : ℝ)).neg
  have hz : (D.overParam q.1.1, (![8 * (q.2 - 1 / 2), -(4 * q.1.2)] : Fin 2 → ℝ)) =
      (D.overParam θ, 0) := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [hq, planeInclusion, middleHeight]
  refine (differential_formula_tube D.over hA hz ((a, b), c)).trans ?_
  congr 2
  funext i
  fin_cases i <;> simp

/-- The derivative of the tube of the lower component along the meridian. -/
lemma differential_underFormula (θ a b c : ℝ) :
    differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) I D.underFormula (planeInclusion ((0, θ), middleHeight))
        ((a, b), c) = (deriv D.underParam θ * b) • D.under.velocity (D.underParam θ) +
      differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => D.under.tube (D.underParam θ, w)) 0
        ![8 * c, 4 * a] := by
  set q : (ℝ × ℝ) × ℝ := planeInclusion ((0, θ), middleHeight) with hq
  have hτ := (D.isCircuit_under.contDiff.differentiable (by simp) θ).hasDerivAt
  have hA : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ =>
      (D.underParam q.1.2, (![8 * (q.2 - 1 / 2), 4 * q.1.1] : Fin 2 → ℝ)))
      ((deriv D.underParam θ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod (ContinuousLinearMap.pi
        ![(8 : ℝ) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ, (4 : ℝ) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)])) q := by
    refine (hτ.comp_hasFDerivAt q (hasFDerivAt_snd.comp q hasFDerivAt_fst)).prodMk
      (hasFDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const (1 / 2)).const_mul (8 : ℝ)
    · exact ((hasFDerivAt_fst (p := q.1)).comp q hasFDerivAt_fst).const_mul (4 : ℝ)
  have hz : (D.underParam q.1.2, (![8 * (q.2 - 1 / 2), 4 * q.1.1] : Fin 2 → ℝ)) =
      (D.underParam θ, 0) := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [hq, planeInclusion, middleHeight]
  refine (differential_formula_tube D.under hA hz ((a, b), c)).trans ?_
  congr 2
  funext i
  fin_cases i <;> simp

/-- At the core the plumbing map preserves orientations. -/
lemma preservesOrientationAt_map (hF : IsPositiveEmbedding o F) {x : punctured × openUnitInterval}
    (hx : x ∈ core (cos (1 / 4)) (1 / 8)) :
    PreservesOrientationAt (thickeningOrientation puncturedOrientation) o D.map x := by
  have hdom := D.core_subset_domain hx
  have hsm : MDifferentiableAt torusModel I D.plumb (puncturedInclusion x) :=
    ((D.contMDiffOn_plumb hF.2.1).contMDiffAt (D.isOpen_domain.mem_nhds hdom)).mdifferentiableAt
      (by simp)
  refine PreservesOrientationAt.comp ?_ (isOrientationPreserving_puncturedInclusion x) hsm
    (contMDiff_puncturedInclusion.mdifferentiableAt (by simp))
  rcases core_cases hx with ⟨p, hp, h1, h2, -⟩ | ⟨θ, hθ, hp⟩ | ⟨θ, hθ, hp⟩
  · rw [hp] at hsm ⊢
    refine preservesOrientationAt_formula (g := fun q => F (planeBox q)) hE
      ((hF.2.1.comp contDiff_planeBox.contMDiff).mdifferentiableAt (by simp)) hsm
      (D.eventuallyEq_box h1 h2) ?_
    obtain ⟨A, hA, hAv⟩ := hasFDerivAt_planeBox (planeInclusion p)
    have hd : ∀ v, differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) I (fun q => F (planeBox q)) (planeInclusion p) v =
        differential (𝓡 3) I F (planeBox (planeInclusion p)) (A v) := fun v => by
      rw [differential, show (fun q => F (planeBox q)) = F ∘ planeBox from rfl,
        ((hF.2.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp (planeInclusion p)
          hA.hasMFDerivAt).mfderiv]
      rfl
    simp only [hd, hAv, mul_zero, mul_one, zero_smul, add_zero, zero_add, map_smul]
    simpa [vertical] using isPositiveFrame_triple_smul (show (0 : ℝ) < 4 by norm_num)
      (show (0 : ℝ) < 4 by norm_num) (show (0 : ℝ) < 8 by norm_num)
      (hF.isPositiveFrame_triple hE (planeBox (planeInclusion p)))
  · rw [hp] at hsm ⊢
    refine preservesOrientationAt_formula (g := D.overFormula) hE
      (D.contMDiff_overFormula.mdifferentiableAt (by simp)) hsm
      (D.eventuallyEq_over (Ioo_subset_Icc_self hθ)) ?_
    have hat : D.overFormula (planeInclusion ((θ, 0), middleHeight)) =
        (D.over.band (D.overParam θ)).proj := by
      rw [← D.over.tube_zero]
      refine congrArg D.over.tube (Prod.ext rfl (funext fun i => ?_))
      fin_cases i <;> simp [planeInclusion, middleHeight]
    rw [hat, D.differential_overFormula, D.differential_overFormula, D.differential_overFormula]
    set W := differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => D.over.tube (D.overParam θ, w)) 0
    have h := isPositiveFrame_triple_smul (D.isCircuit_over.deriv_pos θ)
      (show (0 : ℝ) < 4 by norm_num) (show (0 : ℝ) < 8 by norm_num)
      (isPositiveFrame_triple_swap_last (D.over.positive_tube (D.overParam θ)))
    rw [← D.over.differential_tube] at h
    refine Eq.mp (congrArg (IsPositiveFrame _) ?_) h
    congr 1
    · simp [Strand.velocity, W]
      refine (congrArg W (funext fun i => ?_)).trans (map_zero W)
      fin_cases i <;> rfl
    · simp only [W, smul_neg, ← map_smul, ← map_neg]
      simp
    · simp only [W, ← map_smul]
      simp
  · rw [hp] at hsm ⊢
    refine preservesOrientationAt_formula (g := D.underFormula) hE
      (D.contMDiff_underFormula.mdifferentiableAt (by simp)) hsm
      (D.eventuallyEq_under (Ioo_subset_Icc_self hθ)) ?_
    have hat : D.underFormula (planeInclusion ((0, θ), middleHeight)) =
        (D.under.band (D.underParam θ)).proj := by
      rw [← D.under.tube_zero]
      refine congrArg D.under.tube (Prod.ext rfl (funext fun i => ?_))
      fin_cases i <;> simp [planeInclusion, middleHeight]
    rw [hat, D.differential_underFormula, D.differential_underFormula, D.differential_underFormula]
    set W := differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => D.under.tube (D.underParam θ, w)) 0
    have h := isPositiveFrame_triple_smul (show (0 : ℝ) < 4 by norm_num)
      (D.isCircuit_under.deriv_pos θ) (show (0 : ℝ) < 8 by norm_num)
      (isPositiveFrame_triple_swap_first (isPositiveFrame_triple_swap_last
        (D.under.positive_tube (D.underParam θ))))
    rw [← D.under.differential_tube] at h
    refine Eq.mp (congrArg (IsPositiveFrame _) ?_) h
    congr 1
    · simp only [W, neg_neg, ← map_smul]
      simp
    · simp [Strand.velocity, W]
      refine (congrArg W (funext fun i => ?_)).trans (map_zero W)
      fin_cases i <;> rfl
    · simp only [W, ← map_smul]
      simp

end CrossingData

end Canon.Skein.Plumbing

end
