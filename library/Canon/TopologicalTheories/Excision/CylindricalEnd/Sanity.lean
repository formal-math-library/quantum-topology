/-
Tests for cylindrical ends and almost complex structures of 4-dimensional bifolds.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.TopologicalTheories.Excision.EndsFormUnique
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.ComplexField
import Canon.Lemmas.GaugeAnalysis.ExcisionAsymptoticFrames
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.TopologicalTheories.Excision.PlaneModel
import Canon.Lemmas.GaugeAnalysis.ExcisionEndTerms
import Canon.Lemmas.GaugeAnalysis.ExcisionSingularEnd
import Canon.Lemmas.GaugeAnalysis.ExcisionEndCatchers.EndCharts
import Canon.Lemmas.GaugeAnalysis.ExcisionEndCatchers.EndForms
import Canon.Lemmas.GaugeAnalysis.ExcisionEndCatchers.FieldClauses
import Canon.Lemmas.GaugeAnalysis.ExcisionEndEmbedding
import Canon.Lemmas.TopologicalTheories.Excision.LinearCharts
import Canon.Lemmas.TopologicalTheories.Excision.MeetingCharts

/-!
# Tests for cylindrical ends

Flat space times the line is a bifold with two cylindrical ends and with the almost complex
structure `e₀ ↦ e₁`, `e₂ ↦ e₃`, whose field on the ends is the first coordinate field of space.
Space with a singular line gives ends whose axes are those of the slices moved up by one.
Along that structure the actions on 1-forms and on pairs of a function and a self-dual 2-form are
the action of the field on pairs on the slices, and both square to `-1`.
-/

noncomputable section

namespace FarTopology.Excision.CylindricalEndSanity

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

/-! ### The self-dual part -/

/-- On a product of the line with a 3-manifold it is the self-dual part of the library. -/
theorem selfDual_eq_selfDualPart {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set (ℝ × M)}
    {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × M) S} (g : BifoldMetric A)
    (β : FrameTwoForm A) : selfDual g β = selfDualPart g β :=
  rfl

open scoped MatrixOrder in
/-- A positive definite matrix has a positive orthonormal frame. -/
theorem exists_frame {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℝ, Pᵀ * G * P = 1 ∧ 0 < P.det := by
  have h0 : 0 < (CFC.sqrt G).det := by
    have h := hG.posSemidef.det_sqrt
    rw [h]
    simpa using Real.sqrt_pos.2 hG.det_pos
  have hs : (CFC.sqrt G)ᵀ = CFC.sqrt G := by
    have := (CFC.sqrt_nonneg G).isSelfAdjoint
    simpa [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hm : CFC.sqrt G * CFC.sqrt G = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  refine ⟨(CFC.sqrt G)⁻¹, ?_, ?_⟩
  · rw [Matrix.transpose_nonsing_inv, hs]
    nth_rw 2 [← hm]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h0.ne'.isUnit, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ h0.ne'.isUnit]
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 h0

open GaugeAnalysis.FourComplex in
/-- The star operator of 2-forms is carried along by a matrix of positive determinant. -/
theorem transpose_hodge_mul {G G' J : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef)
    (hJ : Jᵀ * G' * J = G) (hd : 0 < J.det) (β : Matrix (Fin 4) (Fin 4) ℝ) :
    Jᵀ * hodge G' β * J = hodge G (Jᵀ * β * J) := by
  obtain ⟨P, hP, hPd⟩ := exists_frame hG
  have h1 : IsAdapted G (P * stdJ * P⁻¹) P :=
    ⟨hP, Matrix.nonsing_inv_mul_cancel_right _ _ hPd.ne'.isUnit, hPd⟩
  have hd' : 0 < (J * P).det := by rw [Matrix.det_mul]; exact mul_pos hd hPd
  have h2 : IsAdapted G' (J * P * stdJ * (J * P)⁻¹) (J * P) :=
    ⟨by rw [← hP, ← hJ]; simp only [Matrix.transpose_mul, Matrix.mul_assoc],
      Matrix.nonsing_inv_mul_cancel_right _ _ hd'.ne'.isUnit, hd'⟩
  have h3 : Pᵀ * (Jᵀ * hodge G' β * J) * P = Pᵀ * hodge G (Jᵀ * β * J) * P := by
    rw [h1.transpose_hodge]
    refine Eq.trans ?_ ((h2.transpose_hodge β).trans ?_) <;>
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have h4 := congrArg (fun X => Pᵀ⁻¹ * X * P⁻¹) h3
  have hu : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hPd.ne'.isUnit
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPd.ne'.isUnit,
    Matrix.nonsing_inv_mul_cancel_left _ _ hu] using h4


set_option maxSynthPendingDepth 3 in
open GaugeAnalysis.FourComplex in
open GaugeAnalysis.ComplexField (component component_selfDual end3_ext) in
/-- **The charts of an oriented 4-manifold have the same self-dual forms**: the self-dual part of a
2-form with values in the bundle changes between charts as the form does. -/
theorem selfDual_change {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄} (hA : A.IsOriented) (g : BifoldMetric A)
    {P : BifoldBundle A} {β : FrameTwoForm A} (hβ : P.IsTwoForm β) {i j : A.Index}
    {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4} (hl : A.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U)
    (hf : IsFree (A.axes i) r) (μ ν : Fin 4) :
    (∑ a, ∑ b, (jacobian ψ r a μ * jacobian ψ r b ν) • selfDual g β j (ψ r) a b) *
        P.transition i j r (ψ r) = P.transition i j r (ψ r) * selfDual g β i r μ ν := by
  have sum_eq (c : End3 →ₗ[ℝ] ℝ) (γ : FrameTwoForm A) (μ ν : Fin 4) :
      c (∑ a, ∑ b, (jacobian ψ r a μ * jacobian ψ r b ν) • γ j (ψ r) a b) =
        ((jacobian ψ r)ᵀ * component c γ j (ψ r) * jacobian ψ r) μ ν := by
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, component,
      Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  refine end3_ext fun c => ?_
  let c₁ : End3 →ₗ[ℝ] ℝ := c ∘ₗ LinearMap.mulRight ℝ (P.transition i j r (ψ r))
  let c₂ : End3 →ₗ[ℝ] ℝ := c ∘ₗ LinearMap.mulLeft ℝ (P.transition i j r (ψ r))
  have h1 : (jacobian ψ r)ᵀ * component c₁ β j (ψ r) * jacobian ψ r = component c₂ β i r := by
    ext μ ν
    rw [← sum_eq]
    exact congrArg c (hβ.2.2.2.2 i j U ψ hl r hr hf μ ν)
  refine (sum_eq c₁ (selfDual g β) μ ν).trans (Eq.trans ?_
    (congrFun (congrFun (component_selfDual (g := g) c₂ β) μ) ν).symm)
  rw [component_selfDual, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h1,
    transpose_hodge_mul (g.posDef_gram i r (hl.2.1 hr)) (g.gram_lift i j U ψ hl r hr)
      (hA i j U ψ hl r hr), h1]

/-! ### Flat space as a bifold with two ends -/

/-- Flat 4-space with a chart for the whole and charts for the two ends. -/
def lineAtlas : BifoldAtlas 4 (𝓡 4) (Coord 4) ∅ where
  Index := Fin 3
  axes _ := ∅
  card_axes _ := by simp
  domain := ![univ, {z | z 0 < -1}, {z | 1 < z 0}]
  isOpen_domain i := by
    have h : Continuous fun z : Coord 4 => z 0 := by fun_prop
    fin_cases i
    · exact isOpen_univ
    · exact isOpen_lt h continuous_const
    · exact isOpen_lt continuous_const h
  stable_domain _ s hs x hx := by
    rw [mem_signGroup_empty.1 hs]
    simpa using hx
  chart _ := id
  continuousOn_chart _ := continuousOn_id
  isOpen_image _ U hU _ := by simpa using hU
  chart_eq_iff _ x _ y _ := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using h.symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨0, p, mem_univ _, rfl⟩
  contMDiffAt_chart _ _ _ _ := contMDiffAt_id
  bijective_mfderiv _ x _ _ := by
    rw [mfderiv_id]
    exact Function.bijective_id
  exists_lift i j x hx y hy h := by
    let D : Fin 3 → Set (Coord 4) := ![univ, {z | z 0 < -1}, {z | 1 < z 0}]
    have ho : ∀ k, IsOpen (D k) := fun k => by
      have hc : Continuous fun z : Coord 4 => z 0 := by fun_prop
      fin_cases k
      · exact isOpen_univ
      · exact isOpen_lt hc continuous_const
      · exact isOpen_lt continuous_const hc
    exact ⟨D i ∩ D j, id, (ho i).inter (ho j),
      ⟨hx, (show x = y from h) ▸ hy⟩, inter_subset_left, h, fun _ hr => hr.2, contDiffOn_id,
      fun _ _ => rfl⟩

/-- A change of charts of flat space is the identity. -/
theorem lift_eq {i j : lineAtlas.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (h : lineAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    jacobian ψ r = 1 ∧ ψ r = r := by
  have e : ψ =ᶠ[𝓝 r] id := by
    filter_upwards [h.1.mem_nhds hr] with q hq
    exact h.2.2.2.2 q hq
  refine ⟨?_, h.2.2.2.2 r hr⟩
  ext a b
  simp [jacobian, e.fderiv_eq, fderiv_id, Matrix.one_apply]

/-- The charts of flat space are those of an orientation. -/
instance isOriented_lineAtlas : Fact lineAtlas.IsOriented := ⟨fun i j U ψ hl r hr => by
  rw [(lift_eq hl hr).1, Matrix.det_one]
  exact one_pos⟩

/-- The flat metric. -/
def lineMetric : BifoldMetric lineAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by simp [(lift_eq hl hr).1]

theorem productGram_one : productGram (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext a b
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [productGram, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem timeCons_spacePart (z : Coord 4) : timeCons (z 0) (spacePart z) = z :=
  coord_ext fun k => by cases k using Fin.cases <;> simp [timeCons, spacePart]

/-- The line times space, as flat 4-space. -/
def lineCollar (q : ℝ × Coord 3) : Coord 4 := timeCons q.1 q.2

theorem injOn_lineCollar (T : Set ℝ) : InjOn lineCollar (T ×ˢ univ) := by
  intro p _ q _ h
  refine Prod.ext ?_ (coord_ext fun k => ?_)
  · simpa [lineCollar, timeCons] using congrArg (fun z : Coord 4 => z 0) h
  · simpa [lineCollar, timeCons] using congrArg (fun z : Coord 4 => z k.succ) h

/-- The end before the time `-1`. -/
def earlyEnd : CylindricalEnd lineMetric flatMetric lineCollar (Iio (-1)) where
  index _ := (1 : Fin 3)
  index_injective _ _ _ := rfl
  isHalfLine := ⟨_, .inl rfl⟩
  injOn := injOn_lineCollar _
  axes_index _ := rfl
  domain_index _ := Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  chart_index _ _ _ _ _ := rfl
  gram_index _ _ _ _ _ := productGram_one.symm

/-- The end after the time `1`. -/
def lateEnd : CylindricalEnd lineMetric flatMetric lineCollar (Ioi 1) where
  index _ := (2 : Fin 3)
  index_injective _ _ _ := rfl
  isHalfLine := ⟨_, .inr rfl⟩
  injOn := injOn_lineCollar _
  axes_index _ := rfl
  domain_index _ := Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  chart_index _ _ _ _ _ := rfl
  gram_index _ _ _ _ _ := productGram_one.symm

/-- A map that forgets time is no end. -/
theorem isEmpty_end_of_const :
    IsEmpty (CylindricalEnd lineMetric flatMetric (fun q => timeCons (-2) q.2) (Iio (-1))) :=
  ⟨fun e => by
    have := e.injOn (x₁ := ((-2 : ℝ), (0 : Coord 3))) ⟨by norm_num, trivial⟩
      (x₂ := ((-3 : ℝ), (0 : Coord 3))) ⟨by norm_num, trivial⟩ rfl
    norm_num at this⟩

/-- A shift of time is no end: the charts must follow the collar. -/
theorem isEmpty_end_of_shifted :
    IsEmpty (CylindricalEnd lineMetric flatMetric (fun q => timeCons (q.1 + 1) q.2) (Iio (-1))) :=
  ⟨fun e => by
    have h := congrArg (fun z : Coord 4 => z 0)
      (e.chart_index () (-2) (show (-2 : ℝ) < -1 by norm_num) 0 trivial)
    simp [lineAtlas, timeCons] at h⟩

/-- Space with the metric scaled by `4`. -/
def scaledMetric : BifoldMetric (smoothAtlas 3) where
  gram _ _ := (4 : ℝ) • 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one.smul (by norm_num)
  gram_lift i j U ψ hl r hr := by
    have := flatMetric.gram_lift i j U ψ hl r hr
    simp only [flatMetric] at this
    simp only [Matrix.mul_smul, Matrix.smul_mul, this]

/-- The line times the scaled space is no end of flat 4-space. -/
theorem isEmpty_end_of_scaled :
    IsEmpty (CylindricalEnd lineMetric scaledMetric lineCollar (Iio (-1))) :=
  ⟨fun e => by
    have h := congrFun (congrFun
      (e.gram_index () (-2) (show (-2 : ℝ) < -1 by norm_num) 0 trivial) 1) 1
    norm_num [lineMetric, scaledMetric, productGram, Matrix.one_apply,
      show (1 : Fin 4) = Fin.succ 0 from rfl] at h⟩

theorem signGroup_singleton {n : ℕ} (k : Fin n) {s : Fin n → ℤˣ} (hs : s ∈ signGroup {k}) :
    s = 1 := by
  funext l
  rcases eq_or_ne l k with rfl | hl
  · have h := hs.2
    rwa [Finset.prod_eq_single l (fun m _ hm => hs.1 m (by simpa using hm)) (by simp)] at h
  · exact hs.1 l (by simpa using hl)

/-- Space with the first axis of the chart marked; the even sign changes of one axis are trivial. -/
def markedAtlas : BifoldAtlas 3 (𝓡 3) (Coord 3) ∅ :=
  { smoothAtlas 3 with
    axes := fun _ => {0}
    card_axes := fun _ => by simp
    stable_domain := fun _ _ _ _ _ => mem_univ _
    chart_eq_iff := fun _ x _ y _ => by
      constructor
      · exact fun h => ⟨1, one_mem_signGroup _, by simpa using (id h : x = y).symm⟩
      · rintro ⟨s, hs, rfl⟩
        simp [signGroup_singleton _ hs]
    chart_mem_iff := fun _ x _ => by
      simp only [mem_empty_iff_false, false_iff, not_not]
      exact fun s hs _ => signGroup_singleton _ hs
    contMDiffAt_chart := fun _ _ _ _ => contMDiffAt_id
    bijective_mfderiv := fun _ x _ _ => (smoothAtlas 3).bijective_mfderiv () x trivial (isFree_empty _) }

/-- The flat metric in the marked chart. -/
def markedMetric : BifoldMetric markedAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := flatMetric.gram_lift () () U ψ hl r hr

/-- All times are no half line: the whole line times space is no end. -/
theorem isEmpty_end_of_line :
    IsEmpty (CylindricalEnd lineMetric flatMetric lineCollar univ) :=
  ⟨fun e => by
    obtain ⟨r, h | h⟩ := e.isHalfLine <;> have hr : r ∈ (univ : Set ℝ) := trivial <;>
      rw [h] at hr <;> exact lt_irrefl r hr⟩

/-- The marked axes of the slices are those of the product charts. -/
theorem isEmpty_end_of_markedAxis :
    IsEmpty (CylindricalEnd lineMetric markedMetric lineCollar (Iio (-1))) :=
  ⟨fun e => by
    have h : (∅ : Finset (Fin 4)) = ({0} : Finset (Fin 3)).map (Fin.succEmb 3) := e.axes_index ()
    simp at h⟩

/-- The chart of all of space is no product chart: its domain has times outside the half line. -/
theorem not_exists_end_of_wholeChart :
    ¬ ∃ e : CylindricalEnd lineMetric flatMetric lineCollar (Iio (-1)), e.index () = (0 : Fin 3) := by
  rintro ⟨e, h⟩
  have hd := e.domain_index ()
  rw [h] at hd
  have h0 : timeCons 0 (0 : Coord 3) ∈ lineAtlas.domain (0 : Fin 3) := trivial
  rw [hd] at h0
  have := h0.1
  norm_num [timeCons] at this

/-- A 1-form is read on an end as its time part and its spatial part. -/
theorem oneFormPath_apply (u : FrameOneForm lineAtlas) (t : ℝ) (x : Coord 3) (μ : Fin 3) :
    (earlyEnd.oneFormPath u t).1 () x = u (1 : Fin 3) (timeCons t x) 0 ∧
      (earlyEnd.oneFormPath u t).2 () x μ = u (1 : Fin 3) (timeCons t x) μ.succ :=
  ⟨rfl, rfl⟩

/-! ### The almost complex structure -/

/-- The matrix of `e₀ ↦ e₁`, `e₂ ↦ e₃`. -/
def standardJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The standard almost complex structure of flat space. -/
def lineField : ComplexField lineMetric where
  toFun _ _ := standardJ
  contDiffOn_toFun _ _ _ := contDiffOn_const
  square _ _ _ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four]
  orthogonal _ _ _ := by
    show standardJᵀ * 1 * standardJ = 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four]
  positive _ _ _ v u := by
    have key : (Matrix.of ![v, standardJ *ᵥ v, u, standardJ *ᵥ u]).det =
        (v 0 * u 2 - v 1 * u 3 - v 2 * u 0 + v 3 * u 1) ^ 2 +
          (v 0 * u 3 + v 1 * u 2 - v 2 * u 1 - v 3 * u 0) ^ 2 := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, standardJ, dotProduct,
        Fin.succAbove]
      ring
    rw [key]
    positivity
  comm_lift i j U ψ hl r hr := by simp [(lift_eq hl hr).1]

/-- The matrix of `e₀ ↦ e₁`, `e₂ ↦ -e₃`. -/
def reversedJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- An orthogonal square root of `-1` with the opposite orientation is no complex structure. -/
theorem not_exists_field_reversed :
    ¬ ∃ J : ComplexField lineMetric, J.toFun = fun _ _ => reversedJ := by
  rintro ⟨J, hJ⟩
  have h := J.positive (0 : Fin 3) 0 trivial (Pi.single 0 1) (Pi.single 2 1)
  rw [hJ] at h
  have e : Matrix.of ![(Pi.single 0 1 : Fin 4 → ℝ), reversedJ *ᵥ Pi.single 0 1, Pi.single 2 1,
      reversedJ *ᵥ Pi.single 2 1] = Matrix.diagonal ![1, 1, 1, -1] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [reversedJ, Matrix.mulVec_single, Matrix.diagonal]
  rw [e, Matrix.det_diagonal] at h
  simp [Fin.prod_univ_four] at h
  exact absurd h (by norm_num)

/-- The standard matrix is a complex structure of flat space. -/
theorem exists_field_standard :
    ∃ J : ComplexField lineMetric, J.toFun = fun _ _ => standardJ :=
  ⟨lineField, rfl⟩

/-- A structure that jumps to its negative is none. -/
theorem not_exists_field_jumping : ¬ ∃ J : ComplexField lineMetric,
    J.toFun = fun _ z => (if z 0 < 0 then (1 : ℝ) else -1) • standardJ := by
  rintro ⟨J, hJ⟩
  have h := (J.contDiffOn_toFun (0 : Fin 3) 1 0).continuousOn
  rw [hJ] at h
  have hc : Continuous fun t : ℝ => (if t < 0 then (1 : ℝ) else -1) := by
    have h' := (continuousOn_univ.1 h).comp
      (show Continuous fun t : ℝ => timeCons t 0 from
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
          cases k using Fin.cases <;> simp <;> fun_prop))
    refine h'.congr fun t => ?_
    simp [standardJ, timeCons]
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hc.continuousAt 1 one_pos
  have h2 := hd (x := -(δ / 2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos] <;> linarith)
  rw [if_pos (by linarith), if_neg (lt_irrefl _), Real.dist_eq] at h2
  norm_num at h2

/-- The matrix of `e₀ ↦ 2 e₁`, `e₁ ↦ -e₀ / 2`, `e₂ ↦ e₃`. -/
def stretchedJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -(1 / 2), 0, 0; 2, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- A square root of `-1` that is not orthogonal is no structure of flat space. -/
theorem not_exists_field_stretched :
    ¬ ∃ J : ComplexField lineMetric, J.toFun = fun _ _ => stretchedJ := by
  rintro ⟨J, hJ⟩
  have h := congrFun (congrFun (J.orthogonal (0 : Fin 3) 0 trivial) 0) 0
  rw [hJ] at h
  norm_num [stretchedJ, lineMetric, Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Fin.succ] at h

/-- The identity, which is orthogonal, is no structure. -/
theorem not_exists_field_identity :
    ¬ ∃ J : ComplexField lineMetric, J.toFun = fun _ _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rintro ⟨J, hJ⟩
  have h := congrFun (congrFun (J.square (0 : Fin 3) 0 trivial) 0) 0
  rw [hJ] at h
  norm_num at h

/-- The matrix of `e₀ ↦ e₂`, `e₃ ↦ e₁`. -/
def turnedJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]

/-- Two structures in overlapping charts that differ make none. -/
theorem not_exists_field_mismatched : ¬ ∃ J : ComplexField lineMetric,
    J.toFun = fun i _ => if i = (0 : Fin 3) then standardJ else turnedJ := by
  rintro ⟨J, hJ⟩
  have h₁ : timeCons (-3) 0 ∈ lineAtlas.domain (1 : Fin 3) := show (-3 : ℝ) < -1 by norm_num
  obtain ⟨U, ψ, hU, hzU, hsub, hψ, hm, hd, hc⟩ :=
    lineAtlas.exists_lift (0 : Fin 3) (1 : Fin 3) (timeCons (-3) 0) trivial (timeCons (-3) 0) h₁ rfl
  have hl : lineAtlas.IsLift (0 : Fin 3) (1 : Fin 3) U ψ := ⟨hU, hsub, hm, hd, hc⟩
  have h := J.comm_lift _ _ U ψ hl _ hzU
  rw [(lift_eq hl hzU).1, Matrix.one_mul, Matrix.mul_one, hJ] at h
  have h' := congrFun (congrFun h 1) 0
  norm_num [standardJ, turnedJ] at h'

/-- The orders of the coordinates in two charts: `true` moves the last three round. -/
def framePerm (i : Bool) : Equiv.Perm (Fin 4) :=
  cond i ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩ (Equiv.refl _)

/-- The chart in which the coordinates have this order. -/
def frame (i : Bool) : Coord 4 ≃ₗᵢ[ℝ] Coord 4 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (framePerm i)

/-- Flat 4-space in the two charts. -/
def frameAtlas : BifoldAtlas 4 (𝓡 4) (Coord 4) ∅ where
  Index := Bool
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := trivial
  chart i := frame i
  continuousOn_chart i := (frame i).continuous.continuousOn
  isOpen_image i U hU _ := (frame i).toHomeomorph.isOpenMap U hU
  chart_eq_iff i x _ y _ := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by rw [signAct_one, (frame i).injective h]⟩
    · rintro ⟨s, hs, rfl⟩
      rw [mem_signGroup_empty.1 hs, signAct_one]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨false, (frame false).symm p, trivial, (frame false).apply_symm_apply p⟩
  contMDiffAt_chart i x _ _ := (frame i).contDiff.contMDiff x
  bijective_mfderiv i x _ _ := by
    rw [mfderiv_eq_fderiv]
    exact (frame i).toContinuousLinearEquiv.hasFDerivAt.fderiv ▸ (frame i).bijective
  exists_lift i j x _ y _ h := ⟨univ, fun r => (frame j).symm (frame i r), isOpen_univ, trivial,
    subset_rfl, (frame j).symm_apply_eq.2 h, fun _ _ => trivial,
    ((frame j).symm.contDiff.comp (frame i).contDiff).contDiffOn,
    fun r _ => (frame j).apply_symm_apply _⟩

/-- Its changes of charts are changes of the order. -/
theorem frameAtlas_lift {i j : Bool} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : frameAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    jacobian ψ r = Matrix.of fun ν μ => if ν = (framePerm j).symm (framePerm i μ) then 1 else 0 := by
  have e : ψ =ᶠ[𝓝 r] ((frame i).trans (frame j).symm) := by
    filter_upwards [hl.1.mem_nhds hr] with q hq
    exact (frame j).injective ((hl.2.2.2.2 q hq).trans ((frame j).apply_symm_apply _).symm)
  have e' := e.fderiv_eq.trans
    ((frame i).trans (frame j).symm).toContinuousLinearEquiv.hasFDerivAt.fderiv
  ext ν μ
  refine (congrArg (fun L : Coord 4 →L[ℝ] Coord 4 => L (EuclideanSpace.single μ 1) ν) e').trans ?_
  show (frame j).symm (frame i (EuclideanSpace.single μ 1)) ν = _
  simp [frame, EuclideanSpace.single, LinearIsometryEquiv.piLpCongrLeft_single]

/-- Its flat metric. -/
def frameMetric : BifoldMetric frameAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    rw [frameAtlas_lift hl hr, Matrix.mul_one]
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]

/-- The matrix of `e₀ ↦ e₃`, `e₁ ↦ e₂`. -/
def backJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

/-- **The matrices of an almost complex structure are those of one endomorphism.**  Where the second
chart has the last three coordinates moved round, `e₀ ↦ e₁`, `e₂ ↦ e₃` becomes `e₀ ↦ e₂`, `e₃ ↦ e₁`,
and not `e₀ ↦ e₃`, `e₁ ↦ e₂`, which a change of charts read backwards would give. -/
theorem exists_field_carried :
    (∃ J : ComplexField frameMetric, J.toFun = fun i _ => cond i turnedJ standardJ) ∧
      ¬ ∃ J : ComplexField frameMetric, J.toFun = fun i _ => cond i backJ standardJ := by
  refine ⟨⟨{
    toFun := fun i _ => cond i turnedJ standardJ
    contDiffOn_toFun := fun _ _ _ => contDiffOn_const
    square := fun i _ _ => by
      cases i <;> (ext a b; fin_cases a <;> fin_cases b <;>
        simp [standardJ, turnedJ, Matrix.mul_apply, Fin.sum_univ_four])
    orthogonal := fun i _ _ => by
      cases i <;> (ext a b; fin_cases a <;> fin_cases b <;>
        simp [frameMetric, standardJ, turnedJ, Matrix.mul_apply, Fin.sum_univ_four])
    positive := fun i _ _ v u => by
      cases i
      · exact lineField.positive (0 : Fin 3) 0 trivial v u
      · have key : (Matrix.of ![v, turnedJ *ᵥ v, u, turnedJ *ᵥ u]).det =
            (v 0 * u 3 - v 2 * u 1 - v 3 * u 0 + v 1 * u 2) ^ 2 +
              (v 0 * u 1 + v 2 * u 3 - v 3 * u 2 - v 1 * u 0) ^ 2 := by
          simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, turnedJ, dotProduct, Fin.succAbove]
          ring
        show 0 ≤ (Matrix.of ![v, turnedJ *ᵥ v, u, turnedJ *ᵥ u]).det
        rw [key]
        positivity
    comm_lift := fun i j U ψ hl r hr => by
      rw [frameAtlas_lift hl hr]
      cases i <;> cases j <;> (ext a b; fin_cases a <;> fin_cases b <;>
        simp [framePerm, standardJ, turnedJ, Matrix.mul_apply, Fin.sum_univ_four]) }, rfl⟩, ?_⟩
  rintro ⟨J, hJ⟩
  obtain ⟨U, ψ, hU, hr, hsub, -, hm, hd, hc⟩ := frameAtlas.exists_lift false true 0 trivial 0 trivial
    ((frame false).map_zero.trans (frame true).map_zero.symm)
  have h := J.comm_lift false true U ψ ⟨hU, hsub, hm, hd, hc⟩ 0 hr
  rw [frameAtlas_lift ⟨hU, hsub, hm, hd, hc⟩ hr, hJ] at h
  have h' := congrFun (congrFun h 2) 0
  simp [framePerm, standardJ, backJ, Matrix.mul_apply, Fin.sum_univ_four] at h'

/-- Where the singular set is a plane, the standard structure is one, as it turns the plane into
itself; the structure `e₀ ↦ e₂`, which does not commute with the half turn about the plane, is
none. -/
theorem exists_field_plane : (∃ J : ComplexField PlaneModel.planeMetric,
      J.toFun = fun _ _ => standardJ) ∧
    ¬ ∃ J : ComplexField PlaneModel.planeMetric, J.toFun = fun _ _ => turnedJ := by
  refine ⟨⟨{
    toFun := fun _ _ => standardJ
    contDiffOn_toFun := fun _ _ _ => contDiffOn_const
    square := fun _ z _ => lineField.square (0 : Fin 3) z trivial
    orthogonal := fun _ z _ => lineField.orthogonal (0 : Fin 3) z trivial
    positive := fun _ z _ => lineField.positive (0 : Fin 3) z trivial
    comm_lift := fun i j U ψ hl r hr => PlaneModel.jacobian_lift_mem
      (P := {A | A * standardJ = standardJ * A}) (isClosed_eq (by fun_prop) (by fun_prop))
      (by simp) (by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four]) hl hr }, rfl⟩, ?_⟩
  rintro ⟨J, hJ⟩
  have hl₀ : PlaneModel.planeAtlas.IsLift () () univ (signAct PlaneModel.turn) :=
    ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _,
      contDiffOn_euclidean.2 fun k => contDiffOn_const.mul
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ) (i := k)).contDiffOn),
      fun r _ => ((PlaneModel.square_eq_iff r _).2 (Or.inr rfl)).symm⟩
  have h := J.comm_lift () () univ _ hl₀ 0 trivial
  rw [PlaneModel.jacobian_turn, hJ] at h
  have h' := congrFun (congrFun h 2) 0
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h'
  norm_num [turnedJ, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at h'

/-- In the chart with the matrix `P` the standard structure of flat four-space is `P⁻¹ J P`: the
derivatives of the changes of charts carry it. -/
theorem exists_field_linear {ι : Type} [Nonempty ι] (P : ι → (Matrix (Fin 4) (Fin 4) ℝ)ˣ)
    (hP : ∀ i, 0 < (P i).1.det) : ∃ J : ComplexField (linearMetric P),
      J.toFun = fun i _ => (P i)⁻¹.1 * standardJ * (P i).1 := by
  have hsq : standardJ * standardJ = -1 := lineField.square (0 : Fin 3) 0 trivial
  have hort : standardJᵀ * 1 * standardJ = 1 := lineField.orthogonal (0 : Fin 3) 0 trivial
  have hJ : ∀ i, (P i).1 * ((P i)⁻¹.1 * standardJ * (P i).1) = standardJ * (P i).1 := fun i => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (P i).mul_inv, Matrix.one_mul]
  refine ⟨{
    toFun := fun i _ => (P i)⁻¹.1 * standardJ * (P i).1
    contDiffOn_toFun := fun _ _ _ => contDiffOn_const
    square := fun (i : ι) _ _ => ?_
    orthogonal := fun (i : ι) _ _ => ?_
    positive := fun (i : ι) _ _ v u => ?_
    comm_lift := fun (i j : ι) U ψ hl r hr => ?_ }, rfl⟩
  · rw [Matrix.mul_assoc _ (P i).1, hJ, Matrix.mul_assoc _ standardJ, ← Matrix.mul_assoc standardJ,
      hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, (P i).inv_mul]
  · show ((P i)⁻¹.1 * standardJ * (P i).1)ᵀ * ((P i).1ᵀ * (P i).1) *
      ((P i)⁻¹.1 * standardJ * (P i).1) = (P i).1ᵀ * (P i).1
    rw [Matrix.mul_assoc, Matrix.mul_assoc (P i).1ᵀ, hJ, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      hJ, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc standardJᵀ,
      ← Matrix.mul_one standardJᵀ, hort, Matrix.one_mul]
  · have h := lineField.positive (0 : Fin 3) 0 trivial ((P i).1 *ᵥ v) ((P i).1 *ᵥ u)
    refine nonneg_of_mul_nonneg_left (le_of_le_of_eq h ?_) (hP i)
    rw [← Matrix.det_transpose (P i).1, ← Matrix.det_mul]
    simp only [Matrix.cons_mul, Matrix.vecMul_transpose, Matrix.empty_mul, Matrix.mulVec_mulVec, hJ,
      lineField, Equiv.symm_apply_apply]
  · rw [jacobian_linearAtlas hl hr]
    simp only [Units.val_mul]
    rw [Matrix.mul_assoc, hJ, Matrix.mul_assoc, ← Matrix.mul_assoc (P j).1, (P j).mul_inv,
      Matrix.one_mul, Matrix.mul_assoc]

/-- Flat space with the metric scaled by `4`. -/
def lineScaledMetric : BifoldMetric lineAtlas where
  gram _ _ := (4 : ℝ) • 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one.smul (by norm_num)
  gram_lift i j U ψ hl r hr := by simp [(lift_eq hl hr).1]

/-- The standard structure is orthogonal for the scaled metric too. -/
def scaledField : ComplexField lineScaledMetric where
  toFun := lineField.toFun
  contDiffOn_toFun := lineField.contDiffOn_toFun
  square := lineField.square
  orthogonal i z hz := by
    have h := lineField.orthogonal i z hz
    simp only [lineMetric] at h
    simp only [lineScaledMetric, Matrix.mul_smul, Matrix.smul_mul, h]
  positive := lineField.positive
  comm_lift := lineField.comm_lift

/-- For the metric scaled by `4` the Kähler form has the component `4`, and the action on it
gives minus the function back. -/
theorem valueI_scaled (h : FrameZeroForm lineAtlas) (i : lineAtlas.Index) (z : Coord 4) :
    (scaledField.valueI (h, 0)).2 i z 0 1 = (4 : ℝ) • h i z ∧
      (scaledField.valueI (scaledField.valueI (h, 0))).1 i z = -h i z := by
  have hinv : ((4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))⁻¹ = (4 : ℝ)⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by simp [smul_smul])
  refine ⟨?_, ?_⟩ <;>
    simp [ComplexField.valueI, scaledField, lineField, standardJ, lineScaledMetric, hinv,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, zero_smul_end, smul_zero_end] <;>
    module

/-- The first coordinate field of space. -/
def spaceField : OrbifoldField flatMetric where
  toFun _ _ := EuclideanSpace.single 0 1
  contDiffOn_toFun _ := contDiffOn_const
  unit _ _ _ := by simp [flatMetric, Matrix.one_apply]
  fderiv_lift i j U ψ hl r hr := by
    simp [(smoothAtlas_lift hl hr).1.fderiv_eq, fderiv_id]

/-- On the early end the structure has this field. -/
theorem hasField_earlyEnd : earlyEnd.HasField lineField spaceField := by
  intro i t _ x _
  refine ⟨rfl, fun k => ?_⟩
  fin_cases k <;> simp [lineField, standardJ, spaceField]

/-- Minus the field of space. -/
def oppositeField : OrbifoldField flatMetric where
  toFun _ _ := -EuclideanSpace.single 0 1
  contDiffOn_toFun _ := contDiffOn_const
  unit _ _ _ := by simp [flatMetric, Matrix.one_apply]
  fderiv_lift i j U ψ hl r hr := by
    simp [(smoothAtlas_lift hl hr).1.fderiv_eq, fderiv_id]

/-- Minus the field is not the field of the structure. -/
theorem not_hasField_oppositeField : ¬ earlyEnd.HasField lineField oppositeField := by
  intro h
  have h' := (h () (-2) (by norm_num) 0 trivial).2 0
  norm_num [lineField, standardJ, oppositeField] at h'

/-- On the slices the action on 1-forms is that of the field on pairs. -/
theorem oneFormPath_oneFormI (u : FrameOneForm lineAtlas) (t : ℝ) (x : Coord 3) :
    (earlyEnd.oneFormPath (lineField.oneFormI u) t).1 () x =
        (spaceField.pairI (earlyEnd.oneFormPath u t)).1 () x ∧
      ∀ μ, (earlyEnd.oneFormPath (lineField.oneFormI u) t).2 () x μ =
        (spaceField.pairI (earlyEnd.oneFormPath u t)).2 () x μ := by
  refine ⟨?_, fun μ => ?_⟩
  · simp [CylindricalEnd.oneFormPath, CylindricalEnd.slice, ComplexField.oneFormI, lineField,
      standardJ, OrbifoldField.pairI, spaceField, Fin.sum_univ_four, zero_smul_end]
  · fin_cases μ <;>
      simp [CylindricalEnd.oneFormPath, CylindricalEnd.slice, ComplexField.oneFormI, lineField,
        standardJ, OrbifoldField.pairI, OrbifoldField.flat, starTwo, spaceField, flatMetric,
        Matrix.one_apply, Fin.sum_univ_four, zero_smul_end] <;>
      module

/-- The action on 1-forms squares to `-1`. -/
theorem oneFormI_oneFormI (u : FrameOneForm lineAtlas) (i : lineAtlas.Index) (z : Coord 4)
    (μ : Fin 4) : lineField.oneFormI (lineField.oneFormI u) i z μ = -u i z μ := by
  fin_cases μ <;>
    simp [ComplexField.oneFormI, lineField, standardJ, Fin.sum_univ_four, zero_smul_end] <;>
    module

/-- On a function the action gives the Kähler form, of component `1` on `dx₀ ∧ dx₁` and on
`dx₂ ∧ dx₃`, and on the Kähler form it gives minus the function back. -/
theorem valueI_function (h : FrameZeroForm lineAtlas) (i : lineAtlas.Index) (z : Coord 4) :
    (lineField.valueI (h, 0)).2 i z 0 1 = h i z ∧
      (lineField.valueI (h, 0)).2 i z 2 3 = h i z ∧
      (lineField.valueI (lineField.valueI (h, 0))).1 i z = -h i z := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [ComplexField.valueI, lineField, standardJ, lineMetric, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.one_apply, zero_smul_end, smul_zero_end] <;>
    module

/-- A self-dual form across the Kähler form turns by a quarter: `ω₂ ↦ ω₃ ↦ -ω₂`. -/
theorem valueI_form (β : FrameTwoForm lineAtlas) (i : lineAtlas.Index) (z : Coord 4)
    (h : ∀ a b, β i z b a = -β i z a b) (h₁ : β i z 0 1 = 0) (h₁' : β i z 2 3 = 0)
    (h₂ : β i z 1 3 = -β i z 0 2) (h₃ : β i z 1 2 = β i z 0 3) :
    (lineField.valueI (0, β)).1 i z = 0 ∧
      (lineField.valueI (0, β)).2 i z 0 3 = β i z 0 2 ∧
      (lineField.valueI (0, β)).2 i z 0 2 = -β i z 0 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [ComplexField.valueI, lineField, standardJ, lineMetric, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.one_apply, h 0 1, h 2 3, h₁, h₁', h₂, h₃, zero_smul_end,
      smul_zero_end] <;>
    module

/-- An alternating form has no diagonal components. -/
theorem diagonal_zero {β : Fin 4 → Fin 4 → End3} (h : ∀ a b, β b a = -β a b) (a : Fin 4) :
    β a a = 0 := by
  have h' := h a a
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h'
  have := congrArg (fun q : End3 => (2 : ℝ)⁻¹ • q) h'
  simpa [smul_smul, smul_zero_end] using this

/-- The action gives minus the component along the Kähler form as function. -/
theorem valueI_fst (v : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas)
    (i : lineAtlas.Index) (z : Coord 4) (h : ∀ a b, v.2 i z b a = -v.2 i z a b)
    (h₁ : v.2 i z 2 3 = v.2 i z 0 1) :
    (lineField.valueI v).1 i z = -v.2 i z 0 1 := by
  simp [ComplexField.valueI, lineField, standardJ, lineMetric, Matrix.one_apply,
    Fin.sum_univ_four, h 0 1, h 2 3, h₁, zero_smul_end]
  module

/-- The component of the result along the Kähler form is the function. -/
theorem valueI_kahler (v : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas)
    (i : lineAtlas.Index) (z : Coord 4) (h : ∀ a b, v.2 i z b a = -v.2 i z a b) :
    (lineField.valueI v).2 i z 0 1 = v.1 i z := by
  simp [ComplexField.valueI, lineField, standardJ, lineMetric, Fin.sum_univ_four,
    diagonal_zero h, zero_smul_end, smul_zero_end]

/-- The second component is carried to the third, up to sign. -/
theorem valueI_second (v : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas)
    (i : lineAtlas.Index) (z : Coord 4) (h₃ : v.2 i z 1 2 = v.2 i z 0 3) :
    (lineField.valueI v).2 i z 0 2 = -v.2 i z 0 3 := by
  simp [ComplexField.valueI, lineField, standardJ, lineMetric, Fin.sum_univ_four, h₃,
    zero_smul_end]
  module

/-- The third component is carried to the second. -/
theorem valueI_third (v : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas)
    (i : lineAtlas.Index) (z : Coord 4) (h₂ : v.2 i z 1 3 = -v.2 i z 0 2) :
    (lineField.valueI v).2 i z 0 3 = v.2 i z 0 2 := by
  simp [ComplexField.valueI, lineField, standardJ, lineMetric, Fin.sum_univ_four, h₂,
    zero_smul_end]
  module

/-- A form of the line is self-dual at a point of a slice. -/
def IsSelfDualAt (v : FrameTwoForm lineAtlas) (t : ℝ) (x : Coord 3) : Prop :=
  (∀ a b, v (1 : Fin 3) (timeCons t x) b a = -v (1 : Fin 3) (timeCons t x) a b) ∧
    v (1 : Fin 3) (timeCons t x) 2 3 = v (1 : Fin 3) (timeCons t x) 0 1 ∧
    v (1 : Fin 3) (timeCons t x) 1 3 = -v (1 : Fin 3) (timeCons t x) 0 2 ∧
    v (1 : Fin 3) (timeCons t x) 1 2 = v (1 : Fin 3) (timeCons t x) 0 3

/-- On the slices the action on pairs of a function and a self-dual form is that of the field. -/
theorem valuePath_valueI (v : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas) (t : ℝ)
    (x : Coord 3) (hv : IsSelfDualAt v.2 t x) :
    (earlyEnd.valuePath (lineField.valueI v) t).1 () x =
        (spaceField.pairI (earlyEnd.valuePath v t)).1 () x ∧
      ∀ μ, (earlyEnd.valuePath (lineField.valueI v) t).2 () x μ =
        (spaceField.pairI (earlyEnd.valuePath v t)).2 () x μ := by
  obtain ⟨h, h₁, h₂, h₃⟩ := hv
  have e₀ := valueI_fst v (1 : Fin 3) (timeCons t x) h h₁
  have e₁ := valueI_kahler v (1 : Fin 3) (timeCons t x) h
  have e₂ := valueI_second v (1 : Fin 3) (timeCons t x) h₃
  have e₃ := valueI_third v (1 : Fin 3) (timeCons t x) h₂
  refine ⟨e₀.trans ?_, fun μ => ?_⟩
  · simp [CylindricalEnd.valuePath, OrbifoldField.pairI, spaceField,
      zero_smul_end]
    rfl
  · fin_cases μ
    · refine e₁.trans ?_
      simp [CylindricalEnd.valuePath, OrbifoldField.pairI, OrbifoldField.flat, starTwo, spaceField,
        flatMetric, Matrix.one_apply, zero_smul_end]
      rfl
    · refine e₂.trans ?_
      simp [CylindricalEnd.valuePath, OrbifoldField.pairI, OrbifoldField.flat, starTwo, spaceField,
        flatMetric, Matrix.one_apply, zero_smul_end]
      rfl
    · refine e₃.trans ?_
      simp [CylindricalEnd.valuePath, OrbifoldField.pairI, OrbifoldField.flat, starTwo, spaceField,
        flatMetric, Matrix.one_apply, zero_smul_end]
      rfl

/-! ### The self-dual part of flat space -/

/-- On `dx₀ ∧ dx₁` it is the mean of the two components paired by the star. -/
theorem selfDual_flat_one (β : FrameTwoForm lineAtlas) (i : lineAtlas.Index) (z : Coord 4)
    (h : ∀ a b, β i z b a = -β i z a b) :
    selfDual lineMetric β i z 0 1 = (2 : ℝ)⁻¹ • (β i z 0 1 + β i z 2 3) := by
  simp only [selfDual, lineMetric, Matrix.det_one, Real.sqrt_one, mul_one, det_arrangement,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul_end, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [Fin.sum_univ_four, arrangementSign, zero_smul_end, h 2 3]
  module

/-! ### Forms supported in the ends -/

/-- The trivial bundle on flat 4-space. -/
def lineBundle : BifoldBundle lineAtlas where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ _ hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- The factor of `earlyPath`: `1` up to the time `-3` and `0` from the time `-2` on. -/
def earlyFactor (t : ℝ) : ℝ := Real.smoothTransition (-t - 2)

/-- A path on the early end that vanishes near the compact part. -/
def earlyPath (t : ℝ) : FramePair (smoothAtlas 3) :=
  (fun _ _ => earlyFactor t • generator,
    fun _ _ μ => if μ = 0 then earlyFactor t • generator else 0)

open Classical in
/-- The pair that is `earlyPath` on the early end and `0` elsewhere. -/
def earlyPair : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas :=
  (fun i z => if z ∈ lineAtlas.domain i then earlyFactor (z 0) • generator else 0,
    fun i z μ ν => if z ∈ lineAtlas.domain i then
      (standardJ ν μ * earlyFactor (z 0)) • generator else 0)

theorem star_smul_generator (c : ℝ) : star (c • generator) = -(c • generator) := by
  rw [star_smul, star_trivial, star_generator, smul_neg]

theorem earlyFactor_eq_zero {t : ℝ} (h : -2 ≤ t) : earlyFactor t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The path with the factor `f` on both ends. -/
def linePath (f : ℝ → ℝ) (t : ℝ) : FramePair (smoothAtlas 3) :=
  (fun _ _ => f t • generator, fun _ _ μ => if μ = 0 then f t • generator else 0)

open Classical in
/-- The pair that reads as this path on the ends. -/
def linePair (f : ℝ → ℝ) : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas :=
  (fun i z => if z ∈ lineAtlas.domain i then f (z 0) • generator else 0,
    fun i z μ ν => if z ∈ lineAtlas.domain i then (standardJ ν μ * f (z 0)) • generator else 0)

/-- The pair reads as its path on the early end. -/
theorem valuePath_linePair_early (f : ℝ → ℝ) (i : (smoothAtlas 3).Index) {t : ℝ} (ht : t < -1)
    (x : Coord 3) : (earlyEnd.valuePath (linePair f) t).1 i x = (linePath f t).1 i x ∧
      (earlyEnd.valuePath (linePair f) t).2 i x = (linePath f t).2 i x := by
  have hm : timeCons t x ∈ lineAtlas.domain (1 : Fin 3) := show t < -1 from ht
  have e₀ : (timeCons t x) 0 = t := rfl
  refine ⟨(if_pos hm).trans (by rw [e₀]; rfl), funext fun μ => (if_pos hm).trans ?_⟩
  rw [e₀]
  fin_cases μ <;> simp [linePath, standardJ, zero_smul_end]

/-- And as its path on the late end. -/
theorem valuePath_linePair_late (f : ℝ → ℝ) (i : (smoothAtlas 3).Index) {t : ℝ} (ht : 1 < t)
    (x : Coord 3) : (lateEnd.valuePath (linePair f) t).1 i x = (linePath f t).1 i x ∧
      (lateEnd.valuePath (linePair f) t).2 i x = (linePath f t).2 i x := by
  have hm : timeCons t x ∈ lineAtlas.domain (2 : Fin 3) := show 1 < t from ht
  have e₀ : (timeCons t x) 0 = t := rfl
  refine ⟨(if_pos hm).trans (by rw [e₀]; rfl), funext fun μ => (if_pos hm).trans ?_⟩
  rw [e₀]
  fin_cases μ <;> simp [linePath, standardJ, zero_smul_end]

/-- It is such a pair when the factor is smooth and vanishes between the times `-2` and `2`. -/
theorem isEndsForm_linePair {f : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ f)
    (hzero : ∀ t, -2 ≤ t → t ≤ 2 → f t = 0) :
    IsEndsForm earlyEnd lateEnd lineBundle (linePath f) (linePath f) (linePair f) := by
  have hf : ContDiff ℝ ∞ fun z : Coord 4 => f (z 0) := hsmooth.comp (by fun_prop)
  refine ⟨⟨fun i => ?_, fun i x hx => if_neg hx, fun i x => ?_, ?_⟩,
    ⟨fun i μ ν => ?_, fun i x hx => ?_, fun i x μ ν => ?_, fun i x μ ν => ?_, ?_⟩,
    fun i z hz μ ν => ?_, fun i z hz h₁ h₂ => ?_, fun i t ht x _ => ?_, fun i t ht x _ => ?_⟩
  · exact ((hf.smul contDiff_const).contDiffOn).congr fun x hx => if_pos hx
  · dsimp [linePair]
    split_ifs
    exacts [star_smul_generator _, by rw [star_zero_end, neg_zero]]
  · intro i j U ψ hl r hr _
    simp [linePair, lineBundle, (lift_eq hl hr).2, hl.2.1 hr,
      show r ∈ lineAtlas.domain j from (lift_eq hl hr).2 ▸ hl.2.2.1 hr]
  · exact (((contDiff_const.mul hf).smul contDiff_const).contDiffOn).congr
      fun x hx => if_pos hx
  · exact funext fun μ => funext fun ν => if_neg hx
  · dsimp [linePair]
    split_ifs
    exacts [star_smul_generator _, by rw [star_zero_end, neg_zero]]
  · dsimp [linePair]
    split_ifs
    · rw [show standardJ μ ν = -standardJ ν μ by fin_cases μ <;> fin_cases ν <;> simp [standardJ],
        neg_mul]
      exact neg_smul (R := ℝ) (M := End3) _ _
    · simp
  · intro i j U ψ hl r hr _ μ ν
    simp [linePair, lineBundle, (lift_eq hl hr).1, (lift_eq hl hr).2, hl.2.1 hr,
      show r ∈ lineAtlas.domain j from (lift_eq hl hr).2 ▸ hl.2.2.1 hr, Matrix.one_apply,
      zero_smul_end]
  · simp only [selfDual, linePair, if_pos hz, lineMetric, Matrix.det_one, Real.sqrt_one, mul_one,
      det_arrangement, Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul_end,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    fin_cases μ <;> fin_cases ν <;>
      simp [Fin.sum_univ_four, arrangementSign, standardJ, zero_smul_end, smul_zero_end] <;>
      module
  · have hl : -2 ≤ z 0 := by
      refine le_of_not_gt fun hlt => h₁ ⟨(z 0, spacePart z), ⟨?_, trivial⟩, timeCons_spacePart z⟩
      exact show z 0 < -1 by linarith
    have hr : z 0 ≤ 2 := by
      refine le_of_not_gt fun hlt => h₂ ⟨(z 0, spacePart z), ⟨?_, trivial⟩, timeCons_spacePart z⟩
      exact show 1 < z 0 by linarith
    simp [linePair, hzero _ hl hr, zero_smul_end]
    rfl
  · exact valuePath_linePair_early f i ht x
  · exact valuePath_linePair_late f i ht x

/-- It is such a pair. -/
theorem isEndsForm_earlyPair : IsEndsForm earlyEnd lateEnd lineBundle earlyPath 0 earlyPair := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := isEndsForm_linePair (f := earlyFactor)
    (Real.smoothTransition.contDiff.comp (by fun_prop)) fun _ h _ => earlyFactor_eq_zero h
  refine ⟨h₁, h₂, h₃, h₄, h₅, fun i t ht x hx => ?_⟩
  obtain ⟨a, b⟩ := h₆ i t ht x hx
  refine ⟨a.trans ?_, b.trans ?_⟩
  · simp [linePath, earlyFactor_eq_zero (show -2 ≤ t by linarith), zero_smul_end]
  · simp [linePath, earlyFactor_eq_zero (show -2 ≤ t by linarith), zero_smul_end]
    rfl

/-- There is no other. -/
theorem eq_earlyPair {v : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas}
    (hv : IsEndsForm earlyEnd lateEnd lineBundle earlyPath 0 v) : v = earlyPair := by
  obtain ⟨⟨-, hz0, -, hzl⟩, ⟨-, ht0, -, hta, htl⟩, hsd, hoff, hl, hr⟩ := hv
  obtain ⟨⟨-, ez0, -, ezl⟩, ⟨-, et0, -, eta, etl⟩, esd, eoff, el, er⟩ := isEndsForm_earlyPair
  -- a self-dual form is determined by its components with one time index
  have key : ∀ k z, z ∈ lineAtlas.domain k → (∀ μ : Fin 3, v.2 k z 0 μ.succ = earlyPair.2 k z 0 μ.succ) →
      v.2 k z = earlyPair.2 k z := by
    intro k z hz h
    have d : ∀ β : FrameTwoForm lineAtlas, (∀ i z μ ν, β i z ν μ = -β i z μ ν) →
        (∀ μ ν, selfDual lineMetric β k z μ ν = β k z μ ν) →
        β k z 2 3 = β k z 0 1 ∧ β k z 1 3 = -β k z 0 2 ∧ β k z 1 2 = β k z 0 3 := by
      intro β ha hs
      have e₁ := hs 0 1
      have e₂ := hs 0 2
      have e₃ := hs 0 3
      simp only [selfDual, lineMetric, Matrix.det_one, Real.sqrt_one, mul_one, det_arrangement,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul_end,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true] at e₁ e₂ e₃
      simp [Fin.sum_univ_four, arrangementSign, zero_smul_end, ha k z 2 3, ha k z 1 3,
        ha k z 1 2] at e₁ e₂ e₃
      refine ⟨?_, ?_, ?_⟩
      · linear_combination (norm := module) (2 : ℝ) • e₁
      · linear_combination (norm := module) (-2 : ℝ) • e₂
      · linear_combination (norm := module) (2 : ℝ) • e₃
    obtain ⟨v₁, v₂, v₃⟩ := d v.2 hta (hsd k z hz)
    obtain ⟨w₁, w₂, w₃⟩ := d earlyPair.2 eta (esd k z hz)
    have h₁ : v.2 k z 0 1 = earlyPair.2 k z 0 1 := h 0
    have h₂ : v.2 k z 0 2 = earlyPair.2 k z 0 2 := h 1
    have h₃ : v.2 k z 0 3 = earlyPair.2 k z 0 3 := h 2
    funext μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [h₁, h₂, h₃, v₁, v₂, v₃, w₁, w₂, w₃, diagonal_zero (hta k z), diagonal_zero (eta k z),
        hta k z 0 1, hta k z 0 2, hta k z 0 3, hta k z 1 2, hta k z 1 3, hta k z 2 3,
        eta k z 0 1, eta k z 0 2, eta k z 0 3, eta k z 1 2, eta k z 1 3, eta k z 2 3]
  -- charts carry values into each other
  have move : ∀ (i j : lineAtlas.Index) z, z ∈ lineAtlas.domain i → z ∈ lineAtlas.domain j →
      v.1 i z = v.1 j z ∧ v.2 i z = v.2 j z ∧
        earlyPair.1 i z = earlyPair.1 j z ∧ earlyPair.2 i z = earlyPair.2 j z := by
    intro i j z hi hj
    obtain ⟨U, ψ, hU, hzU, hsub, hψ, hm, hd, hc⟩ := lineAtlas.exists_lift i j z hi z hj rfl
    have hlift : lineAtlas.IsLift i j U ψ := ⟨hU, hsub, hm, hd, hc⟩
    refine ⟨?_, funext fun μ => funext fun ν => ?_, ?_, funext fun μ => funext fun ν => ?_⟩
    · simpa [lineBundle, hψ] using (hzl i j U ψ hlift z hzU (isFree_empty _)).symm
    · simpa [lineBundle, hψ, (lift_eq hlift hzU).1, Matrix.one_apply, zero_smul_end] using
        (htl i j U ψ hlift z hzU (isFree_empty _) μ ν).symm
    · simpa [lineBundle, hψ] using (ezl i j U ψ hlift z hzU (isFree_empty _)).symm
    · simpa [lineBundle, hψ, (lift_eq hlift hzU).1, Matrix.one_apply, zero_smul_end] using
        (etl i j U ψ hlift z hzU (isFree_empty _) μ ν).symm
  have main : ∀ i z, v.1 i z = earlyPair.1 i z ∧ v.2 i z = earlyPair.2 i z := by
    intro i z
    by_cases hz : z ∈ lineAtlas.domain i
    swap
    · exact ⟨(hz0 i z hz).trans (ez0 i z hz).symm, (ht0 i z hz).trans (et0 i z hz).symm⟩
    by_cases hA : z 0 < -1
    · obtain ⟨m₁, m₂, m₃, m₄⟩ := move i (1 : Fin 3) z hz hA
      have a := hl () (z 0) hA (spacePart z) trivial
      have b := el () (z 0) hA (spacePart z) trivial
      simp only [CylindricalEnd.valuePath, earlyEnd, timeCons_spacePart] at a b
      refine ⟨m₁.trans ((a.1.trans b.1.symm).trans m₃.symm), ?_⟩
      exact m₂.trans ((key (1 : Fin 3) z hA fun μ => congrFun (a.2.trans b.2.symm) μ).trans m₄.symm)
    by_cases hB : 1 < z 0
    · obtain ⟨m₁, m₂, m₃, m₄⟩ := move i (2 : Fin 3) z hz hB
      have a := hr () (z 0) hB (spacePart z) trivial
      have b := er () (z 0) hB (spacePart z) trivial
      simp only [CylindricalEnd.valuePath, lateEnd, timeCons_spacePart] at a b
      refine ⟨m₁.trans ((a.1.trans b.1.symm).trans m₃.symm), ?_⟩
      exact m₂.trans ((key (2 : Fin 3) z hB fun μ => congrFun (a.2.trans b.2.symm) μ).trans m₄.symm)
    have out : ∀ T : Set ℝ, z 0 ∉ T → lineAtlas.chart i z ∉ lineCollar '' (T ×ˢ univ) := by
      rintro T hT ⟨q, hq, h⟩
      have hq0 := congrArg (fun p : Coord 4 => p 0) h
      simp [lineCollar, lineAtlas, timeCons] at hq0
      exact hT (hq0 ▸ hq.1)
    have a := hoff i z hz (out _ hA) (out _ hB)
    have b := eoff i z hz (out _ hA) (out _ hB)
    exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
  exact Prod.ext (funext fun i => funext fun z => (main i z).1)
    (funext fun i => funext fun z => (main i z).2)

/-- The two ends do not meet. -/
theorem disjoint_ends : Disjoint earlyEnd.image lateEnd.image := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have h0 : q.1 = p.1 := congrArg (fun z : Coord 4 => z 0) h
  linarith [show p.1 < -1 from hp.1, show 1 < q.1 from hq.1]

/-- The form supported in the ends reads as the given path on the early end, also in the chart of
the whole, and vanishes between the ends. -/
theorem endsForm_earlyPath :
    (endsForm earlyEnd lateEnd lineBundle earlyPath 0).1 (0 : Fin 3) (timeCons (-3) 0) =
        generator ∧
      (endsForm earlyEnd lateEnd lineBundle earlyPath 0).2 (0 : Fin 3) (timeCons (-3) 0) 2 3 =
        generator ∧
      (endsForm earlyEnd lateEnd lineBundle earlyPath 0).1 (0 : Fin 3) 0 = 0 := by
  have h : ∃! v, IsEndsForm earlyEnd lateEnd lineBundle earlyPath 0 v :=
    ⟨earlyPair, isEndsForm_earlyPair, fun _ => eq_earlyPair⟩
  rw [show endsForm earlyEnd lateEnd lineBundle earlyPath 0 = earlyPair by
    rw [endsForm, dif_pos ⟨⟨isOriented_lineAtlas.out, disjoint_ends⟩, h⟩]
    exact eq_earlyPair h.choose_spec.1]
  have e : earlyFactor (-3) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  simp [earlyPair, lineAtlas, timeCons, e, standardJ, earlyFactor_eq_zero (show (-2:ℝ) ≤ 0 by norm_num),
    zero_smul_end]

/-- A path on the late end alone is read with its sign, in both components. -/
theorem endsForm_latePath :
    (endsForm earlyEnd lateEnd lineBundle (linePath fun t => earlyFactor (-t))
        (linePath fun t => earlyFactor (-t))).1 (0 : Fin 3) (timeCons 3 0) = generator ∧
      (endsForm earlyEnd lateEnd lineBundle (linePath fun t => earlyFactor (-t))
        (linePath fun t => earlyFactor (-t))).2 (0 : Fin 3) (timeCons 3 0) 0 1 = generator := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => earlyFactor (-t) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  rw [EndsFormUnique.endsForm_eq disjoint_ends
    (isEndsForm_linePair hs fun t _ h => earlyFactor_eq_zero (by linarith))]
  have e : earlyFactor (-3) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  simp [linePair, lineAtlas, timeCons, e, standardJ]

/-- Paths without section part give back the notion of a perturbation: no section, and a
self-dual 2-form, here not zero, which reads as the path on the end. -/
theorem endsForm_without_sections :
    (endsForm earlyEnd lateEnd lineBundle
        (fun t => ((0 : FrameZeroForm (smoothAtlas 3)), (linePath (fun s => earlyFactor (-s)) t).2))
        fun t => ((0 : FrameZeroForm (smoothAtlas 3)), (linePath (fun s => earlyFactor (-s)) t).2)).1
          (2 : Fin 3) (timeCons 3 0) = 0 ∧
      (endsForm earlyEnd lateEnd lineBundle
        (fun t => ((0 : FrameZeroForm (smoothAtlas 3)), (linePath (fun s => earlyFactor (-s)) t).2))
        fun t => ((0 : FrameZeroForm (smoothAtlas 3)), (linePath (fun s => earlyFactor (-s)) t).2)).2
          (2 : Fin 3) (timeCons 3 0) 0 1 = generator := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => earlyFactor (-t) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  obtain ⟨-, h₂, h₃, h₄, h₅, h₆⟩ :=
    isEndsForm_linePair hs fun t _ h => earlyFactor_eq_zero (by linarith)
  have h : IsEndsForm earlyEnd lateEnd lineBundle
      (fun t => ((0 : FrameZeroForm (smoothAtlas 3)), (linePath (fun s => earlyFactor (-s)) t).2))
      (fun t => ((0 : FrameZeroForm (smoothAtlas 3)), (linePath (fun s => earlyFactor (-s)) t).2))
      ((0 : FrameZeroForm lineAtlas), (linePair fun s => earlyFactor (-s)).2) :=
    ⟨GaugeAnalysis.ExcisionEndTerms.isZeroForm_zero _, h₂, h₃,
      fun i z hz k k' => ⟨rfl, (h₄ i z hz k k').2⟩,
      fun i t ht x hx => ⟨rfl, (h₅ i t ht x hx).2⟩, fun i t ht x hx => ⟨rfl, (h₆ i t ht x hx).2⟩⟩
  rw [EndsFormUnique.endsForm_eq disjoint_ends h]
  have e : earlyFactor (-3) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  refine ⟨rfl, ?_⟩
  simp [linePair, lineAtlas, timeCons, e, standardJ]

/-! ### Charts that give no orientation -/

section Mirror

open InstantonWeb.FlatCylinder (Signs signAct_signAct signAct_self contDiff_signAct jacobian_signAct)

/-- The signs of three charts of flat space: that of the whole reverses the last coordinate. -/
def mirrorSigns : Fin 3 → Signs := ![fun k => if k = 3 then -1 else 1, 1, 1]

theorem signAct_mirrorSigns_time (i j : Fin 3) (z : Coord 4) :
    signAct (mirrorSigns j * mirrorSigns i) z 0 = z 0 := by
  fin_cases i <;> fin_cases j <;> simp [mirrorSigns]

theorem mem_domain_signAct (i j k : Fin 3) {z : Coord 4} :
    signAct (mirrorSigns j * mirrorSigns i) z ∈ lineAtlas.domain k ↔ z ∈ lineAtlas.domain k := by
  have h := signAct_mirrorSigns_time i j z
  fin_cases k
  · exact iff_of_true trivial trivial
  · exact iff_of_eq (congrArg (· < -1) h)
  · exact iff_of_eq (congrArg (1 < ·) h)

/-- Flat 4-space with charts for the two ends and a reflected chart for the whole. -/
def mirrorAtlas : BifoldAtlas 4 (𝓡 4) (Coord 4) ∅ where
  Index := Fin 3
  axes _ := ∅
  card_axes _ := by simp
  domain := lineAtlas.domain
  isOpen_domain := lineAtlas.isOpen_domain
  stable_domain := lineAtlas.stable_domain
  chart i := signAct (mirrorSigns i)
  continuousOn_chart i := (contDiff_signAct _).continuous.continuousOn
  isOpen_image i U hU _ := IsOpenMap.of_inverse (contDiff_signAct (mirrorSigns i)).continuous
    (signAct_self _) (signAct_self _) U hU
  chart_eq_iff i x _ y _ := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by
        rw [signAct_one, ← signAct_self (mirrorSigns i) y, ← h, signAct_self]⟩
    · rintro ⟨s, hs, rfl⟩
      rw [mem_signGroup_empty.1 hs, signAct_one]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨(0 : Fin 3), signAct (mirrorSigns 0) p, trivial, signAct_self _ _⟩
  contMDiffAt_chart i x _ _ := (contDiff_signAct _).contMDiff x
  bijective_mfderiv i x _ _ := by
    have h (y : Coord 4) : (fderiv ℝ (signAct (mirrorSigns i)) (signAct (mirrorSigns i) y)).comp
        (fderiv ℝ (signAct (mirrorSigns i)) y) = ContinuousLinearMap.id ℝ _ := by
      have hd := (contDiff_signAct (mirrorSigns i)).differentiable (by simp)
      rw [← fderiv_comp y (hd _) (hd _), show signAct (mirrorSigns i) ∘ signAct (mirrorSigns i) = id
        from funext (signAct_self _), fderiv_id]
    rw [mfderiv_eq_fderiv]
    refine Function.bijective_iff_has_inverse.2
      ⟨fderiv ℝ (signAct (mirrorSigns i)) (signAct (mirrorSigns i) x),
        fun v => DFunLike.congr_fun (h x) v, fun v => ?_⟩
    have h' := DFunLike.congr_fun (h (signAct (mirrorSigns i) x)) v
    rwa [signAct_self] at h'
  exists_lift i j x hx y hy h := by
    refine ⟨lineAtlas.domain i ∩ lineAtlas.domain j, signAct (mirrorSigns j * mirrorSigns i),
      (lineAtlas.isOpen_domain i).inter (lineAtlas.isOpen_domain j), ⟨hx, ?_⟩, inter_subset_left, ?_,
      fun r hr => (mem_domain_signAct i j j).2 hr.2, (contDiff_signAct _).contDiffOn, fun r _ => ?_⟩
    · rw [← mem_domain_signAct i j j, ← signAct_signAct, h, signAct_self]
      exact hy
    · rw [← signAct_signAct, h, signAct_self]
    · rw [← signAct_signAct, signAct_self]

/-- Its changes of charts are changes of signs. -/
theorem mirrorAtlas_lift {i j : mirrorAtlas.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : mirrorAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    jacobian ψ r = Matrix.diagonal fun k => (((mirrorSigns j * mirrorSigns i) k : ℤ) : ℝ) := by
  have e : ψ =ᶠ[𝓝 r] signAct (mirrorSigns j * mirrorSigns i) := by
    filter_upwards [hl.1.mem_nhds hr] with q hq
    have h : signAct (mirrorSigns j) (ψ q) = signAct (mirrorSigns i) q := hl.2.2.2.2 q hq
    rw [← signAct_signAct, ← h, signAct_self]
  rw [← jacobian_signAct _ r]
  simp only [jacobian, e.fderiv_eq]

/-- Its flat metric. -/
def mirrorMetric : BifoldMetric mirrorAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    rw [mirrorAtlas_lift hl hr, Matrix.mul_one, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun k => SphereModel.sign_mul_self _ k)

/-- The reflected chart and those of the ends give no orientation. -/
theorem not_isOriented_mirrorAtlas : ¬ mirrorAtlas.IsOriented := fun h => by
  have h1 : timeCons (-2) 0 ∈ mirrorAtlas.domain (1 : Fin 3) := show (-2 : ℝ) < -1 by norm_num
  obtain ⟨U, ψ, hU, hr, hsub, -, hm, hd, hc⟩ := mirrorAtlas.exists_lift (1 : Fin 3) (0 : Fin 3)
    _ h1 (signAct (mirrorSigns 0) (timeCons (-2) 0)) trivial (by
      show signAct (mirrorSigns 1) _ = signAct (mirrorSigns 0) _
      rw [signAct_self]
      exact signAct_one _)
  have h2 := h _ _ U ψ ⟨hU, hsub, hm, hd, hc⟩ _ hr
  rw [mirrorAtlas_lift ⟨hU, hsub, hm, hd, hc⟩ hr, Matrix.det_diagonal] at h2
  have h3 : ∏ k : Fin 4, (((mirrorSigns 0 * mirrorSigns 1) k : ℤ) : ℝ) = -1 := by
    simp [Fin.prod_univ_four, mirrorSigns]
  linarith

/-- The end before the time `-1` in these charts. -/
def mirrorEarly : CylindricalEnd mirrorMetric flatMetric lineCollar (Iio (-1)) where
  index _ := (1 : Fin 3)
  index_injective _ _ _ := rfl
  isHalfLine := ⟨_, .inl rfl⟩
  injOn := injOn_lineCollar _
  axes_index _ := rfl
  domain_index := earlyEnd.domain_index
  chart_index _ _ _ _ _ := signAct_one _
  gram_index _ _ _ _ _ := productGram_one.symm

/-- The end after the time `1`. -/
def mirrorLate : CylindricalEnd mirrorMetric flatMetric lineCollar (Ioi 1) where
  index _ := (2 : Fin 3)
  index_injective _ _ _ := rfl
  isHalfLine := ⟨_, .inr rfl⟩
  injOn := injOn_lineCollar _
  axes_index _ := rfl
  domain_index := lateEnd.domain_index
  chart_index _ _ _ _ _ := signAct_one _
  gram_index _ _ _ _ _ := productGram_one.symm

/-- The trivial bundle in these charts. -/
def mirrorBundle : BifoldBundle mirrorAtlas where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ _ hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- The function part of `earlyPath`, with no 1-form. -/
def functionPath (t : ℝ) : FramePair (smoothAtlas 3) := ((earlyPath t).1, 0)

/-- **The 4-manifold is oriented by its charts.**  A path of functions has its extension by zero in
the charts of an orientation; in charts that give none, where the forms that are self-dual in one
chart are not so in another, the value is the default. -/
theorem endsForm_orientation :
    (endsForm earlyEnd lateEnd lineBundle functionPath 0).1 (1 : Fin 3) (timeCons (-3) 0) =
        generator ∧
      endsForm mirrorEarly mirrorLate mirrorBundle functionPath 0 = 0 := by
  refine ⟨?_, dif_neg fun h => not_isOriented_mirrorAtlas h.1.1⟩
  obtain ⟨h₁, -, -, h₄, h₅, h₆⟩ := isEndsForm_earlyPair
  have h : IsEndsForm earlyEnd lateEnd lineBundle functionPath 0 (earlyPair.1, 0) :=
    ⟨h₁, ⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => by simp [star_zero_end],
        fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [smul_zero_end]⟩,
      fun _ _ _ _ _ => by simp [selfDual, smul_zero_end], fun i z hz k k' => ⟨(h₄ i z hz k k').1, rfl⟩,
      fun i t ht x hx => ⟨(h₅ i t ht x hx).1, rfl⟩, fun i t ht x hx => ⟨(h₆ i t ht x hx).1, rfl⟩⟩
  rw [EndsFormUnique.endsForm_eq disjoint_ends h]
  have e : earlyFactor (-3) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  simp [earlyPair, lineAtlas, timeCons, e]

end Mirror

/-! ### Ends that meet -/

/-- The end before the time `-1` of flat four-space. -/
def meetingEarly : CylindricalEnd MeetingCharts.metric flatMetric
    (fun q => lineCollar q + MeetingCharts.shift false) (Iio (-1)) where
  index _ := false
  index_injective _ _ _ := rfl
  isHalfLine := ⟨_, .inl rfl⟩
  injOn := (add_left_injective _).comp_injOn (injOn_lineCollar _)
  axes_index _ := rfl
  domain_index _ := Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  chart_index _ _ _ _ _ := rfl
  gram_index _ _ _ _ _ := productGram_one.symm

/-- The end after the time `1`, placed so far back that it meets the other. -/
def meetingLate : CylindricalEnd MeetingCharts.metric flatMetric
    (fun q => lineCollar q + MeetingCharts.shift true) (Ioi 1) where
  index _ := true
  index_injective _ _ _ := rfl
  isHalfLine := ⟨_, .inr rfl⟩
  injOn := (add_left_injective _).comp_injOn (injOn_lineCollar _)
  axes_index _ := rfl
  domain_index _ := Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  chart_index _ _ _ _ _ := rfl
  gram_index _ _ _ _ _ := productGram_one.symm

/-- **The two ends are disjoint.**  Where they meet the value is the default, even for paths that
have a pair that reads as them on both ends. -/
theorem endsForm_meeting :
    (∃ v, v ≠ 0 ∧ IsEndsForm meetingEarly meetingLate MeetingCharts.bundle steadyPath steadyPath v) ∧
      endsForm meetingEarly meetingLate MeetingCharts.bundle steadyPath steadyPath = 0 := by
  refine ⟨⟨(MeetingCharts.steadySection, 0), fun h => ?_, MeetingCharts.isZeroForm_steadySection,
    ⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => by simp [star_zero_end],
      fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [smul_zero_end]⟩,
    fun _ _ _ _ _ => by simp [selfDual, smul_zero_end], fun i z hz h₁ h₂ => ?_,
    fun i t ht x _ => ⟨if_pos ht, rfl⟩, fun i t ht x _ => ⟨if_pos ht, rfl⟩⟩, dif_neg ?_⟩
  · have h1 : MeetingCharts.steadySection false (timeCons (-2) 0) = 0 :=
      congrFun (congrFun (congrArg Prod.fst h) false) _
    exact LineModel.generator_ne_zero ((if_pos (show (-2 : ℝ) < -1 by norm_num)).symm.trans h1)
  · cases i
    · exact (h₁ ⟨(z 0, spacePart z), ⟨hz, trivial⟩, congrArg (· + _) (timeCons_spacePart z)⟩).elim
    · exact (h₂ ⟨(z 0, spacePart z), ⟨hz, trivial⟩, congrArg (· + _) (timeCons_spacePart z)⟩).elim
  · rintro ⟨⟨-, hd⟩, -⟩
    refine disjoint_left.1 hd ⟨(-2, 0), ⟨show (-2 : ℝ) < -1 by norm_num, trivial⟩, rfl⟩
      ⟨(2, 0), ⟨show (1 : ℝ) < 2 by norm_num, trivial⟩, coord_ext fun k => ?_⟩
    cases k using Fin.cases <;> simp [lineCollar, MeetingCharts.shift, timeCons]
    norm_num

section Half

variable {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
  {g : BifoldMetric A} {S : Set M} {S' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W}

/-- The halves of a path of 1-forms, with no function. -/
def halfPath (V : ℝ → FrameOneForm A₃) : ℝ → FramePair A₃ := fun t => (0, (2 : ℝ)⁻¹ • V t)

/-- The value `b` of a 2-form at a point of a product chart is `dt ∧ u`: the time components are
`u` and the spatial components vanish. -/
def IsTimeWedge (b : Fin 4 → Fin 4 → End3) (u : Fin 3 → End3) : Prop :=
  (∀ k, b 0 (Fin.succ k) = u k) ∧ ∀ k l, b (Fin.succ k) (Fin.succ l) = 0

/-- On the first end the pair that extends the halves of `V` reads as the self-dual part of `β`. -/
def ReadsAsSelfDual (e : CylindricalEnd g g₃ collar (Iio (-1)))
    (e' : CylindricalEnd g g₃' collar' (Ioi 1)) (P : BifoldBundle A) (V : ℝ → FrameOneForm A₃)
    (β : FrameTwoForm A) (i : A₃.Index) (z : Coord 4) : Prop :=
  ∀ k : Fin 3, (endsForm e e' P (halfPath V) 0).2 (e.index i) z 0 k.succ =
    selfDual g β (e.index i) z 0 k.succ

/-- On a product end, for any metric of the slice, the self-dual part of a 2-form with time
components `V` and no spatial components has time components `V / 2`: so the form that extends
the halves of `V` is the self-dual part of `dt ∧ V` there. -/
theorem endsForm_half [Fact A.IsOriented] (e : CylindricalEnd g g₃ collar (Iio (-1)))
    (f : CylindricalEnd g g₃' collar' (Ioi 1)) (P : BifoldBundle A) (V : ℝ → FrameOneForm A₃)
    {v : FrameZeroForm A × FrameTwoForm A} (hv : IsEndsForm e f P (halfPath V) 0 v)
    (hd : Disjoint e.image f.image) (β : FrameTwoForm A) (i : A₃.Index) {t : ℝ} (ht : t < -1)
    {x : Coord 3} (hx : x ∈ A₃.domain i) (hβ : IsTimeWedge (β (e.index i) (timeCons t x)) (V t i x)) :
    ReadsAsSelfDual e f P V β i (timeCons t x) := by
  intro k
  rw [EndsFormUnique.endsForm_eq hd hv]
  refine Eq.trans (congrFun (hv.2.2.2.2.1 i t ht x hx).2 k) ?_
  have hz : ∀ a b c d : Fin 4, (g.gram (e.index i) (timeCons t x) 0 a *
      g.gram (e.index i) (timeCons t x) k.succ b *
        (Matrix.of fun j l => if ![a, b, c, d] j = l then (1 : ℝ) else 0).det) •
      β (e.index i) (timeCons t x) c d = 0 := by
    intro a b c d
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c, rfl⟩
      · rw [Matrix.det_zero_of_row_eq (show (0 : Fin 4) ≠ 2 by decide) (by ext; rfl)]
        simp [zero_smul_end]
      · rcases Fin.eq_zero_or_eq_succ d with rfl | ⟨d, rfl⟩
        · rw [Matrix.det_zero_of_row_eq (show (0 : Fin 4) ≠ 3 by decide) (by ext; rfl)]
          simp [zero_smul_end]
        · simp [hβ.2 c d, smul_zero_end]
    · simp [e.gram_index i t ht x hx, productGram, zero_smul_end]
  simp only [selfDual, hβ.1, hz, Finset.sum_const_zero, smul_zero_end, add_zero]
  rfl

end Half

/-! ### Perturbations on an end -/

/-- A perturbation of an end switched on between the distances `1/2` and `1`. -/
def plainTerm {w : Set (Coord 3)} : EndTerm (smoothAtlas 3) w where
  cutoff s := Real.smoothTransition (2 * s - 1)
  bump _ := 0
  auxiliary := ([] : List _)
  contDiff := ⟨Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const), contDiff_const⟩
  cutoff_near := ⟨1 / 2, by norm_num, fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  bump_near _ _ := rfl
  far s hs := ⟨Real.smoothTransition.one_of_one_le (by linarith), rfl⟩

/-- There is an end perturbation: off at the compact part and on far out. -/
theorem exists_endTerm : ∃ η : EndTerm (smoothAtlas 3) (∅ : Set (Coord 3)),
    η.cutoff 0 = 0 ∧ η.cutoff 2 = 1 :=
  ⟨plainTerm, Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num)⟩

/-- No end perturbation is switched on at the compact part. -/
theorem not_exists_cutoff_one :
    ¬ ∃ η : EndTerm (smoothAtlas 3) (∅ : Set (Coord 3)), η.cutoff = fun _ => 1 := by
  rintro ⟨η, h⟩
  obtain ⟨δ, hδ, hv⟩ := η.cutoff_near
  have := hv 0 hδ.le
  rw [h] at this
  norm_num at this

/-- The bump may be on at every positive distance below `1/2`: its support may reach `0`. -/
theorem exists_bump_to_zero : ∃ η : EndTerm (smoothAtlas 3) (∅ : Set (Coord 3)),
    ∀ s ∈ Ioo (0 : ℝ) (1 / 2), η.bump s ≠ 0 :=
  ⟨{ plainTerm with
      bump := fun s => Real.smoothTransition s * Real.smoothTransition (2 - 2 * s)
      contDiff := ⟨plainTerm.contDiff.1, Real.smoothTransition.contDiff.mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))⟩
      bump_near := fun s hs => by rw [Real.smoothTransition.zero_of_nonpos hs, zero_mul]
      far := fun s hs => ⟨(plainTerm.far s hs).1,
        by rw [Real.smoothTransition.zero_of_nonpos (show 2 - 2 * s ≤ 0 by linarith), mul_zero]⟩ },
    fun s hs => mul_ne_zero (Real.smoothTransition.pos_of_pos hs.1).ne'
      (Real.smoothTransition.pos_of_pos (by linarith [hs.2])).ne'⟩

/-- The bump is not on at the compact part. -/
theorem not_exists_bump_falling : ¬ ∃ η : EndTerm (smoothAtlas 3) (∅ : Set (Coord 3)),
    η.bump = fun s => Real.smoothTransition (1 - s) := by
  rintro ⟨η, h⟩
  have := η.bump_near 0 le_rfl
  rw [h] at this
  simp at this

/-- The additional factor is not the cut-off: beyond the distance `1` it is off. -/
theorem not_exists_bump_cutoff :
    ¬ ∃ η : EndTerm (smoothAtlas 3) (∅ : Set (Coord 3)), η.bump = η.cutoff := by
  rintro ⟨η, h⟩
  obtain ⟨h₁, h₂⟩ := η.far 1 le_rfl
  rw [h, h₁] at h₂
  exact one_ne_zero h₂

/-- The bump is smooth: it does not jump. -/
theorem not_exists_bump_step : ¬ ∃ η : EndTerm (smoothAtlas 3) (∅ : Set (Coord 3)),
    η.bump = fun s => if 1 / 4 < s ∧ s < 1 / 2 then 1 else 0 := by
  rintro ⟨η, h⟩
  have hc := η.contDiff.2.continuous
  rw [h] at hc
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := (1 / 2 : ℝ))) 1 one_pos
  have h2 := hd (x := max (3 / 8) (1 / 2 - δ / 2)) (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> rcases max_choice (3 / 8 : ℝ) (1 / 2 - δ / 2) with e | e <;>
      linarith [le_max_left (3 / 8 : ℝ) (1 / 2 - δ / 2), le_max_right (3 / 8 : ℝ) (1 / 2 - δ / 2)])
  rw [if_pos ⟨by linarith [le_max_left (3 / 8 : ℝ) (1 / 2 - δ / 2)],
    max_lt (by norm_num) (by linarith)⟩, if_neg (fun h => lt_irrefl _ h.2), Real.dist_eq] at h2
  norm_num at h2

/-- No end perturbation is switched on in one step. -/
theorem not_exists_cutoff_step : ¬ ∃ η : EndTerm (smoothAtlas 3) (∅ : Set (Coord 3)),
    η.cutoff = fun s => if s < 1 / 2 then 0 else 1 := by
  rintro ⟨η, h⟩
  have hc := η.contDiff.1.continuous
  rw [h] at hc
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := (1 / 2 : ℝ))) 1 one_pos
  have h2 := hd (x := 1 / 2 - δ / 2) (by rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub,
    abs_neg, abs_of_pos] <;> linarith)
  rw [if_pos (by linarith), if_neg (lt_irrefl _), Real.dist_eq] at h2
  norm_num at h2

/-- A term with a bump between the distances `0` and `1` and a cut-off after it. -/
def bumpTerm {w : Set (Coord 3)} (ξ : Perturbation (smoothAtlas 3) univ w) :
    EndTerm (smoothAtlas 3) w where
  cutoff := (plainTerm (w := w)).cutoff
  bump s := Real.smoothTransition (8 * s - 1) * Real.smoothTransition (2 - 2 * s)
  auxiliary := ξ
  contDiff := ⟨(plainTerm (w := w)).contDiff.1, (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))⟩
  cutoff_near := (plainTerm (w := w)).cutoff_near
  bump_near s hs := by
    rw [Real.smoothTransition.zero_of_nonpos (show 8 * s - 1 ≤ 0 by linarith), zero_mul]
  far s hs := ⟨((plainTerm (w := w)).far s hs).1,
    by rw [Real.smoothTransition.zero_of_nonpos (show 2 - 2 * s ≤ 0 by linarith), mul_zero]⟩

/-- Where the cut-off is off and the bump on, the term is the gradient of the additional
perturbation, whatever that of the end. -/
theorem term_bump {w : Set (Coord 3)} {P : BifoldBundle (smoothAtlas 3)}
    (L : SpinLift P (univ \ (∅ ∪ w))) (π ξ : Perturbation (smoothAtlas 3) univ w)
    (g : BifoldMetric (smoothAtlas 3)) (B : FrameOneForm (smoothAtlas 3)) :
    (bumpTerm ξ).term g π L (1 / 4) B = ξ.gradient g L B := by
  funext i x μ
  norm_num [EndTerm.term, bumpTerm, plainTerm, Real.smoothTransition.zero_of_nonpos,
    Real.smoothTransition.one_of_one_le, zero_smul_end]

/-- Near the compact part the term vanishes and far out it is the perturbation of the end. -/
theorem term_near_far {w : Set (Coord 3)} {P : BifoldBundle (smoothAtlas 3)}
    (L : SpinLift P (univ \ (∅ ∪ w))) (π : Perturbation (smoothAtlas 3) univ w)
    (g : BifoldMetric (smoothAtlas 3)) (B : FrameOneForm (smoothAtlas 3)) :
    plainTerm.term g π L 0 B = 0 ∧ plainTerm.term g π L 1 B = π.gradient g L B := by
  constructor <;>
    · funext i x μ
      norm_num [EndTerm.term, plainTerm, Real.smoothTransition.zero_of_nonpos,
        Real.smoothTransition.one_of_one_le, zero_smul_end]

/-- The terms of an end are the perturbations of an end of `InstantonWeb.EndPerturbation` for the
whole of space as the marked region, with the same data and the same term. -/
theorem exists_endTerm_equiv {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S w : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S} :
    ∃ e : EndTerm A₃ w ≃ EndPerturbation A₃ univ w, ∀ η : EndTerm A₃ w,
      (e η).cutoff = η.cutoff ∧ (e η).bump = η.bump ∧ (e η).auxiliary = η.auxiliary ∧
        ∀ (g₃ : BifoldMetric A₃) (π : Perturbation A₃ univ w) {P : BifoldBundle A₃}
          (L : SpinLift P (univ \ (S ∪ w))) (s : ℝ) (B : FrameOneForm A₃),
          (e η).term g₃ π L s B = η.term g₃ π L s B :=
  ⟨{ toFun η := ⟨η.cutoff, η.bump, η.auxiliary, η.contDiff, η.cutoff_near, η.bump_near, η.far⟩
     invFun η := ⟨η.cutoff, η.bump, η.auxiliary, η.contDiff, η.cutoff_near, η.bump_near, η.far⟩
     left_inv _ := rfl
     right_inv _ := rfl }, fun _ => ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl⟩⟩

/-! ### Asymptotic connections -/

open GaugeAnalysis.Excision in
/-- On an end with two product charts the product connection tends to the product connection, and
to neither of two others with the same forms: one in frames turned in one chart, one whose lift
changes its sign there. -/
theorem isAsymptotic_two_charts :
    pairEnd.IsAsymptotic pairConnection (pairLimit (fun _ => 1) fun _ => .inl rfl) (Iic (-2)) ∧
      ¬ pairEnd.IsAsymptotic pairConnection pairTurned (Iic (-2)) ∧
      ¬ pairEnd.IsAsymptotic pairConnection
        (pairLimit chartSign fun i => by cases i <;> simp [chartSign]) (Iic (-2)) :=
  ⟨isAsymptotic_pairProduct, not_isAsymptotic_pairTurned, not_isAsymptotic_pairSigned⟩

/-! ### Ends over a singular bifold -/

open GaugeAnalysis.Excision in
/-- Four-space with a singular plane has ends over space with a singular line at both times.  The
slices have two axes, and those of an end are the same two moved up by one, not the same indices:
time is no axis. -/
theorem exists_singular_ends :
    (∃ e : CylindricalEnd planeEndsMetric singularLineMetric timeCollar (Iio (-1)),
      (singularLineAtlas.axes ()).card = 2 ∧
        planeEndsAtlas.axes (e.index ()) = ({2, 3} : Finset (Fin 4)) ∧
        planeEndsAtlas.axes (e.index ()) ≠ (singularLineAtlas.axes ()).map Fin.castSuccEmb ∧
        (0 : Fin 4) ∉ planeEndsAtlas.axes (e.index ())) ∧
      Nonempty (CylindricalEnd planeEndsMetric singularLineMetric timeCollar (Ioi 1)) := by
  obtain ⟨e, -⟩ := nonempty_singularEarlyEnd
  obtain ⟨e', -⟩ := nonempty_singularLateEnd
  refine ⟨⟨e, by decide, rfl, succ_axes_ne_castSucc _, ?_⟩, ⟨e'⟩⟩
  show (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))
  decide

open GaugeAnalysis.Excision in
/-- The singular locus of that bifold is the line of times times the singular line, which has a
point. -/
theorem singular_locus_of_ends :
    FarTopology.Excision.PlaneModel.plane = timeCollar '' (univ ×ˢ axisLine) ∧
      axisLine.Nonempty :=
  plane_eq_collar_axisLine

section Clauses

open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open GaugeAnalysis.Excision

/-- An end is a copy of the half cylinder in the four-manifold: two copies of space sent to one
half space are none.  Nothing is asked of the collar at the other times, where it may stand
still. -/
theorem end_is_embedded_half_cylinder :
    IsEmpty (CylindricalEnd pairMetric twoSheetMetric foldedCollar (Iio (-1))) ∧
      Nonempty (CylindricalEnd LineModel.lineMetric flatMetric clampedCollar (Iio (-1))) ∧
      ¬ InjOn clampedCollar univ :=
  ⟨isEmpty_end_twoSheets.2, nonempty_end_clamped.2, nonempty_end_clamped.1⟩

/-- The product charts are the half line times the charts of the slice, one for each: a chart of
part of space has one on that part, two charts need two, and charts over the times before `-1`
give no end over the times before `0`. -/
theorem product_charts_of_end :
    Nonempty (CylindricalEnd (subchartMetric earlyPiece)
        (subchartMetric fun _ : Unit => lowerHalfSpace) LineModel.lineCollar (Iio (-1))) ∧
      IsEmpty (CylindricalEnd LineModel.lineMetric SpaceModel.twoChartMetric LineModel.lineCollar
        (Iio (-1))) ∧
      IsEmpty (CylindricalEnd LineModel.lineMetric flatMetric LineModel.lineCollar (Iio 0)) :=
  ⟨nonempty_end_subcharts, isEmpty_end_doubled, isEmpty_end_longer⟩

/-- The component `c` of `B + c dt` must die out at an end along with `B`: the constant `c = J` is
asymptotic to nothing, least to the product connection that equals its spatial part. -/
theorem time_component_decays :
    ¬ LineModel.earlyEnd.IsAsymptotic timeConnection (FlatCylinder.spaceMarked 0) (Iic (-2)) :=
  not_isAsymptotic_timeConnection.2

/-- Paths are extended by zero only if they die before the compact part; of the constant path the
extension is the default. -/
theorem extension_of_constant_path :
    endsForm LineModel.earlyEnd LineModel.lateEnd LineModel.lineBundle steadyPath 0 = 0 :=
  endsForm_steadyPath

/-- A 1-form that is not zero in some component at some point has an evaluation that is not
zero. -/
theorem exists_evaluation_ne_zero (u : FrameOneForm lineAtlas) {i : lineAtlas.Index} {z : Coord 4}
    (hz : z ∈ lineAtlas.domain i) {μ : Fin 4} (hu : u i z μ ≠ 0) :
    ∃ q ∈ oneFormEvals lineAtlas, q u ≠ 0 := by
  by_contra h
  push Not at h
  exact hu ((forall_oneFormEvals_eq_zero_iff lineAtlas u).1 h i z hz μ)

/-- An almost complex structure of the bifold may vary, oddly in the normal coordinate at the
singular plane, and is smooth: an angle with a kink gives none, and neither does one that has no
limit at the plane. -/
theorem field_smooth_and_equivariant :
    (∃ J : ComplexField PlaneModel.planeMetric, J.toFun = fun _ z => turningJ (z 2)) ∧
      (¬ ∃ J : ComplexField LineModel.lineMetric, J.toFun = fun _ z => turningJ |z 0|) ∧
      ¬ ∃ J : ComplexField PlaneModel.planeMetric,
        J.toFun = fun _ z => turningJ (z 2 / Real.sqrt (z 2 ^ 2 + z 3 ^ 2)) :=
  ⟨exists_field_turning, not_exists_field_kinked, not_exists_field_swirling⟩

end Clauses

/-! ### The ends of a cobordism of pairs -/

/-- As on p.37, an end is an open piece `T × Y` of the four-manifold, and its singular surface
there is `T × K`. -/
theorem end_is_open_product {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
    {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃}
    {collar : ℝ × M → W} {T : Set ℝ} (e : CylindricalEnd g g₃ collar T) :
    Topology.IsOpenEmbedding ((T ×ˢ (univ : Set M)).domRestrict collar) ∧
      collar '' (T ×ˢ univ) ∩ S₄ = collar '' (T ×ˢ S) :=
  ⟨GaugeAnalysis.Excision.isOpenEmbedding_collar e, GaugeAnalysis.Excision.inter_singular_eq_image e⟩

/-- The four-manifold `W` with singular set `S₄` has the two ends over the pair of `X`, far out
closed, with a compact part between. -/
def HasTwoEnds (X : TwistedLink) : Prop :=
  ∃ (A₃ : BifoldAtlas 3 (𝓡 3) X.Y X.link) (g₃ : BifoldMetric A₃) (W : Type)
    (_ : TopologicalSpace W) (_ : T2Space W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W)
    (collar : ℝ × X.Y → W) (A : BifoldAtlas 4 (𝓡 4) W (collar '' (univ ×ˢ X.link)))
    (g : BifoldMetric A),
    Nonempty (CylindricalEnd g g₃ collar (Iio (-1))) ∧
      Nonempty (CylindricalEnd g g₃ collar (Ioi 1)) ∧ CobordismData.IsEndPair collar collar

/-- An example of the source's kind: the cylinder on each link in a closed three-manifold has two
cylindrical ends, and there is such a link that is not empty. -/
theorem closed_pair_has_two_ends :
    (∀ X : TwistedLink, HasTwoEnds X) ∧
      ∃ X : TwistedLink, CompactSpace X.Y ∧ X.link.Nonempty ∧ HasTwoEnds X :=
  ⟨GaugeAnalysis.Excision.exists_ends_over_link,
    WinkModel.winkLink, inferInstance,
    ⟨_, (WinkModel.curve_inter_link.ge (mem_insert _ _)).2⟩,
    GaugeAnalysis.Excision.exists_ends_over_link _⟩

end FarTopology.Excision.CylindricalEndSanity

end
