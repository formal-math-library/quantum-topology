import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralSmoothing
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The class of a symmetric loop with increasing ordinate

By induction on the number of double points, the class of a symmetric loop with increasing
ordinate that winds `w` times round a band is, up to sign, the Chebyshev polynomial `C w` of the
class of the core of the band.

## Main results

* `Canon.MarkedSurface.SymmetricLoop.IsIncreasing.mk_eq`;
* `Canon.MarkedSurface.SymmetricLoop.mk_spiral`: the spiral winding `k` times is `C k` of the core.
-/

noncomputable section

open Set Filter Polynomial
open scoped Manifold ContDiff Topology Real

namespace Canon.MarkedSurface.SymmetricLoop

open ClassicalSkeinAlgebra

variable {S : MarkedSurface} {B : LoopBand S}

lemma hasDerivAt_spiral_y (δ v : ℝ) :
    HasDerivAt (fun v => -δ * Real.cos (π * v)) (δ * π * Real.sin (π * v)) v := by
  have h := (((hasDerivAt_id v).const_mul π).cos).const_mul (-δ)
  exact h.congr_deriv (by simp; ring)

/-- The loop winding `w` times round the band with amplitude `δ`. -/
def spiral (a w : ℤ) (δ : ℝ) (hw : w ≠ 0) (h : δ ≠ 0 ∨ w.natAbs = 1) : SymmetricLoop where
  x v := a + w * v
  y v := -δ * Real.cos (π * v)
  first := a
  last := a + w
  contDiff_x := by fun_prop
  contDiff_y := by fun_prop
  x_neg v := by ring
  x_add_two v := by push_cast; ring
  y_neg v := by rw [mul_neg, Real.cos_neg]
  y_periodic v := by
    simp only
    rw [mul_add, mul_comm π 2, Real.cos_add_two_pi]
  regular v _ := .inl (by simp [hw])
  deriv_zero := by simp [hw]
  deriv_one := by simp [hw]
  crossing v hv m hm := by
    refine ⟨by simp [hw], ?_⟩
    rcases h with h | h
    · rw [(hasDerivAt_spiral_y δ v).deriv]
      exact mul_ne_zero (mul_ne_zero h Real.pi_ne_zero)
        (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hv.1, Real.pi_pos])
          (by nlinarith [hv.2, Real.pi_pos])).ne'
    · have e : (w : ℝ) * v = ((m - a : ℤ) : ℝ) := by push_cast; linarith
      have e1 : |((m - a : ℤ) : ℝ)| < 1 := by
        rw [← e, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, h, abs_of_pos hv.1]
        simpa using hv.2
      rw [← Int.cast_abs] at e1
      rw [Int.abs_lt_one_iff.1 (by exact_mod_cast e1 : |m - a| < 1), Int.cast_zero] at e
      rcases mul_eq_zero.1 e with e | e
      · exact absurd (Int.cast_eq_zero.1 e) hw
      · exact absurd e hv.1.ne'
  separated v hv v' hv' hy m hm := by
    rcases h with h | h
    · have := Real.injOn_cos ⟨by nlinarith [hv.1, Real.pi_pos], by nlinarith [hv.2, Real.pi_pos]⟩
        ⟨by nlinarith [hv'.1, Real.pi_pos], by nlinarith [hv'.2, Real.pi_pos]⟩
        (mul_left_cancel₀ (neg_ne_zero.2 h) hy)
      exact mul_left_cancel₀ Real.pi_ne_zero this
    · have hb : (-1 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 := by
        rcases Int.natAbs_eq w with e | e <;> rw [h] at e <;> subst e <;> push_cast at hm <;>
          rcases hm with hm | hm <;> constructor <;> linarith [hv.1, hv.2, hv'.1, hv'.2]
      have h1 : (-1 : ℤ) ≤ m := by exact_mod_cast hb.1
      have h2 : m ≤ 1 := by exact_mod_cast hb.2
      rcases Int.natAbs_eq w with e | e <;> rw [h] at e <;> subst e <;> push_cast at hm <;>
        rcases hm with hm | hm <;> interval_cases m <;> push_cast at hm <;>
          linarith [hv.1, hv.2, hv'.1, hv'.2]

lemma isIncreasing_spiral {a w : ℤ} {δ : ℝ} (hw : w ≠ 0) (hδ : 0 < δ) :
    (spiral a w δ hw (.inl hδ.ne')).IsIncreasing := fun v hv => by
  show 0 < deriv (fun v => -δ * Real.cos (π * v)) v
  rw [(hasDerivAt_spiral_y δ v).deriv]
  exact mul_pos (mul_pos hδ Real.pi_pos)
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hv.1, Real.pi_pos])
      (by nlinarith [hv.2, Real.pi_pos]))

/-- The core of a band as a symmetric loop. -/
def core : SymmetricLoop := spiral 0 1 0 one_ne_zero (.inr rfl)

lemma exists_slope_zero (P : SymmetricLoop) :
    ∃ v ∈ Ioo (0 : ℝ) 1, 0 < (P.x v - P.first) * deriv P.x 0 := by
  have h := hasDerivAt_iff_tendsto_slope.1 (P.contDiff_x.differentiable (by simp) 0).hasDerivAt
  have hpos : 0 < deriv P.x 0 * deriv P.x 0 := mul_self_pos.2 P.deriv_zero
  have h' := ((h.mul_const (deriv P.x 0)).eventually (lt_mem_nhds hpos)).filter_mono
    (nhdsWithin_mono _ fun v (hv : v ∈ Ioi (0 : ℝ)) => ne_of_gt hv)
  obtain ⟨v, h1, h2⟩ := (h'.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨v, h2, ?_⟩
  rw [slope_def_field, P.x_zero, sub_zero, div_mul_eq_mul_div] at h1
  exact (div_pos_iff_of_pos_right h2.1).1 h1

lemma exists_slope_one (P : SymmetricLoop) :
    ∃ v ∈ Ioo (0 : ℝ) 1, (P.x v - P.last) * deriv P.x 1 < 0 := by
  have h := hasDerivAt_iff_tendsto_slope.1 (P.contDiff_x.differentiable (by simp) 1).hasDerivAt
  have hpos : 0 < deriv P.x 1 * deriv P.x 1 := mul_self_pos.2 P.deriv_one
  have h' := ((h.mul_const (deriv P.x 1)).eventually (lt_mem_nhds hpos)).filter_mono
    (nhdsWithin_mono _ fun v (hv : v ∈ Iio (1 : ℝ)) => ne_of_lt hv)
  obtain ⟨v, h1, h2⟩ := (h'.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  refine ⟨v, h2, ?_⟩
  rw [slope_def_field, P.x_one, div_mul_eq_mul_div, div_pos_iff] at h1
  rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
  · linarith [h2.2]
  · exact h1

/-- A loop without double points stays between two adjacent integers. -/
lemma exists_between {P : SymmetricLoop} (h : P.crossingParams = ∅) :
    ∃ m : ℤ, (∀ v ∈ Ioo (0 : ℝ) 1, (m : ℝ) < P.x v ∧ P.x v < m + 1) ∧
      (m ≤ P.first ∧ P.first ≤ m + 1) ∧ m ≤ P.last ∧ P.last ≤ m + 1 := by
  set m := ⌊P.x (1 / 2)⌋
  suffices hin : ∀ v ∈ Ioo (0 : ℝ) 1, (m : ℝ) < P.x v ∧ P.x v < m + 1 by
    have hends := closure_minimal (t := P.x ⁻¹' Icc (m : ℝ) (m + 1))
      (fun v hv => ⟨(hin v hv).1.le, (hin v hv).2.le⟩)
      (isClosed_Icc.preimage P.contDiff_x.continuous)
    rw [closure_Ioo zero_ne_one] at hends
    have a0 := hends (left_mem_Icc.2 zero_le_one)
    have a1 := hends (right_mem_Icc.2 zero_le_one)
    rw [mem_preimage, mem_Icc, P.x_zero] at a0
    rw [mem_preimage, mem_Icc, P.x_one] at a1
    exact ⟨m, hin, ⟨by exact_mod_cast a0.1, by exact_mod_cast a0.2⟩,
      by exact_mod_cast a1.1, by exact_mod_cast a1.2⟩
  intro v hv
  have hne : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ, P.x u ≠ k := fun u hu k e =>
    eq_empty_iff_forall_notMem.1 h u ⟨hu, k, e⟩
  have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (m : ℝ) < P.x (1 / 2) := lt_of_le_of_ne (Int.floor_le _) (hne _ hmem _).symm
  have h2 := Int.lt_floor_add_one (P.x (1 / 2))
  have hc := (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1)).image
    P.x P.contDiff_x.continuous.continuousOn
  constructor <;> by_contra hcon
  · obtain ⟨u, hu, e⟩ := hc.Icc_subset (mem_image_of_mem _ hv) (mem_image_of_mem _ hmem)
      ⟨not_lt.1 hcon, h1.le⟩
    exact hne u hu m e
  · obtain ⟨u, hu, e⟩ := hc.Icc_subset (mem_image_of_mem _ hmem) (mem_image_of_mem _ hv)
      ⟨h2.le, not_lt.1 hcon⟩
    exact hne u hu (m + 1) (by rw [e]; push_cast; rfl)

/-- An oval in the band is `-2`. -/
lemma mk_oval (B : LoopBand S) (P : SymmetricLoop) {a : ℤ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : ∀ v, P.x v = a + σ / 2 * Real.sin (π * v)) (hy : ∀ v, P.y v = -Real.cos (π * v)) :
    ClassicalSkeinAlgebra.mk (P.diagram B) = -2 := by
  set f : Metric.closedBall (0 : ℂ) 1 → S.carrier := fun z =>
    B.toFun (planePoint (a + z.1.re / 2) z.1.im)
  have hnorm : ∀ z : Metric.closedBall (0 : ℂ) 1, |z.1.re| ≤ 1 := fun z =>
    (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 z.2)
  have hf : Continuous f := B.contMDiff.continuous.comp
    ((show ContDiff ℝ ∞ fun p : ℝ × ℝ => planePoint p.1 p.2 from contDiff_iff_contDiffAt.2 fun _ =>
      contDiffAt_planePoint contDiff_fst.contDiffAt contDiff_snd.contDiffAt).continuous.comp
      (by fun_prop : Continuous fun z : Metric.closedBall (0 : ℂ) 1 =>
        ((a : ℝ) + z.1.re / 2, z.1.im)))
  have hinj : Function.Injective f := fun z w e => by
    obtain ⟨hi, k, hk⟩ := B.toFun_eq_iff.1 e
    have h1 := abs_le.1 (hnorm z)
    have h2 := abs_le.1 (hnorm w)
    have hk1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [← Int.cast_abs] at hk1
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast hk1 : |k| < 1), Int.cast_zero] at hk
    exact Subtype.ext (Complex.ext (by linarith) hi)
  have hemb : Topology.IsEmbedding f := (hf.isClosedEmbedding hinj).isEmbedding
  have himage : (P.diagram B).image = f '' {z | ‖(z : ℂ)‖ = 1} := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨t, -, rfl⟩ := hi
      have hn : ‖(⟨σ * Real.sin (π * (2 * t)), -Real.cos (π * (2 * t))⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, neg_sq]
        rcases hσ with rfl | rfl <;> simp
      refine ⟨⟨_, by simp [Metric.mem_closedBall, hn]⟩, hn, ?_⟩
      show _ = B.toFun (planePoint (P.x (2 * t)) (P.y (2 * t)))
      simp only [f, hx, hy]
      congr 2; ring
    · rintro ⟨⟨z, _⟩, hz : ‖z‖ = 1, rfl⟩
      refine mem_iUnion.2 ⟨(0 : Fin 1), σ * (Complex.arg z + π / 2) / (2 * π), trivial, ?_⟩
      show B.toFun (planePoint (P.x _) (P.y _)) = B.toFun _
      have hz0 : z ≠ 0 := fun h => by simp [h] at hz
      have e : π * (2 * (σ * (Complex.arg z + π / 2) / (2 * π))) =
          σ * (Complex.arg z + π / 2) := by
        field_simp
      simp only [hx, hy, e]
      rw [show z.re = Real.cos (Complex.arg z) by rw [Complex.cos_arg hz0, hz, div_one],
        show z.im = Real.sin (Complex.arg z) by rw [Complex.sin_arg, hz, div_one]]
      rcases hσ with rfl | rfl
      · rw [one_mul, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]; congr 2 <;> ring
      · rw [neg_one_mul, Real.sin_neg, Real.cos_neg, Real.sin_add_pi_div_two,
          Real.cos_add_pi_div_two]
        congr 2 <;> ring
  have hfree : ∀ x, f x ∈ S.freePoints := fun _ => B.mem_freePoints _
  rw [mk_eq_of_isLoopRemoval_zero (D' := CurveDiagram.empty S)
    ⟨f, hemb, himage.ge, ?_, ?_, ?_, ?_⟩, mk_empty_eq_one, mul_one]
  · rintro x ⟨z, -, rfl⟩
    exact mem_freePoints.1 (hfree z)
  · rw [himage, disjoint_image_iff hinj, disjoint_left]
    exact fun z (h : ‖(z : ℂ)‖ < 1) (h' : ‖(z : ℂ)‖ = 1) => h.ne h'
  · rw [show f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked = ∅ from ?_, ncard_empty]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨z, -, rfl⟩, hm⟩
    exact (mem_freePoints.1 (hfree z)).2 hm
  · rw [himage, Set.sdiff_self]
    exact iUnion_eq_empty.2 fun i => Fin.elim0 i

/-- A loop without double points that winds once is the core. -/
lemma mk_of_winding_one (B : LoopBand S) {P : SymmetricLoop} (hP : P.IsIncreasing)
    (h : P.crossingParams = ∅) (hw : (P.last - P.first).natAbs = 1) :
    ClassicalSkeinAlgebra.mk (P.diagram B) = ClassicalSkeinAlgebra.mk (core.diagram B) := by
  set w := P.last - P.first with hwdef
  have hw0 : w ≠ 0 := fun e => by rw [e] at hw; simp at hw
  obtain ⟨m, hm, b0, b1⟩ := exists_between h
  obtain ⟨v, hv, hv0⟩ := P.exists_slope_zero
  obtain ⟨u, hu, hu1⟩ := P.exists_slope_one
  have hlast : P.last = P.first + w := by simp [w]
  have hcase : (w = 1 ∧ P.first = m) ∨ (w = -1 ∧ P.first = m + 1) := by omega
  have halike : Alike P (spiral P.first w 1 hw0 (.inl one_ne_zero)) := by
    have hd : ∀ t, deriv (fun s : ℝ => (P.first : ℝ) + w * s) t = w := fun t => by simp
    refine ⟨rfl, hlast, ?_, ?_, fun t ht k => ?_, fun t ht k hk => ?_⟩
    · show 0 < _ * deriv (fun s : ℝ => (P.first : ℝ) + w * s) 0
      rw [hd]
      rcases hcase with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] <;> push_cast <;>
        rw [e'] at hv0 <;> push_cast at hv0 <;> nlinarith [hm v hv]
    · show 0 < _ * deriv (fun s : ℝ => (P.first : ℝ) + w * s) 1
      rw [hd]
      rw [hlast] at hu1
      rcases hcase with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] <;> push_cast <;>
        rw [e, e'] at hu1 <;> push_cast at hu1 <;> nlinarith [hm u hu]
    · show (_ ↔ ((P.first : ℝ) + w * t < k)) ∧ (_ ↔ ((k : ℝ) < P.first + w * t))
      have hb : (m : ℝ) < P.first + w * t ∧ (P.first : ℝ) + w * t < m + 1 := by
        rcases hcase with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> push_cast <;>
          constructor <;> linarith [ht.1, ht.2]
      have := hm t ht
      rcases le_or_gt k m with hk | hk
      · have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
        constructor <;> constructor <;> intro <;> linarith
      · have hk' : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
        constructor <;> constructor <;> intro <;> linarith
    · exact absurd (⟨ht, k, hk⟩ : t ∈ P.crossingParams) (eq_empty_iff_forall_notMem.1 h t)
  rw [halike.mk_eq B hP (isIncreasing_spiral hw0 one_pos)]
  set L : ℝ → SymmetricLoop := fun s => spiral P.first w (1 - s) hw0 (.inr hw)
  have hfam := mk_eq_of_family B L (by simp only [L, spiral]; fun_prop)
    (by simp only [L, spiral]; fun_prop)
  refine Eq.trans ?_ (hfam.trans ?_)
  · exact mk_eq_of_isIsotopic (.of_image_eq (by
      simp [L, spiral, diagram, CurveDiagram.image, CurveDiagram.component]))
  · refine mk_eq_of_isIsotopic (.of_image_eq ?_)
    have hline : ∀ (a k : ℤ), k.natAbs = 1 → ∀ hk h',
        ((spiral a k 0 hk h').diagram B).image = range fun X => B.toFun (planePoint X 0) := by
      intro a k hk1 hk h'
      ext p
      constructor
      · intro hp
        obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        obtain ⟨t, -, rfl⟩ := hi
        exact ⟨a + k * (2 * t), by simp [diagram, spiral, LoopBand.path]⟩
      · rintro ⟨X, rfl⟩
        refine mem_iUnion.2 ⟨(0 : Fin 1), (X - a) / (2 * k), trivial, ?_⟩
        have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
        simp [diagram, spiral, LoopBand.path]
        congr 2
        field_simp
        ring
    simp only [L, sub_self, core]
    rw [hline _ _ hw, hline _ _ rfl]

/-- A loop without double points that does not wind is `-2`. -/
lemma mk_of_winding_zero (B : LoopBand S) {P : SymmetricLoop} (hP : P.IsIncreasing)
    (h : P.crossingParams = ∅) (hw : P.last = P.first) :
    ClassicalSkeinAlgebra.mk (P.diagram B) = -2 := by
  obtain ⟨m, hm, b0, -⟩ := exists_between h
  obtain ⟨v, hv, hv0⟩ := P.exists_slope_zero
  obtain ⟨u, hu, hu1⟩ := P.exists_slope_one
  rw [hw] at hu1
  obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < σ * (P.x t - P.first) ∧ σ * (P.x t - P.first) < 1 := by
    rcases (show P.first = m ∨ P.first = m + 1 by omega) with e | e
    · exact ⟨1, .inl rfl, fun t ht => by rw [e]; constructor <;> linarith [hm t ht]⟩
    · exact ⟨-1, .inr rfl, fun t ht => by rw [e]; push_cast; constructor <;> linarith [hm t ht]⟩
  have hsin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (π * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1, Real.pi_pos])
      (by nlinarith [ht.2, Real.pi_pos])
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set f : ℝ → ℝ := fun t => P.first + σ / 2 * Real.sin (π * t)
  have hdf : ∀ t, deriv f t = σ / 2 * (π * Real.cos (π * t)) := fun t => by
    refine ((((hasDerivAt_id t).const_mul π).sin.const_mul (σ / 2)).const_add _).deriv.trans ?_
    simp only [id, mul_one]; ring
  have hrange : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < σ * (f t - P.first) ∧ σ * (f t - P.first) < 1 := by
    intro t ht
    have e : σ * (f t - P.first) = Real.sin (π * t) / 2 := by
      simp only [f]
      rcases hσ with rfl | rfl <;> ring
    rw [e]
    exact ⟨by linarith [hsin t ht], by linarith [Real.sin_le_one (π * t)]⟩
  have hno : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ, f t ≠ k := fun t ht k e => by
    obtain ⟨h1, h2⟩ := hrange t ht
    rcases hσ with rfl | rfl <;> rw [e] at h1 h2
    · have l1 : P.first < k := by exact_mod_cast (show (P.first : ℝ) < k by linarith)
      have l2 : k < P.first + 1 := by
        exact_mod_cast (show (k : ℝ) < P.first + 1 by linarith)
      omega
    · have l1 : k < P.first := by exact_mod_cast (show (k : ℝ) < P.first by linarith)
      have l2 : P.first < k + 1 := by
        exact_mod_cast (show (P.first : ℝ) < k + 1 by linarith)
      omega
  have hdy : ∀ t : ℝ, HasDerivAt (fun t => -Real.cos (π * t)) (π * Real.sin (π * t)) t :=
    fun t => by simpa using hasDerivAt_spiral_y 1 t
  obtain ⟨Q, hQ⟩ : ∃ Q : SymmetricLoop, Q.x = f ∧ Q.y = (fun t => -Real.cos (π * t)) ∧
      Q.first = P.first ∧ Q.last = P.first :=
    ⟨{ x := f, y := fun t => -Real.cos (π * t), first := P.first, last := P.first
       contDiff_x := by simp only [f]; fun_prop
       contDiff_y := by fun_prop
       x_neg := fun t => by simp only [f, mul_neg, Real.sin_neg]; ring
       x_add_two := fun t => by simp only [f, mul_add, mul_comm π 2, Real.sin_add_two_pi]; ring
       y_neg := fun t => by rw [mul_neg, Real.cos_neg]
       y_periodic := fun t => by simp only [mul_add, mul_comm π 2, Real.cos_add_two_pi]
       regular := fun t ht => .inr (by
         rw [(hdy t).deriv]
         exact (mul_pos Real.pi_pos (hsin t ht)).ne')
       deriv_zero := by simp [hdf, hσ0, Real.pi_ne_zero]
       deriv_one := by simp [hdf, hσ0, Real.pi_ne_zero]
       crossing := fun t ht k hk => absurd hk (hno t ht k)
       separated := fun t ht t' ht' hy _ _ => mul_left_cancel₀ Real.pi_ne_zero
         (Real.injOn_cos ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
           ⟨by nlinarith [ht'.1, Real.pi_pos], by nlinarith [ht'.2, Real.pi_pos]⟩
           (neg_injective hy)) }, rfl, rfl, rfl, rfl⟩
  obtain ⟨hQx, hQy, hQ1, hQ2⟩ := hQ
  have hQinc : Q.IsIncreasing := fun t ht => by
    rw [hQy, (hdy t).deriv]
    exact mul_pos Real.pi_pos (hsin t ht)
  have halike : Alike P Q := by
    refine ⟨hQ1.symm, hw.trans hQ2.symm, ?_, ?_, fun t ht k => ?_,
      fun t ht k hk => absurd (⟨ht, k, hk⟩ : t ∈ P.crossingParams)
        (eq_empty_iff_forall_notMem.1 h t)⟩
    · rw [hQx, hdf, mul_zero, Real.cos_zero]
      obtain ⟨h1, -⟩ := hside v hv
      rcases hσ with rfl | rfl <;> nlinarith [Real.pi_pos]
    · rw [hQx, hdf, mul_one, Real.cos_pi]
      obtain ⟨h1, -⟩ := hside u hu
      rcases hσ with rfl | rfl <;> nlinarith [Real.pi_pos]
    · rw [hQx]
      obtain ⟨g1, g2⟩ := hrange t ht
      obtain ⟨p1, p2⟩ := hside t ht
      rcases hσ with rfl | rfl
      · rcases le_or_gt k P.first with hk | hk
        · have hk' : (k : ℝ) ≤ P.first := by exact_mod_cast hk
          constructor <;> constructor <;> intro <;> linarith
        · have hk' : (P.first : ℝ) + 1 ≤ k := by exact_mod_cast hk
          constructor <;> constructor <;> intro <;> linarith
      · rcases lt_or_ge k P.first with hk | hk
        · have hk' : (k : ℝ) + 1 ≤ P.first := by exact_mod_cast hk
          constructor <;> constructor <;> intro <;> linarith
        · have hk' : (P.first : ℝ) ≤ k := by exact_mod_cast hk
          constructor <;> constructor <;> intro <;> linarith
  rw [halike.mk_eq B hP hQinc]
  exact mk_oval B Q hσ (fun t => congrFun hQx t) (fun t => congrFun hQy t)

/-- **The class of a symmetric loop with increasing ordinate** is, up to sign, the Chebyshev
polynomial of its winding number in the class of the core. -/
theorem IsIncreasing.mk_eq (B : LoopBand S) {P : SymmetricLoop} (hP : P.IsIncreasing) :
    ClassicalSkeinAlgebra.mk (P.diagram B) =
      (-1) ^ (P.crossingParams.ncard + 1 + (P.last - P.first).natAbs) *
        aeval (ClassicalSkeinAlgebra.mk (core.diagram B)) (Chebyshev.C ℤ (P.last - P.first)) := by
  induction hN : P.crossingParams.ncard using Nat.strong_induction_on generalizing P with
  | _ N ih =>
    rcases (P.crossingParams).eq_empty_or_nonempty with h | ⟨v₀, hv₀, m, hm⟩
    · rw [h, ncard_empty] at hN
      subst hN
      obtain ⟨m, -, b0, b1⟩ := exists_between h
      rcases (show P.last = P.first ∨ (P.last - P.first).natAbs = 1 by omega) with hw | hw
      · rw [mk_of_winding_zero B hP h hw, hw]
        simp [Chebyshev.C_zero, map_ofNat]
        ring
      · rw [mk_of_winding_one B hP h hw, hw]
        rcases Int.natAbs_eq (P.last - P.first) with e | e <;> rw [hw] at e <;>
          simp [e, Chebyshev.C_one, Chebyshev.C_neg] <;> ring
    · obtain ⟨Q, r, hPQ, hQ, hlin⟩ := exists_linear_near hP hv₀ hm
      rw [hPQ.mk_eq B hP hQ, hPQ.first_eq, hPQ.last_eq]
      have hv : v₀ ∈ Q.crossingParams := ⟨hv₀, m, hlin.x_eq⟩
      rw [hPQ.crossingParams_eq] at hN
      obtain ⟨T, Lo, Up, ⟨hT1, hT2, hT, hTc⟩, ⟨hLo1, hLo2, hLo, hLoc⟩,
        ⟨hUp1, hUp2, hUp, hUpc⟩, hres⟩ := exists_resolution B hQ hlin
      have h0 : 0 < v₀ := hv₀.1
      have h1 : 0 < 1 - v₀ := sub_pos.2 hv₀.2
      -- the other double points are those of the halves
      have hcard : Lo.crossingParams.ncard + Up.crossingParams.ncard + 1 = N := by
        have hu : Q.crossingParams \ {v₀} = (fun v => v₀ * v) '' Lo.crossingParams ∪
            (fun v => v₀ + (1 - v₀) * v) '' Up.crossingParams := by
          rw [hLoc, hUpc]
          ext t
          constructor
          · rintro ⟨ht, hne⟩
            obtain ⟨t0, t1⟩ := ht.1
            rcases lt_or_gt_of_ne (show t ≠ v₀ from hne) with hlt | hgt
            · refine .inl ⟨t / v₀, ⟨⟨by positivity, (div_lt_one h0).2 hlt⟩, ?_⟩,
                mul_div_cancel₀ _ h0.ne'⟩
              rwa [mul_div_cancel₀ _ h0.ne']
            · refine .inr ⟨(t - v₀) / (1 - v₀), ⟨⟨div_pos (by linarith) h1,
                (div_lt_one h1).2 (by linarith)⟩, ?_⟩, by field_simp; ring⟩
              rwa [mul_div_cancel₀ _ h1.ne', add_sub_cancel]
          · rintro (⟨t, ⟨ht, htQ⟩, rfl⟩ | ⟨t, ⟨ht, htQ⟩, rfl⟩)
            · exact ⟨htQ, (show v₀ * t < v₀ by nlinarith [ht.2]).ne⟩
            · exact ⟨htQ, (show v₀ < v₀ + (1 - v₀) * t by nlinarith [ht.1]).ne'⟩
        have hdisj : Disjoint ((fun v => v₀ * v) '' Lo.crossingParams)
            ((fun v => v₀ + (1 - v₀) * v) '' Up.crossingParams) := by
          rw [hLoc, hUpc, disjoint_left]
          rintro _ ⟨t, ⟨ht, -⟩, rfl⟩ ⟨t', ⟨ht', -⟩, e⟩
          nlinarith [ht.2, ht'.1]
        rw [← hN, ← ncard_sdiff_singleton_add_one hv Q.finite_crossingParams, hu,
          ncard_union_eq hdisj (Lo.finite_crossingParams.image _)
            (Up.finite_crossingParams.image _),
          ncard_image_of_injective _ (mul_right_injective₀ h0.ne'),
          ncard_image_of_injective (f := fun v => v₀ + (1 - v₀) * v) _
            ((add_right_injective v₀).comp (mul_right_injective₀ h1.ne'))]
      have hTcard : T.crossingParams.ncard + 1 = N := by
        rw [hTc, ncard_sdiff_singleton_add_one hv Q.finite_crossingParams, hN]
      rw [hres, ih _ (by omega) hT rfl, ih _ (by omega) hLo rfl, ih _ (by omega) hUp rfl,
        hT1, hT2, hLo1, hLo2, hUp1, hUp2]
      set K := ClassicalSkeinAlgebra.mk (core.diagram B)
      have hC := congrArg (aeval K) (Chebyshev.C_mul_C ℤ (m - Q.first) (Q.last - m))
      rw [map_mul, map_add, show m - Q.first + (Q.last - m) = Q.last - Q.first by ring,
        show m - Q.first - (Q.last - m) = 2 * m - Q.last - Q.first by ring] at hC
      rw [mul_mul_mul_comm, hC, ← pow_add,
        neg_one_pow_congr (R := ClassicalSkeinAlgebra S)
          (show (Even (T.crossingParams.ncard + 1 + (2 * m - Q.last - Q.first).natAbs) ↔
            Even (N + (Q.last - Q.first).natAbs)) by rw [Nat.even_iff, Nat.even_iff]; omega),
        neg_one_pow_congr (R := ClassicalSkeinAlgebra S)
          (show (Even (Lo.crossingParams.ncard + 1 + (m - Q.first).natAbs +
              (Up.crossingParams.ncard + 1 + (Q.last - m).natAbs)) ↔
            Even (N + 1 + (Q.last - Q.first).natAbs)) by
            rw [Nat.even_iff, Nat.even_iff]; omega)]
      ring

/-- The spiral winding `k` times is `C k` of the core. -/
theorem mk_spiral (B : LoopBand S) {k : ℕ} (hk : k ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ClassicalSkeinAlgebra.mk ((spiral 0 k δ (Int.natCast_ne_zero.2 hk) (.inl hδ.ne')).diagram B) =
      aeval (ClassicalSkeinAlgebra.mk (core.diagram B)) (Chebyshev.C ℤ k) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hN : (spiral 0 k δ (Int.natCast_ne_zero.2 hk) (.inl hδ.ne')).crossingParams.ncard =
      k - 1 := by
    have e : (spiral 0 k δ (Int.natCast_ne_zero.2 hk) (.inl hδ.ne')).crossingParams =
        (fun j : ℕ => (j : ℝ) / k) '' (Finset.Ioo 0 k : Set ℕ) := by
      ext v
      simp only [crossingParams, spiral, mem_ofPred_eq, mem_image, Finset.coe_Ioo, mem_Ioo,
        Int.cast_zero, zero_add, Int.cast_natCast]
      constructor
      · rintro ⟨⟨h0, h1⟩, m, hm⟩
        have m0 : (0 : ℝ) < m := hm ▸ mul_pos hk' h0
        have m1 : (m : ℝ) < k := hm ▸ mul_lt_of_lt_one_right hk' h1
        lift m to ℕ using (by exact_mod_cast m0.le)
        push_cast at m0 m1 hm
        exact ⟨m, ⟨by exact_mod_cast m0, by exact_mod_cast m1⟩, by rw [← hm]; field_simp⟩
      · rintro ⟨j, ⟨j0, j1⟩, rfl⟩
        exact ⟨⟨div_pos (by exact_mod_cast j0) hk', (div_lt_one hk').2 (by exact_mod_cast j1)⟩,
          j, by push_cast; field_simp⟩
    rw [e, ncard_image_of_injective _ fun i j h => by simpa [hk] using h, ncard_coe_finset,
      Nat.card_Ioo]
    rfl
  rw [(isIncreasing_spiral (Int.natCast_ne_zero.2 hk) hδ).mk_eq B, hN]
  have hw : (spiral 0 k δ (Int.natCast_ne_zero.2 hk) (.inl hδ.ne')).last -
      (spiral 0 k δ (Int.natCast_ne_zero.2 hk) (.inl hδ.ne')).first = k := by simp [spiral]
  rw [hw]
  refine (congrArg (· * _) (Even.neg_one_pow (α := ClassicalSkeinAlgebra S) ?_)).trans (one_mul _)
  rw [Nat.even_iff, Int.natAbs_natCast]; omega

end Canon.MarkedSurface.SymmetricLoop

end
