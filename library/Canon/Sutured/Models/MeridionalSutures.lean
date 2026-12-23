/-
The solid torus with two longitudinal sutures is a product, with two meridional ones it is not.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Sutured.Models.SolidTorus

/-!
# Longitudes and meridians as sutures of the solid torus

With two longitudes as its sutures the solid torus `S¹ × D²` is the product of the annulus `R₊`
with an interval.  With two meridians, circles that bound discs, `R₊` is an annulus as well, and so
the solid torus is still homeomorphic to `R₊ × [-1, 1]`; but it is no product, as the core of `R₊`
bounds a disc.

## Main definitions

* `Sutured.SolidTorusExample.meridional`: the solid torus with two meridians as sutures.

## Main results

* `Sutured.SolidTorusExample.isProduct_sutured`: with two longitudes it is a product.
* `Sutured.SolidTorusExample.not_isProduct_meridional`: with two meridians it is not.
* `Sutured.SolidTorusExample.nonempty_meridional_homeomorph`: it is still `R₊ × [-1, 1]`.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold Manifold3

noncomputable section

namespace Sutured.SolidTorusExample

attribute [local instance] finrank_real_complex_fact'

/-- Euclidean space of dimension two. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### The disc as the product of an arc with an interval -/

/-- The upper arc of the unit circle, between the angles `π / 4` and `3 π / 4`. -/
def upperArc : Set E2 := {v | ‖v‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ v 1}

/-- The point over the point `v` of the upper arc at the height `t`; for `t = -1` it is the mirror
image of `v`. -/
def fan (v : E2) (t : ℝ) : E2 := !₂[v 0 * Real.sqrt (2 - t ^ 2), t * v 1]

theorem sq_add_sq_of_mem {v : E2} (hv : v ∈ upperArc) : v 0 ^ 2 + v 1 ^ 2 = 1 := by
  have h := hv.1
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa [Fin.sum_univ_two] using h

theorem inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]

theorem pos_of_mem {v : E2} (hv : v ∈ upperArc) : 0 < v 1 :=
  lt_of_lt_of_le (by positivity) hv.2

theorem sq_le_of_mem {v : E2} (hv : v ∈ upperArc) : v 0 ^ 2 ≤ 1 / 2 := by
  have h := pow_le_pow_left₀ (by positivity) hv.2 2
  rw [inv_sqrt_two_sq] at h
  linarith [sq_add_sq_of_mem hv]

theorem one_sub_norm_fan {v : E2} (hv : v 0 ^ 2 + v 1 ^ 2 = 1) {t : ℝ} (ht : t ^ 2 ≤ 1) :
    1 - ‖fan v t‖ ^ 2 = (1 - 2 * v 0 ^ 2) * (1 - t ^ 2) := by
  have h : Real.sqrt (2 - t ^ 2) ^ 2 = 2 - t ^ 2 := Real.sq_sqrt (by linarith)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [fan, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (-(v 0 ^ 2)) * h - t ^ 2 * hv

theorem norm_fan_le {v : E2} (hv : v ∈ upperArc) {t : ℝ} (ht : t ^ 2 ≤ 1) : ‖fan v t‖ ≤ 1 := by
  have h := one_sub_norm_fan (sq_add_sq_of_mem hv) ht
  have h1 : 0 ≤ (1 - 2 * v 0 ^ 2) * (1 - t ^ 2) :=
    mul_nonneg (by linarith [sq_le_of_mem hv]) (by linarith)
  rw [← sq_le_one_iff₀ (norm_nonneg _)]
  linarith

theorem continuous_fan : Continuous fun q : E2 × ℝ => fan q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem fan_one {v : E2} : fan v 1 = v := by
  ext i
  fin_cases i <;> norm_num [fan]

theorem fan_injective {v v' : E2} (hv : v ∈ upperArc) (hv' : v' ∈ upperArc) {t t' : ℝ}
    (ht : t ^ 2 ≤ 1) (ht' : t' ^ 2 ≤ 1) (h : fan v t = fan v' t') : v = v' ∧ t = t' := by
  have s : Real.sqrt (2 - t ^ 2) ^ 2 = 2 - t ^ 2 := Real.sq_sqrt (by linarith)
  have s' : Real.sqrt (2 - t' ^ 2) ^ 2 = 2 - t' ^ 2 := Real.sq_sqrt (by linarith)
  have h0 : v 0 * Real.sqrt (2 - t ^ 2) = v' 0 * Real.sqrt (2 - t' ^ 2) := by
    simpa [fan] using congrArg (fun w : E2 => w 0) h
  have h1 : t * v 1 = t' * v' 1 := by simpa [fan] using congrArg (fun w : E2 => w 1) h
  have n := sq_add_sq_of_mem hv
  have n' := sq_add_sq_of_mem hv'
  have a := sq_le_of_mem hv
  have a' := sq_le_of_mem hv'
  have e0 : v 0 ^ 2 * (2 - t ^ 2) = v' 0 ^ 2 * (2 - t' ^ 2) := by
    rw [← s, ← s', ← mul_pow, ← mul_pow, h0]
  have e1 : t ^ 2 * (1 - v 0 ^ 2) = t' ^ 2 * (1 - v' 0 ^ 2) := by
    have := congrArg (· ^ 2) h1
    simp only [mul_pow] at this
    linear_combination this - t ^ 2 * n + t' ^ 2 * n'
  have hT : t ^ 2 = t' ^ 2 := by
    have e2 : t' ^ 2 - t ^ 2 = 2 * (v' 0 ^ 2 - v 0 ^ 2) := by linear_combination e0 - e1
    have e3 : (t' ^ 2 - t ^ 2) * (1 - v' 0 ^ 2 - t ^ 2 / 2) = 0 := by
      linear_combination -e1 - t ^ 2 / 2 * e2
    rcases mul_eq_zero.1 e3 with e | e <;> linarith
  have hA : v 0 ^ 2 = v' 0 ^ 2 := by
    rw [hT] at e0
    exact mul_right_cancel₀ (by linarith : (2 - t' ^ 2 : ℝ) ≠ 0) e0
  have hv1 : v 1 = v' 1 := by
    have : v 1 ^ 2 = v' 1 ^ 2 := by linarith
    exact (pow_left_inj₀ (pos_of_mem hv).le (pos_of_mem hv').le two_ne_zero).1 this
  have hv0 : v 0 = v' 0 := by
    rw [hT] at h0
    exact mul_right_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne' h0
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    exacts [hv0, hv1]
  · rw [hv1] at h1
    exact mul_right_cancel₀ (pos_of_mem hv').ne' h1

/-- Every point of the open disc lies over a point of the upper arc. -/
theorem exists_fan_eq {w : E2} (hw : ‖w‖ < 1) :
    ∃ v ∈ upperArc, ∃ t ∈ Icc (-1 : ℝ) 1, fan v t = w := by
  have hn : w 0 ^ 2 + w 1 ^ 2 < 1 := by
    have h := pow_lt_one₀ (norm_nonneg w) hw two_ne_zero
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_two] using h
  have hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ 1 - w 0 ^ 2 / (2 - t ^ 2) := fun t ht => by
    have h : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 (abs_le.2 ht)
    rw [sub_nonneg, div_le_one (by linarith)]
    nlinarith [sq_nonneg (w 1)]
  have hne : ∀ t ∈ Icc (-1 : ℝ) 1, (2 - t ^ 2 : ℝ) ≠ 0 := fun t ht => by
    have h : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 (abs_le.2 ht)
    linarith
  let F : ℝ → ℝ := fun t => t * Real.sqrt (1 - w 0 ^ 2 / (2 - t ^ 2))
  have hF : ContinuousOn F (Icc (-1) 1) :=
    continuousOn_id.mul (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.div (by fun_prop) hne)))
  have hend : |w 1| ≤ Real.sqrt (1 - w 0 ^ 2) := Real.abs_le_sqrt (by linarith)
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc (by norm_num) hF (show w 1 ∈ Icc (F (-1)) (F 1) by
    have e : (2 - (1 : ℝ)) = 1 := by norm_num
    simp only [F, neg_sq, one_pow, e, div_one, one_mul, neg_mul]
    exact abs_le.1 hend)
  set r := Real.sqrt (2 - t ^ 2) with hr
  have ht2 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 (abs_le.2 ht)
  have hrr : r ^ 2 = 2 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  let v : E2 := !₂[w 0 / r, Real.sqrt (1 - w 0 ^ 2 / (2 - t ^ 2))]
  have hv0 : v 0 = w 0 / r := rfl
  have hv1 : v 1 = Real.sqrt (1 - w 0 ^ 2 / (2 - t ^ 2)) := rfl
  have hv : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    rw [hv0, hv1, Real.sq_sqrt (hpos t ht), div_pow, hrr]
    ring
  have hfan : fan v t = w := by
    ext i
    fin_cases i
    · show w 0 / r * r = w 0
      exact div_mul_cancel₀ _ hr0
    · exact hFt
  refine ⟨v, ⟨?_, ?_⟩, t, ht, hfan⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [Fin.sum_univ_two] using hv
  · have h := one_sub_norm_fan hv ht2
    have h1 : 0 < 1 - ‖w‖ ^ 2 := sub_pos.2 (pow_lt_one₀ (norm_nonneg w) hw two_ne_zero)
    rw [hfan] at h
    have h2 : 0 < 1 - 2 * v 0 ^ 2 := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by linarith : (0 : ℝ) ≤ 1 - t ^ 2)
      linarith
    have h3 : (Real.sqrt 2)⁻¹ ^ 2 ≤ v 1 ^ 2 := by rw [inv_sqrt_two_sq]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) two_ne_zero).1 h3

theorem isClosed_upperArc : IsClosed upperArc :=
  (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous)

instance : CompactSpace upperArc :=
  isCompact_iff_compactSpace.1 ((isCompact_sphere (0 : E2) 1).of_isClosed_subset isClosed_upperArc
    fun _ h => mem_sphere_zero_iff_norm.2 h.1)

/-- The closed disc is the product of the upper arc with an interval. -/
def fanMap (q : upperArc × Icc (-1 : ℝ) 1) : ClosedBall 2 :=
  ClosedBall.mk (fan q.1 q.2)
    (norm_fan_le q.1.2 ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 q.2.2)))

theorem continuous_fanMap : Continuous fanMap :=
  (continuous_fan.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem bijective_fanMap : Function.Bijective fanMap := by
  have hsq : ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ^ 2 ≤ 1 := fun t =>
    (sq_le_one_iff_abs_le_one _).2 (abs_le.2 t.2)
  refine ⟨fun q q' h => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2⟩ := fan_injective q.1.2 q'.1.2 (hsq _) (hsq _) (congrArg ClosedBall.val h)
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · have hK : IsClosed ((fun q : E2 × ℝ => fan q.1 q.2) '' upperArc ×ˢ Icc (-1) 1) :=
      (((isCompact_iff_compactSpace.2 inferInstance).prod isCompact_Icc).image
        continuous_fan).isClosed
    have hball : Metric.closedBall (0 : E2) 1 ⊆
        (fun q : E2 × ℝ => fan q.1 q.2) '' upperArc ×ˢ Icc (-1) 1 := by
      rw [← closure_ball _ one_ne_zero]
      refine hK.closure_subset_iff.2 fun w hw => ?_
      obtain ⟨v, hv, t, ht, h⟩ := exists_fan_eq (mem_ball_zero_iff.1 hw)
      exact ⟨(v, t), ⟨hv, ht⟩, h⟩
    obtain ⟨⟨v, t⟩, ⟨hv, ht⟩, h⟩ := hball (mem_closedBall_zero_iff.2 x.norm_val_le)
    exact ⟨(⟨v, hv⟩, ⟨t, ht⟩), ClosedBall.ext h⟩

/-- The closed disc is the product of the upper arc with an interval. -/
def fanHomeomorph : upperArc × Icc (-1 : ℝ) 1 ≃ₜ ClosedBall 2 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fanMap bijective_fanMap)
    continuous_fanMap

theorem isPreconnected_upperArc : IsPreconnected upperArc := by
  have h : upperArc = (fun a : ℝ => (!₂[a, Real.sqrt (1 - a ^ 2)] : E2)) ''
      Icc (-(Real.sqrt 2)⁻¹) (Real.sqrt 2)⁻¹ := by
    ext v
    constructor
    · intro hv
      refine ⟨v 0, abs_le.1 (abs_le_of_sq_le_sq ?_ (by positivity)), ?_⟩
      · rw [inv_sqrt_two_sq]; exact sq_le_of_mem hv
      · ext i
        fin_cases i
        · rfl
        · show Real.sqrt (1 - v 0 ^ 2) = v 1
          rw [← sq_add_sq_of_mem hv, add_sub_cancel_left, Real.sqrt_sq (pos_of_mem hv).le]
    · rintro ⟨a, ha, rfl⟩
      have h2 : a ^ 2 ≤ 1 / 2 := by
        rw [← inv_sqrt_two_sq]; exact sq_le_sq' ha.1 ha.2
      have h3 : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
      refine ⟨?_, ?_⟩
      · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
        simp [Fin.sum_univ_two, h3]
      · show (Real.sqrt 2)⁻¹ ≤ Real.sqrt (1 - a ^ 2)
        refine (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) two_ne_zero).1 ?_
        rw [inv_sqrt_two_sq, h3]; linarith
  rw [h]
  refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-! ### Two longitudes -/

/-- The part `R₊` with two longitudes as sutures is an annulus. -/
def annulusHomeomorph : strip 1 ≃ₜ Circle × upperArc where
  toFun p := (SolidTorus.angle p.1, ⟨(SolidTorus.disc p.1).val, p.2.1, by simpa using p.2.2⟩)
  invFun q := ⟨SolidTorus.mk q.1 (ClosedBall.mk q.2 q.2.2.1.le), q.2.2.1, by simpa using q.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (SolidTorus.contMDiff_angle.continuous.comp continuous_subtype_val).prodMk
    ((contMDiff_discVal.continuous.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (SolidTorus.ofProd.continuous.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _

/-- The solid torus as the product of `R₊` with an interval. -/
def stripProduct : strip 1 × Icc (-1 : ℝ) 1 ≃ₜ SolidTorus :=
  ((annulusHomeomorph.prodCongr (Homeomorph.refl _)).trans (Homeomorph.prodAssoc _ _ _)).trans
    (((Homeomorph.refl Circle).prodCongr fanHomeomorph).trans SolidTorus.ofProd.toHomeomorph)

theorem angle_stripProduct (q : strip 1 × Icc (-1 : ℝ) 1) :
    SolidTorus.angle (stripProduct q) = SolidTorus.angle q.1.1 := rfl

theorem disc_stripProduct (q : strip 1 × Icc (-1 : ℝ) 1) :
    (SolidTorus.disc (stripProduct q)).val = fan (SolidTorus.disc q.1.1).val q.2 := rfl

theorem abs_height_le {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : |t * scale t| ≤ (Real.sqrt 2)⁻¹ := by
  rw [abs_le, ← height_neg_one, ← height_one]
  exact ⟨strictMono_height.monotone ht.1, strictMono_height.monotone ht.2⟩

theorem mem_annuli_sutured_iff (p : SolidTorus) : p ∈ sutured.annuli ↔
    ‖(SolidTorus.disc p).val‖ = 1 ∧ |(SolidTorus.disc p).val 1| ≤ (Real.sqrt 2)⁻¹ := by
  constructor
  · intro h
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    exact ⟨norm_sidePoint i q.2, abs_height_le hq⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨i, q, hq, rfl⟩ := exists_band_eq h1 h2
    exact mem_iUnion.2 ⟨i, q, hq, rfl⟩

/-- The points of the disc over the ends of the upper arc. -/
theorem fan_mem_side_iff {v : E2} (hv : v ∈ upperArc) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (‖fan v t‖ = 1 ∧ |fan v t 1| ≤ (Real.sqrt 2)⁻¹) ↔ v 1 = (Real.sqrt 2)⁻¹ := by
  have ht2 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 (abs_le.2 ht)
  have h := one_sub_norm_fan (sq_add_sq_of_mem hv) ht2
  have e : fan v t 1 = t * v 1 := rfl
  have hs := sq_add_sq_of_mem hv
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, one_pow, sub_self, eq_comm, mul_eq_zero] at h
    rcases h with h | h
    · have : v 1 ^ 2 = (Real.sqrt 2)⁻¹ ^ 2 := by rw [inv_sqrt_two_sq]; linarith
      exact (pow_left_inj₀ (pos_of_mem hv).le (by positivity) two_ne_zero).1 this
    · have h3 : |t| = 1 :=
        (pow_eq_one_iff_of_nonneg (abs_nonneg t) two_ne_zero).1 (by rw [sq_abs]; linarith)
      rw [e, abs_mul, h3, one_mul, abs_of_pos (pos_of_mem hv)] at h2
      exact le_antisymm h2 hv.2
  · intro h1
    refine ⟨?_, ?_⟩
    · have : v 0 ^ 2 = 1 / 2 := by rw [h1, inv_sqrt_two_sq] at hs; linarith
      rw [this] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
    · rw [e, h1, abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt 2)⁻¹)]
      exact mul_le_of_le_one_left (by positivity) (abs_le.2 ht)

/-- The points of the disc at the height `-1` make up the lower arc. -/
theorem fan_mem_lower_iff {v : E2} (hv : v ∈ upperArc) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (‖fan v t‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ -1 * fan v t 1) ↔ t = -1 := by
  have h := one_sub_norm_fan (sq_add_sq_of_mem hv) ((sq_le_one_iff_abs_le_one t).2 (abs_le.2 ht))
  have e : fan v t 1 = t * v 1 := rfl
  have hs : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h3 : |fan v t 1| ≤ (Real.sqrt 2)⁻¹
    · rw [e, (fan_mem_side_iff hv ht).1 ⟨h1, h3⟩] at h2
      exact le_antisymm (by nlinarith) ht.1
    · rw [h1, one_pow, sub_self, eq_comm, mul_eq_zero] at h
      rcases h with h | h
      · refine absurd ((fan_mem_side_iff hv ht).2 ?_).2 h3
        have : v 1 ^ 2 = (Real.sqrt 2)⁻¹ ^ 2 := by
          rw [inv_sqrt_two_sq]; linarith [sq_add_sq_of_mem hv]
        exact (pow_left_inj₀ (pos_of_mem hv).le hs.le two_ne_zero).1 this
      · rcases mul_self_eq_one_iff.1 (by rw [← sq]; linarith : t * t = 1) with h | h
        · rw [e, h] at h2
          linarith [pos_of_mem hv]
        · exact h
  · rintro rfl
    norm_num at h
    exact ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith),
      by rw [e]; linarith [hv.2]⟩

theorem isPreconnected_strip : IsPreconnected (strip 1) := by
  have : PreconnectedSpace upperArc :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_upperArc
  exact isPreconnected_iff_preconnectedSpace.2 (annulusHomeomorph.symm.surjective.denseRange
    |>.preconnectedSpace annulusHomeomorph.symm.continuous)

/-- With two longitudes as sutures the solid torus is the product over an annulus. -/
theorem isProduct_sutured : sutured.IsProduct := by
  have hmem : ∀ q : strip 1 × Icc (-1 : ℝ) 1, (SolidTorus.disc q.1.1).val ∈ upperArc := fun q =>
    (annulusHomeomorph q.1).2.2
  have hann : ∀ q : strip 1 × Icc (-1 : ℝ) 1, stripProduct q ∈ sutured.annuli ↔
      (q.1 : SolidTorus) ∈ sutured.annuli := fun q => by
    rw [mem_annuli_sutured_iff, mem_annuli_sutured_iff, disc_stripProduct,
      fan_mem_side_iff (hmem q) q.2.2, ← fan_mem_side_iff (hmem q) (t := 1) (by norm_num), fan_one]
  refine ⟨rfl, fun x hx => ?_, stripProduct, fun x => SolidTorus.ext rfl (ClosedBall.ext fan_one),
    ?_, ?_⟩
  · have h1 : band 0 (1, 1) ∈ strip 1 := (band_mem_strip_one 0 (1, 1)).2 le_rfl
    rw [show sutured.rPlus = strip 1 from rfl, isPreconnected_strip.connectedComponentIn hx]
    exact ⟨_, h1, mem_iUnion.2 ⟨(0 : Fin 2), (1, 1), by norm_num, rfl⟩⟩
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (fan_mem_lower_iff (hmem q) q.2.2).2 hq
    · intro hy
      obtain ⟨q, rfl⟩ := stripProduct.surjective y
      exact ⟨q, (fan_mem_lower_iff (hmem q) q.2.2).1 hy, rfl⟩
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hann q).2 hq
    · intro hy
      obtain ⟨q, rfl⟩ := stripProduct.surjective y
      exact ⟨q, (hann q).1 hy, rfl⟩

/-! ### Two meridians -/

/-- The angle at the height `t` on a side of the circle. -/
def sideAngle (i : Fin 2) (t : ℝ) : Circle :=
  ⟨⟨side i * scale t, t * scale t⟩, by
    have h := norm_sidePoint i t
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    simpa [sidePoint, Fin.sum_univ_two] using h⟩

theorem contMDiff_sideAngle (i : Fin 2) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (sideAngle i) := by
  have h : ContDiff ℝ ∞ scale :=
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by simp only [id]; positivity).inv
      fun t => by simp only [id]; positivity
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (⟨side i * scale t, t * scale t⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.mul h).prodMk (contDiff_id.mul h))
  exact h1.contMDiff.codRestrict_sphere (n := 1) fun t => (sideAngle i t).2

/-- The point of the boundary circle of the disc at the parameter `z`. -/
def rim (i : Fin 2) (z : Circle) : E2 := !₂[(z : ℂ).re, -(side i * (z : ℂ).im)]

theorem norm_rim (i : Fin 2) (z : Circle) : ‖rim i z‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [rim, Fin.sum_univ_two, mul_pow, side_sq, re_sq_add_im_sq]

theorem contMDiff_rim (i : Fin 2) : ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (rim i) := by
  have h : ContDiff ℝ ∞ fun z : ℂ => (!₂[z.re, -(side i * z.im)] : E2) := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact Complex.reCLM.contDiff
    · exact (contDiff_const.mul Complex.imCLM.contDiff).neg
  exact h.comp_contMDiff (contMDiff_coe_sphere (n := 1) (E := ℂ))

/-- The parametrisation of an annulus around a meridian. -/
def wall (i : Fin 2) (q : Circle × ℝ) : SolidTorus :=
  SolidTorus.mk (sideAngle i q.2) (ClosedBall.mk (rim i q.1) (norm_rim i q.1).le)

theorem contMDiff_wall (i : Fin 2) : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (wall i) :=
  SolidTorus.contMDiff_mk ((contMDiff_sideAngle i).comp contMDiff_snd)
    (ClosedBall.contMDiff_mk ((contMDiff_rim i).comp contMDiff_fst) fun q => (norm_rim i q.1).le)

theorem side_ne_zero (i : Fin 2) : side i ≠ 0 := fun h => by simpa [h] using side_sq i

theorem isEmbedding_wall (i : Fin 2) : Topology.IsEmbedding (wall i) := by
  let D : Set SolidTorus := {p | (SolidTorus.angle p : ℂ).re ≠ 0}
  have hmem : ∀ q, wall i q ∈ D := fun q =>
    mul_ne_zero (side_ne_zero i) (scale_pos q.2).ne'
  let g : D → ℂ × ℝ := fun p =>
    (Complex.equivRealProdCLM.symm ((SolidTorus.disc p.1).val 0,
        -(side i * (SolidTorus.disc p.1).val 1)),
      side i * ((SolidTorus.angle p.1 : ℂ).im / (SolidTorus.angle p.1 : ℂ).re))
  have hg : Continuous g := by
    have hc : ∀ j, Continuous fun p : D => (SolidTorus.disc p.1).val j := fun j =>
      (EuclideanSpace.proj j : E2 →L[ℝ] ℝ).continuous.comp
        (contMDiff_discVal.continuous.comp continuous_subtype_val)
    have ha : Continuous fun p : D => (SolidTorus.angle p.1 : ℂ) :=
      contMDiff_angleCoe.continuous.comp continuous_subtype_val
    exact (Complex.equivRealProdCLM.symm.continuous.comp
        ((hc 0).prodMk (continuous_const.mul (hc 1)).neg)).prodMk
      (continuous_const.mul ((Complex.continuous_im.comp ha).div
        (Complex.continuous_re.comp ha) fun p => p.2))
  have hcr : Continuous (Set.codRestrict (wall i) D hmem) :=
    (contMDiff_wall i).continuous.subtype_mk _
  have hcoe : Topology.IsEmbedding ((↑) : Circle → ℂ) := Topology.IsEmbedding.subtypeVal
  have hgw : g ∘ Set.codRestrict (wall i) D hmem = Prod.map ((↑) : Circle → ℂ) id := by
    funext q
    refine Prod.ext (Complex.ext rfl ?_) ?_
    · show -(side i * -(side i * (q.1 : ℂ).im)) = (q.1 : ℂ).im
      linear_combination (q.1 : ℂ).im * side_sq i
    · show side i * (q.2 * scale q.2 / (side i * scale q.2)) = q.2
      have := (scale_pos q.2).ne'
      have := side_ne_zero i
      field_simp
  refine Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.of_comp hcr hg ?_)
  rw [hgw]
  exact hcoe.prodMap Topology.IsEmbedding.id

/-- The part of the boundary torus at the upper (`σ = 1`) or lower (`σ = -1`) angles. -/
def face (σ : ℝ) : Set SolidTorus :=
  {p | ‖(SolidTorus.disc p).val‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ σ * (SolidTorus.angle p : ℂ).im}

theorem isClosed_face (σ : ℝ) : IsClosed (face σ) :=
  (isClosed_eq contMDiff_discVal.continuous.norm continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul
      (Complex.continuous_im.comp contMDiff_angleCoe.continuous)))

theorem wall_mem_face_iff (i : Fin 2) (q : Circle × ℝ) (σ : ℝ) :
    wall i q ∈ face σ ↔ (Real.sqrt 2)⁻¹ ≤ σ * (q.2 * scale q.2) :=
  and_iff_right (norm_rim i q.1)

theorem wall_mem_face_one (i : Fin 2) (q : Circle × ℝ) : wall i q ∈ face 1 ↔ 1 ≤ q.2 := by
  rw [wall_mem_face_iff, one_mul, ← height_one]
  exact strictMono_height.le_iff_le

theorem wall_mem_face_neg (i : Fin 2) (q : Circle × ℝ) : wall i q ∈ face (-1) ↔ q.2 ≤ -1 := by
  rw [wall_mem_face_iff, neg_one_mul, le_neg, ← height_neg_one]
  exact strictMono_height.le_iff_le

theorem exists_wall_eq {p : SolidTorus} (hp : ‖(SolidTorus.disc p).val‖ = 1)
    (h : |(SolidTorus.angle p : ℂ).im| ≤ (Real.sqrt 2)⁻¹) :
    ∃ i q, q.2 ∈ Icc (-1 : ℝ) 1 ∧ wall i q = p := by
  set a := (SolidTorus.angle p : ℂ)
  have ha : ‖(!₂[a.re, a.im] : E2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_two, a, re_sq_add_im_sq]
  obtain ⟨i, q, hq, he⟩ := exists_band_eq (p := SolidTorus.mk 1 (ClosedBall.mk _ ha.le)) ha h
  have hs : sidePoint i q.2 = !₂[a.re, a.im] :=
    congrArg (fun p => (SolidTorus.disc p).val) he
  have hd : (SolidTorus.disc p).val 0 ^ 2 + (SolidTorus.disc p).val 1 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hp
    simpa [Fin.sum_univ_two] using hp
  let z : Circle := ⟨⟨(SolidTorus.disc p).val 0, -(side i * (SolidTorus.disc p).val 1)⟩,
    mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one, neg_sq, mul_pow, side_sq, one_mul]
      exact hd)⟩
  refine ⟨i, (z, q.2), hq, SolidTorus.ext (Circle.ext (Complex.ext ?_ ?_)) (ClosedBall.ext ?_)⟩
  · exact congrArg (fun w : E2 => w 0) hs
  · exact congrArg (fun w : E2 => w 1) hs
  · ext j
    fin_cases j
    · rfl
    · show -(side i * -(side i * (SolidTorus.disc p).val 1)) = (SolidTorus.disc p).val 1
      linear_combination (SolidTorus.disc p).val 1 * side_sq i

/-- The point of an annulus in `ℝ³`. -/
theorem immersion_wall (i : Fin 2) (q : Circle × ℝ) :
    immersion (wall i q) = !₂[(2 + (q.1 : ℂ).re) * (side i * scale q.2),
      (2 + (q.1 : ℂ).re) * (q.2 * scale q.2), -(side i * (q.1 : ℂ).im)] := rfl

/-- The velocity across an annulus, in `ℝ³`. -/
theorem derivEquiv_wall_across (i : Fin 2) (z : Circle) (t : ℝ) :
    derivEquiv (wall i (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => wall i (z, s)) t (1 : ℝ)) =
      ((2 + (z : ℂ).re) * scale t ^ 3) • !₂[-(side i * t), 1, 0] := by
  refine derivEquiv_velocity (c := fun s => wall i (z, s))
    (((contMDiff_wall i).comp (contMDiff_const.prodMk contMDiff_id)) t |>.mdifferentiableAt
      (by simp)) (hasDerivAt_coords fun j => ?_)
  have h := hasDerivAt_scale t
  simp only [Function.comp_apply, immersion_wall]
  fin_cases j
  · simp
    refine ((h.const_mul (side i)).const_mul (2 + (z : ℂ).re)).congr_deriv ?_
    ring
  · simp
    refine (((hasDerivAt_id t).mul h).const_mul (2 + (z : ℂ).re)).congr_deriv ?_
    simp only [id_eq, one_mul]
    linear_combination (-(2 + (z : ℂ).re) * scale t) * scale_sq t
  · simpa using hasDerivAt_const t (-(side i * (z : ℂ).im))

/-- The velocity along an annulus, in `ℝ³`. -/
theorem derivEquiv_wall_along (i : Fin 2) (z : Circle) (t : ℝ) :
    derivEquiv (wall i (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => wall i (z * Circle.exp s, t)) 0 (1 : ℝ)) =
      !₂[-(z : ℂ).im * (side i * scale t), -(z : ℂ).im * (t * scale t),
        -(side i * (z : ℂ).re)] := by
  have key := derivEquiv_velocity (c := fun s => wall i (z * Circle.exp s, t)) (s₀ := 0)
    (w := !₂[-(z : ℂ).im * (side i * scale t), -(z : ℂ).im * (t * scale t),
        -(side i * (z : ℂ).re)])
    ((((contMDiff_wall i).comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
        contMDiff_const)) 0).mdifferentiableAt (by simp)) (hasDerivAt_coords fun j => ?_)
  · simp only [Circle.exp_zero, mul_one] at key
    exact key
  have hc : HasDerivAt (fun s : ℝ => Real.cos s) 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt (fun s : ℝ => Real.sin s) 1 0 := by simpa using Real.hasDerivAt_sin 0
  simp only [Function.comp_apply, immersion_wall]
  fin_cases j <;> simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im]
  · refine ((((hc.const_mul (z : ℂ).re).sub (hs.const_mul (z : ℂ).im)).const_add 2).mul_const
      _).congr_deriv ?_
    ring
  · refine ((((hc.const_mul (z : ℂ).re).sub (hs.const_mul (z : ℂ).im)).const_add 2).mul_const
      _).congr_deriv ?_
    ring
  · refine (((hs.const_mul (z : ℂ).re).add (hc.const_mul (z : ℂ).im)).const_mul
      (side i)).neg.congr_deriv ?_
    ring

/-- The frame of an annulus is positive. -/
theorem positive_wall (i : Fin 2) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (wall i (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (wall i (z, t)) ν) :
    IsPositiveFrame orientation (wall i (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => wall i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => wall i (z, s)) t (1 : ℝ)] := by
  refine isPositiveFrame_of_det_pos ?_
  have hN := (isOutwardPointing_iff (p := wall i (z, t)) (norm_rim i z) ν).1 hν
  set u := derivEquiv (wall i (z, t)) ν with hu
  replace hN : 0 < (z : ℂ).re * (side i * scale t * u 0 + t * scale t * u 1) +
    -(side i * (z : ℂ).im) * u 2 := hN
  have hvw : (fun j => derivEquiv (wall i (z, t))
      (![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => wall i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => wall i (z, s)) t (1 : ℝ)] j)) =
      ![u, !₂[-(z : ℂ).im * (side i * scale t), -(z : ℂ).im * (t * scale t),
          -(side i * (z : ℂ).re)],
        ((2 + (z : ℂ).re) * scale t ^ 3) • !₂[-(side i * t), 1, 0]] := by
    funext j
    fin_cases j
    exacts [hu.symm, derivEquiv_wall_along i z t, derivEquiv_wall_across i z t]
  rw [hvw, SingularInstanton.det_basisFun_three]
  simp
  have hpos : 0 < (2 + (z : ℂ).re) * scale t ^ 2 := by
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))).1
    exact mul_pos (by linarith) (pow_pos (scale_pos t) 2)
  rw [← sub_pos]
  refine lt_of_lt_of_eq (mul_pos hpos hN) ?_
  linear_combination
    (-((2 + (z : ℂ).re) * scale t ^ 3 * t * (z : ℂ).re * u 1)) * side_sq i +
      ((2 + (z : ℂ).re) * scale t ^ 2 * side i * (z : ℂ).im * u 2) * scale_sq t

/-- The solid torus with the meridians over `±1` as sutures. -/
def meridional : SuturedManifold orientation where
  numAnnuli := 2
  collar i := ⟨wall i, contMDiff_wall i⟩
  collar_isEmbedding := isEmbedding_wall
  collar_subset i := by
    rintro _ ⟨q, rfl⟩
    rw [SolidTorus.boundary_eq]
    exact norm_rim i q.1
  collar_disjoint i j hij := by
    show Disjoint (range (wall i)) (range (wall j))
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', he⟩
    have h : side j * scale q'.2 = side i * scale q.2 :=
      congrArg (fun p => (SolidTorus.angle p : ℂ).re) he
    have h1 := scale_pos q.2
    have h2 := scale_pos q'.2
    fin_cases i <;> fin_cases j <;> simp_all [side] <;> linarith
  tori := ∅
  rPlus := face 1
  rMinus := face (-1)
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_face _
  isClosed_rMinus := isClosed_face _
  disjoint_rPlus_rMinus := by
    rw [disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    linarith
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [SolidTorus.boundary_eq]
    ext x
    constructor
    · intro hx
      by_cases h1 : x ∈ face 1
      · exact Or.inl (Or.inl (Or.inl h1))
      by_cases h2 : x ∈ face (-1)
      · exact Or.inl (Or.inl (Or.inr h2))
      have h : |(SolidTorus.angle x : ℂ).im| ≤ (Real.sqrt 2)⁻¹ := by
        rw [abs_le]
        constructor <;> by_contra hc
        · exact h2 ⟨hx, by linarith⟩
        · exact h1 ⟨hx, by linarith⟩
      obtain ⟨i, q, -, rfl⟩ := exists_wall_eq hx h
      rw [wall_mem_face_one, not_le] at h1
      rw [wall_mem_face_neg, not_le] at h2
      exact Or.inr (mem_iUnion.2 ⟨i, q, ⟨h2, h1⟩, rfl⟩)
    · rintro (((h | h) | h) | h)
      exacts [h.1, h.1, h.elim, by
        obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 h
        exact norm_rim i q.1]
  mem_rPlus_iff := wall_mem_face_one
  mem_rMinus_iff := wall_mem_face_neg
  positive := positive_wall

/-- The unit circle of the plane as the circle. -/
def circleHomeomorph : {v : E2 | ‖v‖ = 1} ≃ₜ Circle where
  toFun v := ⟨Complex.equivRealProdCLM.symm (v.1 0, v.1 1), mem_sphere_zero_iff_norm.2 (by
    have h := v.2
    rw [mem_ofPred, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    simpa [Fin.sum_univ_two] using h)⟩
  invFun z := ⟨!₂[(z : ℂ).re, (z : ℂ).im], by
    rw [mem_ofPred, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_two, re_sq_add_im_sq]⟩
  left_inv v := by
    refine Subtype.ext ?_
    ext j
    fin_cases j <;> rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp ?_) _
    have h : ∀ j, Continuous fun v : {v : E2 | ‖v‖ = 1} => v.1 j := fun j =>
      (EuclideanSpace.proj j : E2 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
    exact (h 0).prodMk (h 1)
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have h : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
    fin_cases i
    exacts [Complex.continuous_re.comp h, Complex.continuous_im.comp h]

/-- The part `R₊` with two meridians as sutures is an annulus too. -/
def meridionalAnnulus : face 1 ≃ₜ Circle × upperArc where
  toFun p := (circleHomeomorph ⟨(SolidTorus.disc p.1).val, p.2.1⟩,
    ⟨circleHomeomorph.symm (SolidTorus.angle p.1), (circleHomeomorph.symm _).2, by
      have h := p.2.2
      rwa [one_mul] at h⟩)
  invFun q := ⟨SolidTorus.mk (circleHomeomorph ⟨q.2, q.2.2.1⟩)
    (ClosedBall.mk (circleHomeomorph.symm q.1) (circleHomeomorph.symm q.1).2.le),
    (circleHomeomorph.symm q.1).2, by
      rw [one_mul]
      exact q.2.2.2⟩
  left_inv p := by
    have h := congrArg Subtype.val
      (circleHomeomorph.symm_apply_apply ⟨(SolidTorus.disc p.1).val, p.2.1⟩)
    exact Subtype.ext (SolidTorus.ext rfl (ClosedBall.ext h))
  right_inv q := by
    have h := congrArg Subtype.val (circleHomeomorph.symm_apply_apply ⟨q.2.1, q.2.2.1⟩)
    exact Prod.ext rfl (Subtype.ext h)
  continuous_toFun := by
    refine Continuous.prodMk (circleHomeomorph.continuous.comp
      ((contMDiff_discVal.continuous.comp continuous_subtype_val).subtype_mk _)) ?_
    exact (continuous_subtype_val.comp (circleHomeomorph.symm.continuous.comp
      (SolidTorus.contMDiff_angle.continuous.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (SolidTorus.ofProd.continuous.comp (Continuous.prodMk
      (circleHomeomorph.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)) ?_)) _
    exact (continuous_subtype_val.comp
      (circleHomeomorph.symm.continuous.comp continuous_fst)).subtype_mk _

/-- With two meridians as sutures the solid torus is homeomorphic to `R₊ × [-1, 1]`. -/
theorem nonempty_meridional_homeomorph :
    Nonempty (meridional.rPlus × Icc (-1 : ℝ) 1 ≃ₜ SolidTorus) :=
  ⟨((meridionalAnnulus.trans annulusHomeomorph.symm).prodCongr (Homeomorph.refl _)).trans
    stripProduct⟩

/-- Every component of its part `R₊` meets an annulus. -/
theorem meridional_meets_annuli {x : SolidTorus} (hx : x ∈ meridional.rPlus) :
    (connectedComponentIn meridional.rPlus x ∩ meridional.annuli).Nonempty := by
  have : PreconnectedSpace upperArc :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_upperArc
  have hc : IsPreconnected (face 1) := isPreconnected_iff_preconnectedSpace.2
    (meridionalAnnulus.symm.surjective.denseRange.preconnectedSpace
      meridionalAnnulus.symm.continuous)
  have h1 : wall 0 (1, 1) ∈ face 1 := (wall_mem_face_one 0 (1, 1)).2 le_rfl
  rw [show meridional.rPlus = face 1 from rfl, hc.connectedComponentIn hx]
  exact ⟨_, h1, mem_iUnion.2 ⟨(0 : Fin 2), (1, 1), by norm_num, rfl⟩⟩

/-- With two meridians as sutures the solid torus is no product: the core would be homotopic to a
loop in `R₊`, where the angle stays in a half circle. -/
theorem not_isProduct_meridional : ¬ meridional.IsProduct := by
  rintro ⟨-, -, h, htop, -, -⟩
  let c : C(Circle, SolidTorus) := ⟨SolidTorus.core, SolidTorus.contMDiff_core.continuous⟩
  let a : C(SolidTorus, Circle) := ⟨SolidTorus.angle, SolidTorus.contMDiff_angle.continuous⟩
  -- the loop in `R₊` over which the core lies
  let r : C(Circle, Circle) :=
    ⟨fun z => SolidTorus.angle (h.symm (c z)).1, a.continuous.comp (continuous_subtype_val.comp
      (continuous_fst.comp (h.symm.continuous.comp c.continuous)))⟩
  have h1 : (ContinuousMap.id Circle).Homotopic r := by
    let u : unitInterval × Circle → Icc (-1 : ℝ) 1 := fun q =>
      ⟨(1 - q.1) * (h.symm (c q.2)).2 + q.1, by
        have h1 := (h.symm (c q.2)).2.2
        have h2 := q.1.2
        constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
    have hu : Continuous u := by
      refine Continuous.subtype_mk (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp
          (continuous_snd.comp (h.symm.continuous.comp (c.continuous.comp continuous_snd))))).add
        (continuous_subtype_val.comp continuous_fst)) _
    refine ⟨⟨⟨fun q => a (h ((h.symm (c q.2)).1, u q)), a.continuous.comp (h.continuous.comp
      ((continuous_fst.comp (h.symm.continuous.comp (c.continuous.comp continuous_snd))).prodMk
        hu))⟩, fun z => ?_, fun z => ?_⟩⟩
    · have e : u (0, z) = (h.symm (c z)).2 := Subtype.ext (by simp [u])
      show a (h ((h.symm (c z)).1, u (0, z))) = z
      rw [e, Prod.mk.eta, h.apply_symm_apply]
      rfl
    · have e : u (1, z) = ⟨1, by norm_num⟩ := Subtype.ext (by simp [u])
      show a (h ((h.symm (c z)).1, u (1, z))) = r z
      rw [e, htop]
      rfl
  have h2 : r.Homotopic (ContinuousMap.const Circle 1) := by
    have him : ∀ z, 0 < (r z : ℂ).im := fun z => by
      have h1 := (h.symm (c z)).1.2.2
      rw [one_mul] at h1
      exact lt_of_lt_of_le (by positivity) h1
    have hr : Continuous fun q : unitInterval × Circle => (r q.2 : ℂ) :=
      continuous_subtype_val.comp (r.continuous.comp continuous_snd)
    have harg : Continuous fun q : unitInterval × Circle => Complex.arg (r q.2) :=
      continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (g := Complex.arg)
        (Complex.continuousAt_arg (Or.inr (him q.2).ne')) hr.continuousAt
    refine ⟨⟨⟨fun q => Circle.exp ((1 - q.1) * Complex.arg (r q.2)), Circle.exp.continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul harg)⟩,
      fun z => ?_, fun z => ?_⟩⟩
    · simp
    · simp
  have : ContractibleSpace Circle :=
    (contractible_iff_id_nullhomotopic Circle).2 ⟨1, h1.trans h2⟩
  exact Circle.not_simplyConnectedSpace inferInstance

end Sutured.SolidTorusExample
