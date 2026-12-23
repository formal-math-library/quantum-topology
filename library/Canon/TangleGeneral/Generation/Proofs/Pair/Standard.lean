import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.TangleGeneral.Generation.Proofs.OpenCurve
import Canon.TangleGeneral.Generation.Proofs.Pair.Cubic

/-!
# The standard cubic of a cell

A centre in the horizontal part of a cell has a radius below its distances to the walls, smooth
in the intervals and the centre; a nonnegative excess `e` gives a smaller half width. The cubic
about the middle of the last gap which passes the outer levels within the half width, with least
slope a positive multiple of a given number, is a pair profile. These functions depend only on
the values at the parameter, so they commute with maps of vertices.

## Main definitions

* `TangleGeneral.Generation.cellRadius`, `halfWidth`: the radius and the half width.
* `TangleGeneral.Generation.standardHeight`: the cubic.

## Main results

* `TangleGeneral.Generation.isPairProfile_standardHeight`, `standardHeight_notMem_levels`.
* `TangleGeneral.Generation.deriv_standardHeight_mem`: the least slope.
-/

open Set HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ}

/-- A smooth function on the extended simplex is smooth as a function of the last coordinates. -/
theorem contDiff_comp_simplexPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ExtSimplex l → F} (hg : ExtSimplex.IsSmooth g) :
    ContDiff ℝ ∞ fun x ↦ g (OpenCurve.simplexPoint x) := by
  obtain ⟨G, hG, hg⟩ := hg
  have e : (fun x ↦ g (OpenCurve.simplexPoint x)) =
      fun x ↦ G (OpenCurve.simplexPoint (l := l) x).1 := funext fun x ↦ (hg _).symm
  rw [e]
  refine hG.comp (contDiff_pi.2 fun i ↦ ?_)
  cases i using Fin.cases with
  | zero =>
    simp only [OpenCurve.simplexPoint, Curve.affineChart, Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum fun j _ ↦ contDiff_apply ℝ ℝ j.succ)
  | succ i =>
    simp only [OpenCurve.simplexPoint, Curve.affineChart, Fin.cons_succ]
    exact contDiff_apply ℝ ℝ i.succ

variable (I : ∀ i, IntSimplex (kk i) l) (c : ∀ i, Fin (kk i)) (z : ExtSimplex l → Fin k → ℝ)
  (e : ExtSimplex l → ℝ) (c₀ : ℝ) (s : ExtSimplex l)

/-- The lower end of the gap of the cell in a direction. -/
def gapLo (i : Fin (k + 1)) : ℝ :=
  (I i).b (c i).castSucc s

/-- The upper end of the gap of the cell in a direction. -/
def gapHi (i : Fin (k + 1)) : ℝ :=
  (I i).a (c i).succ s

/-- The bottom level. -/
def botLevel : ℝ :=
  (I (Fin.last k)).a 0 s

/-- The top level. -/
def topLevel : ℝ :=
  (I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s

/-- The centre is in the cell. -/
def InCell : Prop :=
  ∀ i : Fin k, z s i ∈ Ioo (gapLo I c s i.castSucc) (gapHi I c s i.castSucc)

/-- The radius about a centre, below its distances to the walls of the cell. -/
def cellRadius : ℝ :=
  (1 + ∑ i : Fin k, ((z s i - gapLo I c s i.castSucc)⁻¹ + (gapHi I c s i.castSucc - z s i)⁻¹))⁻¹

/-- The half width of the cubic. -/
def halfWidth : ℝ :=
  (e s + 2 / cellRadius I c z s)⁻¹

/-- The factor of the cubic. -/
def stiffness : ℝ :=
  6 * (topLevel I s - botLevel I s) / halfWidth I c z e s ^ 3

/-- The linear term of the cubic, with least slope a multiple of `c₀`. -/
def tiltTerm : ℝ :=
  -(c₀ / (1 + |c₀|)) * halfWidth I c z e s ^ 2 *
    (gapHi I c s (Fin.last k) - gapLo I c s (Fin.last k)) /
      (12 * (topLevel I s - botLevel I s))

/-- **The standard cubic of the cell.** -/
def standardHeight (v : ℝ) : ℝ :=
  (gapLo I c s (Fin.last k) + gapHi I c s (Fin.last k)) / 2 +
    stiffness I c z e s * (v ^ 3 / 3 - tiltTerm I c z e c₀ s * v)

variable {I c z e c₀ s}

/-- The outer levels enclose the gap. -/
theorem levels_lt : botLevel I s < gapLo I c s (Fin.last k) ∧
    gapHi I c s (Fin.last k) < topLevel I s :=
  ⟨((I _).a_mono 0 _ (Fin.zero_le _) s).trans_lt ((I _).lt _ s),
    ((I _).lt _ s).trans_le ((I _).b_mono _ _ (Fin.le_last _) s)⟩

section InCell

variable (hz : InCell I c z s)
include hz

/-- The radius is positive. -/
theorem cellRadius_pos : 0 < cellRadius I c z s := by
  refine inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ ?_))
  have h₁ := sub_pos.2 (hz i).1
  have h₂ := sub_pos.2 (hz i).2
  positivity

/-- **Within the radius the points stay in the cell.** -/
theorem mem_gap_of_abs_le {i : Fin k} {w : ℝ} (hw : |w - z s i| < cellRadius I c z s) :
    w ∈ Ioo (gapLo I c s i.castSucc) (gapHi I c s i.castSucc) := by
  have h₁ := sub_pos.2 (hz i).1
  have h₂ := sub_pos.2 (hz i).2
  have hle : (z s i - gapLo I c s i.castSucc)⁻¹ + (gapHi I c s i.castSucc - z s i)⁻¹ ≤
      (cellRadius I c z s)⁻¹ := by
    rw [cellRadius, inv_inv]
    refine le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (f := fun j : Fin k ↦ (z s j - gapLo I c s j.castSucc)⁻¹ +
        (gapHi I c s j.castSucc - z s j)⁻¹) (fun j _ ↦ ?_) (Finset.mem_univ i))
    have h₁ := sub_pos.2 (hz j).1
    have h₂ := sub_pos.2 (hz j).2
    positivity
  have hr := cellRadius_pos hz
  obtain ⟨hw₁, hw₂⟩ := abs_lt.1 hw
  have g₁ : cellRadius I c z s ≤ z s i - gapLo I c s i.castSucc :=
    (inv_le_inv₀ h₁ hr).1 ((le_add_of_nonneg_right (inv_pos.2 h₂).le).trans hle)
  have g₂ : cellRadius I c z s ≤ gapHi I c s i.castSucc - z s i :=
    (inv_le_inv₀ h₂ hr).1 ((le_add_of_nonneg_left (inv_pos.2 h₁).le).trans hle)
  constructor <;> linarith

variable (he : 0 ≤ e s)
include he

/-- The half width is positive and less than the radius, and less than the inverse of the
excess. -/
theorem halfWidth_bounds : 0 < halfWidth I c z e s ∧ halfWidth I c z e s < cellRadius I c z s ∧
    halfWidth I c z e s * e s ≤ 1 := by
  have hr := cellRadius_pos hz
  have hd : 0 < e s + 2 / cellRadius I c z s := by positivity
  refine ⟨inv_pos.2 hd, ?_, ?_⟩
  · rw [halfWidth, inv_lt_iff_one_lt_mul₀ hd, mul_add, mul_div_cancel₀ _ hr.ne']
    linarith [mul_nonneg hr.le he]
  · rw [halfWidth, inv_mul_le_iff₀ hd, mul_one]
    exact le_add_of_nonneg_right (by positivity)

variable (hgap : gapLo I c s (Fin.last k) < gapHi I c s (Fin.last k))
include hgap

/-- The data of the cubic satisfy the bounds of a pair profile. -/
theorem stiffness_bounds :
    0 < stiffness I c z e s ∧ tiltTerm I c z e c₀ s < halfWidth I c z e s ^ 2 ∧
      (gapLo I c s (Fin.last k) + gapHi I c s (Fin.last k)) / 2 -
          stiffness I c z e s * (halfWidth I c z e s ^ 3 / 3 -
            tiltTerm I c z e c₀ s * halfWidth I c z e s) ≤ botLevel I s ∧
      topLevel I s ≤ (gapLo I c s (Fin.last k) + gapHi I c s (Fin.last k)) / 2 +
          stiffness I c z e s * (halfWidth I c z e s ^ 3 / 3 -
            tiltTerm I c z e c₀ s * halfWidth I c z e s) ∧
      stiffness I c z e s * |tiltTerm I c z e c₀ s| * halfWidth I c z e s <
        (gapHi I c s (Fin.last k) - gapLo I c s (Fin.last k)) / 2 := by
  obtain ⟨hlo, hhi⟩ := levels_lt (I := I) (c := c) (s := s)
  set d := halfWidth I c z e s
  set T := topLevel I s - botLevel I s with hT
  set G := gapHi I c s (Fin.last k) - gapLo I c s (Fin.last k) with hG
  have hd : 0 < d := (halfWidth_bounds hz he).1
  have hT₀ : 0 < T := by linarith
  have hG₀ : 0 < G := by linarith
  have hK : stiffness I c z e s = 6 * T / d ^ 3 := rfl
  set σ := c₀ / (1 + |c₀|) with hσ
  have hσ₁ : |σ| < 1 := by
    rw [hσ, abs_div, div_lt_one (by positivity), abs_of_pos (by positivity : (0 : ℝ) < 1 + |c₀|)]
    linarith
  have htilt : tiltTerm I c z e c₀ s = -σ * d ^ 2 * G / (12 * T) := rfl
  have hprod : stiffness I c z e s * (d ^ 3 / 3) = 2 * T := by
    rw [hK]; field_simp; ring
  have hlin : stiffness I c z e s * (tiltTerm I c z e c₀ s * d) = -σ * G / 2 := by
    rw [hK, htilt]; field_simp; ring
  have hσG : |σ * G| < G := by
    rw [abs_mul, abs_of_pos hG₀]
    exact mul_lt_of_lt_one_left hG₀ hσ₁
  obtain ⟨hσ₂, hσ₃⟩ := abs_lt.1 hσG
  refine ⟨by rw [hK]; positivity, ?_, ?_, ?_, ?_⟩
  · rw [htilt, div_lt_iff₀ (by positivity)]
    nlinarith [pow_pos hd 2]
  · rw [mul_sub, hprod, hlin]
    linarith
  · rw [mul_sub, hprod, hlin]
    linarith
  · rw [mul_assoc, ← abs_of_pos hd, ← abs_mul,
      ← abs_of_pos (show 0 < stiffness I c z e s by rw [hK]; positivity), ← abs_mul, hlin,
      abs_div, abs_two, neg_mul, abs_neg]
    linarith

/-- **The standard cubic is a pair profile** on times containing both ends of the half width. -/
theorem isPairProfile_standardHeight {D : Set ℝ} (hl : -halfWidth I c z e s ∈ D)
    (hr : halfWidth I c z e s ∈ D) :
    IsPairProfile D (botLevel I s) (gapLo I c s (Fin.last k)) (gapHi I c s (Fin.last k))
      (topLevel I s) (standardHeight I c z e c₀ s) := by
  obtain ⟨hK, hc, hb, ht, hm⟩ := stiffness_bounds (c₀ := c₀) hz he hgap
  exact isPairProfile_cubic hK hc (halfWidth_bounds hz he).1 hb ht hl hr (by linarith) (by linarith)

/-- From the half width on it is outside the outer levels. -/
theorem standardHeight_notMem_levels {v : ℝ} (hv : halfWidth I c z e s ≤ |v|) :
    standardHeight I c z e c₀ s v ∉ Ioo (botLevel I s) (topLevel I s) := by
  obtain ⟨hK, hc, hb, ht, -⟩ := stiffness_bounds (c₀ := c₀) hz he hgap
  exact cubic_notMem_levels hK hc (halfWidth_bounds hz he).1 hb ht hv

/-- From the half width on it is at the top, and up to its negative at the bottom. -/
theorem standardHeight_outside {v : ℝ} :
    (halfWidth I c z e s ≤ v → topLevel I s ≤ standardHeight I c z e c₀ s v) ∧
      (v ≤ -halfWidth I c z e s → standardHeight I c z e c₀ s v ≤ botLevel I s) := by
  obtain ⟨hK, hc, hb, ht, -⟩ := stiffness_bounds (c₀ := c₀) hz he hgap
  refine ⟨fun hv ↦ ht.trans ?_, fun hv ↦ le_trans ?_ hb⟩
  · exact add_le_add_right ((cubic_le_of_le hK hc (halfWidth_bounds hz he).1).2 hv) _
  · rw [sub_eq_add_neg]
    exact add_le_add_right ((cubic_le_of_le hK hc (halfWidth_bounds hz he).1).1 hv) _

/-- **The least slope lies in each cone that contains the given number.** -/
theorem deriv_standardHeight_mem {J : Set ℝ} (hJ : ∀ a : ℝ, 0 < a → ∀ x ∈ J, a * x ∈ J)
    (hc₀ : c₀ ∈ J) : deriv (standardHeight I c z e c₀ s) 0 ∈ J := by
  obtain ⟨hK, -⟩ := stiffness_bounds (c₀ := c₀) hz he hgap
  obtain ⟨hlo, hhi⟩ := levels_lt (I := I) (c := c) (s := s)
  have hd := (halfWidth_bounds hz he).1
  rw [show deriv (standardHeight I c z e c₀ s) 0 = _ from (hasDerivAt_cubic _ _ _ 0).deriv]
  have e : stiffness I c z e s * (0 ^ 2 - tiltTerm I c z e c₀ s) =
      stiffness I c z e s * halfWidth I c z e s ^ 2 *
        (gapHi I c s (Fin.last k) - gapLo I c s (Fin.last k)) /
          ((1 + |c₀|) * (12 * (topLevel I s - botLevel I s))) * c₀ := by
    have : 0 < topLevel I s - botLevel I s := by linarith
    rw [tiltTerm]
    field_simp
    ring
  rw [e]
  refine hJ _ ?_ _ hc₀
  have : 0 < topLevel I s - botLevel I s := by linarith
  have := sub_pos.2 hgap
  positivity

end InCell

section Smooth

variable (hz : ExtSimplex.IsSmooth z) (hcell : ∀ s, InCell I c z s)
include hz hcell

/-- The radius is smooth. -/
theorem contDiff_cellRadius :
    ContDiff ℝ ∞ fun x ↦ cellRadius I c z (OpenCurve.simplexPoint x) := by
  have hzi : ∀ i, ContDiff ℝ ∞ fun x ↦ z (OpenCurve.simplexPoint x) i := fun i ↦
    contDiff_pi.1 (contDiff_comp_simplexPoint hz) i
  refine (contDiff_const.add (ContDiff.sum fun i _ ↦ (((hzi i).sub
    (contDiff_comp_simplexPoint ((I i.castSucc).smooth_b _))).inv fun x ↦ ?_).add
      (((contDiff_comp_simplexPoint ((I i.castSucc).smooth_a _)).sub (hzi i)).inv
        fun x ↦ ?_))).inv fun x ↦ ?_
  · exact (sub_pos.2 (hcell _ i).1).ne'
  · exact (sub_pos.2 (hcell _ i).2).ne'
  · exact (inv_pos.1 (cellRadius_pos (hcell (OpenCurve.simplexPoint x)))).ne'

variable (he : ExtSimplex.IsSmooth e) (he₀ : ∀ s, 0 ≤ e s)
include he he₀

/-- The half width is smooth. -/
theorem contDiff_halfWidth :
    ContDiff ℝ ∞ fun x ↦ halfWidth I c z e (OpenCurve.simplexPoint x) :=
  ((contDiff_comp_simplexPoint he).add (contDiff_const.div (contDiff_cellRadius hz hcell)
    fun _ ↦ (cellRadius_pos (hcell _)).ne')).inv fun x ↦
      (inv_pos.1 (halfWidth_bounds (hcell (OpenCurve.simplexPoint x)) (he₀ _)).1).ne'

/-- **The standard cubic is smooth in the time and the parameter.** -/
theorem contDiff_standardHeight : ContDiff ℝ ∞ fun q : ℝ × (Fin (l + 1) → ℝ) ↦
    standardHeight I c z e c₀ (OpenCurve.simplexPoint q.2) q.1 := by
  have hlo := contDiff_comp_simplexPoint ((I (Fin.last k)).smooth_b (c (Fin.last k)).castSucc)
  have hhi := contDiff_comp_simplexPoint ((I (Fin.last k)).smooth_a (c (Fin.last k)).succ)
  have hT : ContDiff ℝ ∞ fun x ↦
      topLevel I (OpenCurve.simplexPoint x) - botLevel I (OpenCurve.simplexPoint x) :=
    (contDiff_comp_simplexPoint ((I (Fin.last k)).smooth_b _)).sub
      (contDiff_comp_simplexPoint ((I (Fin.last k)).smooth_a 0))
  have hd := contDiff_halfWidth hz hcell he he₀
  have hK : ContDiff ℝ ∞ fun x ↦ stiffness I c z e (OpenCurve.simplexPoint x) :=
    (contDiff_const.mul hT).div (hd.pow 3) fun x ↦
      pow_ne_zero 3 (halfWidth_bounds (hcell _) (he₀ _)).1.ne'
  have ht : ContDiff ℝ ∞ fun x ↦ tiltTerm I c z e c₀ (OpenCurve.simplexPoint x) := by
    refine ((contDiff_const.mul (hd.pow 2)).mul (hhi.sub hlo)).div (contDiff_const.mul hT)
      fun x ↦ mul_ne_zero (by norm_num) (sub_pos.2 ?_).ne'
    exact (I (Fin.last k)).lt 0 _ |>.trans_le ((I _).b_mono _ _ (Fin.le_last _) _)
  exact (((hlo.add hhi).div_const 2).comp contDiff_snd).add ((hK.comp contDiff_snd).mul
    (((contDiff_fst.pow 3).div_const 3).sub ((ht.comp contDiff_snd).mul contDiff_fst)))

end Smooth

end TangleGeneral.Generation
