import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.Basic
import Canon.Other.Proofs.Lemmas.Topology.RoundCircleWinding
import Mathlib.Analysis.Complex.Circle

/-!
# Directions seen from the punctures

A point of the axis outside the twice-punctured disc sees every point of the disc in a direction,
which depends continuously on the point.
-/

noncomputable section

open Set Function Metric
open scoped Topology

namespace Canon.Skein.TwicePuncturedDisc

lemma axisOffset_ne_zero {a : ℝ} (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc)
    (q : twicePuncturedDisc) : axisOffset a q.1 ≠ 0 := fun e => by
  simp only [axisOffset, Complex.ext_iff, Complex.zero_re, Complex.zero_im] at e
  exact ha ((show (q : ℝ × ℝ) = (a, 0) from Prod.ext (by linarith [e.1]) e.2) ▸ q.2)

/-- The direction in which a point of the disc is seen from a point of the axis outside it. -/
def punctureDirection {a : ℝ} (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc)
    (q : twicePuncturedDisc) : Circle :=
  ⟨axisOffset a q.1 / (‖axisOffset a q.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2
      (axisOffset_ne_zero ha q))])⟩

lemma continuous_axisOffset (a : ℝ) : Continuous fun q : twicePuncturedDisc => axisOffset a q.1 :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_fst.comp continuous_subtype_val).sub continuous_const).prodMk
      (continuous_snd.comp continuous_subtype_val) :
      Continuous fun q : twicePuncturedDisc => (q.1.1 - a, q.1.2))

lemma continuous_punctureDirection {a : ℝ} (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc) :
    Continuous (punctureDirection ha) :=
  Continuous.subtype_mk ((continuous_axisOffset a).div
    (Complex.continuous_ofReal.comp (continuous_axisOffset a).norm)
    fun q => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (axisOffset_ne_zero ha q))) _

lemma notMem_puncture_left : ((-2, 0) : ℝ × ℝ) ∉ twicePuncturedDisc := fun h =>
  (mem_twicePuncturedDisc.1 h).2.2 rfl

lemma notMem_puncture_right : ((2, 0) : ℝ × ℝ) ∉ twicePuncturedDisc := fun h =>
  (mem_twicePuncturedDisc.1 h).2.1 rfl

end Canon.Skein.TwicePuncturedDisc

end
