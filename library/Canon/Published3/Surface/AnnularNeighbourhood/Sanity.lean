/-
Tests for annular neighbourhoods of curves.
-/
import Canon.MarkedSurface.LoopBracelet
import Canon.Published3.Surface.AnnularNeighbourhood
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for `Published3.IsAnnularNeighbourhood`

The annular neighbourhoods of a curve are its bicollars, and their closed parts `S¹ × [-1, 1]` are
annular neighbourhoods on a marked surface.  The unit circle has the annular neighbourhood
`ℂ ∖ {0}` in the plane; a curve in a one-dimensional space and an annulus in a three-dimensional one
are excluded.
-/

namespace Published3
namespace IsAnnularNeighbourhoodSanity

open Set Topology

variable {S : Type*} [TopologicalSpace S]

/-- Property: the annular neighbourhoods of a curve are its bicollars. -/
theorem iff_bicollar (γ : C(Circle, S)) (b : Circle × ℝ → S) :
    IsAnnularNeighbourhood γ b ↔ ∃ C : γ.Bicollar, ⇑C.toFun = b :=
  ⟨fun h => ⟨⟨⟨b, h.1.continuous⟩, h.1, h.2⟩, rfl⟩, by
    rintro ⟨C, rfl⟩
    exact ⟨C.isOpenEmbedding, C.zero⟩⟩

/-- Property: the part `S¹ × [-1, 1]` is an annular neighbourhood of the image of the curve on the
marked surface `S` without marked points. -/
theorem marked {γ : Circle → S} {b : Circle × ℝ → S} (h : IsAnnularNeighbourhood γ b) :
    MarkedSurface.IsAnnularNeighbourhood ∅ (range γ) b := by
  refine ⟨h.1.isEmbedding.comp .subtypeVal, h.1.isOpenMap _ (isOpen_univ.prod isOpen_Ioo),
    disjoint_empty _, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨z, (h.2 z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 0), ⟨mem_univ z, rfl⟩, h.2 z⟩

/-- Property: a curve with an annular neighbourhood is simple. -/
theorem injective {γ : Circle → S} {b : Circle × ℝ → S} (h : IsAnnularNeighbourhood γ b) :
    Function.Injective γ := fun z w hzw =>
  congr(Prod.fst $(h.1.injective ((h.2 z).trans (hzw.trans (h.2 w).symm))))

/-- Example: the plane without the origin is an annular neighbourhood of the unit circle. -/
theorem unit_circle :
    IsAnnularNeighbourhood (fun z => (z : ℂ)) (fun p => Real.exp p.2 * (p.1 : ℂ)) := by
  have h0 (t : ℝ) : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'
  have h1 (p : Circle × ℝ) : ‖(Real.exp p.2 * (p.1 : ℂ) : ℂ)‖ = Real.exp p.2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  let e : Circle × ℝ ≃ₜ {w : ℂ | w ≠ 0} :=
    { toFun := fun p => ⟨Real.exp p.2 * p.1, mul_ne_zero (h0 p.2) p.1.coe_ne_zero⟩
      invFun := fun w => (⟨w / ‖(w : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 w.2)])⟩,
          Real.log ‖(w : ℂ)‖)
      left_inv := fun p => Prod.ext (Subtype.ext (by
        simp only [h1]
        exact mul_div_cancel_left₀ _ (h0 p.2))) (by simp only [h1, Real.log_exp])
      right_inv := fun w => Subtype.ext (by
        simp only [Real.exp_log (norm_pos_iff.2 w.2)]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2)))
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine .prodMk (.subtype_mk (.div continuous_subtype_val (by fun_prop) fun w =>
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2)) _) ?_
        exact (continuous_norm.comp continuous_subtype_val).log fun w => norm_ne_zero_iff.2 w.2 }
  exact ⟨isOpen_ne.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, fun z => by simp⟩

/-- Non-example: a curve in a one-dimensional space has no annular neighbourhood. -/
theorem not_circle (b : Circle × ℝ → Circle) : ¬ IsAnnularNeighbourhood id b := fun h => by
  have h1 := h.1.injective (h.2 (b (1, 1)))
  exact zero_ne_one congr(Prod.snd $h1)

/-- Non-example: an annulus in a three-dimensional space is not a neighbourhood of its core. -/
theorem not_in_space : ¬ IsAnnularNeighbourhood (fun z : Circle => (z, (0 : ℝ), (0 : ℝ)))
    (fun p => (p.1, p.2, 0)) := fun h => by
  have h1 := h.1.isOpen_range.preimage
    (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
      Continuous fun t : ℝ => ((1 : Circle), (0 : ℝ), t))
  have h2 : (fun t : ℝ => ((1 : Circle), (0 : ℝ), t)) ⁻¹'
      range (fun p : Circle × ℝ => (p.1, p.2, (0 : ℝ))) = {0} := by
    ext t
    exact ⟨fun ⟨p, hp⟩ => congr($hp.2.2).symm, fun ht => ⟨(1, 0), by rw [ht]⟩⟩
  exact not_isOpen_singleton 0 (h2 ▸ h1)

end IsAnnularNeighbourhoodSanity
end Published3
