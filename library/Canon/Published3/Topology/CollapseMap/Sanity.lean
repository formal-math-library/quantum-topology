/-
Tests for collapse maps of bicollars.
-/
import Canon.Lemmas.Links3.Topology.LineCollapse
import Canon.Published3.Topology.CollapseMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Tests for `Published3.IsCollapseMap`

A bicollar has at most one collapse map.  It has the value `-exp (π i t)` at height `t` of the
collar, so that exactly the points of the hypersurface have the value `-1`.  The collapse map of the
origin of the real line runs once round the circle between `-1` and `1` and then stops.
-/

namespace Published3

open Set

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)} {C : f.Bicollar}
  {u v : C(M, Circle)}

/-- The value at height `t` of the collar is `-exp (π i t)`. -/
theorem IsCollapseMap.apply_collar (h : IsCollapseMap C u) (x : F) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    (u (C.toFun (x, t)) : ℂ) = -Complex.exp (Real.pi * t * Complex.I) := by
  rw [h.1 x t ht, Circle.coe_exp]
  push_cast
  rw [mul_add, mul_one, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- Outside the collar the value is one. -/
theorem IsCollapseMap.apply_eq_one (h : IsCollapseMap C u) {y : M}
    (hy : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, C.toFun (x, t) ≠ y) : u y = 1 :=
  h.2 y fun ⟨p, hp, hpy⟩ => hy p.1 p.2 hp.2 hpy

/-- The points with the value `-1` are those of the hypersurface. -/
theorem IsCollapseMap.eq_neg_one_iff (h : IsCollapseMap C u) (y : M) :
    (u y : ℂ) = -1 ↔ y ∈ range f := by
  constructor
  · intro hy
    by_cases hc : ∃ x, ∃ t ∈ Icc (-1 : ℝ) 1, C.toFun (x, t) = y
    · obtain ⟨x, t, ht, rfl⟩ := hc
      rw [h.apply_collar x ht, neg_inj, Complex.exp_eq_one_iff] at hy
      obtain ⟨n, hn⟩ := hy
      have hn' : t = 2 * n := by
        have h1 : (Real.pi * t * Complex.I : ℂ) = Real.pi * (2 * n) * Complex.I := by
          rw [hn]; ring
        have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
          (mul_right_cancel₀ Complex.I_ne_zero h1)
        exact_mod_cast h2
      have h0 : n = 0 := by
        have h1 : (-1 : ℝ) ≤ 2 * n := hn' ▸ ht.1
        have h2 : (2 * n : ℝ) ≤ 1 := hn' ▸ ht.2
        have h1' : (-1 : ℤ) ≤ 2 * n := by exact_mod_cast h1
        have h2' : 2 * n ≤ (1 : ℤ) := by exact_mod_cast h2
        omega
      exact ⟨x, by rw [hn', h0, ← C.zero]; simp⟩
    · push Not at hc
      rw [h.apply_eq_one hc] at hy
      norm_num at hy
  · rintro ⟨x, rfl⟩
    rw [← C.zero, h.apply_collar x (by norm_num)]
    simp

/-- A bicollar has at most one collapse map. -/
theorem IsCollapseMap.unique (hu : IsCollapseMap C u) (hv : IsCollapseMap C v) : u = v := by
  ext y
  by_cases hc : ∃ x, ∃ t ∈ Icc (-1 : ℝ) 1, C.toFun (x, t) = y
  · obtain ⟨x, t, ht, rfl⟩ := hc
    rw [hu.apply_collar x ht, hv.apply_collar x ht]
  · push Not at hc
    rw [hu.apply_eq_one hc, hv.apply_eq_one hc]

/-- The collapse map of the origin of the real line. -/
theorem isCollapseMap_line : IsCollapseMap Links.lineBicollar Links.lineTurn :=
  ⟨fun _ _ ht => Links.lineTurn_apply ht,
    fun _ ht => Links.lineTurn_apply_of_notMem (Links.notMem_image_lineBicollar.1 ht)⟩

/-- A map that goes on turning outside the collar is no collapse map. -/
theorem not_isCollapseMap_spiral : ¬ IsCollapseMap Links.lineBicollar Links.lineSpiral :=
  fun h => Links.lineSpiral_two (h.2 2 (Links.notMem_image_lineBicollar.2 (by norm_num)))

end Published3
