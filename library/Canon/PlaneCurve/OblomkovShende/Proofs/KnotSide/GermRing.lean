/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Eval
import Mathlib.Order.Filter.Germ.Basic

/-!
# The germ of a convergent series

Taking the germ at the origin of its function is an injective homomorphism of rings on `ℂ{x, y}`,
as the derivatives at the origin give back the coefficients.

## Main declarations

* `SkeinStructure.PlaneCurve.germHom`: the homomorphism.
* `SkeinStructure.PlaneCurve.germHom_injective`: it is injective.
* `SkeinStructure.PlaneCurve.eventually_germFun_prod`, `eventually_germFun_sum`: finite products
  and sums.
-/

open MvPowerSeries Filter Metric
open scoped Topology

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve

/-- The function of a constant series is constant. -/
theorem germFun_algebraMap (c : ℂ) (p : ℂ × ℂ) :
    germFun (algebraMap ℂ convergentSeries c) p = c := by
  classical
  rw [germFun, eval, tsum_eq_single 0 fun d hd => by
    simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C, hd]]
  simp [MvPowerSeries.algebraMap_apply]

/-- The value at the origin is the constant coefficient. -/
theorem germFun_apply_zero (g : convergentSeries) : germFun g 0 = constantCoeff g.1 := by
  rw [germFun, eval, tsum_eq_single 0 fun d hd => ?_]
  · simp
  · obtain h | h : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finsupp.ext fun i => by fin_cases i <;> simp [h.1, h.2])
    all_goals simp [zero_pow h]

/-- Near the origin the function of a sum is the sum of the functions. -/
theorem eventually_germFun_add (g h : convergentSeries) :
    germFun (g + h) =ᶠ[𝓝 0] germFun g + germFun h := by
  obtain ⟨r, hr, hg⟩ := exists_convergesOn g
  obtain ⟨s, hs, hh⟩ := exists_convergesOn h
  filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) (lt_min hr hs)] with p hp
  exact germFun_add (hg.mono (min_le_left r s)) (hh.mono (min_le_right r s))
    (mem_ball_zero_iff.1 hp)

/-- Near the origin the function of a product is the product of the functions. -/
theorem eventually_germFun_mul (g h : convergentSeries) :
    germFun (g * h) =ᶠ[𝓝 0] germFun g * germFun h := by
  obtain ⟨r, hr, hg⟩ := exists_convergesOn g
  obtain ⟨s, hs, hh⟩ := exists_convergesOn h
  filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) (lt_min hr hs)] with p hp
  exact germFun_mul (hg.mono (min_le_left r s)) (hh.mono (min_le_right r s))
    (mem_ball_zero_iff.1 hp)

/-- The germ at the origin of the function of a series. -/
def germHom : convergentSeries →+* Germ (𝓝 (0 : ℂ × ℂ)) ℂ where
  toFun g := (germFun g : Germ (𝓝 (0 : ℂ × ℂ)) ℂ)
  map_one' := Germ.coe_eq.2 (Eventually.of_forall fun p => by
    simpa using germFun_algebraMap 1 p)
  map_mul' g h := Germ.coe_eq.2 (eventually_germFun_mul g h)
  map_zero' := Germ.coe_eq.2 (Eventually.of_forall fun p => by
    simpa using germFun_algebraMap 0 p)
  map_add' g h := Germ.coe_eq.2 (eventually_germFun_add g h)

/-- The homomorphism to germs sends a series to the germ of its function. -/
theorem germHom_apply (g : convergentSeries) : germHom g = ↑(germFun g) := rfl

/-- Near the origin the function of a finite product is the product of the functions. -/
theorem eventually_germFun_prod {ι : Type*} (s : Finset ι) (g : ι → convergentSeries) :
    germFun (∏ i ∈ s, g i) =ᶠ[𝓝 0] ∏ i ∈ s, germFun (g i) := by
  rw [← Germ.coe_eq, ← germHom_apply, map_prod]
  exact (map_prod (Germ.coeRingHom _) (fun i => germFun (g i)) s).symm

/-- Near the origin the function of a finite sum is the sum of the functions. -/
theorem eventually_germFun_sum {ι : Type*} (s : Finset ι) (g : ι → convergentSeries) :
    germFun (∑ i ∈ s, g i) =ᶠ[𝓝 0] ∑ i ∈ s, germFun (g i) := by
  rw [← Germ.coe_eq, ← germHom_apply, map_sum]
  exact (map_sum (Germ.coeRingHom _) (fun i => germFun (g i)) s).symm

/-- The germ of a partial derivative of a series with zero germ is zero. -/
theorem eventually_germFun_partialDeriv_eq_zero {g : convergentSeries}
    (h : germFun g =ᶠ[𝓝 0] 0) (i : Fin 2) : germFun (partialDeriv i g) =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hg⟩ := exists_convergesOn g
  filter_upwards [h.eventuallyEq_nhds, ball_mem_nhds (0 : ℂ × ℂ) hr] with p hp hpr
  have hd := (hasFDerivAt_germFun hg (mem_ball_zero_iff.1 hpr)).congr_of_eventuallyEq hp.symm
  have heq := hd.unique (hasFDerivAt_const (0 : ℂ) p)
  fin_cases i
  · simpa using DFunLike.congr_fun heq ((1, 0) : ℂ × ℂ)
  · simpa using DFunLike.congr_fun heq ((0, 1) : ℂ × ℂ)

/-- **A series is determined by its germ.** -/
theorem germHom_injective : Function.Injective germHom := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  suffices h : ∀ (k : ℕ) (g : convergentSeries), germFun g =ᶠ[𝓝 0] 0 →
      ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 = k → coeff d g.1 = 0 from
    Subtype.ext (MvPowerSeries.ext fun d => h _ g (Germ.coe_eq.1 hg) d rfl)
  intro k
  induction k with
  | zero =>
    intro g hg d hd
    obtain rfl : d = 0 := Finsupp.ext fun i => by fin_cases i <;> simp <;> omega
    rw [coeff_zero_eq_constantCoeff_apply, ← germFun_apply_zero]
    exact hg.self_of_nhds
  | succ k ih =>
    intro g hg d hd
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, d i ≠ 0 := by
      by_contra h
      push Not at h
      have := h 0; have := h 1
      omega
    obtain ⟨e, rfl⟩ : ∃ e, e + Finsupp.single i 1 = d :=
      ⟨d - Finsupp.single i 1,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))⟩
    have h := ih (partialDeriv i g) (eventually_germFun_partialDeriv_eq_zero hg i) e (by
      fin_cases i <;> simp at hd <;> omega)
    change coeff e (MvPowerSeries.pderiv ℂ i g.1) = 0 at h
    rw [coeff_pderiv] at h
    exact (mul_eq_zero.1 h).resolve_right (Nat.cast_add_one_ne_zero _)

end SkeinStructure.PlaneCurve
