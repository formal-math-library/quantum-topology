/-
Germs of plane curves: convergent power series in two variables, the local ring of the curve and
the Milnor number.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Germs of plane curves

A germ at the origin of a plane curve is given by a power series `f` in two variables over `ℂ`
which converges near the origin.  The series which do form a subalgebra of the algebra of formal
series; the curve has the quotient by `f` as its local ring, and the quotient by the two partial
derivatives of `f` measures its singularity.

## Main definitions

* `PlaneCurve.IsConvergent f`: the series converges on a neighbourhood of the origin.
* `PlaneCurve.convergentSeries`: the algebra `ℂ{x, y}` of convergent series.
* `PlaneCurve.eval f a b`: the value of a series at the point `(a, b)`.
* `PlaneCurve.LocalRing f`, `PlaneCurve.maximalIdeal f`: the local ring `ℂ{x, y}/(f)` of the
  germ and its maximal ideal `(x, y)`.
* `PlaneCurve.milnorNumber f`: the dimension of `ℂ{x, y}/(∂f/∂x, ∂f/∂y)`.
-/

open MvPowerSeries Finset

namespace PlaneCurve

/-- A formal power series in two variables over `ℂ` is **convergent** when it converges on a
neighbourhood of the origin: for some radius `r > 0` the numbers `‖c_d‖ r^|d|`, for its
coefficients `c_d`, are bounded.  It then converges absolutely on the bidisc of radius `r`.

See more: standard textbooks -/
def IsConvergent (f : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ d : Fin 2 →₀ ℕ, ‖coeff d f‖ * r ^ (d 0 + d 1) ≤ C

theorem IsConvergent.mono {f : MvPowerSeries (Fin 2) ℂ} {r s C : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (h : ∀ d : Fin 2 →₀ ℕ, ‖coeff d f‖ * r ^ (d 0 + d 1) ≤ C) (d : Fin 2 →₀ ℕ) :
    ‖coeff d f‖ * s ^ (d 0 + d 1) ≤ C :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsr _) (norm_nonneg _)).trans (h d)

theorem IsConvergent.algebraMap (c : ℂ) :
    IsConvergent (algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) c) := by
  classical
  refine ⟨1, one_pos, ‖c‖, fun d => ?_⟩
  rw [one_pow, mul_one, MvPowerSeries.algebraMap_apply, coeff_C]
  split_ifs <;> simp

theorem IsConvergent.add {f g : MvPowerSeries (Fin 2) ℂ} (hf : IsConvergent f)
    (hg : IsConvergent g) : IsConvergent (f + g) := by
  obtain ⟨r, hr, C, hC⟩ := hf
  obtain ⟨s, hs, D, hD⟩ := hg
  refine ⟨min r s, lt_min hr hs, C + D, fun d => ?_⟩
  have h₁ := IsConvergent.mono (lt_min hr hs).le (min_le_left r s) hC d
  have h₂ := IsConvergent.mono (lt_min hr hs).le (min_le_right r s) hD d
  calc ‖coeff d (f + g)‖ * min r s ^ (d 0 + d 1)
      ≤ (‖coeff d f‖ + ‖coeff d g‖) * min r s ^ (d 0 + d 1) := by
        rw [map_add]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (lt_min hr hs).le _)
    _ ≤ C + D := by rw [add_mul]; exact add_le_add h₁ h₂

theorem IsConvergent.mul {f g : MvPowerSeries (Fin 2) ℂ} (hf : IsConvergent f)
    (hg : IsConvergent g) : IsConvergent (f * g) := by
  classical
  obtain ⟨r₁, hr₁, C, hC⟩ := hf
  obtain ⟨r₂, hr₂, D, hD⟩ := hg
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hr₁.le _)).trans (hC 0)
  have hD0 : 0 ≤ D := (mul_nonneg (norm_nonneg _) (pow_nonneg hr₂.le _)).trans (hD 0)
  refine ⟨r / 4, by positivity, C * D, fun d => ?_⟩
  have hterm : ∀ p ∈ antidiagonal d,
      ‖coeff p.1 f * coeff p.2 g‖ * r ^ (d 0 + d 1) ≤ C * D := fun p hp => by
    rw [mem_antidiagonal] at hp
    rw [← hp, norm_mul, Finsupp.add_apply, Finsupp.add_apply,
      show p.1 0 + p.2 0 + (p.1 1 + p.2 1) = (p.1 0 + p.1 1) + (p.2 0 + p.2 1) by omega,
      pow_add, mul_mul_mul_comm]
    exact mul_le_mul (IsConvergent.mono hr.le (min_le_left _ _) hC _)
      (IsConvergent.mono hr.le (min_le_right _ _) hD _) (by positivity) hC0
  have hcard : (antidiagonal d).card ≤ (d 0 + 1) * (d 1 + 1) := by
    refine (card_le_card_of_injOn (fun p => (p.1 0, p.1 1)) (t := range (d 0 + 1) ×ˢ range (d 1 + 1))
      (fun p hp => ?_) (fun p hp p' hp' h => ?_)).trans (by simp)
    · rw [mem_coe, mem_antidiagonal] at hp
      rw [mem_coe, mem_product, mem_range, mem_range]
      constructor <;> (rw [← hp, Finsupp.add_apply]; dsimp only; omega)
    · rw [mem_coe, mem_antidiagonal] at hp hp'
      rw [Prod.mk.injEq] at h
      have h1 : p.1 = p'.1 := Finsupp.ext fun i => by fin_cases i <;> simp [h.1, h.2]
      exact Prod.ext h1 (add_left_cancel (a := p.1) (hp.trans (by rw [h1, hp'])))
  have hnat : (d 0 + 1) * (d 1 + 1) ≤ 4 ^ (d 0 + d 1) := by
    have h : ∀ k : ℕ, k + 1 ≤ 4 ^ k := fun k => Nat.lt_pow_self (by norm_num)
    exact (Nat.mul_le_mul (h _) (h _)).trans_eq (pow_add 4 _ _).symm
  calc ‖coeff d (f * g)‖ * (r / 4) ^ (d 0 + d 1)
      ≤ (∑ p ∈ antidiagonal d, ‖coeff p.1 f * coeff p.2 g‖) * (r / 4) ^ (d 0 + d 1) := by
        rw [coeff_mul]
        exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = (∑ p ∈ antidiagonal d, ‖coeff p.1 f * coeff p.2 g‖ * r ^ (d 0 + d 1)) /
          4 ^ (d 0 + d 1) := by
        rw [div_pow, ← sum_mul, mul_div_assoc]
    _ ≤ ((antidiagonal d).card : ℝ) * (C * D) / 4 ^ (d 0 + d 1) := by
        gcongr
        exact (sum_le_card_nsmul _ _ _ hterm).trans_eq (nsmul_eq_mul _ _)
    _ ≤ C * D := by
        rw [div_le_iff₀ (by positivity), mul_comm (C * D)]
        gcongr
        exact_mod_cast hcard.trans hnat

theorem IsConvergent.pderiv {f : MvPowerSeries (Fin 2) ℂ} (hf : IsConvergent f) (i : Fin 2) :
    IsConvergent (MvPowerSeries.pderiv ℂ i f) := by
  obtain ⟨r, hr, C, hC⟩ := hf
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)).trans (hC 0)
  refine ⟨r / 2, by positivity, C / r, fun d => ?_⟩
  have hd : (d + Finsupp.single i 1 : Fin 2 →₀ ℕ) 0 + (d + Finsupp.single i 1 : Fin 2 →₀ ℕ) 1 =
      d 0 + d 1 + 1 := by
    fin_cases i <;> simp <;> omega
  have h := hC (d + Finsupp.single i 1)
  rw [hd] at h
  have hk : ((d i : ℝ) + 1) ≤ 2 ^ (d 0 + d 1) := by
    have h1 : d i + 1 ≤ 2 ^ d i := Nat.lt_two_pow_self
    have h2 : 2 ^ d i ≤ 2 ^ (d 0 + d 1) :=
      Nat.pow_le_pow_right (by norm_num) (by fin_cases i <;> simp)
    exact_mod_cast h1.trans h2
  rw [MvPowerSeries.coeff_pderiv, norm_mul, div_pow, show ‖((d i : ℕ) : ℂ) + 1‖ = (d i : ℝ) + 1 by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]]
  calc ‖coeff (d + Finsupp.single i 1) f‖ * ((d i : ℝ) + 1) *
        (r ^ (d 0 + d 1) / 2 ^ (d 0 + d 1))
      = (((d i : ℝ) + 1) / 2 ^ (d 0 + d 1)) *
          (‖coeff (d + Finsupp.single i 1) f‖ * r ^ (d 0 + d 1)) := by ring
    _ ≤ 1 * (C / r) := by
        refine mul_le_mul ((div_le_one (by positivity)).2 hk) ?_ (by positivity) zero_le_one
        rw [le_div_iff₀ hr, mul_assoc, ← pow_succ]
        exact h
    _ = C / r := one_mul _

/-- The algebra **`ℂ{x, y}`** of convergent power series in two variables, a subalgebra of the
algebra of formal power series.

See more: standard textbooks -/
def convergentSeries : Subalgebra ℂ (MvPowerSeries (Fin 2) ℂ) where
  carrier := {f | IsConvergent f}
  mul_mem' := IsConvergent.mul
  add_mem' := IsConvergent.add
  algebraMap_mem' := IsConvergent.algebraMap

/-- A variable is a convergent series. -/
theorem X_mem_convergentSeries (i : Fin 2) :
    (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ) ∈ convergentSeries :=
  ⟨1, one_pos, 1, fun d => by
    classical
    rw [one_pow, mul_one, coeff_X]
    split_ifs <;> simp⟩

/-- The derivatives of a convergent series are convergent. -/
theorem pderiv_mem_convergentSeries (i : Fin 2) (f : convergentSeries) :
    MvPowerSeries.pderiv ℂ i f.1 ∈ convergentSeries :=
  IsConvergent.pderiv f.2 i

/-- The two variables of `ℂ{x, y}`: `x` for the index `0` and `y` for the index `1`.

See more: standard textbooks -/
noncomputable def X (i : Fin 2) : convergentSeries :=
  ⟨MvPowerSeries.X i, X_mem_convergentSeries i⟩

/-- The partial derivative of a convergent series with respect to its `i`-th variable.

See more: standard textbooks -/
noncomputable def partialDeriv (i : Fin 2) (f : convergentSeries) : convergentSeries :=
  ⟨MvPowerSeries.pderiv ℂ i f.1, pderiv_mem_convergentSeries i f⟩

/-- The **value** of a power series at the point `(a, b)`, the sum of `c_d a^d₀ b^d₁`.  For a
convergent series the sum converges absolutely when `a` and `b` are small.

See more: standard textbooks
Convention: the value is `0` at a point at which the sum does not converge; it is used only near the origin, where it does. -/
noncomputable def eval (f : convergentSeries) (a b : ℂ) : ℂ :=
  ∑' d : Fin 2 →₀ ℕ, coeff d f.1 * a ^ d 0 * b ^ d 1

/-- The **local ring** `ℂ{x, y}/(f)` of the germ at the origin of the plane curve `f = 0`.

See more: maulik-stable-pairs-homfly p.2
Convention: convergent series are used; `f` is any series, the sources' case being a reduced one that vanishes at the origin. -/
abbrev LocalRing (f : convergentSeries) : Type :=
  convergentSeries ⧸ Ideal.span {f}

/-- The ideal `(x, y)` of the local ring of a plane curve germ `f = 0`, its maximal ideal when
`f` vanishes at the origin.

See more: standard textbooks
Convention: it is taken for every `f`; when `f` does not vanish at the origin the ring is zero and so is the ideal. -/
noncomputable def maximalIdeal (f : convergentSeries) : Ideal (LocalRing f) :=
  (Ideal.span {X 0, X 1}).map (Ideal.Quotient.mk (Ideal.span {f}))

/-- The **Milnor number** of the germ at the origin of `f`: the dimension over `ℂ` of the algebra
`ℂ{x, y}/(∂f/∂x, ∂f/∂y)`.

See more: maulik-stable-pairs-homfly p.3
Convention: the value is `0` when the dimension is infinite, which happens only for a critical point that is not isolated; for a reduced curve germ it is finite. -/
noncomputable def milnorNumber (f : convergentSeries) : ℕ :=
  Module.finrank ℂ (convergentSeries ⧸ Ideal.span {partialDeriv 0 f, partialDeriv 1 f})

end PlaneCurve
