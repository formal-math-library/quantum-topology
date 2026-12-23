/-
Tests for Morse knots with `n` maxima.
-/
import Canon.Published3.Knot.MorseMaxima
import Canon.Knot.Standard
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.DividingPlane
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.TrefoilBridge

/-!
# Tests for `Published3.IsMorseWithMaxima`

* Values: the vertical circle has one maximum, the trefoil turned by a quarter turn two, and a
  trivial knot with a hump two as well; the plane circle, on which the height is constant, and a
  circle with a single but flat maximum are no Morse knots with any number of maxima.
* The number of maxima is determined by the knot, it is at least one, and it is the number of the
  minima and half the number of the critical points; every Morse knot has one.
* The bridge number is the least `n` for which an isotopic knot has `n` maxima, and the maxima can
  be raised above the minima.
-/

namespace Published3.MorseMaximaSanity

open Knot
open scoped Manifold ContDiff

/-- The vertical circle `(cos t, 0, sin t)` is a Morse knot with one maximum. -/
theorem verticalCircle : IsMorseWithMaxima (unknot.mapEquiv (rotX (Real.pi / 2))) 1 :=
  ⟨isMorse_rotX_unknot, by rw [heightMaxima_rotX_unknot]; simp⟩

/-- The trefoil turned by a quarter turn about the first axis is a Morse knot with two maxima. -/
theorem trefoil : IsMorseWithMaxima (leftTrefoil.mapEquiv (rotX (Real.pi / 2))) 2 :=
  ⟨TrefoilHeight.isMorse_mapEquiv_rotX leftTrefoil_apply_one,
    TrefoilHeight.encard_heightMaxima_mapEquiv_rotX leftTrefoil_apply_one⟩

/-- The hump `(cos t, 0, sin t + cos² t - 1/2)` is a trivial knot and a Morse knot with two
maxima, so isotopic knots may have different numbers of maxima. -/
theorem hump : ∃ H : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
    (∀ t, H 0 t = !₂[Real.cos t, 0, Real.sin t + Real.cos t ^ 2 - 1 / 2]) ∧
      unknot.IsotopicB H ∧ IsMorseWithMaxima H 2 := by
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_hump
  refine ⟨H, h1, h2, fun i t => ?_, h4⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact h3 t

/-- On the plane circle `(cos t, sin t, 0)` the height is constant, and no number of maxima makes
it a Morse knot. -/
theorem planeCircle (n : ℕ) : ¬ IsMorseWithMaxima unknot n :=
  fun h => not_isMorse_unknot h.1

/-- The shear `(x, y, z) ↦ (x, y, z - (1 - x)²)` of space. -/
noncomputable def shear :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯
      EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 0, p 1, p 2 - (1 - p 0) ^ 2]
  invFun p := !₂[p 0, p 1, p 2 + (1 - p 0) ^ 2]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  contMDiff_toFun := (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop).contMDiff
  contMDiff_invFun := (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop).contMDiff

/-- The circle `(cos t, sin t, -(1 - cos t)²)` has one maximum, the point `(1, 0, 0)`, but it is
flat there: the critical point is degenerate, and the circle is no Morse knot. -/
theorem flatTop : ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
    (∀ t, K 0 t = !₂[Real.cos t, Real.sin t, -(1 - Real.cos t) ^ 2]) ∧
      heightMaxima K = {!₂[1, 0, 0]} ∧ ∀ n, ¬ IsMorseWithMaxima K n := by
  have hK : ∀ t, unknot.mapDiffeo shear 0 t =
      !₂[Real.cos t, Real.sin t, -(1 - Real.cos t) ^ 2] := by
    intro t
    have h : unknot.mapDiffeo shear 0 t =
      !₂[Real.cos t, Real.sin t, 0 - (1 - Real.cos t) ^ 2] := rfl
    rw [h, zero_sub]
  have hh : (unknot.mapDiffeo shear).height 0 = fun t => -(1 - Real.cos t) ^ 2 :=
    funext fun t => congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (hK t)
  have hd : ∀ t, HasDerivAt (fun t => -(1 - Real.cos t) ^ 2)
      (-(2 * (1 - Real.cos t) * Real.sin t)) t := by
    intro t
    simpa using (((Real.hasDerivAt_cos t).const_sub 1).fun_pow 2).fun_neg
  refine ⟨_, hK, ?_, fun n h => ?_⟩
  · ext p
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl, ht⟩
      rw [hh] at ht
      have h0 := ht.hasDerivAt_eq_zero (hd t)
      have h1 := Real.sin_sq_add_cos_sq t
      have h2 : Real.cos t = 1 ∨ Real.cos t = -1 := by
        rcases mul_eq_zero.1 (neg_eq_zero.1 h0) with h3 | h3
        · left; linarith
        · rw [h3] at h1
          exact mul_self_eq_one_iff.1 (by linarith)
      rcases h2 with h2 | h2
      · have h3 : Real.sin t = 0 := by
          rw [h2] at h1
          simpa using h1
        rw [hK, h2, h3]
        simp
      · have h3 : ∀ᶠ s in nhds t, Real.sin s = 0 := by
          filter_upwards [ht] with s hs
          rw [h2] at hs
          have h4 := Real.neg_one_le_cos s
          have h5 := Real.sin_sq_add_cos_sq s
          have h6 := Real.cos_le_one s
          have h7 : Real.cos s = -1 := by nlinarith
          rw [h7] at h5
          simpa using h5
        have h4 := (Real.hasDerivAt_sin t).congr_of_eventuallyEq (f₁ := fun _ => 0)
          (h3.mono fun s hs => hs.symm)
        have h5 := h4.unique (hasDerivAt_const t (0 : ℝ))
        linarith
    · rintro rfl
      refine ⟨0, by rw [hK]; simp, ?_⟩
      rw [hh]
      exact Filter.Eventually.of_forall fun s => by simpa using sq_nonneg _
  · have h1 := h.1 0 0
    rw [hh, (hd 0).deriv] at h1
    refine h1 (by simp) ?_
    rw [funext fun t => (hd t).deriv]
    have h2 := ((((Real.hasDerivAt_cos 0).const_sub 1).const_mul 2).fun_mul
      (Real.hasDerivAt_sin 0)).fun_neg
    rw [h2.deriv]
    simp

/-- The vertical circle has no other number of maxima than one. -/
theorem verticalCircle_iff (n : ℕ) :
    IsMorseWithMaxima (unknot.mapEquiv (rotX (Real.pi / 2))) n ↔ n = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ verticalCircle⟩
  exact_mod_cast h.2.symm.trans verticalCircle.2

/-- A knot has one number of maxima. -/
theorem unique {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {m n : ℕ}
    (hm : IsMorseWithMaxima K m) (hn : IsMorseWithMaxima K n) : m = n := by
  exact_mod_cast hm.2.symm.trans hn.2

/-- A Morse knot has a number of maxima, which is at least one. -/
theorem exists_of_isMorse
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    ∃ n, 1 ≤ n ∧ IsMorseWithMaxima K n := by
  have hfin := finite_heightMaxima K hK
  refine ⟨hfin.toFinset.card, ?_, hK, hfin.encard_eq_coe_toFinset_card⟩
  rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Set.Finite.toFinset_nonempty]
  exact heightMaxima_nonempty K

/-- A Morse knot with `n` maxima has `n` minima. -/
theorem minima {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ}
    (h : IsMorseWithMaxima K n) :
    {p | ∃ t, K 0 t = p ∧ IsLocalMin (K.height 0) t}.encard = n :=
  (encard_heightMinima_eq h.1).trans h.2

/-- A Morse knot with `n` maxima has `2 n` critical parameters in a period. -/
theorem critical {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ}
    (h : IsMorseWithMaxima K n) :
    {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ deriv (K.height 0) t = 0}.encard = 2 * n :=
  (encard_critical_eq_two_mul_encard_heightMaxima h.1).trans (by rw [h.2])

/-- The bridge number of a knot is the least number of maxima of a Morse knot isotopic to it. -/
theorem bridgeNumber_isLeast
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsLeast {n | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ IsMorseWithMaxima K' n} (bridgeNumber K) :=
  ⟨exists_isMorse_encard_eq_bridgeNumber K,
    fun _ ⟨_, h, hM, hn⟩ => bridgeNumber_le_of_isMorse h hM hn⟩

/-- Raising maxima and lowering minima puts a Morse knot with `n` maxima in bridge position with `n`
maxima: a horizontal plane at the height `c` has the maxima above it and the minima below it. -/
theorem bridgePosition
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ}
    (h : IsMorseWithMaxima K n) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ IsMorseWithMaxima K' n ∧
      ∃ c, (∀ t, IsLocalMax (K'.height 0) t → c < K'.height 0 t) ∧
        ∀ t, IsLocalMin (K'.height 0) t → K'.height 0 t < c := by
  obtain ⟨K', h1, h2, h3, h4⟩ := h.1.exists_isotopic_bridgePosition
  exact ⟨K', h1, ⟨h2, h3.trans h.2⟩, h4⟩

end Published3.MorseMaximaSanity
