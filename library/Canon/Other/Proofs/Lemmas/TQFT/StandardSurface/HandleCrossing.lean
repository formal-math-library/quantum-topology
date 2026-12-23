import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.RangeCurve

/-!
# The two curves of a handle of the standard surface

The curve across a hole on the positive side and the circle of the upper sheet about that hole,
both started at the point where they meet and based by a path in the quarter of that point, give
the loop across the hole and the inverse of the loop about it. Both are the standard parametrised
curves with the parameter moved.

## Main results

* `Canon.StandardSurface.fromPath_arcCurve`
* `Canon.StandardSurface.exists_handleCurves`
-/

noncomputable section

open Set
open scoped unitInterval Manifold
open Path.Homotopic.Quotient (mk)
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ}

/-- The curve across a hole, read from a parameter of its upper half and based by a path in the
front upper quarter, is the loop across the hole. -/
theorem fromPath_arcCurve (hk : k < g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) {x : Surface g}
    (c : Path (base g) x) (hc : range c ⊆ quarter g (true, true)) (ℓ : Path x x)
    (hℓ : ∀ r : I, ℓ r = arcCurve g true hk (t + r)) :
    FundamentalGroup.fromPath (mk ((c.trans ℓ).trans c.symm)) = (loops g).s k := by
  have h0 : ∀ τ, 0 ≤ sign τ * Real.sin (2 * Real.pi * 0) := fun τ => by simp
  have h2 : ∀ τ, 0 ≤ sign τ * Real.sin (2 * Real.pi * (1 / 2)) := fun τ => by
    rw [sin_turn_half, mul_zero]
  rw [fromPath_two_quarters (arcCurve g true hk).contMDiff_toFun.continuous
    (arcCurve g true hk).periodic
    (fun r hr => arcCurve_mem_quarter hk true (τ := true)
      (by simpa [sign] using sin_turn_nonneg hr))
    (fun r hr => arcCurve_mem_quarter hk true (τ := false)
      (by simpa [sign] using sin_turn_nonpos hr))
    (arcCurve_mem_quarter hk true (h0 true)) (arcCurve_mem_quarter hk true (h0 false))
    (arcCurve_mem_quarter hk true (h2 true)) (arcCurve_mem_quarter hk true (h2 false)) ht
    c hc ℓ hℓ, switch_arcCurve hk true]
  exact (switch_inv _ _).symm

/-- A curve across a hole and the circle about that hole, started where they meet, give the loop
across the hole and the inverse of the loop about it; they are shifts of the standard curves. -/
theorem exists_handleCurves (hk : k < g) :
    ∃ γ η : SimpleClosedCurve (𝓡 2) (Surface g), γ.range = (arcCurve g true hk).range ∧
      γ 0 = η 0 ∧ γ.IsTransverse η ∧ (∀ s t, γ s = η t → ∃ m : ℤ, s = m) ∧
      (∃ u t : ℝ, (∀ r, γ r = arcCurve g true hk (r + t)) ∧
        ∀ r, η r = rangeCurve g k.lt_succ_self hk (r + u)) ∧
      ∃ (c : Path (base g) (γ 0)) (la lb : Path (γ 0) (γ 0)), (∀ t : I, la t = γ t) ∧
        (∀ t : I, lb t = η t) ∧ range c ⊆ quarter g (true, true) ∧
        FundamentalGroup.fromPath (mk ((c.trans la).trans c.symm)) = (loops g).s k ∧
        FundamentalGroup.fromPath (mk ((c.trans lb).trans c.symm)) = ((loops g).x k)⁻¹ := by
  have hkk : k < k + 1 := k.lt_succ_self
  set R := rangeCurve g hkk hk with hR
  set A := arcCurve g true hk with hA
  obtain ⟨u₀, t₀, hmeet, huniq⟩ := exists_rangeCurve_eq_arcCurve hkk hk true le_rfl hkk
  -- normalise the parameters to a period
  set u := Int.fract u₀
  set t := Int.fract t₀
  have hu : R u = R u₀ := by
    show R.toFun (u₀ - ⌊u₀⌋) = R.toFun u₀
    simpa using (R.periodic.sub_int_mul_eq ⌊u₀⌋ (x := u₀))
  have ht : A t = A t₀ := by
    show A.toFun (t₀ - ⌊t₀⌋) = A.toFun t₀
    simpa using (A.periodic.sub_int_mul_eq ⌊t₀⌋ (x := t₀))
  have hp : R u = A t := hu.trans (hmeet.trans ht.symm)
  have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hz : 0 < incl (R u) 2 := by
    simp [R, incl_rangeCurve, rangePoint, profile_rangePlane_pos hkk hk]
  -- the meeting point is on the upper front halves of both curves
  have htI : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht01.1, le_of_lt (not_le.1 fun hh => by
    have h0 := sin_turn_nonpos ⟨hh, ht01.2⟩
    rw [hp] at hz
    simp [A, arcCurve, incl_arcBand hk, arcPoint] at hz
    obtain ⟨-, -, hr, -⟩ := arcPlane_mem hk (t, 0)
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le h0)
      (Real.sqrt_nonneg (arcStretch g k (arcPlane g k (t, 0))))
    linarith)⟩
  have hM : 0 < middleRadius k (k + 1) :=
    lt_of_le_of_lt (abs_nonneg _) (abs_centreBetween_sub_lt le_rfl hkk)
  have hsu : Real.sin (2 * Real.pi * u) < 0 := by
    obtain ⟨-, h1⟩ := arcCurve_coord (s := true) hk (p := R u) ⟨t, hp.symm⟩
    simp [R, incl_rangeCurve, rangePoint, rangePlane, sign] at h1
    nlinarith
  have huI : u - 1 / 2 ∈ Icc (0 : ℝ) (1 / 2) := by
    refine ⟨sub_nonneg.2 (not_lt.1 fun hh => ?_), by linarith [hu01.2]⟩
    linarith [sin_turn_nonneg ⟨hu01.1, hh.le⟩]
  obtain ⟨γ, hγ, hγr, hγv⟩ := A.exists_shift t
  obtain ⟨η, hη, -, hηv⟩ := R.exists_shift u
  have h0 : γ 0 = η 0 := by rw [hγ, hη, zero_add, zero_add, hp]
  refine ⟨γ, η, hγr, h0, fun s r h => ?_, fun s r h => ?_, ?_⟩
  · rw [hγv, hηv, Set.pair_comm]
    exact isTransverse_rangeCurve_arcCurve hkk hk true hk _ _ (by
      rw [← hγ, ← hη]; exact h.symm)
  · obtain ⟨-, m, hm⟩ := huniq (r + u) (s + t) (by rw [← hγ, ← hη]; exact h.symm)
    exact ⟨m + ⌊t₀⌋, by push_cast; simp only [t, Int.fract] at hm; linarith⟩
  refine ⟨⟨u, t, hγ, hη⟩, ?_⟩
  -- the path and the loops
  have hmem : γ 0 ∈ quarter g (true, true) := by
    rw [hγ, zero_add, ← hp]
    exact ⟨(arcCurve_coord (s := true) hk (p := R u) ⟨t, hp.symm⟩).2.le, by simp [sign, hz.le]⟩
  set c := (joinedIn_base hmem).somePath
  have hc : range c ⊆ quarter g (true, true) :=
    range_subset_iff.2 (joinedIn_base hmem).somePath_mem
  let la : Path (γ 0) (γ 0) :=
    ⟨⟨fun r => γ r, γ.contMDiff_toFun.continuous.comp continuous_subtype_val⟩, by simp,
      by simpa using γ.periodic 0⟩
  let lb : Path (γ 0) (γ 0) :=
    ⟨⟨fun r => η r, η.contMDiff_toFun.continuous.comp continuous_subtype_val⟩, by simp [h0],
      by simpa [h0] using η.periodic 0⟩
  refine ⟨c, la, lb, fun r => rfl, fun r => rfl, hc, ?_, ?_⟩
  · exact fromPath_arcCurve hk htI c hc la fun r => (hγ r).trans
      (congrArg A.toFun (add_comm (r : ℝ) t))
  · -- the circle, read half a period later, starts in the front quarter
    have h0' : ∀ s, sign s * Real.sin (2 * Real.pi * 0) ≤ 0 := fun s => by simp
    have h2' : ∀ s, sign s * Real.sin (2 * Real.pi * (1 / 2)) ≤ 0 := fun s => by
      rw [sin_turn_half, mul_zero]
    have h1 : R 1 = R 0 := by simpa using R.periodic 0
    obtain ⟨ei, ej⟩ := switch_rangeCurve hkk hk (rangeCurve_mem_quarter hkk hk (h0' false))
      (rangeCurve_mem_quarter hkk hk (h0' true)) (rangeCurve_mem_quarter hkk hk (h2' false))
      (rangeCurve_mem_quarter hkk hk (h2' true))
    have hone : ((1 : ℝ) / 2 + 1 / 2) = 1 := by norm_num
    rw [fromPath_two_quarters (γ := fun r => R (r + 1 / 2))
      (q := (true, true)) (q' := (false, true))
      (R.contMDiff_toFun.continuous.comp (by fun_prop))
      (fun r => by
        show R.toFun (r + 1 + 1 / 2) = R.toFun (r + 1 / 2)
        rw [show r + 1 + 1 / 2 = r + 1 / 2 + 1 by ring, R.periodic])
      (fun r hr => rangeCurve_mem_quarter hkk hk (s := true) (by
        simpa [sign] using sin_turn_nonpos (t := r + 1 / 2)
          ⟨by linarith [hr.1], by linarith [hr.2]⟩))
      (fun r hr => rangeCurve_mem_quarter hkk hk (s := false) (by
        rw [show r + 1 / 2 = r - 1 / 2 + 1 by ring, mul_add, mul_one, Real.sin_add_two_pi]
        simpa [sign] using sin_turn_nonneg (t := r - 1 / 2)
          ⟨by linarith [hr.1], by linarith [hr.2]⟩))
      (by simpa using rangeCurve_mem_quarter hkk hk (h2' true))
      (by simpa using rangeCurve_mem_quarter hkk hk (h2' false))
      (by
        show R ((1 : ℝ) / 2 + 1 / 2) ∈ _
        rw [hone, h1]
        exact rangeCurve_mem_quarter hkk hk (h0' true))
      (by
        show R ((1 : ℝ) / 2 + 1 / 2) ∈ _
        rw [hone, h1]
        exact rangeCurve_mem_quarter hkk hk (h0' false)) huI
      c hc lb (fun r => (hη r).trans (congrArg R.toFun (by ring)))]
    rw [show (loops g).x k = upperLoop g k from rfl, upperLoop, mul_inv_rev, inv_inv,
      show (crossing g (true, true) (false, true) k)⁻¹ = crossing g (false, true) (true, true) k
        from switch_inv _ _]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine (switch_eq_of_joinedIn ?_ _ _ _ _).trans ej
      simp only [zero_add]
      exact JoinedIn.refl ⟨rangeCurve_mem_quarter hkk hk (h2' true),
        rangeCurve_mem_quarter hkk hk (h2' false)⟩
    · refine (switch_eq_of_joinedIn ?_ _ _ _ _).trans ei
      simp only [hone, h1]
      exact JoinedIn.refl ⟨rangeCurve_mem_quarter hkk hk (h0' false),
        rangeCurve_mem_quarter hkk hk (h0' true)⟩

end Canon.StandardSurface

end
