/-
Bijections between piecewise-affine circles, and lifts of loops in them.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.Loops
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.ArcCell
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell

/-!
# Maps of piecewise-affine circles

Two parametrised circles are matched by a piecewise-affine bijection that respects the parameters.
A loop may be started at any of its points, the boundary of a cell of dimension two is a loop, and
whether a closed curve in a circle turns does not depend on the parametrisation.

## Main results

* `Canon.MarkedSphere.IsLoopParam.exists_bijOn`, `Canon.MarkedSphere.IsLoopParam.rotate`,
  `Canon.MarkedSphere.IsLoopParam.map`.
* `Canon.MarkedSphere.exists_loopParam_of_cell`.
* `Canon.MarkedSphere.IsLoopParam.exists_lift_other`: lifts in two parametrisations.
* `Canon.MarkedSphere.IsPiecewiseAffineBijOn.prodMap`: products.
-/

noncomputable section

open Set Topology Function

namespace Canon.MarkedSphere

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {S : Set E} {S' : Set F} {γ : ℝ → E} {γ' : ℝ → F}

/-- Products of piecewise-affine bijections. -/
theorem isPiecewiseAffineBijOn_prodMap {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E → F} {g : E' → F'} {s : Set E} {t : Set F}
    {s' : Set E'} {t' : Set F'} (hf : IsPiecewiseAffineBijOn f s t)
    (hg : IsPiecewiseAffineBijOn g s' t') :
    IsPiecewiseAffineBijOn (Prod.map f g) (s ×ˢ s') (t ×ˢ t') := by
  refine ⟨((hf.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ E E').toContinuousAffineMap _) fun _ hz ↦ hz.1).prodMk
    (hg.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ E E').toContinuousAffineMap _) fun _ hz ↦ hz.2)).congr
        fun _ _ ↦ rfl, ⟨hf.bijOn.mapsTo.prodMap hg.bijOn.mapsTo, fun x hx y hy he ↦ ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact Prod.ext (hf.bijOn.injOn hx.1 hy.1 h1) (hg.bijOn.injOn hx.2 hy.2 h2)
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain ⟨x, hx, rfl⟩ := hf.bijOn.surjOn ha
    obtain ⟨y, hy, rfl⟩ := hg.bijOn.surjOn hb
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

namespace IsLoopParam

variable (h : IsLoopParam γ S)
include h

/-- A loop carried by a bijection of its circle. -/
theorem map {ψ : E → F} (hψ : IsPiecewiseAffineBijOn ψ S S') : IsLoopParam (ψ ∘ γ) S' := by
  have hm : MapsTo γ (Icc 0 1) S := fun t ht ↦ h.image ▸ mem_image_of_mem γ ht
  refine ⟨hψ.isPiecewiseAffineOn.comp h.pl hm,
    hψ.bijOn.injOn.comp h.injOn (hm.mono_left Ico_subset_Icc_self), congrArg ψ h.closed, ?_⟩
  rw [image_comp, h.image, hψ.bijOn.image_eq]

/-- A loop started at another of its points. -/
theorem rotate (s₀ : ℝ) : IsLoopParam (fun t ↦ loopCover γ (t + s₀)) S := by
  refine ⟨((h.isPiecewiseAffineOn_loopCover (isCompact_Icc.image (continuous_add_const s₀))).comp
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ s₀) _)
    fun t ht ↦ mem_image_of_mem (fun x ↦ x + s₀) ht).congr fun t _ ↦ rfl,
    fun s hs t ht he ↦ ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := h.loopCover_eq_iff.1 he
    have h1 : |(k : ℝ)| < ((1 : ℤ) : ℝ) := by
      push_cast
      exact abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    rw [← Int.cast_abs, Int.cast_lt, Int.abs_lt_one_iff] at h1
    subst h1
    simpa using hk
  · exact h.loopCover_eq_iff.2 ⟨-1, by push_cast; ring⟩
  · refine Subset.antisymm (image_subset_iff.2 fun t _ ↦ h.loopCover_mem _) fun y hy ↦ ?_
    obtain ⟨s, hs, rfl⟩ := h.image.ge hy
    refine ⟨Int.fract (s - s₀), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [← h.loopCover_eq hs]
    exact h.loopCover_eq_iff.2 ⟨-⌊s - s₀⌋, by rw [Int.fract]; push_cast; ring⟩

/-- The line over a loop started at another point. -/
theorem loopCover_rotate (s₀ s : ℝ) :
    loopCover (fun t ↦ loopCover γ (t + s₀)) s = loopCover γ (s + s₀) :=
  h.loopCover_eq_iff.2 ⟨-⌊s⌋, by rw [Int.fract]; push_cast; ring⟩

/-- Finitely many affine sections on the unit segment. -/
theorem exists_segment_sections [FiniteDimensional ℝ E] : ∃ Sec : Set (E →ᴬ[ℝ] ℝ), Sec.Finite ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ a ∈ Sec, a (γ t) = t := by
  obtain ⟨Sec, hSec, hsec⟩ := h.exists_sections
  choose M hM using fun p : E →ᴬ[ℝ] ℝ ↦
    h.isCompact.exists_bound_of_continuousOn p.continuous.continuousOn
  obtain ⟨C, hC⟩ := (hSec.image M).bddAbove
  refine ⟨image2 (fun (k : ℤ) p ↦ ContinuousAffineMap.const ℝ E (k : ℝ) + p)
    (Icc ⌊-C⌋ ⌈1 + C⌉) Sec, (finite_Icc _ _).image2 _ hSec, fun t ht ↦ ?_⟩
  obtain ⟨p, hp, k, hk⟩ := hsec t
  rw [h.loopCover_eq ht] at hk
  have h2 := abs_le.1 (Real.norm_eq_abs _ ▸ hM p (γ t) (h.image ▸ mem_image_of_mem γ ht))
  have h3 := hC (mem_image_of_mem M hp)
  refine ⟨_, mem_image2_of_mem (a := k) ⟨?_, ?_⟩ hp, by simp [← hk]⟩
  · have : ((⌊-C⌋ : ℤ) : ℝ) ≤ k := (Int.floor_le _).trans (by linarith [ht.1])
    exact Int.cast_le.1 this
  · have : (k : ℝ) ≤ ((⌈1 + C⌉ : ℤ) : ℝ) := (show (k : ℝ) ≤ 1 + C by linarith [ht.2]).trans
      (Int.le_ceil _)
    exact Int.cast_le.1 this

/-- **Circles with parameters.**  Two loops are matched by a bijection of their circles. -/
theorem exists_bijOn [FiniteDimensional ℝ E] (h' : IsLoopParam γ' S') :
    ∃ ψ, IsPiecewiseAffineBijOn ψ S S' ∧ ∀ s, ψ (loopCover γ s) = loopCover γ' s := by
  obtain ⟨Sec, hSec, hsec⟩ := h.exists_segment_sections
  have hfib : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ t = γ t' → γ' t = γ' t' := by
    intro t ht t' ht' he
    rw [← h.loopCover_eq ht, ← h.loopCover_eq ht', h.loopCover_eq_iff] at he
    rw [← h'.loopCover_eq ht, ← h'.loopCover_eq ht']
    exact h'.loopCover_eq_iff.2 he
  obtain ⟨ψ, hψ, hψγ⟩ :=
    exists_descend isCompact_Icc h.pl h.image hSec hsec (g := γ') h'.pl hfib
  have hval : ∀ s, ψ (loopCover γ s) = loopCover γ' s := fun s ↦
    hψγ _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  refine ⟨ψ, ⟨hψ, fun y hy ↦ ?_, fun y hy y' hy' he ↦ ?_, fun z hz ↦ ?_⟩, hval⟩
  · obtain ⟨t, ht, rfl⟩ := h.image.ge hy
    rw [hψγ t ht]
    exact h'.image ▸ mem_image_of_mem γ' ht
  · obtain ⟨t, ht, rfl⟩ := h.image.ge hy
    obtain ⟨t', ht', rfl⟩ := h.image.ge hy'
    rw [hψγ t ht, hψγ t' ht', ← h'.loopCover_eq ht, ← h'.loopCover_eq ht',
      h'.loopCover_eq_iff] at he
    rw [← h.loopCover_eq ht, ← h.loopCover_eq ht']
    exact h.loopCover_eq_iff.2 he
  · obtain ⟨t, ht, rfl⟩ := h'.image.ge hz
    exact ⟨γ t, h.image ▸ mem_image_of_mem γ ht, hψγ t ht⟩

/-- **The parametrisation does not matter.**  A closed curve in the circle whose lift in one
parametrisation is closed has closed lifts in every other, starting at zero where it starts at the
first point. -/
theorem exists_lift_other {γ₂ : ℝ → E} (h₂ : IsLoopParam γ₂ S) {v : ℝ → E} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hfv : ∀ t ∈ Icc (0 : ℝ) 1, loopCover γ (f t) = v t)
    (hf01 : f 0 = f 1) (hv0 : v 0 = γ₂ 0) :
    ∃ f' : ℝ → ℝ, ContinuousOn f' (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, loopCover γ₂ (f' t) = v t) ∧ f' 0 = 0 ∧ f' 1 = 0 := by
  obtain ⟨s₀, hs₀I, hs₀⟩ := h₂.image.ge (h.loopCover_mem (f 0))
  rw [← h₂.loopCover_eq hs₀I] at hs₀
  obtain ⟨g, hg, hg0, hgl⟩ :=
    h₂.exists_lift h.continuous_loopCover h.loopCover_mem (z₀ := f 0) hs₀
  have h0 : loopCover γ₂ (g (f 0)) = γ₂ 0 := by
    rw [hgl, hfv 0 (left_mem_Icc.2 zero_le_one), hv0]
  rw [← h₂.loopCover_eq (left_mem_Icc.2 zero_le_one), h₂.loopCover_eq_iff] at h0
  obtain ⟨k, hk⟩ := h0
  refine ⟨fun t ↦ g (f t) - k, (hg.comp_continuousOn hf).sub continuousOn_const,
    fun t ht ↦ ?_, by simp [hk], by simp [← hf01, hk]⟩
  rw [← hfv t ht, ← hgl, h₂.loopCover_eq_iff]
  exact ⟨-k, by push_cast; ring⟩

end IsLoopParam

/-- The boundary of a cell of dimension two is a loop. -/
theorem exists_loopParam_of_cell {A R : Set E} (hA : Ends.IsPLCell 1 A R) :
    ∃ γ, IsLoopParam γ R := by
  obtain ⟨j, hj, rfl⟩ := hA
  have hp : (![1, 0] : Fin 2 → ℝ) ∈ plSphere 1 :=
    ⟨fun i ↦ by fin_cases i <;> simp, 0, by simp⟩
  obtain ⟨δ, hδ, hinj, himg, h0, h4⟩ := Ends.exists_loop_plSphere hp
  have hjs : IsPiecewiseAffineBijOn j (plSphere 1) (j '' plSphere 1) :=
    ⟨hj.isPiecewiseAffineOn.mono (plSphere_subset_plBall 1),
      (hj.bijOn.injOn.mono (plSphere_subset_plBall 1)).bijOn_image⟩
  have hm : MapsTo (fun t : ℝ ↦ 4 * t) (Icc 0 1) (Icc 0 4) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hδl : IsLoopParam (fun t ↦ δ (4 * t)) (plSphere 1) := by
    refine ⟨(hδ.comp (isPiecewiseAffineOn_continuousAffineMap
      ((4 : ℝ) • ContinuousAffineMap.id ℝ ℝ) _) hm).congr fun t _ ↦ by simp,
      fun s hs t ht he ↦ ?_, by simp [h0, h4], ?_⟩
    · have := hinj ⟨by linarith [hs.1], by linarith [hs.2]⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ he
      linarith
    · rw [← image_image δ fun t : ℝ ↦ 4 * t, image_mul_left_Icc (by norm_num) zero_le_one,
        mul_zero, mul_one, himg]
  exact ⟨_, hδl.map hjs⟩

end Canon.MarkedSphere
