/-
Filling piecewise affine maps between rims of squares.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.PL.ConeExtension
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall

/-!
# Filling a piecewise affine map of rims

A piecewise affine bijection between the rims of two piecewise affine squares extends over the
squares, by coning from the centres.

## Main results

* `NormalSurfaces.Conjugacy.exists_bijOn_fill`: the extension.
-/

open Set Metric Canon

namespace NormalSurfaces.Conjugacy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A piecewise affine bijection of the square's rim extends to the square. -/
theorem exists_bijOn_cone {ψ : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere 1) (plSphere 1)) :
    ∃ h, IsPiecewiseAffineBijOn h (plBall 2) (plBall 2) ∧ EqOn h ψ (plSphere 1) := by
  have hn : ∀ y ∈ plSphere 1, ‖y‖ = 1 := fun y hy => by
    simpa [plSphere_eq_sphere] using hy
  let Λ : Set ((Fin 2 → ℝ) →ᴬ[ℝ] ℝ) := range fun p : Fin 2 × Bool =>
    ((if p.2 then (1 : ℝ) else -1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) p.1).toContinuousAffineMap
  obtain ⟨h, hh, hval⟩ := exists_isPiecewiseAffineOn_coneOver (isCompact_plSphere 1)
    hψ.isPiecewiseAffineOn (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) (Λ := Λ) (finite_range _)
    (fun y hy => by
      obtain ⟨i, hi⟩ := hy.2
      rcases le_total 0 (y i) with h0 | h0
      · exact ⟨_, ⟨(i, true), rfl⟩, by simp, by simpa [abs_of_nonneg h0] using hi⟩
      · exact ⟨_, ⟨(i, false), rfl⟩, by simp, by simpa [abs_of_nonpos h0] using hi⟩)
    fun y hy z hz s hs t ht he => by
      simp only [sub_zero, zero_add] at he
      have hst : s = t := by
        have := congrArg norm he
        rwa [norm_smul, norm_smul, hn y hy, hn z hz, Real.norm_of_nonneg hs.1.le,
          Real.norm_of_nonneg ht.1.le, mul_one, mul_one] at this
      subst hst
      exact ⟨(smul_right_inj hs.1.ne').1 he, rfl⟩
  have hval' : ∀ y ∈ plSphere 1, ∀ t ∈ Icc (0 : ℝ) 1, h (t • y) = t • ψ y := fun y hy t ht => by
    simpa using hval y hy t ht
  have hdecomp : ∀ x ∈ plBall 2, ∃ y ∈ plSphere 1, ∃ t ∈ Icc (0 : ℝ) 1, t • y = x := fun x hx => by
    rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at hx
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · exact ⟨1, by rw [plSphere_eq_sphere]; simp, 0, left_mem_Icc.2 zero_le_one,
        by rw [zero_smul, norm_eq_zero.1 h0.symm]⟩
    · exact ⟨‖x‖⁻¹ • x, by rw [plSphere_eq_sphere]; simp [norm_smul, h0.ne'], ‖x‖, ⟨h0.le, hx⟩,
        by simp [h0.ne']⟩
  have hcone : coneOver (0 : Fin 2 → ℝ) (plSphere 1) = plBall 2 := by
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      rw [plBall_eq_closedBall, mem_closedBall_zero_iff]
      simpa [norm_smul, hn y hy, abs_of_nonneg ht.1] using ht.2
    · obtain ⟨y, hy, t, ht, rfl⟩ := hdecomp x hx
      simpa using add_smul_mem_coneOver (v := (0 : Fin 2 → ℝ)) hy ht
  refine ⟨h, ⟨hcone ▸ hh, fun x hx => ?_, fun x hx x' hx' he => ?_, fun x hx => ?_⟩,
    fun y hy => by simpa using hval' y hy 1 (right_mem_Icc.2 zero_le_one)⟩
  · obtain ⟨y, hy, t, ht, rfl⟩ := hdecomp x hx
    rw [hval' y hy t ht, plBall_eq_closedBall, mem_closedBall_zero_iff]
    simpa [norm_smul, hn _ (hψ.bijOn.mapsTo hy), abs_of_nonneg ht.1] using ht.2
  · obtain ⟨y, hy, t, ht, rfl⟩ := hdecomp x hx
    obtain ⟨z, hz, s, hs, rfl⟩ := hdecomp x' hx'
    rw [hval' y hy t ht, hval' z hz s hs] at he
    have hts : t = s := by
      have := congrArg norm he
      rwa [norm_smul, norm_smul, hn _ (hψ.bijOn.mapsTo hy), hn _ (hψ.bijOn.mapsTo hz),
        Real.norm_of_nonneg ht.1, Real.norm_of_nonneg hs.1, mul_one, mul_one] at this
    subst hts
    rcases ht.1.eq_or_lt with rfl | h0
    · simp
    · rw [hψ.bijOn.injOn hy hz ((smul_right_inj h0.ne').1 he)]
  · obtain ⟨z, hz, t, ht, rfl⟩ := hdecomp x hx
    obtain ⟨y, hy, rfl⟩ := hψ.bijOn.surjOn hz
    exact ⟨t • y, hcone ▸ by simpa using add_smul_mem_coneOver (v := (0 : Fin 2 → ℝ)) hy ht,
      hval' y hy t ht⟩

/-- A piecewise affine bijection between the rims of two piecewise affine squares extends to one
between the squares. -/
theorem exists_bijOn_fill [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {D : Set E} {D' : Set F}
    {j : (Fin 2 → ℝ) → E} {j' : (Fin 2 → ℝ) → F} {φ : E → F}
    (hj : IsPiecewiseAffineBijOn j (plBall 2) D) (hj' : IsPiecewiseAffineBijOn j' (plBall 2) D')
    (hφ : IsPiecewiseAffineBijOn φ (j '' plSphere 1) (j' '' plSphere 1)) :
    ∃ f, IsPiecewiseAffineBijOn f D D' ∧ EqOn f φ (j '' plSphere 1) := by
  obtain ⟨J, hJ, hJinv⟩ := Ends.exists_symm (ι := Unit) (C := fun _ => plBall 2)
    (fun _ => convex_plBall 2) (fun _ => isCompact_plBall 2) (iUnion_const _).symm hj
  obtain ⟨J', hJ', hJ'inv⟩ := Ends.exists_symm (ι := Unit) (C := fun _ => plBall 2)
    (fun _ => convex_plBall 2) (fun _ => isCompact_plBall 2) (iUnion_const _).symm hj'
  have hS : plSphere 1 ⊆ plBall 2 := plSphere_subset_plBall 1
  have h1 : IsPiecewiseAffineBijOn j (plSphere 1) (j '' plSphere 1) :=
    ⟨hj.isPiecewiseAffineOn.mono hS, (hj.bijOn.injOn.mono hS).bijOn_image⟩
  have h2 : IsPiecewiseAffineBijOn J' (j' '' plSphere 1) (plSphere 1) :=
    ⟨hJ'.isPiecewiseAffineOn.mono (image_subset_iff.2 fun y hy => hj'.bijOn.mapsTo (hS hy)),
      ⟨mapsTo_image_iff.2 fun y hy => by rwa [Function.comp_apply, hJ'inv.1 (hS hy)],
        hJ'.bijOn.injOn.mono (image_subset_iff.2 fun y hy => hj'.bijOn.mapsTo (hS hy)),
        fun y hy => ⟨j' y, mem_image_of_mem j' hy, hJ'inv.1 (hS hy)⟩⟩⟩
  obtain ⟨h, hh, heq⟩ := exists_bijOn_cone ((h2.comp hφ).comp h1)
  refine ⟨j' ∘ h ∘ J, hj'.comp (hh.comp hJ), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [Function.comp_apply, Function.comp_apply, hJinv.1 (hS hy), heq hy]
  obtain ⟨z, hz, hzy⟩ := hφ.bijOn.mapsTo (mem_image_of_mem j hy)
  simp only [Function.comp_apply, ← hzy, hJ'inv.1 (hS hz)]

end NormalSurfaces.Conjugacy
