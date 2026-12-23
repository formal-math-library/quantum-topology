import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PlaneMaps

/-!
# Squeezing the cube inside its column

A motion of space shrinks a box about the closed cube linearly by any factor. The vertical lines
through the box stay vertical lines and are stretched to reach as high as before, and nothing
enters the column over the square from outside.

## Main results

* `Canon.Skein.RibbonTangle.exists_cubeSqueeze`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

/-- A motion that shrinks the box of the points with `|x₀|, |x₂| ≤ a` and `|x₁| ≤ 1 + δ / 4` by
the factor `ε`, that scales the other two coordinates alike and the height increasingly up to
`|x₁| = 1 + δ / 2`, and that lets nothing into the open column below that height. -/
theorem exists_cubeSqueeze {δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (ha' : a < 1) (hε : 0 < ε)
    (hε' : ε ≤ 1) :
    ∃ (h : Space → Space) (f : ℝ → ℝ), IsIsotopicToIdIn (𝓡 3) univ h ∧ ContDiff ℝ ∞ f ∧
      (∀ y, 0 < deriv f y) ∧ (∀ y, |y| ≤ 1 + δ / 4 → f y = ε * y) ∧
      (∀ y, 1 + δ / 2 ≤ |y| → f y = y) ∧
      (∀ v, |h v 0| < 1 → |h v 1| < 1 + δ / 2 → |h v 2| < 1 →
        |v 0| < 1 ∧ |v 1| < 1 + δ / 2 ∧ |v 2| < 1) ∧
      ∀ v, |v 0| ≤ a → |v 1| ≤ 1 + δ / 2 → |v 2| ≤ a →
        h v = !₂[ε * v 0, f (v 1), ε * v 2] := by
  set A : Fin 3 → ℝ := ![a, 1 + δ / 2, a] with hA
  set B : Fin 3 → ℝ := ![1, 1 + δ, 1] with hB
  set A' : Fin 3 → ℝ := ![a, 1 + δ / 4, a] with hA'
  set B' : Fin 3 → ℝ := ![1, 1 + δ / 2, 1] with hB'
  have hab : ∀ i, 0 ≤ A i ∧ A i < B i := fun i => by
    fin_cases i <;> simp [A, B] <;> constructor <;> linarith
  have hab' : ∀ i, 0 ≤ A' i ∧ A' i < B' i := fun i => by
    fin_cases i <;> simp [A', B'] <;> constructor <;> linarith
  have ht : (0 : ℝ) ≤ 1 - ε := by linarith
  have ht' : 1 - ε < 1 := by linarith
  set S₂ := boxSqueeze 2 0 A B (1 - ε)
  set S₀ := boxSqueeze 0 0 A B (1 - ε)
  set S₁ := boxSqueeze 1 0 A' B' (1 - ε)
  set f : ℝ → ℝ := squeezeFun (1 + δ / 4) (1 + δ / 2) (1 - ε) with hf
  have hc : (0 : ℝ) ≤ 1 + δ / 4 := by linarith
  have hcd : 1 + δ / 4 < 1 + δ / 2 := by linarith
  refine ⟨S₁ ∘ S₀ ∘ S₂, f, ?_, ?_, fun y => ?_, fun y hy => ?_, fun y hy => ?_,
    fun v h0 h1 h2 => ?_, fun v h0 h1 h2 => ?_⟩
  · exact (isIsotopicToIdIn_boxSqueeze hab' ht ht' (subset_univ _)).comp
      ((isIsotopicToIdIn_boxSqueeze hab ht ht' (subset_univ _)).comp
        (isIsotopicToIdIn_boxSqueeze hab ht ht' (subset_univ _)))
  · exact (contDiff_squeezeFun _ _).comp (contDiff_const.prodMk contDiff_id)
  · rw [hf, (hasDerivAt_squeezeFun _ _ _ y).deriv]
    exact deriv_squeezeFun_pos hc hcd ht ht' y
  · rw [hf, squeezeFun_of_abs_le hc hcd hy, sub_sub_cancel]
  · simp [f, squeezeFun, evenCutoff_of_le_abs hc hcd hy]
  · simp only [comp_apply] at h0 h1 h2
    refine ⟨lt_of_not_ge fun hge => h0.not_ge ?_, lt_of_not_ge fun hge => h1.not_ge ?_,
      lt_of_not_ge fun hge => h2.not_ge ?_⟩
    · rw [show S₂ v = v from boxSqueeze_eq_self hab (i := 0) (by simpa [B] using hge),
        show S₀ v = v from boxSqueeze_eq_self hab (i := 0) (by simpa [B] using hge),
        boxSqueeze_apply_ne (by decide)]
      exact hge
    · have e : S₀ (S₂ v) 1 = v 1 := by
        rw [boxSqueeze_apply_ne (by decide), boxSqueeze_apply_ne (by decide)]
      rw [show S₁ (S₀ (S₂ v)) = S₀ (S₂ v) from
        boxSqueeze_eq_self hab' (i := 1) (by simpa [B', e] using hge), e]
      exact hge
    · rw [show S₂ v = v from boxSqueeze_eq_self hab (i := 2) (by simpa [B] using hge),
        show S₀ v = v from boxSqueeze_eq_self hab (i := 2) (by simpa [B] using hge),
        boxSqueeze_apply_ne (by decide)]
      exact hge
  · have hA₀ : ∀ i, |v i - (0 : Space) i| ≤ A i := fun i => by
      fin_cases i <;> simp [A, h0, h1, h2]
    have hv₂ : S₂ v = !₂[v 0, v 1, ε * v 2] := by
      ext i
      fin_cases i
      · simpa using boxSqueeze_apply_ne (j := (2 : Fin 3)) (i := 0) (by decide) v
      · simpa using boxSqueeze_apply_ne (j := (2 : Fin 3)) (i := 1) (by decide) v
      · simpa using boxSqueeze_apply_of_inner (j := (2 : Fin 3)) (t := 1 - ε) hab hA₀
    have hshrink : |ε * v 2| ≤ a := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_of_le_one_left (abs_nonneg _) hε').trans h2
    have hA₁ : ∀ i, |S₂ v i - (0 : Space) i| ≤ A i := fun i => by
      rw [hv₂]
      fin_cases i
      exacts [by simpa [A] using h0, by simpa [A] using h1,
        by simpa [A, abs_mul] using hshrink]
    have hv₀ : S₀ (S₂ v) = !₂[ε * v 0, v 1, ε * v 2] := by
      ext i
      fin_cases i
      · simpa [hv₂] using boxSqueeze_apply_of_inner (j := (0 : Fin 3)) (t := 1 - ε) hab hA₁
      · simpa [hv₂] using boxSqueeze_apply_ne (j := (0 : Fin 3)) (i := 1) (by decide) (S₂ v)
      · simpa [hv₂] using boxSqueeze_apply_ne (j := (0 : Fin 3)) (i := 2) (by decide) (S₂ v)
    simp only [comp_apply, hv₀]
    ext i
    fin_cases i
    · simpa using boxSqueeze_apply_ne (j := (1 : Fin 3)) (i := 0) (by decide)
        !₂[ε * v 0, v 1, ε * v 2]
    · have hshrink' : |ε * v 0| ≤ a := by
        rw [abs_mul, abs_of_pos hε]
        exact (mul_le_of_le_one_left (abs_nonneg _) hε').trans h0
      have hcut : boxCutoff 1 A' B' (!₂[ε * v 0, v 1, ε * v 2] - 0) = 1 := by
        refine boxCutoff_eq_one hab' fun i hi => ?_
        fin_cases i
        · simpa [A'] using hshrink'
        · exact absurd rfl hi
        · simpa [A'] using hshrink
      show S₁ !₂[ε * v 0, v 1, ε * v 2] 1 = _
      rw [boxSqueeze_apply_self, hcut]
      simp [A', B', f]
    · simpa using boxSqueeze_apply_ne (j := (1 : Fin 3)) (i := 2) (by decide)
        !₂[ε * v 0, v 1, ε * v 2]

end Canon.Skein.RibbonTangle

end
