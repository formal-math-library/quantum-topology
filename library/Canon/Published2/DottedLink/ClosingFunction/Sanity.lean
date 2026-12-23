import Canon.Published2.DottedLink.ClosingFunction
import Canon.Lemmas.Manifold.HandleOrderModels

/-!
# Tests for closing functions
-/

namespace Published2.DottedLink

open Metric Set Manifold Manifold.HandleModels
open scoped Manifold ContDiff

/-- The critical points of the height of the four-sphere are the two poles. -/
private theorem isCriticalPoint_sphereFun_iff (v x : S4) :
    IsCriticalPoint (𝓡 4) (sphereFun v 30) x ↔ x = v ∨ x = -v := by
  obtain ⟨hpg, hz, -⟩ := sphere_pseudoGradient v
  have hx : sphereField v x = 0 ↔ x = v ∨ x = -v := Set.ext_iff.1 hz x
  rw [← hx]
  refine ⟨hpg.eq_zero x, fun h => ?_⟩
  by_contra hc
  have := hpg.pos x hc
  rw [h, map_zero] at this
  exact lt_irrefl _ this

/-- The profile of the height is at least `1` off the unit interval. -/
private theorem one_le_profile {r : ℝ} (hr : 1 ≤ r) : 1 ≤ profile 30 r := by
  have h1 : 16 / r ≤ 16 := div_le_self (by norm_num) hr
  have h2 := Real.smoothTransition.nonneg (r - 1)
  have h3 := Real.smoothTransition.le_one (r - 1)
  rw [profile]
  nlinarith

/-- The four-sphere is the ball, below the level `1` of a height function, closed up by a
4-handle. -/
theorem isClosingFunction_sphere (v : S4) :
    IsClosingFunction ((stereo v).symm '' ball 0 1) 0 0 (sphereFun v 30) 1 := by
  obtain ⟨hpg, hz, h4, h0⟩ := sphere_pseudoGradient v
  have hc := isCriticalPoint_sphereFun_iff v
  have hv : sphereFun v 30 v = 30 := sphereFun_self v 30
  have hv' : sphereFun v 30 (-v) = 0 := sphereFun_neg v 30
  refine ⟨hpg.isMorseFunction, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_ofPred_eq, mem_image, mem_ball_zero_iff]
    constructor
    · intro hx
      have hxv : x ≠ v := by
        rintro rfl
        rw [hv] at hx
        norm_num at hx
      refine ⟨stereo v x, ?_, (stereo v).left_inv (mem_stereo_source.2 hxv)⟩
      rw [sphereFun, if_neg hxv] at hx
      by_contra hc
      exact hx.not_ge (one_le_profile (one_le_pow₀ (not_lt.1 hc)))
    · rintro ⟨y, hy, rfl⟩
      have hs : (stereo v).symm y ∈ (stereo v).source := (stereo v).map_target (by simp [stereo])
      rw [sphereFun, if_neg (mem_stereo_source.1 hs), (stereo v).right_inv (by simp [stereo])]
      have h1 : ‖y‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg y)).2 hy
      rwa [profile_of_le_one _ h1.le]
  · intro x y hx hy hxy
    rcases (hc x).1 hx with rfl | rfl <;> rcases (hc y).1 hy with rfl | rfl <;>
      simp_all
  · intro x hx
    rcases (hc x).1 hx with rfl | rfl
    · exact Or.inr ⟨by rw [hv]; norm_num, by omega⟩
    · exact Or.inl ⟨by rw [hv']; norm_num, by omega⟩
  · refine ⟨-v, ⟨(hc _).2 (Or.inr rfl), h0⟩, fun q ⟨hq, hqi⟩ => ?_⟩
    rcases (hc q).1 hq with rfl | rfl
    · omega
    · rfl
  all_goals try
    rw [Nat.cast_zero, encard_eq_zero]
    refine eq_empty_of_forall_notMem fun q ⟨hq, hqi⟩ => ?_
    rcases (hc q).1 hq with rfl | rfl <;> omega
  refine ⟨v, ⟨(hc _).2 (Or.inl rfl), h4⟩, fun q ⟨hq, hqi⟩ => ?_⟩
  rcases (hc q).1 hq with rfl | rfl
  · rfl
  · omega

/-- The critical points of the height of `S¹ × S³`, with their indices and values. -/
private theorem prod_cases (v₁ : Sn 1) (v₃ : Sn 3) {p : S1S3} :
    IsCriticalPoint (𝓡 4) (prodFun v₁ v₃) p ↔
      (p = (-v₁, -v₃) ∧ morseIndexB (𝓡 4) (prodFun v₁ v₃) p = 0 ∧ prodFun v₁ v₃ p = 0) ∨
      (p = (v₁, -v₃) ∧ morseIndexB (𝓡 4) (prodFun v₁ v₃) p = 1 ∧ prodFun v₁ v₃ p = 30) ∨
      (p = (-v₁, v₃) ∧ morseIndexB (𝓡 4) (prodFun v₁ v₃) p = 3 ∧ prodFun v₁ v₃ p = 60) ∨
      (p = (v₁, v₃) ∧ morseIndexB (𝓡 4) (prodFun v₁ v₃) p = 4 ∧ prodFun v₁ v₃ p = 90) := by
  obtain ⟨hpg, hz, h0, h1, h3, h4⟩ := prod_pseudoGradient v₁ v₃
  have hc : IsCriticalPoint (𝓡 4) (prodFun v₁ v₃) p ↔ p ∈ poles v₁ v₃ := by
    rw [← hz]
    refine ⟨hpg.eq_zero p, fun h => ?_⟩
    by_contra hc
    have := hpg.pos p hc
    rw [h, map_zero] at this
    exact lt_irrefl _ this
  rw [hc]
  constructor
  · obtain ⟨p₁, p₃⟩ := p
    rintro ⟨rfl | rfl, rfl | rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, h4, by simp [prodFun]; norm_num⟩))
    · exact Or.inr (Or.inl ⟨rfl, h1, by simp [prodFun]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h3, by simp [prodFun]⟩))
    · exact Or.inl ⟨rfl, h0, by simp [prodFun]⟩
  · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact ⟨Or.inr rfl, Or.inr rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- The manifold `S¹ × S³` is the part below the level `45` of a height function, a 0-handle with a
1-handle, closed up by a 3-handle and a 4-handle. -/
theorem isClosingFunction_prod (v₁ : Sn 1) (v₃ : Sn 3) :
    IsClosingFunction {x | prodFun v₁ v₃ x < 45} 1 0 (prodFun v₁ v₃) 45 := by
  obtain ⟨hpg, -, h0, h1, -, h4⟩ := prod_pseudoGradient v₁ v₃
  have hc := @prod_cases v₁ v₃
  refine ⟨hpg.isMorseFunction, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    rcases hc.1 hx with ⟨-, hi, ha⟩ | ⟨-, hi, ha⟩ | ⟨-, hi, ha⟩ | ⟨-, hi, ha⟩ <;>
      rcases hc.1 hy with ⟨-, hj, hb⟩ | ⟨-, hj, hb⟩ | ⟨-, hj, hb⟩ | ⟨-, hj, hb⟩ <;>
        first | omega | (rw [ha, hb]; norm_num)
  · intro x hx
    rcases hc.1 hx with ⟨-, hi, ha⟩ | ⟨-, hi, ha⟩ | ⟨-, hi, ha⟩ | ⟨-, hi, ha⟩ <;>
      rw [hi, ha] <;> norm_num
  · refine ⟨(-v₁, -v₃), ⟨hc.2 (Or.inl ⟨rfl, h0, by simp [prodFun]⟩), h0⟩, fun q ⟨hq, hqi⟩ => ?_⟩
    rcases hc.1 hq with ⟨hp, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ <;> first | exact hp | omega
  · refine (encard_eq_one.2 ⟨(v₁, -v₃), ?_⟩).trans (by simp)
    ext q
    constructor
    · rintro ⟨hq, hqi⟩
      rcases hc.1 hq with ⟨-, hi, -⟩ | ⟨hp, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ <;>
        first | exact hp | omega
    · rintro rfl
      exact ⟨hc.2 (Or.inr (Or.inl ⟨rfl, h1, by simp [prodFun]⟩)), h1⟩
  · rw [Nat.cast_zero, encard_eq_zero]
    refine eq_empty_of_forall_notMem fun q ⟨hq, hqi⟩ => ?_
    rcases hc.1 hq with ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ <;> omega
  · refine ⟨(v₁, v₃), ⟨hc.2 (Or.inr (Or.inr (Or.inr ⟨rfl, h4, ?_⟩))), h4⟩, fun q ⟨hq, hqi⟩ => ?_⟩
    · simp [prodFun]
      norm_num
    · rcases hc.1 hq with ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨hp, hi, -⟩ <;>
        first | exact hp | omega

/-- The function and the level determine the handlebody and the numbers of its handles. -/
theorem IsClosingFunction.eq {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] {U U' : Set W}
    {k₁ k₂ k₁' k₂' : ℕ} {f : W → ℝ} {b : ℝ} (h : IsClosingFunction U k₁ k₂ f b)
    (h' : IsClosingFunction U' k₁' k₂' f b) : U = U' ∧ k₁ = k₁' ∧ k₂ = k₂' :=
  ⟨h.sublevel_eq.symm.trans h'.sublevel_eq,
    by exact_mod_cast h.encard_index_one.symm.trans h'.encard_index_one,
    by exact_mod_cast h.encard_index_two.symm.trans h'.encard_index_two⟩

/-- The 3-handles and the 4-handle lie above the level. -/
theorem IsClosingFunction.lt_iff {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] {U : Set W} {k₁ k₂ : ℕ}
    {f : W → ℝ} {b : ℝ} (h : IsClosingFunction U k₁ k₂ f b) {x : W}
    (hx : IsCriticalPoint (𝓡 4) f x) : b < f x ↔ 3 ≤ morseIndexB (𝓡 4) f x := by
  rcases h.index_le_two_or x hx with h' | h'
  · exact iff_of_false h'.1.not_gt (by omega)
  · exact iff_of_true h'.1 h'.2

end Published2.DottedLink
