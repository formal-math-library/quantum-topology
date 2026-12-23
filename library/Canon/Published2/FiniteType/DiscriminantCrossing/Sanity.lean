/-
Tests for paths of closed curves that cross the discriminant.
-/
import Canon.Lemmas.Knot.SingularCurvesLinking
import Canon.Lemmas.Knot.SingularLinkMarking
import Canon.Published2.FiniteType.DiscriminantCrossing

/-!
# Tests for paths that cross the discriminant

A path crosses the discriminant at the time `0` exactly when it unfolds a singular link with one
double point.  So the links at the times `1` and `-1` are the two resolutions of the double point.

Two examples: a circle moves into a linked position with a second circle, and a knot changes its
crossing.  These paths do not cross the discriminant once: a path that stays in one place, one on
which the two branches touch and move apart again on the same side, one that returns to the
discriminant, and one that jumps.
-/

namespace Published2.DiscriminantCrossingSanity

open scoped Manifold ContDiff
open Knot FiniteType

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {F : ℝ → Fin n → ℝ → M}

/-- **Unfoldings.**  A path crosses the discriminant exactly when it unfolds a singular link with
one double point. -/
theorem isDiscriminantCrossing_iff : IsDiscriminantCrossing I F ↔
    ∃ K : MarkedSingularLink I M n 1, K.IsUnfolding fun u => F (u 0) := by
  constructor
  · rintro ⟨hF, hL, ⟨K₀, hK₀⟩, hlin⟩
    obtain ⟨K, hK⟩ : ∃ K : MarkedSingularLink I M n 1, K.toFun = F 0 :=
      ⟨⟨K₀, K₀.exists_marking.choose, K₀.exists_marking.choose_spec⟩, hK₀⟩
    refine ⟨K, fun i => ?_, fun i t => (congrFun (congrFun hK i) t).symm, fun u i t => ?_,
      fun u p q => ?_, fun u j hu => ?_⟩
    · exact (hF i).comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
        0).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    · change mfderiv 𝓘(ℝ, ℝ) I (F (u 0) i) t ≠ 0
      by_cases hu : u 0 = 0
      · rw [hu, ← hK]
        exact K.mfderiv_ne_zero i t
      · obtain ⟨L, hL⟩ := hL _ hu
        rw [← hL]
        exact L.mfderiv_ne_zero i t
    · by_cases hu : u 0 = 0
      · have h := K.eq_iff p q
        rw [hK] at h
        simpa [hu, Fin.exists_fin_one] using h
      · obtain ⟨L, hL⟩ := hL _ hu
        have h := L.apply_eq_iff_sameParam p q
        change L.toFun p.1 p.2 = L.toFun q.1 q.2 ↔ _ at h
        rw [hL] at h
        simpa [hu, Fin.exists_fin_one] using h
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      have h := hlin _ _ (K.not_sameParam_branch 0) (by rw [← hK]; exact K.apply_branch 0)
      simpa [hu] using h
  · rintro ⟨K, hF⟩
    have h0 : K.toFun = F 0 := funext fun i => funext fun t => (hF.apply_zero i t).symm
    refine ⟨fun i => ?_, fun u hu => ⟨hF.link (fun _ => u) fun _ => hu, rfl⟩, ⟨K.1, h0⟩,
      fun p q hpq h => ?_⟩
    · exact (hF.contMDiff_uncurry i).comp
        ((contMDiff_pi_space.2 fun _ => contMDiff_fst).prodMk contMDiff_snd)
    · obtain ⟨j, b, -, hp, hq⟩ := ((hF.eq_iff 0 p q).1 h).resolve_left hpq
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have hv {p q : Fin n × ℝ} (h : SameParam p q) :
          velocity I (fun u => F u p.1 p.2) 0 = velocity I (fun u => F u q.1 q.2) 0 :=
        congrArg (velocity I · 0) (funext fun u => hF.apply_eq_of_sameParam (fun _ => u) h)
      have hlin := hF.linearIndependent 0 0 rfl
      simp only [Function.update_self] at hlin
      rw [hv hp, hv hq, show velocity I (F 0 p.1) p.2 = _ from hF.velocity_eq_of_sameParam 0 hp,
        show velocity I (F 0 q.1) q.2 = _ from hF.velocity_eq_of_sameParam 0 hq]
      cases b
      · exact MarkedSingularLink.linearIndependent_swap_neg_sub hlin
      · exact hlin

/-- **Resolutions.**  The links at the times `1` and `-1` are the two resolutions of the singular
link at the time `0`. -/
theorem exists_isUnsignedResolution (h : IsDiscriminantCrossing I F) :
    ∃ (K : MarkedSingularLink I M n 1) (T : (Fin 1 → Bool) → Link I M n),
      K.toFun = F 0 ∧ K.IsUnsignedResolution T ∧ (T fun _ => true).toFun = F 1 ∧
        (T fun _ => false).toFun = F (-1) := by
  obtain ⟨K, hF⟩ := isDiscriminantCrossing_iff.1 h
  exact ⟨K, _, funext fun i => funext fun t => (hF.apply_zero i t).symm, hF.isUnsignedResolution,
    rfl, rfl⟩

/-- The path may be run through backwards. -/
theorem isDiscriminantCrossing_neg (h : IsDiscriminantCrossing I F) :
    IsDiscriminantCrossing I fun u => F (-u) := by
  obtain ⟨K, hF⟩ := isDiscriminantCrossing_iff.1 h
  exact isDiscriminantCrossing_iff.2 ⟨K, by simpa [negCoord] using hF.comp_negCoord 0⟩

/-- A path that stays in one place does not cross the discriminant. -/
theorem not_isDiscriminantCrossing_const (γ : Fin n → ℝ → M) :
    ¬ IsDiscriminantCrossing I fun _ => γ := by
  rintro ⟨-, hL, ⟨K₀, hK₀⟩, -⟩
  obtain ⟨L, hL⟩ := hL 1 one_ne_zero
  let K : MarkedSingularLink I M n 1 :=
    ⟨K₀, K₀.exists_marking.choose, K₀.exists_marking.choose_spec⟩
  refine K.not_sameParam_branch 0 ((L.apply_eq_iff_sameParam _ _).1 ?_)
  rw [hL, ← hK₀]
  exact K.apply_branch 0

end General

section Examples

/-- A knot changes a crossing: the vertical lifts of the plane figure-eight curve. -/
theorem isDiscriminantCrossing_figureEight :
    IsDiscriminantCrossing 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun u (_ : Fin 1) t =>
      !₂[Real.sin t, Real.sin t * Real.cos t, u * Real.cos t] := by
  change IsDiscriminantCrossing _ fun u _ => lemniscateFamily u
  refine isDiscriminantCrossing_iff.2 ⟨.ofContDiff (fun _ => lemniscateCurve) lemniscateBranch
    (fun _ => contDiff_lemniscateCurve) (fun _ => deriv_lemniscateCurve_ne_zero)
    lemniscateCurve_eq_iff_branch lemniscateBranch_injective lemniscateCurve_transversal,
    MarkedSingularLink.isUnfolding_of_contDiff _ _ (fun _ => ?_) (fun _ t => ?_)
      (fun u _ => deriv_lemniscateFamily_ne_zero (u 0)) lemniscateFamily_eq_iff_branch
      fun u j _ => ?_⟩
  · exact contDiff_comp_pi_zero contDiff_lemniscateFamily_uncurry
  · exact congrFun lemniscateFamily_zero t
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [Function.update_self]
    exact lemniscateFamily_transversal (u 0) 0

/-- One component of a link moves through the other one: the second of two circles moves from a
position in which it passes through the disc of the first one to a position beside it. -/
theorem isDiscriminantCrossing_circles :
    IsDiscriminantCrossing 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun u (i : Fin 2) t =>
      if i = 0 then !₂[Real.cos t, Real.sin t, 0]
      else !₂[2 + 2 * u / (1 + u ^ 2) + Real.cos t, 0, Real.sin t] := by
  simp only [← crossingFamily_apply]
  refine isDiscriminantCrossing_iff.2 ⟨.ofContDiff (crossingFamily 0) crossingBranch
    (contDiff_crossingFamily 0) (deriv_crossingFamily_ne_zero 0) crossingFamily_zero_eq_iff_branch
    crossingBranch_injective crossingFamily_zero_transversal,
    MarkedSingularLink.isUnfolding_of_contDiff _ _ (fun i => ?_) (fun _ _ => rfl)
      (fun u => deriv_crossingFamily_ne_zero (u 0)) crossingFamily_eq_iff_branch fun u j hu => ?_⟩
  · exact contDiff_comp_pi_zero (contDiff_crossingFamily_uncurry i)
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [hu, Function.update_self]
    exact crossingFamily_transversal 0

/-- Two branches that touch and move apart again do not cross the discriminant. -/
theorem not_isDiscriminantCrossing_touch :
    ¬ IsDiscriminantCrossing 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun u (_ : Fin 1) t =>
      !₂[Real.sin t, Real.sin t * Real.cos t, u ^ 2 * Real.cos t] := by
  intro h
  have h := h.linearIndependent (0, 0) (0, Real.pi) ?_ (by simp)
  · have hd (t : ℝ) := deriv_lemniscateFamily_sq t
    simp only [lemniscateFamily] at hd
    simp only [velocity_eq_deriv, hd, sub_zero] at h
    exact h.ne_zero 2 rfl
  · rintro ⟨-, m, hm⟩
    exact pi_ne_int_mul_two_pi (-m) (by push_cast; linarith)

/-- A path that returns to the discriminant at the time `1` crosses it twice. -/
theorem not_isDiscriminantCrossing_twice :
    ¬ IsDiscriminantCrossing 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun u (_ : Fin 1) t =>
      !₂[Real.sin t, Real.sin t * Real.cos t, u * (1 - u) * Real.cos t] := by
  intro h
  obtain ⟨L, hL⟩ := h.exists_link 1 one_ne_zero
  obtain ⟨-, m, hm⟩ := (L.apply_eq_iff_sameParam (0, 0) (0, Real.pi)).1 (by simp [hL])
  exact pi_ne_int_mul_two_pi (-m) (by push_cast; linarith)

/-- The knots of the path may not jump from one position to another one. -/
theorem not_isDiscriminantCrossing_jump :
    ¬ IsDiscriminantCrossing 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun u (_ : Fin 1) t =>
      !₂[Real.sin t, Real.sin t * Real.cos t, (if u < 1 then u else u + 1) * Real.cos t] := by
  intro h
  have hc : Continuous fun u : ℝ => if u < 1 then u else u + 1 := by
    convert (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((h.contMDiff 0).continuous.comp (Continuous.prodMk_left (0 : ℝ))) using 2
    simp
  obtain ⟨u, hu, h2⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (3 / 2 : ℝ) ∈ _ by norm_num)
  dsimp only at h2
  split_ifs at h2 with h3
  · linarith
  · linarith [hu.2]

end Examples

end Published2.DiscriminantCrossingSanity
