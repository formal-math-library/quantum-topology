/-
A sutured ball has at most one Spin^c structure.
-/
import Canon.Lemmas.Sutured.Spinc.PunctureMove
import Canon.Lemmas.Sutured.Spinc.RelBoundary
import Canon.Manifold.Models.ClosedBallFrame

/-!
# `Spin^c` structures of a ball

On a sutured ball without tori two compatible fields are homotopic off the centre: each is pushed
radially to its values on the sphere, where their straight segment has no zero.  So all compatible
fields are homologous and `Spin^c` of the ball has at most one element.

## Main results

* `Sutured.SuturedManifold.areHomologousFields_closedBall`: all compatible fields are homologous.
* `Sutured.SuturedManifold.subsingleton_spinc_closedBall`: `Spin^c` of a ball is a subsingleton.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Sutured.SuturedManifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {o : Manifold.Orientation (𝓡∂ 3) (ClosedBall 3)} {γ : SuturedManifold o}
  {u v : ∀ x : ClosedBall 3, TangentSpace (𝓡∂ 3) x}

/-- The radial push of a point off the centre towards the sphere, by the amount `s`. -/
private theorem exists_radialPush :
    ∃ r : ℝ → ClosedBall 3 → ClosedBall 3,
      ContinuousOn (fun q : ℝ × ClosedBall 3 => r q.1 q.2) (univ ×ˢ {y | y.val ≠ 0}) ∧
      (∀ y, y.val ≠ 0 → r 0 y = y) ∧
      (∀ s y, ‖y.val‖ = 1 → r s y = y) ∧ ∀ y, y.val ≠ 0 → ‖(r 1 y).val‖ = 1 := by
  classical
  let w : ℝ → ClosedBall 3 → E3 := fun s y =>
    ((1 - (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) +
      (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) * ‖y.val‖⁻¹) • y.val
  have hw : ∀ s y, ‖w s y‖ ≤ 1 := by
    intro s y
    obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one s).2
    simp only [w, norm_smul]
    set c : ℝ := (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
    have hn := y.norm_val_le
    have hinv : (0 : ℝ) ≤ ‖y.val‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    rw [Real.norm_of_nonneg (by nlinarith [mul_nonneg h0 hinv]), add_mul, mul_assoc]
    have h2 : ‖y.val‖⁻¹ * ‖y.val‖ ≤ 1 := inv_mul_le_one
    nlinarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left h2 h0]
  refine ⟨fun s y => ClosedBall.mk (w s y) (hw s y), ?_, fun y _ => ?_, fun s y hy => ?_,
    fun y hy => ?_⟩
  · rw [ClosedBall.isEmbedding_val.isInducing.continuousOn_iff]
    show ContinuousOn (fun q : ℝ × ClosedBall 3 => w q.1 q.2) _
    have hv : ContinuousOn (fun q : ℝ × ClosedBall 3 => q.2.val) (univ ×ˢ {y | y.val ≠ 0}) :=
      (ClosedBall.continuous_val.comp continuous_snd).continuousOn
    have hp : ContinuousOn (fun q : ℝ × ClosedBall 3 => (projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ))
        (univ ×ˢ {y | y.val ≠ 0}) :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).continuousOn
    exact ((continuousOn_const.sub hp).add
      (hp.mul (hv.norm.inv₀ fun q hq => norm_ne_zero_iff.2 hq.2))).smul hv
  · ext1; simp [w]
  · ext1; simp [w, hy]
  · simp [w, norm_smul, norm_ne_zero_iff.2 hy]

/-- All compatible fields of a sutured ball without tori are homologous. -/
theorem areHomologousFields_closedBall (hT : γ.tori = ∅) (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v) : γ.AreHomologousFields u v := by
  refine areHomologousFields_of_homotopy_off_point hu hv fun x =>
    ⟨ClosedBall.mk 0 (by simp), by simp [ClosedBall.interior_eq], ?_, ?_⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  set D : Set (ClosedBall 3) := connectedComponent x \ {ClosedBall.mk 0 (by simp)}
  have hD : ∀ y ∈ D, y.val ≠ 0 := fun y hy h => hy.2 (ClosedBall.ext (by simpa using h))
  obtain ⟨r, hr, hr0, hrs, hr1⟩ := exists_radialPush
  let T := ClosedBall.tangentHomeomorph (n := 3)
  let u' : ClosedBall 3 → E3 := u
  let v' : ClosedBall 3 → E3 := v
  let U : ClosedBall 3 → E3 := fun y => ClosedBall.derivEquiv y (u' y)
  let V : ClosedBall 3 → E3 := fun y => ClosedBall.derivEquiv y (v' y)
  have hUc : Continuous U :=
    (continuous_snd.comp (T.continuous.comp hu.1)).congr fun y =>
      (ClosedBall.derivEquiv_apply y (u' y)).symm
  have hVc : Continuous V :=
    (continuous_snd.comp (T.continuous.comp hv.1)).congr fun y =>
      (ClosedBall.derivEquiv_apply y (v' y)).symm
  -- first `u` is pushed out, then the straight segment is run, then `v` is pushed back
  let a : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one (3 * t - 1) : ℝ)
  let m : ℝ → ℝ := fun t => min (min (3 * t) (3 - 3 * t)) 1
  let W : ℝ → ClosedBall 3 → E3 := fun t y =>
    (1 - a t) • U (r (m t) y) + a t • V (r (m t) y)
  have ha : ∀ t, a t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one (3 * t - 1)).2
  have hac : Continuous a := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  have hWc : ContinuousOn (fun q : ℝ × ClosedBall 3 => W q.1 q.2) (Icc 0 1 ×ˢ D) := by
    have hR : ContinuousOn (fun q : ℝ × ClosedBall 3 => r (m q.1) q.2) (Icc 0 1 ×ˢ D) :=
      hr.comp (f := fun q : ℝ × ClosedBall 3 => (m q.1, q.2)) (by fun_prop)
        fun q hq => ⟨mem_univ _, hD _ hq.2⟩
    have h1 : Continuous fun q : ℝ × ClosedBall 3 => a q.1 := hac.comp continuous_fst
    have h0 : Continuous fun q : ℝ × ClosedBall 3 => 1 - a q.1 := continuous_const.sub h1
    exact (h0.continuousOn.smul (hUc.comp_continuousOn hR)).add
      (h1.continuousOn.smul (hVc.comp_continuousOn hR))
  have hlin : ∀ (p : ClosedBall 3) (c : ℝ), (1 - c) • U p + c • V p =
      ClosedBall.derivEquiv p ((1 - c) • u' p + c • v' p) := fun p c => by
    simp only [U, V, map_add, map_smul]
  let G : ℝ → ∀ y : ClosedBall 3, TangentSpace (𝓡∂ 3) y := fun t y =>
    (ClosedBall.derivEquiv y).symm (W t y)
  refine ⟨G, ?_, fun t ht y hy => ?_, fun y hy => ?_⟩
  · refine (T.symm.continuous.comp_continuousOn (continuousOn_snd.prodMk hWc)).congr fun q _ => ?_
    exact (ClosedBall.tangentHomeomorph_symm_apply q.2 _).symm
  · refine ⟨fun h => ?_, ?_⟩
    · have hW : W t y = 0 := (LinearEquiv.map_eq_zero_iff
        (ClosedBall.derivEquiv y).symm.toLinearEquiv).1 h
      simp only [W, hlin] at hW
      have hz : (1 - a t) • u (r (m t) y) + a t • v (r (m t) y) = 0 :=
        (LinearEquiv.map_eq_zero_iff (ClosedBall.derivEquiv (r (m t) y)).toLinearEquiv).1 hW
      by_cases h1 : m t = 1
      · refine (hu.2.2.1 (r (m t) y)).segment_ne_zero ⟨?_, by simp [hT]⟩ (hu.2.1 _) (hv.2.2.1 _)
          (ha t) hz
        rw [ClosedBall.boundary_eq, h1]
        exact hr1 y (hD y hy)
      · rcases le_or_gt (3 * t) 1 with h2 | h2
        · have : a t = 0 := by
            simp only [a]
            rw [projIcc_of_le_left _ (by linarith)]
          exact hu.2.1 _ (by simpa [this] using hz)
        · have h3 : 2 ≤ 3 * t := by
            by_contra hc
            exact h1 (min_eq_right (le_min h2.le (by linarith [not_le.1 hc])))
          have : a t = 1 := by
            simp only [a]
            rw [projIcc_of_right_le _ (by linarith)]
          exact hv.2.1 _ (by simpa [this] using hz)
    · by_cases hb : ‖y.val‖ = 1
      · have e : G t y = (1 - a t) • u y + a t • v y := by
          simp only [G, W, hrs _ y hb, hlin]
          exact (ClosedBall.derivEquiv y).symm_apply_apply _
        rw [e]
        exact (hu.2.2.1 y).segment (hv.2.2.1 y) (ha t)
      · refine isBoundaryVector_of_isInteriorPoint ?_ _
        rw [ClosedBall.interior_eq]
        exact lt_of_le_of_ne y.norm_val_le hb
  · have h0 : a 0 = 0 ∧ m 0 = 0 := ⟨by simp [a, projIcc_of_le_left], by simp [m]⟩
    have h1 : a 1 = 1 ∧ m 1 = 0 := ⟨by norm_num [a, projIcc_of_right_le], by norm_num [m]⟩
    constructor
    · simp only [G, W, h0.1, h0.2, hr0 y (hD y hy), hlin]
      exact ((ClosedBall.derivEquiv y).symm_apply_apply _).trans (by
        show (1 - (0 : ℝ)) • u y + (0 : ℝ) • v y = u y
        module)
    · simp only [G, W, h1.1, h1.2, hr0 y (hD y hy), hlin]
      exact ((ClosedBall.derivEquiv y).symm_apply_apply _).trans (by
        show (1 - (1 : ℝ)) • u y + (1 : ℝ) • v y = v y
        module)

/-- A sutured ball without tori has at most one `Spin^c` structure. -/
theorem subsingleton_spinc_closedBall (hT : γ.tori = ∅) : Subsingleton γ.Spinc :=
  ⟨fun s t => Quot.induction_on₂ s t fun a b =>
    Quot.sound (areHomologousFields_closedBall hT a.2 b.2)⟩

end Sutured.SuturedManifold
