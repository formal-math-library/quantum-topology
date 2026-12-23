import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Loops bounding discs

A loop `ℓ : ℝ → X` of period one bounds a disc in a set `s` when a map of the closed unit disc of
`ℂ` into `s`, continuous there, is `ℓ t` at the point of angle `t` turns. Such discs are made from
maps of the square, are carried along homotopies and along maps of the circle to itself, and exist
for all loops of simply connected spaces.

## Main results

* `Canon.exists_loopDisc_of_square`, `Canon.exists_disc_of_homotopy`, `Canon.exists_disc_reparam`,
  `Canon.exists_disc_of_simplyConnected`.
-/

open Set Metric Function Topology
open scoped unitInterval Real

noncomputable section

namespace Canon

variable {X : Type*} [TopologicalSpace X] {s : Set X} {ℓ : ℝ → X}

/-- The point of angle `t` turns on the unit circle has length one. -/
theorem norm_exp_turn (t : ℝ) : ‖Complex.exp (2 * π * Complex.I * t)‖ = 1 := by
  rw [show (2 * π * Complex.I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- A map of the square which is constant at radius zero and periodic in the angle gives a disc
bounded by its top edge. -/
theorem exists_loopDisc_of_square (G : C(I × I, X)) (h0 : ∀ θ, G (0, θ) = G (0, 0))
    (h1 : ∀ ρ, G (ρ, 1) = G (ρ, 0)) (hs : ∀ q, G q ∈ s) (hℓ : Periodic ℓ 1)
    (hG : ∀ θ : I, G (1, θ) = ℓ θ) :
    ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = ℓ t := by
  classical
  obtain ⟨F, hF⟩ := exists_disc_lift G h0 h1
  set L := Complex.orthonormalBasisOneI.repr with hL
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, L z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz => by simpa using hz
  refine ⟨fun z => if h : L z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then F ⟨L z, h⟩
    else G (0, 0), ?_, fun z hz => ?_, fun t => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (F.continuous.comp
      ((L.continuous.comp continuous_subtype_val).subtype_mk fun z => hmem z.1 z.2)) fun z => ?_
    simp only [domRestrict_apply, dif_pos (hmem z.1 z.2)]
    rfl
  · simp only [dif_pos (hmem z hz)]
    obtain ⟨q, hq⟩ := surjective_discPolar ⟨L z, hmem z hz⟩
    rw [← hq, hF]
    exact hs q
  · have hz : Complex.exp (2 * π * Complex.I * t) ∈ closedBall (0 : ℂ) 1 := by
      simpa using (norm_exp_turn t).le
    simp only [dif_pos (hmem _ hz)]
    set θ : I := ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hq : discPolar (1, θ) = ⟨_, hmem _ hz⟩ := by
      refine Subtype.ext ?_
      rw [coe_discPolar]
      show turnPolar (Int.fract t, (1 : ℝ)) = L _
      rw [turnPolar, ← hL]
      refine congrArg L ?_
      have h : (2 * π * Complex.I * t : ℂ) =
          (2 * π * Int.fract t : ℝ) * Complex.I + (⌊t⌋ : ℂ) * (2 * π * Complex.I) := by
        conv_lhs => rw [← Int.floor_add_fract t]
        push_cast
        ring
      rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
      simp
    rw [← hq, hF, hG]
    show ℓ (Int.fract t) = ℓ t
    rw [← Int.self_sub_floor, ← mul_one (⌊t⌋ : ℝ)]
    exact hℓ.sub_int_mul_eq _

/-- A disc pulled back along a map of the circle to itself. -/
theorem exists_disc_reparam {D : ℂ → X} (hD : ContinuousOn D (closedBall 0 1))
    (hs : ∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) {w : ℝ → ℂ} (hw : Continuous w)
    (hp : Periodic w 1) (h1 : ∀ t, ‖w t‖ = 1) :
    ∃ D' : ℂ → X, ContinuousOn D' (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, D' z ∈ s) ∧
      ∀ t : ℝ, D' (Complex.exp (2 * π * Complex.I * t)) = D (w t) := by
  have hmem : ∀ q : I × I, ((q.1 : ℝ) : ℂ) * w q.2 ∈ closedBall (0 : ℂ) 1 := fun q => by
    simpa [h1, abs_of_nonneg q.1.2.1] using q.1.2.2
  refine exists_loopDisc_of_square ⟨fun q => D (((q.1 : ℝ) : ℂ) * w q.2),
    hD.comp_continuous (by fun_prop) hmem⟩ (fun θ => by simp) (fun ρ => ?_)
    (fun q => hs _ (hmem q)) (fun t => congrArg D (hp t)) fun θ => by simp
  simp [show w 1 = w 0 by simpa using hp 0]

/-- A disc with a collar round it swept out by a homotopy of the boundary loop. -/
theorem exists_disc_of_homotopy {D : ℂ → X} (hD : ContinuousOn D (closedBall 0 1))
    (hs : ∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) {H : ℝ × ℝ → X} (hH : Continuous H)
    (hp : ∀ u t, H (u, t + 1) = H (u, t)) (hHs : ∀ p, H p ∈ s)
    (h0 : ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = H (0, t)) :
    ∃ D' : ℂ → X, ContinuousOn D' (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, D' z ∈ s) ∧
      ∀ t : ℝ, D' (Complex.exp (2 * π * Complex.I * t)) = H (1, t) := by
  set a : I × I → ℂ := fun q =>
    ((min (2 * (q.1 : ℝ)) 1 : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * ((q.2 : ℝ) : ℂ)) with ha
  have hmem : ∀ q, a q ∈ closedBall (0 : ℂ) 1 := fun q => by
    have h : 0 ≤ min (2 * (q.1 : ℝ)) 1 := le_min (mul_nonneg zero_le_two q.1.2.1) zero_le_one
    rw [mem_closedBall_zero_iff, ha, norm_mul, norm_exp_turn, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg h]
    exact min_le_right _ _
  let G : I × I → X := fun q =>
    if (q.1 : ℝ) ≤ 1 / 2 then D (a q) else H (2 * (q.1 : ℝ) - 1, (q.2 : ℝ))
  have hG : Continuous G := by
    refine continuous_if_le (by fun_prop) continuous_const
      (hD.comp_continuous (by fun_prop) hmem).continuousOn
      (hH.comp (by fun_prop)).continuousOn fun q hq => ?_
    have e : a q = Complex.exp (2 * π * Complex.I * ((q.2 : ℝ) : ℂ)) := by
      simp [ha, hq]
    rw [e, h0, hq]
    norm_num
  refine exists_loopDisc_of_square ⟨G, hG⟩ (fun θ => ?_) (fun ρ => ?_) (fun q => ?_)
    (fun t => hp 1 t) fun θ => ?_
  · show G _ = G _
    simp [G, ha]
  · show G _ = G _
    simp only [G]
    split_ifs
    · simp [ha, Complex.exp_two_pi_mul_I]
    · simpa using hp (2 * (ρ : ℝ) - 1) 0
  · show G q ∈ s
    simp only [G]
    split_ifs
    exacts [hs _ (hmem q), hHs _]
  · show G _ = _
    simp only [G]
    rw [if_neg (by norm_num)]
    norm_num

/-- Every loop of a simply connected space bounds a disc. -/
theorem exists_disc_of_simplyConnected [SimplyConnectedSpace X] (hℓ : Continuous ℓ)
    (hp : Periodic ℓ 1) :
    ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = ℓ t := by
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic
    (Path.mk ⟨fun θ : I => ℓ θ, hℓ.comp continuous_subtype_val⟩ rfl
      (by simpa using hp 0) : Path (ℓ 0) (ℓ 0)) (Path.refl _)
  obtain ⟨D, hD, -, hDt⟩ := exists_loopDisc_of_square (s := univ)
    ⟨fun q => K (unitInterval.symm q.1, q.2), by fun_prop⟩ (fun θ => by simp) (fun ρ => by simp)
    (fun _ => mem_univ _) hp (fun θ => by simp)
  exact ⟨D, hD, hDt⟩

end Canon

end
