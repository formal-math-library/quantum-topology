/-
The order of the edges of the twist at the marked points of the annulus.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceAnnulus
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.TurnOrder

/-!
# The turns of the arcs of the twist

For a fine subdivision the edges at the two marked points of the annulus come in one order: from
the edge of the circle that follows the corner of its disc the arc `0`, the arc `1` and then the
other edge of the circle.  On the inner circle the first of these edges goes towards smaller,
on the outer one towards greater parameters.

## Main results

* `ShortProofs.TuraevViroExtended.eventually_turn_twistArc`: the orders of the angles.
* `ShortProofs.TuraevViroExtended.exists_orderedTwistTriangulation`: straightened surfaces in
  which the edges have these orders.
-/

open Function Set Filter BordismB TuraevViro TuraevViro.Surfaces
open scoped Topology Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The point at the parameter `t` of the circle `j` of the annulus. -/
def annulusLoopPoint (j : Fin 2) (t : ℝ) : ℂ :=
  ((![2, 1] : Fin 2 → ℝ) j : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

theorem hasDerivAt_annulusLoopPoint (j : Fin 2) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    HasDerivAt (annulusLoopPoint j)
      (((![2, 1] : Fin 2 → ℝ) j * (2 * Real.pi) : ℝ) * Complex.I) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi * 1 : ℝ) : ℂ) * Complex.I) t :=
    (((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
  refine (h1.cexp.const_mul (((![2, 1] : Fin 2 → ℝ) j : ℂ))).congr_deriv ?_
  rcases ht with rfl | rfl <;> simp [Complex.exp_two_pi_mul_I] <;> ring

/-- **The orders of the angles.** -/
theorem eventually_turn_twistArc : ∀ᶠ N : ℕ in atTop,
    (0 < turnFrom 1 (annulusLoopPoint 1 (1 - 1 / N)) (twistArc 0 (1 / N)) ∧
      turnFrom 1 (annulusLoopPoint 1 (1 - 1 / N)) (twistArc 0 (1 / N)) <
        turnFrom 1 (annulusLoopPoint 1 (1 - 1 / N)) (twistArc 1 (1 / N)) ∧
      turnFrom 1 (annulusLoopPoint 1 (1 - 1 / N)) (twistArc 1 (1 / N)) <
        turnFrom 1 (annulusLoopPoint 1 (1 - 1 / N)) (annulusLoopPoint 1 (1 / N))) ∧
    (0 < turnFrom 2 (annulusLoopPoint 0 (1 / N)) (twistArc 0 (1 - 1 / N)) ∧
      turnFrom 2 (annulusLoopPoint 0 (1 / N)) (twistArc 0 (1 - 1 / N)) <
        turnFrom 2 (annulusLoopPoint 0 (1 / N)) (twistArc 1 (1 - 1 / N)) ∧
      turnFrom 2 (annulusLoopPoint 0 (1 / N)) (twistArc 1 (1 - 1 / N)) <
        turnFrom 2 (annulusLoopPoint 0 (1 / N)) (annulusLoopPoint 0 (1 - 1 / N))) := by
  have hpi := Real.pi_pos
  have hder : ∀ k {t : ℝ}, t = 0 ∨ t = 1 → HasDerivAt (twistArc k)
      (1 + (k : ℕ) * ((4 * Real.pi / 3 * (1 + t) ^ 2 : ℝ) : ℂ) * Complex.I) t := fun k t ht => by
    rw [← deriv_twistArc_ends k ht]
    exact (hasDerivAt_twistArc k t).differentiableAt.hasDerivAt
  have hD : ∀ j, (((![2, 1] : Fin 2 → ℝ) j * (2 * Real.pi) : ℝ) : ℂ) * Complex.I ≠ 0 := fun j => by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) Complex.I_ne_zero
    fin_cases j <;> simp [hpi.ne']
  have hw : annulusLoopPoint 0 0 = 2 ∧ annulusLoopPoint 0 1 = 2 ∧ annulusLoopPoint 1 0 = 1 ∧
      annulusLoopPoint 1 1 = 1 := by
    simp [annulusLoopPoint, Complex.exp_two_pi_mul_I]
  have u0 := tendsto_step_after (hasDerivAt_annulusLoopPoint 0 (Or.inl rfl))
  have d0 := tendsto_step_before (hasDerivAt_annulusLoopPoint 0 (Or.inr rfl))
  have u1 := tendsto_step_after (hasDerivAt_annulusLoopPoint 1 (Or.inl rfl))
  have d1 := tendsto_step_before (hasDerivAt_annulusLoopPoint 1 (Or.inr rfl))
  simp only [zero_add, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2] at u0 d0 u1 d1
  have a := fun k => tendsto_step_after (hder k (Or.inl rfl))
  have b := fun k => tendsto_step_before (hder k (Or.inr rfl))
  simp only [zero_add, twistArc_start, twistArc_end] at a b
  have i : ∀ k, _ := fun k => tendsto_step_div (a k) d1 (neg_ne_zero.2 (hD 1))
  have iC := tendsto_step_div u1 d1 (neg_ne_zero.2 (hD 1))
  have o : ∀ k, _ := fun k => tendsto_step_div (b k) u0 (hD 0)
  have oC := tendsto_step_div d0 u0 (hD 0)
  have e1 := eventually_turn_lt (i 0) (i 1) ?_ ?_
  have e2 := eventually_turn_lt (i 1) iC ?_ ?_
  have e3 := eventually_turn_lt (o 0) (o 1) ?_ ?_
  have e4 := eventually_turn_lt (o 1) oC ?_ ?_
  · filter_upwards [e1, e2, e3, e4] with N p q r s
    exact ⟨⟨p.1, p.2, q.2⟩, r.1, r.2, s.2⟩
  all_goals
    simp [Complex.div_im, Complex.div_re, Complex.normSq_apply, -Complex.ofReal_mul,
      -Complex.ofReal_div, -Complex.ofReal_pow]
    field_simp
    nlinarith

variable {S : BordismB circle circle} {f : circle.carrier → circle.carrier}
  {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}

/-- **Straightened surfaces through the arcs of the twist, with their orders.** -/
theorem exists_orderedTwistTriangulation (h : IsProduct S f c) (hf : ∀ x, f x = x) {κ : Type}
    {q : κ → (circle.sum circle.reverse).carrier} (e : κ ≃ Fin 2)
    (hq : ∀ x, q x = annulusLoops (e x) 0) :
    ∃ γ : Fin 2 → ℝ → S.bendIn.carrier,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t = annulusModel c (γ i t)) ∧
      (∀ i, γ i 0 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
        γ i 1 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0)) ∧
      ∃ N₀, ∀ N, N₀ ≤ N → 1 < N ∧ ∃ U : SurfaceTriangulation false S.bendIn q,
        U.IsChordFree ∧ U.triangulation.IsOfClass (𝓡∂ 2) 1 ∧
        ∃ (φ : Fin (2 * N) → Fin U.triangulation.numVertices)
          (v : Fin 2 → ℕ → Fin U.triangulation.numVertices),
          IsCutThrough U annulusLoops γ N φ v ∧
          ∃ p : Fin U.triangulation.numVertices → ℂ, IsStraight U.triangulation p ∧
            (∀ x y z, x ≠ y → x ≠ z → y ≠ z → {x, y, z} ∈ U.triangulation.faces →
              (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![x, y, z] ↔
                0 < area p x y z)) ∧
            ∃ w u d : Fin 2 → Fin U.triangulation.numVertices,
              (∀ j, ∀ ha : 0 < N, w j = φ (finProdFinEquiv (j, ⟨0, ha⟩))) ∧
              (∀ j, ∀ ha : 1 < N, u j = φ (finProdFinEquiv (j, ⟨1, ha⟩))) ∧
              (∀ j, ∀ ha : N - 1 < N, d j = φ (finProdFinEquiv (j, ⟨N - 1, ha⟩))) ∧
              (∀ i, v i 0 = w 1 ∧ v i N = w 0) ∧
              (0 < turnFrom (p (w 1)) (p (d 1)) (p (v 0 1)) ∧
                turnFrom (p (w 1)) (p (d 1)) (p (v 0 1)) <
                  turnFrom (p (w 1)) (p (d 1)) (p (v 1 1)) ∧
                turnFrom (p (w 1)) (p (d 1)) (p (v 1 1)) <
                  turnFrom (p (w 1)) (p (d 1)) (p (u 1))) ∧
              (0 < turnFrom (p (w 0)) (p (u 0)) (p (v 0 (N - 1))) ∧
                turnFrom (p (w 0)) (p (u 0)) (p (v 0 (N - 1))) <
                  turnFrom (p (w 0)) (p (u 0)) (p (v 1 (N - 1))) ∧
                turnFrom (p (w 0)) (p (u 0)) (p (v 1 (N - 1))) <
                  turnFrom (p (w 0)) (p (u 0)) (p (d 0))) := by
  obtain ⟨γ, hγ, hend, N₀, hN₀⟩ := exists_twistTriangulation h hf e hq
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 eventually_turn_twistArc
  refine ⟨γ, hγ, hend, max (max N₀ N₁) 2, fun N hN => ?_⟩
  have hN2 : 1 < N := by omega
  obtain ⟨-, U, hU, φ, v, hcut, hclass, p, hst, hP, hv, hφ⟩ := hN₀ N (by omega)
  let w : Fin 2 → Fin U.triangulation.numVertices := fun j =>
    φ (finProdFinEquiv (j, ⟨0, by omega⟩))
  let u : Fin 2 → Fin U.triangulation.numVertices := fun j =>
    φ (finProdFinEquiv (j, ⟨1, hN2⟩))
  let d : Fin 2 → Fin U.triangulation.numVertices := fun j =>
    φ (finProdFinEquiv (j, ⟨N - 1, by omega⟩))
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsub : ((N - 1 : ℕ) : ℝ) / N = 1 - 1 / N := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div, div_self hN']
  have hp : ∀ j t, circleCurve (S := S.bendIn) (annulusModel c) annulusLoops j t =
      annulusLoopPoint j t := circleCurve_annulusLoops h hf
  have hpw : p (w 0) = 2 ∧ p (w 1) = 1 := by
    constructor <;> rw [hφ, hp] <;> simp [annulusLoopPoint]
  have hpu : ∀ j, p (u j) = annulusLoopPoint j (1 / N) := fun j => by rw [hφ, hp]; simp
  have hpd : ∀ j, p (d j) = annulusLoopPoint j (1 - 1 / N) := fun j => by rw [hφ, hp, hsub]
  have hv1 : ∀ i, p (v i 1) = twistArc i (1 / N) := fun i => by rw [hv i 1 hN2.le]; simp
  have hvn : ∀ i, p (v i (N - 1)) = twistArc i (1 - 1 / N) := fun i => by
    rw [hv i _ (Nat.sub_le N 1), hsub]
  refine ⟨hN2, U, hU, hclass, φ, v, hcut, p, hst, hP, w, u, d, fun j _ => rfl, fun j _ => rfl,
    fun j _ => rfl, fun i => ⟨hst.vertex_injective ?_, hst.vertex_injective ?_⟩, ?_⟩
  · rw [hv i 0 (Nat.zero_le _), hpw.2, Nat.cast_zero, zero_div, twistArc_start]
  · rw [hv i N le_rfl, hpw.1, div_self hN', twistArc_end]
  simp only [hpw.1, hpw.2, hpu, hpd, hv1, hvn]
  exact hN₁ N (by omega)

end ShortProofs.TuraevViroExtended
