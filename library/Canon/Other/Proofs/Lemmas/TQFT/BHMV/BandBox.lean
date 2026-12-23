import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push

/-!
# The margin of a compact part of the standard handlebodies

A compact part of the standard handlebodies keeps a positive distance from the bottom, the top, the
rim and the boundary of each hole of the handlebody in which it lies.

## Main results

* `Canon.BHMVPlanar.exists_margin`
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

/-- A compact part of the handlebodies keeps a margin to their boundary in each of them. -/
theorem exists_margin {genera : List ℕ} (k : Fin genera.length) (j : Fin genera[k])
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsCompact D)
    (hDU : D ⊆ standardHandlebodyUnion genera) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ x ∈ D, x 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 →
      x 2 - 2 * (k : ℝ) ∈ Ioo δ (1 - δ) ∧ ‖planeCoord x‖ + δ < 3 * (genera[k] : ℝ) + 2 ∧
        1 + δ < ‖planeCoord x - ((3 * ((j : ℝ) + 1) : ℝ) : ℂ)‖ := by
  obtain ⟨δ₀, hδ₀, hthick⟩ := hD.exists_cthickening_subset_open
    (standardHandlebodyUnion genera).isOpen hDU
  set δ : ℝ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  set c : ℝ := 3 * ((j : ℝ) + 1)
  set R : ℝ := 3 * (genera[k] : ℝ) + 2
  have hj : (j : ℝ) + 1 ≤ (genera[k] : ℝ) := mod_cast j.2
  have hc3 : 3 ≤ c := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; simp only [c]; linarith
  have hcR : c + 2 ≤ R := by simp only [c, R]; linarith
  refine ⟨δ, hδ, hδ2, fun x hx hxk => ?_⟩
  have hnear : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ δ → ∀ hz : v 2 + x 2 - 2 * (k : ℝ) ∈
      Ioo (-1 : ℝ) 2, ‖planeCoord (x + v)‖ < R ∧ 1 < ‖planeCoord (x + v) - (c : ℂ)‖ ∧
        v 2 + x 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    intro v hv hz
    obtain ⟨k', h1, h2, h3⟩ := mem_standardHandlebodyUnion.1
      (hthick (Metric.mem_cthickening_of_dist_le (x + v) x δ₀ D hx
        (by rw [dist_eq_norm, add_sub_cancel_left]; exact hv.trans (min_le_left _ _))))
    have hk : k' = k := by
      rw [PiLp.add_apply] at h3
      have e1 : ((k' : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith [h3.1, hz.2]
      have e2 : ((k : ℕ) : ℝ) < (k' : ℕ) + 1 := by linarith [h3.2, hz.1]
      exact Fin.ext (by norm_cast at e1 e2; omega)
    subst hk
    refine ⟨h1, ?_, by rw [PiLp.add_apply] at h3; rwa [add_comm (v 2)]⟩
    have := h2 j
    simpa [c] using this
  have hin : ∀ w : ℂ, ‖w‖ ≤ δ →
      ‖planeCoord x + w‖ < R ∧ 1 < ‖planeCoord x + w - (c : ℂ)‖ := by
    intro w hw
    set v : EuclideanSpace ℝ (Fin 3) := !₂[w.re, w.im, 0]
    have hpv : planeCoord (x + v) = planeCoord x + w := by
      rw [map_add, planeCoord_apply v]
      exact congrArg _ (Complex.ext (by simp [v]) (by simp [v]))
    have hnv : ‖v‖ = ‖w‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_eq_sqrt_sq_add_sq]
      simp [v]
    obtain ⟨h1, h2, -⟩ := hnear v (hnv ▸ hw) (by
      simp [v]; constructor <;> linarith [hxk.1, hxk.2])
    exact ⟨hpv ▸ h1, hpv ▸ h2⟩
  have hvz : ∀ s : ℝ, |s| ≤ δ →
      x 2 - 2 * (k : ℝ) + s ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    obtain ⟨-, -, h3⟩ := hnear (s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (by simp [norm_smul, hs]) (by
        simp; constructor <;> linarith [hxk.1, hxk.2, abs_le.1 (hs.trans hδ2)])
    simp at h3
    constructor <;> linarith [h3.1, h3.2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [(hvz (-δ) (by rw [abs_neg, abs_of_pos hδ])).1]
  · linarith [(hvz δ (abs_of_pos hδ).le).2]
  · rcases eq_or_ne (planeCoord x) 0 with h0 | h0
    · simp only [h0, norm_zero]; linarith
    · obtain ⟨h1, -⟩ := hin (((δ / ‖planeCoord x‖ : ℝ) : ℂ) * planeCoord x) (by
        simp [abs_of_pos hδ, h0])
      rw [show planeCoord x + ((δ / ‖planeCoord x‖ : ℝ) : ℂ) * planeCoord x =
        ((1 + δ / ‖planeCoord x‖ : ℝ) : ℂ) * planeCoord x by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)] at h1
      exact h1
  · set w := planeCoord x - (c : ℂ)
    have hw1 : 1 < ‖w‖ := by simpa using (hin 0 (by simpa using hδ.le)).2
    obtain ⟨-, h2⟩ := hin (((-(δ / ‖w‖) : ℝ) : ℂ) * w) (by
      simp [abs_of_pos hδ, show w ≠ 0 by intro h; simp [h] at hw1; linarith])
    rw [show planeCoord x + ((-(δ / ‖w‖) : ℝ) : ℂ) * w - (c : ℂ) =
      ((1 - δ / ‖w‖ : ℝ) : ℂ) * w by simp only [w]; push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
        rw [sub_pos, div_lt_one (by linarith)]; linarith), sub_mul, one_mul,
      div_mul_cancel₀ _ (by linarith : ‖w‖ ≠ 0)] at h2
    linarith

end Canon.BHMVPlanar
