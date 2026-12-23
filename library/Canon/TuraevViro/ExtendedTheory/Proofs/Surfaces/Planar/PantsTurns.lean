/-
The order of the edges of the braiding at the marked points of the pair of pants.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PiecePants
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.TurnOrder

/-!
# The turns of the arcs of the braiding

For a fine subdivision the first edges of the arcs at a marked point leave in the order of their
tangents.  At the outer marked point, from the edge of the circle towards greater parameters,
these are the arcs `0`, `1`, `2` and then the other edge of the circle.  At the two inner ones,
from the edge towards smaller parameters, they are the arc `1`, respectively the arcs `2` and
`0`, and then the other edge of the circle.

## Main results

* `ShortProofs.TuraevViroExtended.eventually_turn_braidArc`: the orders of the angles.
* `ShortProofs.TuraevViroExtended.exists_orderedBraidTriangulation`: straightened surfaces in
  which the edges have these orders.
-/

open Function Set Filter BordismB TuraevViro TuraevViro.Surfaces
open scoped Topology Manifold ComplexConjugate

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The point at the parameter `t` of the circle `j` of the standard pair of pants. -/
def pantsPoint (j : Fin 3) (t : ℝ) : ℂ :=
  pantsCentres j + (pantsRadii j : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

theorem hasDerivAt_pantsPoint (j : Fin 3) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    HasDerivAt (pantsPoint j) ((pantsRadii j * (2 * Real.pi) : ℝ) * Complex.I) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi * 1 : ℝ) : ℂ) * Complex.I) t :=
    (((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
  refine ((h1.cexp.const_mul (pantsRadii j : ℂ)).const_add (pantsCentres j)).congr_deriv ?_
  rcases ht with rfl | rfl <;> simp [Complex.exp_two_pi_mul_I] <;> ring

/-- **The orders of the angles.**  At each marked point the first edges of the arcs and of the
circle have the order of the tangents. -/
theorem eventually_turn_braidArc : ∀ᶠ N : ℕ in atTop,
    (0 < turnFrom 1 (pantsPoint 0 (1 / N)) (braidArc 0 (1 / N)) ∧
      turnFrom 1 (pantsPoint 0 (1 / N)) (braidArc 0 (1 / N)) <
        turnFrom 1 (pantsPoint 0 (1 / N)) (braidArc 1 (1 / N)) ∧
      turnFrom 1 (pantsPoint 0 (1 / N)) (braidArc 1 (1 / N)) <
        turnFrom 1 (pantsPoint 0 (1 / N)) (braidArc 2 (1 / N)) ∧
      turnFrom 1 (pantsPoint 0 (1 / N)) (braidArc 2 (1 / N)) <
        turnFrom 1 (pantsPoint 0 (1 / N)) (pantsPoint 0 (1 - 1 / N))) ∧
    (0 < turnFrom (-1 / 6) (pantsPoint 1 (1 - 1 / N)) (braidArc 1 (1 - 1 / N)) ∧
      turnFrom (-1 / 6) (pantsPoint 1 (1 - 1 / N)) (braidArc 1 (1 - 1 / N)) <
        turnFrom (-1 / 6) (pantsPoint 1 (1 - 1 / N)) (pantsPoint 1 (1 / N))) ∧
    (0 < turnFrom (1 / 3) (pantsPoint 2 (1 - 1 / N)) (braidArc 2 (1 - 1 / N)) ∧
      turnFrom (1 / 3) (pantsPoint 2 (1 - 1 / N)) (braidArc 2 (1 - 1 / N)) <
        turnFrom (1 / 3) (pantsPoint 2 (1 - 1 / N)) (braidArc 0 (1 - 1 / N)) ∧
      turnFrom (1 / 3) (pantsPoint 2 (1 - 1 / N)) (braidArc 0 (1 - 1 / N)) <
        turnFrom (1 / 3) (pantsPoint 2 (1 - 1 / N)) (pantsPoint 2 (1 / N))) := by
  set S : ℝ := 2 * Real.pi / (1 - (13 / 32) ^ 2) with hS
  set A : ℝ := 2 / 144 * Real.pi / (1 / 144 - 9 / 256) with hA
  have hS0 : 0 < S := by rw [hS]; exact div_pos (by positivity) (by norm_num)
  have hA0 : A < 0 := by rw [hA]; exact div_neg_of_pos_of_neg (by positivity) (by norm_num)
  have hpi := Real.pi_pos
  have hr : ∀ j, 0 < pantsRadii j := fun j => by
    fin_cases j <;> simp [pantsRadii]
  have hD : ∀ j, ((pantsRadii j * (2 * Real.pi) : ℝ) : ℂ) * Complex.I ≠ 0 := fun j =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos (hr j) (by positivity)).ne') Complex.I_ne_zero
  -- the values at the marked points
  have hw : ∀ j, pantsPoint j 0 = pantsCentres j + pantsRadii j ∧
      pantsPoint j 1 = pantsCentres j + pantsRadii j := fun j => by
    constructor <;> simp [pantsPoint, Complex.exp_two_pi_mul_I]
  have hb : ∀ k, braidArc k 1 = ![1 / 3, -1 / 6, 1 / 3] k := fun k => by
    rw [braidArc_end]
    fin_cases k <;> norm_num
  -- the quotients of the steps
  have out : ∀ k : Fin 3, Tendsto (fun N : ℕ => (braidArc k (1 / N) - 1) /
      (pantsPoint 0 (1 / N) - 1)) atTop (𝓝 ((-(2 / 3) * (1 + (k : ℕ) * (S : ℂ) * Complex.I)) /
        ((pantsRadii 0 * (2 * Real.pi) : ℝ) * Complex.I))) := fun k => by
    refine tendsto_step_div ?_ ?_ (hD 0)
    · have := tendsto_step_after (hasDerivAt_braidArc_start k)
      rw [← hS] at this
      simpa [braidArc_start] using this
    · simpa [(hw 0).1, pantsCentres, pantsRadii] using
        tendsto_step_after (hasDerivAt_pantsPoint 0 (Or.inl rfl))
  have outC : Tendsto (fun N : ℕ => (pantsPoint 0 (1 - 1 / N) - 1) /
      (pantsPoint 0 (1 / N) - 1)) atTop (𝓝 (-1)) := by
    rw [← div_self (hD 0), ← neg_div]
    refine tendsto_step_div ?_ ?_ (hD 0)
    · simpa [(hw 0).2, pantsCentres, pantsRadii] using
        tendsto_step_before (hasDerivAt_pantsPoint 0 (Or.inr rfl))
    · simpa [(hw 0).1, pantsCentres, pantsRadii] using
        tendsto_step_after (hasDerivAt_pantsPoint 0 (Or.inl rfl))
  have hend : ∀ k : Fin 3, pantsCentres (![2, 1, 2] k) + pantsRadii (![2, 1, 2] k) =
      braidArc k 1 := fun k => by
    rw [hb k]
    fin_cases k <;> simp [pantsCentres, pantsRadii] <;> norm_num
  have inn : ∀ k : Fin 3, Tendsto (fun N : ℕ => (braidArc k (1 - 1 / N) - braidArc k 1) /
      (pantsPoint (![2, 1, 2] k) (1 - 1 / N) - braidArc k 1)) atTop
      (𝓝 (-(-(2 / 3) * (1 + (k : ℕ) * (A : ℂ) * Complex.I)) /
        -(((pantsRadii (![2, 1, 2] k) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))) := fun k => by
    refine tendsto_step_div (tendsto_step_before (hasDerivAt_braidArc_end k)) ?_
      (neg_ne_zero.2 (hD _))
    rw [← hend, ← (hw _).2]
    exact tendsto_step_before (hasDerivAt_pantsPoint _ (Or.inr rfl))
  have innC : ∀ j, Tendsto (fun N : ℕ => (pantsPoint j (1 / N) - (pantsCentres j + pantsRadii j)) /
      (pantsPoint j (1 - 1 / N) - (pantsCentres j + pantsRadii j))) atTop (𝓝 (-1)) := fun j => by
    rw [← div_self (hD j), ← div_neg]
    refine tendsto_step_div ?_ ?_ (neg_ne_zero.2 (hD j))
    · rw [← (hw j).1]
      simpa using tendsto_step_after (hasDerivAt_pantsPoint j (Or.inl rfl))
    · rw [← (hw j).2]
      exact tendsto_step_before (hasDerivAt_pantsPoint j (Or.inr rfl))
  have h1 : braidArc 1 1 = -1 / 6 := hb 1
  have h2 : braidArc 2 1 = 1 / 3 := hb 2
  have h0 : braidArc 0 1 = 1 / 3 := hb 0
  have c1 : pantsCentres 1 + pantsRadii 1 = -1 / 6 := (hend 1).trans h1
  have c2 : pantsCentres 2 + pantsRadii 2 = 1 / 3 := (hend 2).trans h2
  have i0 := inn 0
  have i1 := inn 1
  have i2 := inn 2
  have n1 := innC 1
  have n2 := innC 2
  simp only [h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at i0 i1 i2
  rw [c1] at n1
  rw [c2] at n2
  have e1 := eventually_turn_lt (out 0) (out 1) ?_ ?_
  have e2 := eventually_turn_lt (out 1) (out 2) ?_ ?_
  have e3 := eventually_turn_lt (out 2) outC ?_ ?_
  have e4 := eventually_turn_lt i1 n1 ?_ ?_
  have e5 := eventually_turn_lt i2 i0 ?_ ?_
  have e6 := eventually_turn_lt i0 n2 ?_ ?_
  · filter_upwards [e1, e2, e3, e4, e5, e6] with N a b c d e f
    exact ⟨⟨a.1, a.2, b.2, c.2⟩, d, e.1, e.2, f.2⟩
  all_goals
    simp [pantsRadii, Complex.div_im, Complex.div_re, Complex.normSq_apply, -Complex.ofReal_mul]
    field_simp
    nlinarith

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- **Straightened surfaces through the arcs, with their orders.**  The surfaces of
`exists_braidTriangulation`, for which the edges at the marked points have these orders. -/
theorem exists_orderedBraidTriangulation (h : IsStandardPants W ι) {κ : Type}
    {q : κ → (circle.sum (circle.sum circle).reverse).carrier} (e : κ ≃ Fin 3)
    (hq : ∀ x, q x = pantsLoops (e x) 0) :
    ∃ γ : Fin 3 → ℝ → W.bendIn.carrier,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t)) ∧
      (∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
        γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0)) ∧
      ∃ N₀, ∀ N, N₀ ≤ N → ∃ _ : 1 < N, ∃ U : SurfaceTriangulation false W.bendIn q,
        U.IsChordFree ∧ U.triangulation.IsOfClass (𝓡∂ 2) 1 ∧
        ∃ (φ : Fin (3 * N) → Fin U.triangulation.numVertices)
          (v : Fin 3 → ℕ → Fin U.triangulation.numVertices),
          IsCutThrough U pantsLoops γ N φ v ∧
          ∃ p : Fin U.triangulation.numVertices → ℂ, IsStraight U.triangulation p ∧
            (∀ x y z, x ≠ y → x ≠ z → y ≠ z → {x, y, z} ∈ U.triangulation.faces →
              (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![x, y, z] ↔
                0 < area p x y z)) ∧
            ∃ w u d : Fin 3 → Fin U.triangulation.numVertices,
              (∀ j, ∀ ha : 0 < N, w j = φ (finProdFinEquiv (j, ⟨0, ha⟩))) ∧
              (∀ j, ∀ ha : 1 < N, u j = φ (finProdFinEquiv (j, ⟨1, ha⟩))) ∧
              (∀ j, ∀ ha : N - 1 < N, d j = φ (finProdFinEquiv (j, ⟨N - 1, ha⟩))) ∧
              (∀ i, v i 0 = w 0 ∧ v i N = w (![2, 1, 2] i)) ∧
              (0 < turnFrom (p (w 0)) (p (u 0)) (p (v 0 1)) ∧
                turnFrom (p (w 0)) (p (u 0)) (p (v 0 1)) <
                  turnFrom (p (w 0)) (p (u 0)) (p (v 1 1)) ∧
                turnFrom (p (w 0)) (p (u 0)) (p (v 1 1)) <
                  turnFrom (p (w 0)) (p (u 0)) (p (v 2 1)) ∧
                turnFrom (p (w 0)) (p (u 0)) (p (v 2 1)) <
                  turnFrom (p (w 0)) (p (u 0)) (p (d 0))) ∧
              (0 < turnFrom (p (w 1)) (p (d 1)) (p (v 1 (N - 1))) ∧
                turnFrom (p (w 1)) (p (d 1)) (p (v 1 (N - 1))) <
                  turnFrom (p (w 1)) (p (d 1)) (p (u 1))) ∧
              (0 < turnFrom (p (w 2)) (p (d 2)) (p (v 2 (N - 1))) ∧
                turnFrom (p (w 2)) (p (d 2)) (p (v 2 (N - 1))) <
                  turnFrom (p (w 2)) (p (d 2)) (p (v 0 (N - 1))) ∧
                turnFrom (p (w 2)) (p (d 2)) (p (v 0 (N - 1))) <
                  turnFrom (p (w 2)) (p (d 2)) (p (u 2))) := by
  obtain ⟨γ, hγ, hend, N₀, hN₀⟩ := exists_braidTriangulation h e hq
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 eventually_turn_braidArc
  refine ⟨γ, hγ, hend, max (max N₀ N₁) 2, fun N hN => ?_⟩
  have hN2 : 1 < N := by omega
  obtain ⟨-, U, hU, φ, v, hcut, hclass, p, hst, hP, hv, hφ⟩ := hN₀ N (by omega)
  let w : Fin 3 → Fin U.triangulation.numVertices := fun j =>
    φ (finProdFinEquiv (j, ⟨0, by omega⟩))
  let u : Fin 3 → Fin U.triangulation.numVertices := fun j =>
    φ (finProdFinEquiv (j, ⟨1, hN2⟩))
  let d : Fin 3 → Fin U.triangulation.numVertices := fun j =>
    φ (finProdFinEquiv (j, ⟨N - 1, by omega⟩))
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsub : ((N - 1 : ℕ) : ℝ) / N = 1 - 1 / N := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div, div_self hN']
  have hp : ∀ j t, circleCurve (S := W.bendIn) ι pantsLoops j t = pantsPoint j t :=
    circleCurve_pantsLoops h
  have hpw : ∀ j, p (w j) = pantsCentres j + pantsRadii j := fun j => by
    rw [hφ, hp]; simp [pantsPoint]
  have hpu : ∀ j, p (u j) = pantsPoint j (1 / N) := fun j => by rw [hφ, hp]; simp
  have hpd : ∀ j, p (d j) = pantsPoint j (1 - 1 / N) := fun j => by rw [hφ, hp, hsub]
  have hv1 : ∀ i, p (v i 1) = braidArc i (1 / N) := fun i => by
    rw [hv i 1 hN2.le]; simp
  have hvn : ∀ i, p (v i (N - 1)) = braidArc i (1 - 1 / N) := fun i => by
    rw [hv i _ (Nat.sub_le N 1), hsub]
  have hpi : Injective p := hst.vertex_injective
  have hc : pantsCentres 0 + pantsRadii 0 = 1 ∧ pantsCentres 1 + pantsRadii 1 = -1 / 6 ∧
      pantsCentres 2 + pantsRadii 2 = 1 / 3 := by
    simp [pantsCentres, pantsRadii]
    norm_num
  refine ⟨hN2, U, hU, hclass, φ, v, hcut, p, hst, hP, w, u, d, fun j _ => rfl, fun j _ => rfl,
    fun j _ => rfl, fun i => ⟨hpi ?_, hpi ?_⟩, ?_⟩
  · rw [hv i 0 (Nat.zero_le _), hpw, hc.1, Nat.cast_zero, zero_div,
      hγ i 0 (left_mem_Icc.2 zero_le_one), (hend i).1]
    refine (hp 0 0).trans ?_
    simp [pantsPoint, pantsCentres, pantsRadii]
  · rw [hv i N le_rfl, hpw, div_self hN', hγ i 1 (right_mem_Icc.2 zero_le_one), (hend i).2]
    refine (hp _ 0).trans ?_
    simp [pantsPoint]
  simp only [hpw, hpu, hpd, hv1, hvn, hc.1, hc.2.1, hc.2.2]
  exact hN₁ N (by omega)

end ShortProofs.TuraevViroExtended
