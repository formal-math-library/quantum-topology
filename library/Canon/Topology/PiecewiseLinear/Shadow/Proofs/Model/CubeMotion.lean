/-
Small motions of the vertices of a complex in the open cube, by homeomorphisms of the cube.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CollarStep
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.PL.GenericMotion

/-!
# Small motions inside the cube

When the vertices of a finite complex in the open cube of `ℝ³` are moved by little, a PL
homeomorphism of space that fixes every point outside the open cube moves each simplex along
linearly.

## Main results

* `HandleCalculus.Shadow.eventually_exists_cubeMotion`: the homeomorphisms.
-/

noncomputable section

open Set Filter Topology Canon Canon.Ends
open scoped NNReal

namespace HandleCalculus.Shadow

/-- A coordinate of space is piecewise affine. -/
theorem isPiecewiseAffineOn_coord₃ (i : Fin 3) :
    IsPiecewiseAffineOn (fun x : Fin 3 → ℝ => x i) univ :=
  isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).toContinuousAffineMap _

/-- The supremum norm of space is piecewise affine. -/
theorem isPiecewiseAffineOn_norm₃ :
    IsPiecewiseAffineOn (fun x : Fin 3 → ℝ => ‖x‖) univ := by
  have habs : ∀ i : Fin 3, IsPiecewiseAffineOn (fun x : Fin 3 → ℝ => |x i|) univ := fun i =>
    (isPiecewiseAffineOn_abs univ).comp (isPiecewiseAffineOn_coord₃ i) (mapsTo_univ _ _)
  refine (((habs 0).max (habs 1)).max (habs 2)).congr fun x _ => ?_
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
    (max_le (max_le ?_ ?_) ?_)
  · fin_cases i <;> simp [Real.norm_eq_abs]
  all_goals simpa [Real.norm_eq_abs] using norm_le_pi_norm x _

/-- A point is in the open cube when its supremum norm is less than one. -/
theorem norm_lt_one_iff {x : Fin 3 → ℝ} : ‖x‖ < 1 ↔ ∀ i, |x i| < 1 := by
  simp [pi_norm_lt_iff one_pos, Real.norm_eq_abs]

/-- Small motions of the vertices of a complex in the open cube are induced by PL homeomorphisms
of space that fix all outside the open cube. -/
theorem eventually_exists_cubeMotion {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK : K.faces.Finite) (hcube : ∀ x ∈ K.space, ∀ i, |x i| < 1) :
    ∀ᶠ q in 𝓝 (id : (Fin 3 → ℝ) → Fin 3 → ℝ), ∃ H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      IsPiecewiseAffineOn H univ ∧ IsPiecewiseAffineOn H.symm univ ∧
      (∀ x, (∃ i, 1 ≤ |x i|) → H x = x) ∧
      ∀ s ∈ K.faces, ∀ w : (Fin 3 → ℝ) → ℝ, (∀ v ∈ s, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
        H (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • q v := by
  classical
  have hcpt : IsCompact K.space :=
    hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨η, hη, hηK⟩ : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K.space, ‖x‖ ≤ 1 - η := by
    rcases K.space.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, hz, hmax⟩ := hcpt.exists_isMaxOn h continuous_norm.continuousOn
      have := norm_lt_one_iff.2 (hcube z hz)
      exact ⟨1 - ‖z‖, by linarith, fun x hx => by have : ‖x‖ ≤ ‖z‖ := hmax hx; linarith⟩
  set κ : ℝ≥0 := 1 / 4
  have hκ : (0 : ℝ) < κ * η := by positivity
  have hsmall : ∀ᶠ q in 𝓝 (id : (Fin 3 → ℝ) → Fin 3 → ℝ),
      ∀ v ∈ hK.toFinset.biUnion id, ‖q v - v‖ < κ * η :=
    (eventually_all_finset _).2 fun v _ =>
      (((continuous_apply v).sub continuous_const).norm.tendsto' _ 0 (by simp)).eventually
        (gt_mem_nhds hκ)
  filter_upwards [eventually_exists_homeomorph_id hK (show (0 : ℝ≥0) < κ by positivity), hsmall]
    with q hG hq
  obtain ⟨G, hGPA, -, -, hGL, hGK⟩ := hG
  -- the displacement, clamped to vanish outside the open cube
  set b : (Fin 3 → ℝ) → ℝ := fun x => κ * max 0 (1 - ‖x‖) with hb
  set ψ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x i => max (-1 * b x) (min (G x i - x i) (b x)) with hψ
  have hbL : LipschitzWith κ b := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [b, Real.dist_eq, ← mul_sub, abs_mul, NNReal.abs_eq]
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans ?_) κ.2
    rw [sub_self, abs_zero, sub_sub_sub_cancel_left, max_eq_right (abs_nonneg _), dist_eq_norm,
      abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  have hψL : LipschitzWith κ ψ := by
    refine LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).2 fun i => ?_
    simp only [ψ, Real.dist_eq]
    have h1 : |(G x i - x i) - (G y i - y i)| ≤ κ * dist x y :=
      (norm_le_pi_norm ((G x - x) - (G y - y)) i).trans
        (by simpa [dist_eq_norm] using hGL.dist_le_mul x y)
    have h2 : |b x - b y| ≤ κ * dist x y := by simpa [Real.dist_eq] using hbL.dist_le_mul x y
    have h3 : |-1 * b x - -1 * b y| ≤ κ * dist x y := by
      rwa [← mul_sub, abs_mul, abs_neg, abs_one, one_mul]
    exact (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le h3 ((abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2)))
  obtain ⟨H, hH⟩ := exists_homeomorph_add_of_lipschitzWith hψL
    (show κ < 1 by rw [← NNReal.coe_lt_coe]; norm_num [κ])
  have hbPA : IsPiecewiseAffineOn b univ :=
    isPiecewiseAffineOn_const_mul _ ((isPiecewiseAffineOn_const 0 _).max
      (isPiecewiseAffineOn_sub (isPiecewiseAffineOn_const 1 _) isPiecewiseAffineOn_norm₃))
  have hHPA : IsPiecewiseAffineOn H univ := by
    refine (isPiecewiseAffineOn_pi (f := fun x i => x i + ψ x i) fun i => ?_).congr
      fun x _ => hH x
    exact isPiecewiseAffineOn_add (isPiecewiseAffineOn_coord₃ i)
      ((isPiecewiseAffineOn_const_mul (-1) hbPA).max ((isPiecewiseAffineOn_sub
        ((isPiecewiseAffineOn_coord₃ i).comp hGPA (mapsTo_univ _ _))
          (isPiecewiseAffineOn_coord₃ i)).min hbPA))
  refine ⟨H, hHPA, hHPA.homeomorph_symm, fun x hx => ?_, fun s hs w hw hw1 => ?_⟩
  · have hb0 : b x = 0 := by
      have h1 : ¬ ‖x‖ < 1 := fun h => by
        obtain ⟨i, hi⟩ := hx
        linarith [norm_lt_one_iff.1 h i]
      simp [b, not_lt.1 h1]
    rw [hH, add_eq_left]
    ext i
    rcases le_total (G x i - x i) 0 with h | h <;> simp [ψ, hb0, h]
  · set x := ∑ v ∈ s, w v • v
    have hx : x ∈ K.space := K.convexHull_subset_space hs
      ((convex_convexHull ℝ _).sum_mem hw hw1 fun v hv => subset_convexHull ℝ _ hv)
    have hG : G x = ∑ v ∈ s, w v • q v := hGK s (hK.mem_toFinset.2 hs) w hw hw1
    have hbx : κ * η ≤ b x :=
      mul_le_mul_of_nonneg_left (le_max_of_le_right (by linarith [hηK x hx])) κ.2
    have hd : ‖G x - x‖ ≤ κ * η := by
      rw [hG, show x = ∑ v ∈ s, w v • v from rfl, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ v ∈ s, ‖w v • q v - w v • v‖ ≤ ∑ v ∈ s, w v * (κ * η) :=
            Finset.sum_le_sum fun v hv => by
              rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw v hv)]
              exact mul_le_mul_of_nonneg_left (hq v (Finset.mem_biUnion.2
                ⟨s, hK.mem_toFinset.2 hs, hv⟩)).le (hw v hv)
        _ = κ * η := by rw [← Finset.sum_mul, hw1, one_mul]
    rw [hH, ← hG]
    ext i
    have hi : |G x i - x i| ≤ b x :=
      ((norm_le_pi_norm (G x - x) i).trans hd).trans hbx
    rw [abs_le] at hi
    simp [ψ, hi.2, hi.1]

end HandleCalculus.Shadow
