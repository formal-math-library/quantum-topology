import Canon.Topology.Knot.Kontsevich.QTangle

open Set Filter Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Tangle

variable {X : TangleSkeleton}

/-- The sign of the vertical component of the tangent of an arc at an end, where it is not zero:
at an end on the top line it is negative exactly when the arc starts there (`b = false`); at an
end on the bottom line it is negative exactly when the arc ends there (`b = true`). So the `+1`
of `TangleSkeleton.topWord` and `TangleSkeleton.bottomWord`, read from the start/end bit, is the
downward end tangent, and `-1` the upward one, wherever the end tangent is not horizontal.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-tangle-diagram-2. -/
theorem deriv_arc_boundary_sign (T : Tangle X) (j : Fin X.arcs) (b : Bool)
    (h : deriv (T.arc j) (if b then 1 else 0) 2 ≠ 0) :
    (∀ k, X.ends (j, b) = .inl k → (deriv (T.arc j) (if b then 1 else 0) 2 < 0 ↔ b = false)) ∧
      ∀ k, X.ends (j, b) = .inr k → (deriv (T.arc j) (if b then 1 else 0) 2 < 0 ↔ b = true) := by
  have hd : ∀ s, HasDerivAt (fun s => T.arc j s 2) (deriv (T.arc j) s 2) s := fun s =>
    (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (((T.arc_contDiff j).differentiable (by simp)) s).hasDerivAt
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < T.arc j s 2 ∧ T.arc j s 2 < T.height := fun s hs =>
    (T.arc_mem j s hs).2.2
  have hR : Ioi (0 : ℝ) ∩ Iio 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iio_mem_nhds one_pos)
  have hL : Ioo (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hend := T.arc_end j b
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h hend ⊢
    have hlim := (hd 0).tendsto_slope_zero_right
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [hk] at hend
      have h0 : T.arc j 0 2 = T.height := by rw [hend]; simp
      simp only [iff_true]
      refine lt_of_le_of_ne (le_of_tendsto hlim ?_) h
      filter_upwards [hR] with t ht
      rw [smul_eq_mul, zero_add, h0]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le)
        (by linarith [(hin t ⟨ht.1, ht.2⟩).2])
    · rw [hk] at hend
      have h0 : T.arc j 0 2 = 0 := by rw [hend]; simp
      simp only [iff_false, not_lt]
      refine ge_of_tendsto hlim ?_
      filter_upwards [hR] with t ht
      rw [smul_eq_mul, zero_add, h0, sub_zero]
      exact mul_nonneg (inv_nonneg.2 ht.1.le) (hin t ⟨ht.1, ht.2⟩).1.le
  | true =>
    simp only [↓reduceIte] at h hend ⊢
    have hlim := (hd 1).tendsto_slope_zero_left
    have hmem : ∀ t ∈ Ioo (-1 : ℝ) 0, 1 + t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [hk] at hend
      have h1 : T.arc j 1 2 = T.height := by rw [hend]; simp
      simp only [Bool.true_eq_false, iff_false, not_lt]
      refine ge_of_tendsto hlim ?_
      filter_upwards [hL] with t ht
      rw [smul_eq_mul, h1]
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 ht.2.le)
        (by linarith [(hin (1 + t) (hmem t ht)).2])
    · rw [hk] at hend
      have h1 : T.arc j 1 2 = 0 := by rw [hend]; simp
      simp only [iff_true]
      refine lt_of_le_of_ne (le_of_tendsto hlim ?_) h
      filter_upwards [hL] with t ht
      rw [smul_eq_mul, h1, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht.2.le)
        (hin (1 + t) (hmem t ht)).1.le

end Tangle
