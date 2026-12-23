import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Moving maps off a point of a sphere

A map into an open subset of a sphere from a compact piece of a space of dimension smaller than
that of the sphere can be moved off a given point inside that subset, fixing a closed set on which
it already avoids the point. This is why removing a point from an open subset of a sphere of
dimension at least three does not change the fundamental group.
-/

noncomputable section

open Metric Set
open scoped Topology unitInterval

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map to an open subset of the unit sphere from a compact retract of a space of dimension at
most `dim E - 2` is homotopic in that subset to a map that misses a given point, relative to a
closed set where it misses the point already. -/
theorem exists_homotopicRel_forall_ne {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hVE : Module.finrank ℝ V + 1 < Module.finrank ℝ E) (r : C(X, V)) (j : C(V, X))
    (hjr : ∀ x, j (r x) = x) {U : Set (sphere (0 : E) 1)} (hU : IsOpen U) (f : C(X, ↥U))
    (c : sphere (0 : E) 1) {A : Set X} (hA : IsClosed A)
    (hc : ∀ a ∈ A, (f a : sphere (0 : E) 1) ≠ c) :
    ∃ g : C(X, ↥U), (∀ x, (g x : sphere (0 : E) 1) ≠ c) ∧ f.HomotopicRel g A := by
  set F : X → E := fun x ↦ ((f x : sphere (0 : E) 1) : E) with hF
  have hFc : Continuous F := by fun_prop
  have hF1 : ∀ x, ‖F x‖ = 1 := fun x ↦ mem_sphere_zero_iff_norm.1 (f x).1.2
  obtain ⟨δ, hδ, hδA⟩ := hA.isCompact.exists_forall_le' (f := fun a ↦ ‖F a - c‖) (a := (0 : ℝ))
    (by fun_prop) fun a ha ↦ norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hc a ha (Subtype.ext h))
  obtain ⟨η, hη, hηU⟩ :=
    (isCompact_range (continuous_subtype_val.comp f.continuous)).exists_thickening_subset_open hU
      (range_subset_iff.2 fun x ↦ (f x).2)
  set e : ℝ := min (1 / 4) (min (η / 4) (δ / 8))
  have he : 0 < e := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have he1 : e ≤ 1 / 4 := min_le_left _ _
  have heη : e ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have heδ : e ≤ δ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨φ, hφ, happrox, -⟩ := (hFc.comp j.continuous).exists_contDiff_approx 1
    continuous_const (ε := fun _ ↦ e / 2) fun _ ↦ by positivity
  -- a small vector outside the image of the approximation swept along the line of `c`
  obtain ⟨q, hq, hq'⟩ := ((show ContDiff ℝ 1 fun p : V × ℝ ↦ φ p.1 - p.2 • (c : E) from
      ((hφ.of_le le_rfl).comp contDiff_fst).sub (contDiff_snd.smul contDiff_const))
    |>.dense_compl_range_of_finrank_lt_finrank (by simpa using hVE)).exists_dist_lt (0 : E)
    (half_pos he)
  rw [dist_zero_left] at hq'
  let μ : X → ℝ := fun x ↦ max 0 (min 1 (2 - 2 / δ * ‖F x - c‖))
  have hμc : Continuous μ := by fun_prop
  have hμ : ∀ x, μ x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let P : I × X → E := fun p ↦ F p.2 + ((p.1 : ℝ) * μ p.2) • (φ (r p.2) - q - F p.2)
  have hPc : Continuous P := by
    have := hφ.continuous
    fun_prop
  have hP : ∀ p, ‖P p - F p.2‖ ≤ e := fun p ↦ by
    have h1 : ‖φ (r p.2) - q - F p.2‖ ≤ e := by
      have h2 := happrox (r p.2)
      simp only [Function.comp_apply, hjr, dist_eq_norm] at h2
      rw [sub_right_comm]
      exact (norm_sub_le _ _).trans (by linarith)
    simp only [P, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg p.1.2.1 (hμ p.2).1)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ p.1.2.2 (hμ p.2).1 (hμ p.2).2)).trans h1
  have hP0 : ∀ p, P p ≠ 0 := fun p h ↦ by
    have := hP p
    rw [h, zero_sub, norm_neg, hF1] at this
    linarith
  let K : I × X → sphere (0 : E) 1 := fun p ↦ unitSphereRetraction E ⟨P p, hP0 p⟩
  have hKF : ∀ p, ‖(K p : E) - F p.2‖ ≤ 2 * e := fun p ↦
    (dist_unit_smul_le (hP0 p) (hF1 p.2)).trans (by linarith [hP p])
  have hKU : ∀ p, K p ∈ U := fun p ↦ hηU (mem_thickening_iff.2 ⟨_, ⟨p.2, rfl⟩, by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact lt_of_le_of_lt (hKF p) (by linarith)⟩)
  let H : C(I × X, ↥U) := ⟨fun p ↦ ⟨K p, hKU p⟩,
    ((unitSphereRetraction E).continuous.comp (hPc.subtype_mk _)).subtype_mk _⟩
  have hK0 : ∀ p : I × X, (p.1 : ℝ) * μ p.2 = 0 → H p = f p.2 := fun p hp ↦ by
    ext1; ext1
    simp [H, K, P, hp, hF]
  refine ⟨H.comp ((ContinuousMap.const X 1).prodMk (ContinuousMap.id X)), fun x h ↦ ?_, ⟨{
    toContinuousMap := H
    map_zero_left := fun x ↦ hK0 (0, x) (by simp)
    map_one_left := fun x ↦ rfl
    prop' := fun t a ha ↦ hK0 (t, a) <| by
      have h2 : (2 : ℝ) ≤ 2 / δ * ‖F a - c‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith [hδA a ha]
      have : μ a = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simp [this] }⟩⟩
  replace h : (K (1, x) : E) = c := congrArg Subtype.val h
  by_cases hx : ‖F x - c‖ ≤ δ / 2
  · have hμ1 : μ x = 1 := by
      have h2 : 2 / δ * ‖F x - c‖ ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hδ]
        linarith
      simp only [μ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hP1 : P (1, x) = φ (r x) - q := by simp [P, hμ1]
    refine hq ⟨(r x, ‖φ (r x) - q‖), ?_⟩
    simp only [K, coe_unitSphereRetraction, hP1] at h
    have h0 := hP0 (1, x)
    rw [hP1] at h0
    simp only [← h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul, sub_sub_cancel]
  · have := hKF (1, x)
    rw [h, norm_sub_rev] at this
    linarith

end Canon

end
