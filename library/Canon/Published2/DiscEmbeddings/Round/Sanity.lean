/-
Tests for the round embeddings of discs.
-/
import Canon.Geometry.Manifold.Topological.Germ
import Canon.Lemmas.Links2.DiscEmbeddings.Round
import Canon.Published2.DiscEmbeddings.Round

/-!
# Tests for the round embeddings of discs

* In dimension two the projective isometries that preserve the orientation are the maps
  `z ↦ c + a z`, `a ≠ 0`, of the open unit disc.
* They are the maps of `EuclideanSpace.IsOrientedProjectiveIsometry`.
* They compose, the image is a round ball and the centre and the radius are determined.
* Constant maps and reflections are excluded.
* Every configuration of disjoint round discs in the unit disc, each with an angle, is a round
  embedding; the identity is one, and composites of round embeddings are round.
* The dilation of the plane by two is an embedding that is not round.
-/

noncomputable section

namespace Published2.DiscEmbeddings.RoundSanity

open Metric FactorizationHomology.Disk2Op FactorizationHomology.PlaneMap

variable {k l m n : ℕ}

/-! ### Projective isometries -/

/-- Link with `EuclideanSpace.IsOrientedProjectiveIsometry`, which asks for the determinant `1`: the
determinant of a linear isometry is `1` or `-1`. -/
theorem isOrientedProjectiveIsometry_iff
    (f : ball (0 : EuclideanSpace ℝ (Fin k)) 1 → ball (0 : EuclideanSpace ℝ (Fin k)) 1) :
    IsOrientedProjectiveIsometry f ↔ EuclideanSpace.IsOrientedProjectiveIsometry f := by
  have h (γ : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
      0 < LinearMap.det (γ.toLinearEquiv : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _) ↔
        LinearMap.det (γ.toLinearEquiv : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _) = 1 := by
    let b := EuclideanSpace.basisFun (Fin k) ℝ
    have hb : b.toBasis.det (b.map γ) =
        LinearMap.det (γ.toLinearEquiv : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _) := by
      have h1 := b.toBasis.det_comp
        (γ.toLinearEquiv : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) b.toBasis
      rw [b.toBasis.det_self, mul_one] at h1
      rw [← h1]
      congr 1
    rcases b.det_to_matrix_orthonormalBasis_real (b.map γ) with h1 | h1 <;>
      rw [← hb, h1] <;> norm_num
  simp only [IsOrientedProjectiveIsometry, EuclideanSpace.IsOrientedProjectiveIsometry, h]

/-- The identity is a projective isometry. -/
theorem isOrientedProjectiveIsometry_id : IsOrientedProjectiveIsometry (k := k) id :=
  ⟨.refl ℝ _, 1, ⟨0, by simp⟩, one_pos.trans_eq
    (LinearMap.det_id (M := EuclideanSpace ℝ (Fin k)) (A := ℝ)).symm, one_pos, fun w => by simp⟩

/-- **Composites** of projective isometries are projective isometries. -/
theorem isOrientedProjectiveIsometry_comp
    {f g : ball (0 : EuclideanSpace ℝ (Fin k)) 1 → ball (0 : EuclideanSpace ℝ (Fin k)) 1}
    (hg : IsOrientedProjectiveIsometry g) (hf : IsOrientedProjectiveIsometry f) :
    IsOrientedProjectiveIsometry (g ∘ f) := by
  obtain ⟨γ, r, v, hγ, hr, hf⟩ := hf
  obtain ⟨δ, s, u, hδ, hs, hg⟩ := hg
  refine ⟨γ.trans δ, s * r, g v, ?_, mul_pos hs hr, fun w => ?_⟩
  · have h := LinearMap.det_comp (γ.toLinearEquiv : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _)
      (δ.toLinearEquiv : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _)
    rw [mul_comm, ← LinearMap.det_comp] at h
    exact lt_of_lt_of_eq (mul_pos hδ hγ) (LinearMap.det_comp _ _).symm
  · rw [Function.comp_apply, hg, hf, hg, map_add, map_smul, smul_add, smul_smul, add_assoc]
    rfl

/-- **The image** is a ball whose centre is the image of the origin. -/
theorem exists_range_eq_ball
    {f : ball (0 : EuclideanSpace ℝ (Fin k)) 1 → ball (0 : EuclideanSpace ℝ (Fin k)) 1}
    (hf : IsOrientedProjectiveIsometry f) :
    ∃ r > 0, Set.range (fun w => (f w : EuclideanSpace ℝ (Fin k))) =
      ball (f ⟨0, by simp⟩ : EuclideanSpace ℝ (Fin k)) r := by
  obtain ⟨γ, r, v, -, hr, hf⟩ := hf
  refine ⟨r, hr, Set.ext fun x => ?_⟩
  have h0 : (f ⟨0, by simp⟩ : EuclideanSpace ℝ (Fin k)) = v := by simp [hf]
  rw [h0, mem_ball_iff_norm]
  constructor
  · rintro ⟨w, rfl⟩
    dsimp only
    rw [hf, add_sub_cancel_left, norm_smul, γ.norm_map, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 w.2)
  · intro hx
    refine ⟨⟨r⁻¹ • γ.symm (x - v), ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, γ.symm.norm_map, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      rwa [inv_mul_lt_one₀ hr]
    · simp only [hf, map_smul, γ.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
        add_sub_cancel]

/-- **Distances are multiplied** by one positive number. -/
theorem exists_dist_eq
    {f : ball (0 : EuclideanSpace ℝ (Fin k)) 1 → ball (0 : EuclideanSpace ℝ (Fin k)) 1}
    (hf : IsOrientedProjectiveIsometry f) : ∃ r > 0, ∀ w w', dist (f w) (f w') = r * dist w w' := by
  obtain ⟨γ, r, v, -, hr, hf⟩ := hf
  refine ⟨r, hr, fun w w' => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, hf, hf, dist_add_left, dist_smul₀, γ.dist_map,
    Real.norm_of_nonneg hr.le]

/-- The reflection of the interval `(-1, 1)` reverses the orientation. -/
theorem not_isOrientedProjectiveIsometry_neg :
    ¬ IsOrientedProjectiveIsometry (k := 1) fun w => -w := by
  rintro ⟨γ, r, v, hγ, hr, hf⟩
  have hv : (v : EuclideanSpace ℝ (Fin 1)) = 0 := by
    have h := hf ⟨0, by simp⟩
    simpa using h.symm
  have h1 : (γ.toLinearEquiv : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
      (-r⁻¹) • LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨c, hc, hx⟩ : ∃ c : ℝ, 0 < c ∧ c • x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      refine ⟨(‖x‖ + 1)⁻¹, by positivity, ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_lt_one₀ (by positivity)]
      exact lt_add_one _
    have h := hf ⟨c • x, hx⟩
    rw [hv, zero_add] at h
    change -(c • x) = r • γ (c • x) at h
    rw [map_smul, smul_comm, ← smul_neg] at h
    have h2 : -x = r • γ x := smul_right_injective _ hc.ne' h
    change γ x = (-r⁻¹) • x
    rw [neg_smul, ← smul_neg, h2, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [h1, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, pow_one, mul_one,
    neg_pos] at hγ
  exact (inv_pos.2 hr).not_gt hγ

/-- The complex conjugation of the unit disc reverses the orientation. -/
theorem not_isOrientedProjectiveIsometry_conj
    (f : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hf : ∀ w, Complex.orthonormalBasisOneI.repr.symm (f w) =
      (starRingEnd ℂ) (Complex.orthonormalBasisOneI.repr.symm w)) :
    ¬ IsOrientedProjectiveIsometry f := by
  rw [isOrientedProjectiveIsometry_iff_complex]
  rintro ⟨c, a, -, h⟩
  have h1 : ∀ z : ℂ, ‖z‖ < 1 → (starRingEnd ℂ) z = c + a * z := fun z hz => by
    have h2 := h ⟨Complex.orthonormalBasisOneI.repr z, by simpa using hz⟩
    rw [hf] at h2
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h2
  have h0 := h1 0 (by simp)
  have h2 := h1 (1 / 2) (by norm_num)
  have h3 := h1 (Complex.I / 2) (by simp; norm_num)
  simp only [map_zero, mul_zero, add_zero] at h0
  subst h0
  have ha : a = 1 := by
    simp only [map_div₀, map_one, Complex.conj_ofNat, zero_add] at h2
    linear_combination -2 * h2
  subst ha
  simp only [map_div₀, Complex.conj_I, Complex.conj_ofNat, zero_add, one_mul] at h3
  refine Complex.I_ne_zero ?_
  linear_combination -h3

/-- A constant map is no projective isometry. -/
theorem not_isOrientedProjectiveIsometry_const (v : ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ¬ IsOrientedProjectiveIsometry fun _ : ball (0 : EuclideanSpace ℝ (Fin 1)) 1 => v := fun h => by
  obtain ⟨r, hr, h⟩ := exists_dist_eq h
  have h1 := h ⟨0, by simp⟩ ⟨EuclideanSpace.single 0 (1 / 2), by simp; norm_num⟩
  rw [dist_self, eq_comm, mul_eq_zero, or_iff_right hr.ne', Subtype.dist_eq] at h1
  simp at h1

/-! ### Round embeddings -/

variable {φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1}

/-- The identity is round. -/
theorem isRound_refl (n : ℕ) : IsRound φ (PlanesEmbedding.refl n) := fun _ => by
  have h : φ ∘ (id : EuclideanSpace ℝ (Fin 2) → _) ∘ φ.symm = id :=
    funext fun w => φ.apply_symm_apply w
  exact h ▸ isOrientedProjectiveIsometry_id

/-- **Composites** of round embeddings are round. -/
theorem isRound_comp {f : PlanesEmbedding l m} {g : PlanesEmbedding m n} (hf : IsRound φ f)
    (hg : IsRound φ g) : IsRound φ (f.comp g) := fun i => by
  have h := isOrientedProjectiveIsometry_comp (hg (f.index i)) (hf i)
  have h1 : (φ ∘ g.map (f.index i) ∘ φ.symm) ∘ φ ∘ f.map i ∘ φ.symm =
      φ ∘ (f.comp g).map i ∘ φ.symm :=
    funext fun w => congrArg (fun p => φ (g.map (f.index i) p)) (φ.symm_apply_apply _)
  exact h1 ▸ h

theorem norm_vec (a : ℝ) : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- Two discs of radius `1 / 2` side by side in the unit disc, the second turned by a right
angle. -/
def twoDiscs : PlanesEmbedding 2 1 :=
  framedDiscs ![!₂[-1 / 2, 0], !₂[1 / 2, 0]] ![1 / 2, 1 / 2] ![0, Real.pi / 2]
    (by simp [Fin.forall_fin_two]) (by
      simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_vec]
      norm_num [abs_of_pos, abs_of_neg])
    (by
      have h : dist (!₂[-1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1 / 2, 0] = 1 := by
        rw [EuclideanSpace.dist_eq]
        norm_num [Real.dist_eq]
      simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, h]
      norm_num)

/-- **Two little discs** are a round embedding. -/
theorem isRound_twoDiscs : IsRound Homeomorph.unitBall twoDiscs :=
  isRound_framedDiscs _ _ _ _ _ _

/-- **The dilation of the plane** by two is an embedding that is not round, however the plane is
identified with the open unit disc. -/
theorem not_isRound_double (f : PlanesEmbedding 1 1) (hf : ∀ p, f.map 0 p = (2 : ℝ) • p) :
    ¬ IsRound φ f := fun h => by
  obtain ⟨r, hr, hd⟩ := exists_dist_eq (h 0)
  have h1 : ∀ p q, dist (φ ((2 : ℝ) • p)) (φ ((2 : ℝ) • q)) = r * dist (φ p) (φ q) := fun p q => by
    have h2 := hd (φ p) (φ q)
    simpa only [Function.comp_apply, φ.symm_apply_apply, hf] using h2
  let e : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he : 0 < dist (φ e) (φ 0) := dist_pos.2 fun h2 => by
    have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) (φ.injective h2)
    exact one_ne_zero h3
  rcases le_or_gt r 1 with hr1 | hr1
  · have h2 : ∀ j : ℕ, dist (φ e) (φ 0) ≤ dist (φ ((1 / 2 : ℝ) ^ j • e)) (φ 0) := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        refine ih.trans ?_
        have h3 := h1 ((1 / 2 : ℝ) ^ (j + 1) • e) 0
        rw [smul_zero, smul_smul, pow_succ', ← mul_assoc, mul_one_div_cancel two_ne_zero,
          one_mul, ← pow_succ'] at h3
        rw [h3]
        exact mul_le_of_le_one_left dist_nonneg hr1
    have h3 : Filter.Tendsto (fun j : ℕ => dist (φ ((1 / 2 : ℝ) ^ j • e)) (φ 0)) Filter.atTop
        (nhds 0) := by
      have h4 : Filter.Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j • e) Filter.atTop (nhds 0) := by
        have h5 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).smul_const e
        rwa [zero_smul] at h5
      have h5 := ((φ.continuous.tendsto 0).comp h4).dist (tendsto_const_nhds (x := φ 0))
      rwa [dist_self] at h5
    exact he.not_ge (ge_of_tendsto' h3 h2)
  · have h2 : ∀ j : ℕ, dist (φ ((2 : ℝ) ^ j • e)) (φ 0) = r ^ j * dist (φ e) (φ 0) := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        have h3 := h1 ((2 : ℝ) ^ j • e) 0
        rwa [smul_zero, smul_smul, ← pow_succ', ih, ← mul_assoc, ← pow_succ'] at h3
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 / dist (φ e) (φ 0)) hr1
    rw [div_lt_iff₀ he, ← h2] at hj
    have h3 := dist_triangle_right (φ ((2 : ℝ) ^ j • e) : EuclideanSpace ℝ (Fin 2)) (φ 0) 0
    have h4 := (φ ((2 : ℝ) ^ j • e)).2
    have h5 := (φ 0).2
    rw [mem_ball] at h4 h5
    rw [Subtype.dist_eq] at hj
    linarith

end Published2.DiscEmbeddings.RoundSanity

end
