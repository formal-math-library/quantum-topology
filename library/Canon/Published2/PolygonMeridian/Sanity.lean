import Canon.Published2.Polygon.Simple
import Canon.Published2.PolygonMeridian

/-!
# Tests for meridians of polygonal knots

* A meridian circle is determined by its edge and its radius, up to the starting point.
* It consists of all points at the distance `r` from the middle of the edge in the normal plane.
* Around every edge of a simple polygon the small meridian circles miss the polygon.
* Around an edge in the first direction of space they turn from the second to the third direction.
-/

namespace Published2.PolygonMeridian.Sanity

open scoped Matrix

variable {n : ℕ} {p : Polygon (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n} {r : ℝ}
  {c c' : ℝ → EuclideanSpace ℝ (Fin 3)}

private theorem inner_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem orthonormal_iff {u v : EuclideanSpace ℝ (Fin 3)} : Orthonormal ℝ ![u, v] ↔
    u.ofLp ⬝ᵥ u.ofLp = 1 ∧ v.ofLp ⬝ᵥ v.ofLp = 1 ∧ u.ofLp ⬝ᵥ v.ofLp = 0 := by
  rw [orthonormal_iff_ite]
  simp only [Fin.forall_fin_two, inner_eq]
  simp [dotProduct_comm v.ofLp]
  tauto

/-- Two meridian circles of the same radius differ by their starting points only. -/
theorem exists_eq_add (h : IsMeridian p i r c) (h' : IsMeridian p i r c') :
    ∃ a, ∀ t, c' t = c (t + a) := by
  obtain ⟨u, v, h1, ⟨l, hl, h2⟩, h3⟩ := h
  obtain ⟨u', v', h1', ⟨l', hl', h2'⟩, h3'⟩ := h'
  obtain ⟨huu, hvv, huv⟩ := orthonormal_iff.1 h1
  obtain ⟨huu', hvv', huv'⟩ := orthonormal_iff.1 h1'
  have h4 : l • (u.ofLp ⨯₃ v.ofLp) = l' • (u'.ofLp ⨯₃ v'.ofLp) :=
    congrArg WithLp.ofLp (h2.symm.trans h2')
  have h5 : l = l' := by
    have h6 := congrArg (fun w => w ⬝ᵥ w) h4
    simp only [smul_dotProduct, dotProduct_smul, cross_dot_cross, huu, hvv, huv, huu', hvv', huv',
      dotProduct_comm v.ofLp u.ofLp, dotProduct_comm v'.ofLp u'.ofLp, smul_eq_mul] at h6
    nlinarith
  have h6 : u.ofLp ⨯₃ v.ofLp = u'.ofLp ⨯₃ v'.ofLp := by
    rw [← h5] at h4
    exact smul_right_injective _ hl.ne' h4
  have hv : v' = (u.ofLp ⬝ᵥ u'.ofLp) • v - (v.ofLp ⬝ᵥ u'.ofLp) • u := by
    have h7 := cross_cross_eq_smul_sub_smul u'.ofLp v'.ofLp u'.ofLp
    rw [← h6, cross_cross_eq_smul_sub_smul, huu', dotProduct_comm v'.ofLp, huv', one_smul,
      zero_smul, sub_zero] at h7
    exact (WithLp.ofLp_injective 2 h7).symm
  obtain ⟨x, hx⟩ : ∃ x, x = u.ofLp ⬝ᵥ u'.ofLp := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = v.ofLp ⬝ᵥ u'.ofLp := ⟨_, rfl⟩
  rw [← hx, ← hy] at hv
  have hvv2 : v'.ofLp ⬝ᵥ v.ofLp = x := by
    rw [hv]
    simp [huv, hvv]
  have huv2 : u.ofLp ⬝ᵥ v'.ofLp = -y := by
    rw [hv]
    simp [huv, huu]
  have hu : u' = x • u + y • v := by
    have h7 := cross_cross_eq_smul_sub_smul' v'.ofLp u'.ofLp v'.ofLp
    rw [← h6, cross_cross_eq_smul_sub_smul', hvv', huv', hvv2, huv2, one_smul, zero_smul, sub_zero,
      neg_smul, sub_neg_eq_add] at h7
    exact (WithLp.ofLp_injective 2 h7).symm
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have h7 := huu'
    rw [hu] at h7
    simp [huv, huu, hvv, dotProduct_comm v.ofLp u.ofLp] at h7
    linarith
  obtain ⟨a, ha⟩ := (Complex.norm_eq_one_iff (⟨x, y⟩ : ℂ)).1 (by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hxy, Real.sqrt_one])
  have hxa : Real.cos a = x := by simpa using congrArg Complex.re ha
  have hya : Real.sin a = y := by simpa using congrArg Complex.im ha
  refine ⟨a, fun t => ?_⟩
  rw [h3', h3, hu, hv, Real.cos_add, Real.sin_add, hxa, hya]
  module

/-- Every point at the distance `r` from the middle of the edge in the normal plane is the starting
point of a meridian circle. -/
theorem exists_isMeridian (hp : p i ≠ p (finRotate n i)) {x : EuclideanSpace ℝ (Fin 3)} (hr : 0 < r)
    (hx : dist x (midpoint ℝ (p i) (p (finRotate n i))) = r)
    (hx' : inner ℝ (x - midpoint ℝ (p i) (p (finRotate n i))) (p (finRotate n i) - p i) = 0) :
    ∃ c, IsMeridian p i r c ∧ c 0 = x := by
  set m := midpoint ℝ (p i) (p (finRotate n i))
  set d := p (finRotate n i) - p i
  have hd : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hp.symm)
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin 3), e = ‖d‖⁻¹ • d := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), u = r⁻¹ • (x - m) := ⟨_, rfl⟩
  have hee : e.ofLp ⬝ᵥ e.ofLp = 1 := by
    rw [← inner_eq, real_inner_self_eq_norm_sq, he, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hd.ne', one_pow]
  have huu : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [← inner_eq, real_inner_self_eq_norm_sq, hu, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      ← dist_eq_norm, hx, inv_mul_cancel₀ hr.ne', one_pow]
  have heu : e.ofLp ⬝ᵥ u.ofLp = 0 := by
    rw [← inner_eq, he, hu, real_inner_smul_left, real_inner_smul_right, real_inner_comm, hx',
      mul_zero, mul_zero]
  have hcr : u.ofLp ⨯₃ (e.ofLp ⨯₃ u.ofLp) = e.ofLp := by
    rw [cross_cross_eq_smul_sub_smul', huu, heu, one_smul, zero_smul, sub_zero]
  refine ⟨fun t => m + r • (Real.cos t • u + Real.sin t • WithLp.toLp 2 (e.ofLp ⨯₃ u.ofLp)),
    ⟨u, WithLp.toLp 2 (e.ofLp ⨯₃ u.ofLp), orthonormal_iff.2 ⟨huu, ?_, dot_cross_self _ _⟩,
      ⟨‖d‖, hd, ?_⟩, fun t => rfl⟩, ?_⟩
  · rw [cross_dot_cross, hee, huu, heu]
    norm_num
  · change d = ‖d‖ • WithLp.toLp 2 (u.ofLp ⨯₃ (e.ofLp ⨯₃ u.ofLp))
    rw [hcr, WithLp.toLp_ofLp, he, smul_inv_smul₀ hd.ne']
  · simp [hu, hr.ne']

/-- A meridian circle consists of all points at the distance `r` from the middle of the edge in the
plane normal to the edge. -/
theorem range_eq (hr : 0 < r) (h : IsMeridian p i r c) :
    Set.range c = {x | dist x (midpoint ℝ (p i) (p (finRotate n i))) = r ∧
      inner ℝ (x - midpoint ℝ (p i) (p (finRotate n i))) (p (finRotate n i) - p i) = 0} := by
  obtain ⟨u, v, h1, ⟨l, hl, h2⟩, h3⟩ := id h
  obtain ⟨huu, hvv, huv⟩ := orthonormal_iff.1 h1
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨t, rfl⟩
    rw [Set.mem_ofPred_eq, dist_eq_norm, h3, add_sub_cancel_left, h2]
    have h4 : ‖Real.cos t • u + Real.sin t • v‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_eq]
      simp [huu, hvv, huv, dotProduct_comm v.ofLp u.ofLp]
      linarith [Real.cos_sq_add_sin_sq t]
    refine ⟨by rw [norm_smul, h4, mul_one, Real.norm_of_nonneg hr.le], ?_⟩
    rw [inner_eq]
    simp
  · have hp : p i ≠ p (finRotate n i) := fun hp => by
      rw [hp, sub_self] at h2
      have h4 := congrArg (fun w => w ⬝ᵥ w) (congrArg WithLp.ofLp h2)
      simp [cross_dot_cross, huu, hvv, huv, hl.ne'] at h4
    obtain ⟨c', h4, rfl⟩ := exists_isMeridian hp hr hx.1 hx.2
    obtain ⟨a, ha⟩ := exists_eq_add h h4
    exact ⟨_, (ha 0).symm⟩

/-- Small meridian circles of a simple polygon do not meet it. -/
theorem exists_disjoint_boundary (hp : Polygon.IsSimple p) (i : Fin n) :
    ∃ ε > 0, ∀ r c, 0 < r → r < ε → IsMeridian p i r c → Disjoint (Set.range c) (p.boundary ℝ) := by
  set m := midpoint ℝ (p i) (p (finRotate n i))
  have hne : p i ≠ p (finRotate n i) := fun h => by
    have h1 := hp.injective h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp.three_le
    rw [finRotate_apply] at h1
    simp at h1
  have hcl : IsClosed (⋃ j : {j // j ≠ i}, p.edgeSet ℝ j.1) :=
    isClosed_iUnion_of_finite fun j => (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hm : m ∉ ⋃ j : {j // j ≠ i}, p.edgeSet ℝ j.1 := fun h => by
    obtain ⟨⟨j, hji⟩, hj⟩ := Set.mem_iUnion.1 h
    obtain h1 | h1 := (hp.inter_subset i j hji.symm ⟨wbtw_midpoint ℝ _ _, hj⟩).1
    · exact hne ((midpoint_eq_left_iff ℝ).1 h1)
    · exact hne ((midpoint_eq_right_iff ℝ).1 h1)
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl m hm
  refine ⟨ε, hε, fun r c hr hrε hc => ?_⟩
  rw [range_eq hr hc, Set.disjoint_left]
  rintro x ⟨hx, hx'⟩ hxp
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hxp
  obtain rfl | hji := eq_or_ne j i
  · obtain ⟨s, -, rfl⟩ := hj
    have h1 : AffineMap.lineMap (p j) (p (finRotate n j)) s -
        midpoint ℝ (p j) (p (finRotate n j)) = (s - 2⁻¹) • (p (finRotate n j) - p j) := by
      rw [AffineMap.lineMap_apply_module', midpoint_eq_smul_add, invOf_eq_inv]
      module
    rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_eq_zero] at hx'
    obtain h2 | h2 := hx'
    · rw [dist_eq_norm, h1, h2, zero_smul, norm_zero] at hx
      exact hr.ne hx
    · exact hne (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))).symm
  · exact h (Metric.mem_ball.2 (hx.trans_lt hrε)) (Set.mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)

/-! ### A triangle -/

/-- The triangle in the horizontal plane with the vertices `(-1, 0, 0)`, `(1, 0, 0)`, `(0, 1, 0)`.
-/
def triangle : Polygon (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨![!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0]]⟩

/-- A meridian circle around the first edge, which points in the first direction, turns from the
second direction to the third one. -/
theorem isMeridian_triangle (r : ℝ) :
    IsMeridian triangle 0 r fun t => !₂[0, r * Real.cos t, r * Real.sin t] := by
  have h : finRotate 3 0 = 1 := by decide
  refine ⟨!₂[0, 1, 0], !₂[0, 0, 1], orthonormal_iff.2 ?_, ⟨2, two_pos, ?_⟩, fun t => ?_⟩
  · simp
  · rw [h, cross_apply]
    ext k
    fin_cases k <;> simp [triangle]
    norm_num
  · rw [h, midpoint_eq_smul_add]
    ext k
    fin_cases k <;> simp [triangle]

/-- The other sense of rotation is wrong. -/
theorem not_isMeridian_triangle {r : ℝ} (hr : r ≠ 0) :
    ¬ IsMeridian triangle 0 r fun t => !₂[0, r * Real.cos t, -(r * Real.sin t)] := by
  intro h
  obtain ⟨a, ha⟩ := exists_eq_add (isMeridian_triangle r) h
  have h1 : r * Real.cos 0 = r * Real.cos (0 + a) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) (ha 0)
  have h2 : -(r * Real.sin (Real.pi / 2)) = r * Real.sin (Real.pi / 2 + a) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (ha (Real.pi / 2))
  rw [Real.sin_pi_div_two, add_comm, Real.sin_add_pi_div_two] at h2
  rw [zero_add, Real.cos_zero] at h1
  exact hr (by linarith)

end Published2.PolygonMeridian.Sanity
