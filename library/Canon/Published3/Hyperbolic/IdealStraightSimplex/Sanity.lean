import Canon.Hyperbolic.CuspCompactification.Sanity
import Canon.Published3.Hyperbolic.IdealStraightSimplex

/-!
# Tests for the straight ideal simplices

* The vertices are the cusps of the vectors.
* The edges that start at `∞` are vertical lines; an edge of the Picard group.
* The faces are the straight simplices of the vectors that are left.
* The image of a tetrahedron is the convex hull of its vertices.
-/

noncomputable section

namespace Published3

open _root_.Hyperbolic (CuspidalHalfSpace HalfSpaceAux.herm IsParabolicFixedPoint idealSimplex
  idealPointMatrix)

open Published2.HermitianModel (ofHermitian)

open scoped ComplexOrder Matrix OnePoint

variable {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)} {n : ℕ}
  {v : Fin (n + 1) → {v : Fin 2 → ℂ // v ≠ 0}}

/-- Property: the vertices, the points with a coordinate equal to one, go to the cusps of the
vectors. -/
theorem idealStraightSimplex_of_eq_one
    (hv : Function.Injective fun i => Projectivization.mk' ℂ (v i))
    (hΓ : ∀ i, IsParabolicFixedPoint Γ
      ((OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (v i))))
    (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) (hi : x i = 1) :
    idealStraightSimplex v hv hΓ x = CuspidalHalfSpace.ofCusp ⟨_, hΓ i⟩ := by
  have h : ∃ j, x j = 1 := ⟨i, hi⟩
  exact (dif_pos h).trans (congrArg CuspidalHalfSpace.ofCusp (Subtype.ext (congrArg (fun i =>
    (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (v i)))
      (HermitianPoint.eq_of_eq_one h.choose_spec hi))))

/-- Property: the value at every other point. -/
theorem idealStraightSimplex_of_posDef
    (hv : Function.Injective fun i => Projectivization.mk' ℂ (v i))
    (hΓ : ∀ i, IsParabolicFixedPoint Γ
      ((OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (v i))))
    (x : stdSimplex ℝ (Fin (n + 1)))
    (h : (∑ i, x i • Matrix.vecMulVec (v i).1 (star (v i).1)).PosDef) :
    idealStraightSimplex v hv hΓ x = CuspidalHalfSpace.ofPoint (ofHermitian _ h) := by
  refine dif_neg fun ⟨i, hi⟩ => h.det_pos.ne' ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by
    rw [HermitianPoint.eq_zero_of_eq_one hi hj, zero_smul]) (by simp), hi, one_smul,
    Matrix.det_vecMulVec]

/-- The vectors `(1, 0)` and `(w, 1)` of the points `∞` and `w`. -/
def edgeVectors (w : ℂ) : Fin 2 → {v : Fin 2 → ℂ // v ≠ 0} :=
  ![⟨![1, 0], fun h => one_ne_zero (congrFun h 0)⟩, ⟨![w, 1], fun h => one_ne_zero (congrFun h 1)⟩]

/-- Example: the edge from `∞` to a point `w` of the plane is the vertical line over `w`. -/
theorem idealStraightSimplex_edge (w : ℂ)
    (hv : Function.Injective fun i => Projectivization.mk' ℂ (edgeVectors w i))
    (hΓ : ∀ i, IsParabolicFixedPoint Γ
      ((OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (edgeVectors w i))))
    (x : stdSimplex ℝ (Fin 2)) (h0 : 0 < x 0) (h1 : 0 < x 1) :
    idealStraightSimplex (edgeVectors w) hv hΓ x =
      CuspidalHalfSpace.ofPoint (Hyperbolic.UpperHalfSpace.mk w √(x 0 / x 1)
        (Real.sqrt_pos.2 (div_pos h0 h1))) := by
  have h := HermitianPoint.posDef_sum hv x.2.1 zero_ne_one h0 h1
  have e : ∑ i, x i • Matrix.vecMulVec (edgeVectors w i).1 (star (edgeVectors w i).1) =
      !![(x 0 + x 1 * Complex.normSq w : ℂ), x 1 * w; x 1 * (starRingEnd ℂ) w, x 1] := by
    ext i j
    rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [edgeVectors, Complex.mul_conj]
  rw [idealStraightSimplex_of_posDef hv hΓ x h]
  refine congrArg CuspidalHalfSpace.ofPoint ?_
  generalize ∑ i, x i • Matrix.vecMulVec (edgeVectors w i).1 (star (edgeVectors w i).1) = N at h e
  subst e
  refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
  · exact mul_div_cancel_left₀ w (Complex.ofReal_ne_zero.2 h1.ne')
  · change √(Complex.re (Matrix.det _)) / x 1 = √(x 0 / x 1)
    have e : (x 0 + x 1 * Complex.normSq w) * x 1 - x 1 * w * (x 1 * (starRingEnd ℂ) w) =
        ((x 0 / x 1 * x 1 ^ 2 : ℝ) : ℂ) := by
      have : (x 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
      rw [← Complex.mul_conj]
      push_cast
      field_simp
      ring
    rw [Matrix.det_fin_two_of, e, Complex.ofReal_re, Real.sqrt_mul (div_pos h0 h1).le,
      Real.sqrt_sq h1.le, mul_div_cancel_right₀ _ h1.ne']

/-- Example: in the Picard group, whose cusps include `∞` and `0`, the midpoint of the edge between
these two cusps with the vectors `(1, 0)` and `(0, 1)` is the point `(0, 1)`. -/
theorem idealStraightSimplex_picard : ∃ hv hΓ, ∀ x : stdSimplex ℝ (Fin 2),
    x 0 = 1 / 2 → x 1 = 1 / 2 →
      idealStraightSimplex (Γ := CuspCompactificationSanity.picard) (edgeVectors 0) hv hΓ x =
        CuspidalHalfSpace.ofPoint (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos) := by
  have e0 : (OnePoint.equivProjectivization ℂ).symm
      (Projectivization.mk' ℂ (edgeVectors 0 0)) = ∞ :=
    (OnePoint.equivProjectivization_symm_apply_mk ℂ _ _).trans (if_pos rfl)
  have e1 : (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (edgeVectors 0 1)) =
      ((0 : ℂ) : OnePoint ℂ) := by
    refine (OnePoint.equivProjectivization_symm_apply_mk ℂ _ _).trans ?_
    simp
  have hv : Function.Injective fun i => Projectivization.mk' ℂ (edgeVectors 0 i) := by
    refine fun i j h => ?_
    replace h := congrArg (OnePoint.equivProjectivization ℂ).symm h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (OnePoint.infty_ne_coe _ (e0.symm.trans (h.trans e1))).elim
    · exact (OnePoint.coe_ne_infty _ (e1.symm.trans (h.trans e0))).elim
    · rfl
  have hΓ : ∀ i, IsParabolicFixedPoint CuspCompactificationSanity.picard
      ((OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (edgeVectors 0 i))) := by
    intro i
    fin_cases i
    · exact e0 ▸ CuspCompactificationSanity.isParabolicFixedPoint_picard_infty
    · exact e1 ▸ CuspCompactificationSanity.isParabolicFixedPoint_picard_zero
  refine ⟨hv, hΓ, fun x h0 h1 => ?_⟩
  rw [idealStraightSimplex_edge 0 hv hΓ x (by rw [h0]; norm_num) (by rw [h1]; norm_num)]
  refine congrArg CuspidalHalfSpace.ofPoint (Hyperbolic.UpperHalfSpace.ext rfl ?_)
  change √(x 0 / x 1) = 1
  rw [h0, h1, div_self (by norm_num), Real.sqrt_one]

/-- Property: on a face, that is on the points with `xᵢ = 0`, the simplex is the straight ideal
simplex of the other vectors. -/
theorem idealStraightSimplex_face {v : Fin (n + 2) → {v : Fin 2 → ℂ // v ≠ 0}}
    (hv : Function.Injective fun i => Projectivization.mk' ℂ (v i))
    (hΓ : ∀ i, IsParabolicFixedPoint Γ
      ((OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (v i))))
    (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))) :
    idealStraightSimplex v hv hΓ (stdSimplex.map i.succAbove x) =
      idealStraightSimplex (v ∘ i.succAbove) (hv.comp i.succAbove_right_injective)
        (fun j => hΓ (i.succAbove j)) x := by
  have hx : ∀ j, stdSimplex.map i.succAbove x (i.succAbove j) = x j := fun j => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single j]
    · exact fun k hk hkj => absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hk).2) hkj
    · exact fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩)).elim
  have hi : stdSimplex.map i.succAbove x i = 0 := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun k hk => absurd (Finset.mem_filter.1 hk).2 (Fin.succAbove_ne i k)
  by_cases h : ∃ j, x j = 1
  · obtain ⟨j, hj⟩ := h
    rw [idealStraightSimplex_of_eq_one _ _ x j hj,
      idealStraightSimplex_of_eq_one hv hΓ _ (i.succAbove j) ((hx j).trans hj)]
    rfl
  · have h1 := HermitianPoint.posDef_of_ne_one (hv.comp i.succAbove_right_injective) x
      (not_exists.1 h)
    have e : ∑ k, stdSimplex.map i.succAbove x k • Matrix.vecMulVec (v k).1 (star (v k).1) =
        ∑ j, x j • Matrix.vecMulVec ((v ∘ i.succAbove) j).1 (star ((v ∘ i.succAbove) j).1) := by
      rw [Fin.sum_univ_succAbove _ i, hi, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun j _ => by rw [hx]; rfl
    refine (idealStraightSimplex_of_posDef hv hΓ _ (by rw [e]; exact h1)).trans (Eq.trans ?_
      (idealStraightSimplex_of_posDef (v := v ∘ i.succAbove)
        (hv.comp i.succAbove_right_injective) (fun j => hΓ (i.succAbove j)) x h1).symm)
    congr 2

/-- The matrix `v v*` of a vector is a positive multiple of the null matrix of its point at
infinity. -/
theorem exists_vecMulVec_eq_smul (w : {v : Fin 2 → ℂ // v ≠ 0}) :
    ∃ κ : ℝ, 0 < κ ∧ Matrix.vecMulVec w.1 (star w.1) = κ • idealPointMatrix
      ((OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ w)) := by
  have e : Matrix.vecMulVec w.1 (star w.1) =
      !![w.1 0 * (starRingEnd ℂ) (w.1 0), w.1 0 * (starRingEnd ℂ) (w.1 1);
        w.1 1 * (starRingEnd ℂ) (w.1 0), w.1 1 * (starRingEnd ℂ) (w.1 1)] := by
    ext i j
    rw [Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have h : (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ w) =
      if w.1 1 = 0 then ∞ else ((w.1 1)⁻¹ * w.1 0 : ℂ) :=
    OnePoint.equivProjectivization_symm_apply_mk ℂ w.1 w.2
  rw [e, h]
  split_ifs with h1
  · refine ⟨Complex.normSq (w.1 0), Complex.normSq_pos.2 fun h0 => w.2 (funext fun i => ?_), ?_⟩
    · fin_cases i <;> assumption
    · rw [h1]
      exact Hyperbolic.rankOne_eq_smul_idealPointMatrix_infty (w.1 0)
  · refine ⟨Complex.normSq (w.1 1), Complex.normSq_pos.2 h1, ?_⟩
    rw [inv_mul_eq_div]
    exact Hyperbolic.rankOne_eq_smul_idealPointMatrix_coe (w.1 0) h1

/-- Property: the image of a tetrahedron in hyperbolic space is the convex hull of its four vertices
at infinity. -/
theorem ofPoint_mem_range_iff {v : Fin 4 → {v : Fin 2 → ℂ // v ≠ 0}}
    (hv : Function.Injective fun i => Projectivization.mk' ℂ (v i))
    (hΓ : ∀ i, IsParabolicFixedPoint Γ
      ((OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (v i))))
    (p : Hyperbolic.UpperHalfSpace) :
    CuspidalHalfSpace.ofPoint p ∈ Set.range (idealStraightSimplex v hv hΓ) ↔
      p ∈ idealSimplex fun i =>
        (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (v i)) := by
  choose κ hκ e using fun i => exists_vecMulVec_eq_smul (v i)
  constructor
  · rintro ⟨x, hx⟩
    by_cases h : ∃ i, x i = 1
    · obtain ⟨i, hi⟩ := h
      rw [idealStraightSimplex_of_eq_one hv hΓ x i hi] at hx
      exact (Sum.inr_ne_inl hx).elim
    · have h1 := HermitianPoint.posDef_of_ne_one hv x (not_exists.1 h)
      rw [idealStraightSimplex_of_posDef hv hΓ x h1] at hx
      obtain rfl := Sum.inl_injective hx
      obtain ⟨r, hr, h2⟩ : ∃ r : ℝ, 0 ≤ r ∧ HalfSpaceAux.herm (ofHermitian _ h1).z
          (ofHermitian _ h1).t = r • ∑ i, x i • Matrix.vecMulVec (v i).1 (star (v i).1) :=
        ⟨_, inv_nonneg.2 (Real.sqrt_nonneg _), HermitianPoint.herm_ofHermitian h1⟩
      refine ⟨fun i => r * (x i * κ i), fun i => mul_nonneg hr (mul_nonneg (x.2.1 i) (hκ i).le),
        h2.trans ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [e, smul_smul, smul_smul, mul_assoc]
  · rintro ⟨c, hc, h⟩
    have h1 : HalfSpaceAux.herm p.z p.t =
        ∑ i, (c i / κ i) • Matrix.vecMulVec (v i).1 (star (v i).1) := by
      rw [h]
      exact Finset.sum_congr rfl fun i _ => by rw [e, smul_smul, div_mul_cancel₀ _ (hκ i).ne']
    have hy : ∀ i, 0 ≤ c i / κ i := fun i => div_nonneg (hc i) (hκ i).le
    have hS : 0 < ∑ i, c i / κ i := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hy i) fun h0 => ?_
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy i).1 h0.symm
      rw [Finset.sum_eq_zero fun i hi => by rw [h2 i hi, zero_smul]] at h1
      have h3 := HermitianPoint.det_herm p
      rw [h1, Matrix.det_zero] at h3
      exact zero_ne_one h3
    let x : stdSimplex ℝ (Fin 4) := ⟨fun i => (∑ i, c i / κ i)⁻¹ * (c i / κ i),
      fun i => mul_nonneg (inv_nonneg.2 hS.le) (hy i), by
        rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']⟩
    have h2 : ∑ i, x i • Matrix.vecMulVec (v i).1 (star (v i).1) =
        (∑ i, c i / κ i)⁻¹ • HalfSpaceAux.herm p.z p.t := by
      rw [h1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; rfl
    have h3 : ∀ N (hN : N.PosDef), N = (∑ i, c i / κ i)⁻¹ • HalfSpaceAux.herm p.z p.t →
        ofHermitian N hN = p := by
      rintro _ hN rfl
      exact HermitianPoint.ofHermitian_smul_herm p (inv_pos.2 hS) hN
    have h4 : (∑ i, x i • Matrix.vecMulVec (v i).1 (star (v i).1)).PosDef := by
      rw [h2]
      exact (HermitianPoint.posDef_herm p).smul (inv_pos.2 hS)
    exact ⟨x, (idealStraightSimplex_of_posDef hv hΓ x h4).trans
      (congrArg CuspidalHalfSpace.ofPoint (h3 _ h4 h2))⟩

end Published3

end
