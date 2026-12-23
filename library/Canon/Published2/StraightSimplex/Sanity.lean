import Canon.Hyperbolic.IdealSimplex.Sanity
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Links2.IdealSimplexCone
import Canon.Lemmas.Links2.StraightSimplex
import Canon.Published2.KleinModel.Sanity
import Canon.Published2.StraightSimplex
import Canon.Published3.Hyperbolic.StraightSimplex

/-!
# Tests of the straight simplices of hyperbolic 3-space
-/

noncomputable section

open Hyperbolic hiding kleinPoint
open MeasureTheory Hyperbolic.UpperHalfSpace
open scoped OnePoint

namespace Published2.StraightSimplexTests

open KleinModel KleinModelTests LorentzModel LorentzModelTests StraightSimplex

/-! ### The simplex -/

/-- The straight simplex with two vertices in hyperbolic space is the geodesic segment. -/
theorem mem_simplex_pair_iff (p q r : Hyperbolic.UpperHalfSpace) :
    q ∈ simplex ![hyperboloidPoint p, hyperboloidPoint r] ↔ dist p q + dist q r = dist p r := by
  have hp := hyperboloidPoint_zero_pos p
  have hq := hyperboloidPoint_zero_pos q
  have hr := hyperboloidPoint_zero_pos r
  rw [← kleinPoint_mem_segment_iff]
  constructor
  · rintro ⟨c, hc, e⟩
    rw [Fin.sum_univ_two] at e
    have e0 := congrFun e 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at e e0
    refine ⟨c 0 * hyperboloidPoint p 0 / hyperboloidPoint q 0,
      c 1 * hyperboloidPoint r 0 / hyperboloidPoint q 0, div_nonneg (mul_nonneg (hc 0) hp.le) hq.le,
      div_nonneg (mul_nonneg (hc 1) hr.le) hq.le, ?_, ?_⟩
    · rw [← add_div, ← e0, div_self hq.ne']
    · rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul, mul_smul, smul_kleinPoint,
        smul_kleinPoint, ← smul_add, ← e]
      rfl
  · rintro ⟨a, b, ha, hb, -, e⟩
    refine ⟨![hyperboloidPoint q 0 * (a * (hyperboloidPoint p 0)⁻¹),
      hyperboloidPoint q 0 * (b * (hyperboloidPoint r 0)⁻¹)], ?_, ?_⟩
    · exact Fin.forall_fin_two.2 ⟨by simp; positivity, by simp; positivity⟩
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_smul, mul_smul, mul_smul, mul_smul, ← smul_add]
      exact (smul_kleinPoint q).symm.trans (congrArg _ e.symm)

/-- **The parametrised simplex**: with its vertices in hyperbolic space the simplex is the image of
the parametrised straight simplex, which carries barycentric coordinates to the hyperboloid. -/
theorem image_simplex {k : ℕ} (v : Fin (k + 1) → Hyperboloid.sheet 3) :
    hyperboloidPoint '' simplex (fun i => (v i : Fin 4 → ℝ)) =
      Set.range fun t => (Published3.Hyperbolic.straightSimplex v t : Fin 4 → ℝ) := by
  have h (x : Fin 4 → ℝ) : x ∈ Hyperboloid.sheet 3 ↔ ∃ p, hyperboloidPoint p = x := by
    rw [exists_hyperboloidPoint_eq_iff, form_eq, neg_eq_iff_eq_neg, lorentz_apply]
    refine and_congr_left' (Eq.congr_left ?_)
    simp [Hyperboloid.lorentzForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨t, ht⟩ := (Hyperboloid.mem_range_straightSimplex_iff v ⟨_, (h _).2 ⟨p, rfl⟩⟩).2 hp
    exact ⟨t, congrArg Subtype.val ht⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨p, hp⟩ := (h _).1 (Published3.Hyperbolic.straightSimplex v t).2
    refine ⟨p, ?_, hp⟩
    obtain ⟨c, hc, e⟩ := (Hyperboloid.mem_range_straightSimplex_iff v _).1 ⟨t, rfl⟩
    exact ⟨c, hc, hp.trans e⟩

/-- Positive multiples of the vertices give the same simplex. -/
theorem simplex_smul {n : ℕ} (v : Fin n → Fin 4 → ℝ) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    simplex (fun i => c i • v i) = simplex v := by
  ext p
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨fun i => a i * c i, fun i => mul_nonneg (ha i) (hc i).le, by simpa [mul_smul] using e⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨fun i => a i / c i, fun i => div_nonneg (ha i) (hc i).le, by
      simpa [smul_smul, div_mul_cancel₀ _ (hc _).ne'] using e⟩

/-- The straight simplex with four vertices at infinity is the ideal simplex. -/
theorem simplex_idealPoint (x : Fin 4 → OnePoint ℂ) :
    simplex (fun i => idealPoint (x i)) = idealSimplex x :=
  Set.ext fun p => (mem_idealSimplex_iff x p).symm

/-- The point `(0, 2)` lies on the segment from `(0, 1)` to `(0, 4)`, and `(0, 4)` does not lie on
that from `(0, 1)` to `(0, 2)`. -/
theorem simplex_value :
    mk 0 2 two_pos ∈ simplex ![hyperboloidPoint (mk 0 1 one_pos),
        hyperboloidPoint (mk 0 4 four_pos)] ∧
      mk 0 4 four_pos ∉ simplex ![hyperboloidPoint (mk 0 1 one_pos),
        hyperboloidPoint (mk 0 2 two_pos)] := by
  constructor
  · refine ⟨![2 / 5, 2 / 5], ?_, ?_⟩
    · exact Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩
    · ext i
      fin_cases i <;> simp [hyperboloidPoint, Fin.sum_univ_two] <;> norm_num
  · rintro ⟨c, hc, e⟩
    have e0 := congrFun e 0
    have e3 := congrFun e 3
    simp [hyperboloidPoint, Fin.sum_univ_two] at e0 e3
    norm_num at e0 e3
    linarith [hc 0]

/-! ### The signed volume -/

/-- The ideal simplex with the vertices `0, 1, i, ∞` has positive orientation. -/
theorem det_idealPoint_pos :
    0 < (Matrix.of ![idealPoint (0 : ℂ), idealPoint (1 : ℂ), idealPoint Complex.I,
      idealPoint ∞]).det := by
  rw [Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, idealPoint, centralProjection, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

/-- The signed volume of the regular ideal simplex. -/
theorem signedVolume_regular :
    signedVolume ![idealPoint ∞, idealPoint (1 : ℂ), idealPoint (⟨-1 / 2, -(√3 / 2)⟩ : ℂ),
      idealPoint (⟨-1 / 2, √3 / 2⟩ : ℂ)] = v3 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hv : ![idealPoint ∞, idealPoint (1 : ℂ), idealPoint (⟨-1 / 2, -(√3 / 2)⟩ : ℂ),
      idealPoint (⟨-1 / 2, √3 / 2⟩ : ℂ)] = ![![1, 0, 0, 1], ![1, 1, 0, 0],
        ![1, -1 / 2, -(√3 / 2), 0], ![1, -1 / 2, √3 / 2, 0]] := by
    rw [idealPoint_of_normSq_eq_one Complex.normSq_one, idealPoint_of_normSq_eq_one (by
      rw [Complex.normSq_mk]; linarith), idealPoint_of_normSq_eq_one (by
        rw [Complex.normSq_mk]; linarith)]
    rfl
  have h : 0 < (Matrix.of ![idealPoint ∞, idealPoint (1 : ℂ), idealPoint (⟨-1 / 2, -(√3 / 2)⟩ : ℂ),
      idealPoint (⟨-1 / 2, √3 / 2⟩ : ℂ)]).det := by
    rw [hv, Matrix.det_succ_row_zero]
    simp [Matrix.det_fin_three, Fin.sum_univ_succ, Fin.succAbove]
    linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  have hs : simplex ![idealPoint ∞, idealPoint (1 : ℂ), idealPoint (⟨-1 / 2, -(√3 / 2)⟩ : ℂ),
      idealPoint (⟨-1 / 2, √3 / 2⟩ : ℂ)] = v3.regularIdealTetrahedron := by
    rw [← idealSimplex_cubeRoots, ← idealSimplex_comp_perm _ (Equiv.swap 2 3),
      ← simplex_idealPoint]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [signedVolume, sign_pos h, hs]
  simp
  rfl

/-- A permutation of the vertices multiplies the signed volume by its sign. -/
theorem signedVolume_comp_perm (v : Fin 4 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    signedVolume (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) * signedVolume v := by
  have h : simplex (v ∘ σ) = simplex v := by
    ext p
    constructor
    · rintro ⟨c, hc, e⟩
      refine ⟨c ∘ σ.symm, fun i => hc _, e.trans ?_⟩
      rw [← Equiv.sum_comp σ fun i => (c ∘ σ.symm) i • v i]
      simp
    · rintro ⟨c, hc, e⟩
      exact ⟨c ∘ σ, fun i => hc _, e.trans (Equiv.sum_comp σ fun i => c i • v i).symm⟩
  have h' : (Matrix.of (v ∘ σ)).det = (Equiv.Perm.sign σ : ℤ) * (Matrix.of v).det :=
    Matrix.det_permute σ (Matrix.of v)
  rw [signedVolume, h, h', signedVolume]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e, Left.sign_neg]

/-- With two vertices exchanged the signed volume of the regular ideal simplex is negative. -/
theorem signedVolume_regular_swap :
    signedVolume ![idealPoint ∞, idealPoint (1 : ℂ), idealPoint (⟨-1 / 2, √3 / 2⟩ : ℂ),
      idealPoint (⟨-1 / 2, -(√3 / 2)⟩ : ℂ)] = -v3 := by
  have h := signedVolume_comp_perm ![idealPoint ∞, idealPoint (1 : ℂ),
    idealPoint (⟨-1 / 2, -(√3 / 2)⟩ : ℂ), idealPoint (⟨-1 / 2, √3 / 2⟩ : ℂ)] (Equiv.swap 2 3)
  rw [signedVolume_regular, Equiv.Perm.sign_swap (by decide)] at h
  convert h using 2
  · ext i
    fin_cases i <;> rfl
  · simp

/-- An isometry preserves the signed volume up to the determinant of its Lorentz transformation. -/
theorem signedVolume_lorentz (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (A : MinkowskiSpace.orthogonalGroup 4)
    (hA : ∀ p, A.1 (hyperboloidPoint p) = hyperboloidPoint (γ p)) (v : Fin 4 → Fin 4 → ℝ) :
    signedVolume (fun i => A.1 (v i)) =
      SignType.sign (LinearMap.det A.1.toLinearMap) * signedVolume v := by
  have h : simplex (fun i => A.1 (v i)) = γ '' simplex v := by
    ext p
    constructor
    · rintro ⟨c, hc, e⟩
      refine ⟨γ.symm p, ⟨c, hc, A.1.injective ?_⟩, γ.apply_symm_apply p⟩
      rw [hA, γ.apply_symm_apply, e, map_sum]
      simp
    · rintro ⟨q, ⟨c, hc, e⟩, rfl⟩
      exact ⟨c, hc, by rw [← hA, e, map_sum]; simp⟩
  have h' : (Matrix.of fun i => A.1 (v i)).det =
      LinearMap.det A.1.toLinearMap * (Matrix.of v).det := by
    rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose (Matrix.of v), ← Matrix.det_mul,
      ← Matrix.det_transpose]
    exact congrArg Matrix.det (Matrix.ext fun i j =>
      (congrFun (LinearMap.toMatrix'_mulVec A.1.toLinearMap (v j)) i).symm)
  rw [signedVolume, h, volume_image_isometryEquiv, h', sign_mul]
  push_cast
  rw [signedVolume, mul_assoc]

end Published2.StraightSimplexTests

end
