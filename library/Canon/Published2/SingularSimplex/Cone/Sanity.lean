/-
Tests for the cone on a singular simplex.
-/
import Canon.AlgebraicTopology.SingularHomology.BarycentricSubdivision
import Canon.Lemmas.Links2.SingularSimplex.Cone
import Canon.Published2.SingularSimplex.Cone
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Tests for the cone on a singular simplex

The faces of a cone are the simplex itself and the cones on its faces, so the boundary of `bσ` is
`σ - b(∂σ)`.  The cone on the simplex with vertices `w₀, …, wₙ` is the simplex with vertices
`b, w₀, …, wₙ`.  The example is the cone on a loop around the unit circle, which fills the disc.
-/

namespace Published2.SingularSimplex.ConeSanity

open Set

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E} {b : Y} (hb : StarConvex ℝ (b : E) Y)

/-- The face of a simplex opposite the vertex `i`. -/
noncomputable def face (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

theorem face_apply_succAbove (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    face i x (i.succAbove j) = x j := by
  rw [face, ContinuousMap.coe_mk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [Finset.filter_eq']

theorem face_apply_self (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))) : face i x i = 0 := by
  rw [face, ContinuousMap.coe_mk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_ne]

/-- The vertex `0` of the cone is its apex. -/
theorem cone_vertex (σ : C(stdSimplex ℝ (Fin (n + 1)), Y)) :
    cone b hb σ (stdSimplex.vertex 0) = b :=
  Subtype.ext ((cone_apply hb σ _ (stdSimplex.vertex 0) (by simp)).trans (by simp))

/-- The face of the cone opposite its apex is the given simplex. -/
theorem cone_comp_face_zero (σ : C(stdSimplex ℝ (Fin (n + 1)), Y)) :
    (cone b hb σ).comp (face 0) = σ := by
  ext x
  have h0 : face 0 x 0 = 0 := face_apply_self 0 x
  refine (cone_apply hb σ _ x fun i => ?_).trans (by simp [h0])
  simpa [h0] using face_apply_succAbove 0 x i

/-- Each other face of the cone is the cone on a face. -/
theorem cone_comp_face_succ (σ : C(stdSimplex ℝ (Fin (n + 2)), Y)) (i : Fin (n + 2)) :
    (cone b hb σ).comp (face i.succ) = cone b hb (σ.comp (face i)) := by
  ext t
  obtain ⟨x, hx⟩ := exists_eq_mul t
  have h0 : face i.succ t 0 = t 0 := face_apply_succAbove i.succ t 0
  rw [cone_apply hb _ t x hx, ContinuousMap.comp_apply, cone_apply hb σ _ (face i x), h0]
  · rfl
  · intro j
    rw [h0]
    rcases eq_or_ne j i with rfl | hj
    · rw [face_apply_self, face_apply_self, mul_zero]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [face_apply_succAbove, ← hx, ← Fin.succ_succAbove_succ, face_apply_succAbove]

section Chains

open CategoryTheory Limits Simplicial Opposite

universe u

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- A singular simplex as a singular chain with coefficients in `R`. -/
noncomputable def chain {X : Type u} [TopologicalSpace X] (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    R ⟶ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ)

theorem chain_d {X : Type u} [TopologicalSpace X] (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    chain R σ ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) • chain R (σ.comp (face i)) :=
  SSet.ιChainComplex_d _ _ _

variable {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] {Z : Set V} {a : Z}

/-- The boundary of a cone is the given simplex minus the cone on its boundary. -/
theorem cone_d (ha : StarConvex ℝ (a : V) Z) (σ : C(stdSimplex ℝ (Fin (n + 2)), Z)) :
    chain R (cone a ha σ) ≫ ((TopCat.toSSet.obj (TopCat.of Z)).chainComplex R).d (n + 2) (n + 1) =
      chain R σ - ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) • chain R (cone a ha (σ.comp (face i))) := by
  rw [chain_d, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib, cone_comp_face_zero]
  simp [cone_comp_face_succ, pow_succ]

/-- The boundary of the cone on a point is the point minus the apex. -/
theorem cone_d_zero (ha : StarConvex ℝ (a : V) Z) (σ : C(stdSimplex ℝ (Fin 1), Z)) :
    chain R (cone a ha σ) ≫ ((TopCat.toSSet.obj (TopCat.of Z)).chainComplex R).d 1 0 =
      chain R σ - chain R (ContinuousMap.const _ a) := by
  have h : (cone a ha σ).comp (face 1) = ContinuousMap.const _ a := by
    ext x
    have hx : face 1 x = stdSimplex.vertex 0 := by
      rw [@Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ x (stdSimplex.vertex 0)]
      exact stdSimplex.map_vertex _ _
    rw [ContinuousMap.comp_apply, hx, cone_vertex, ContinuousMap.const_apply]
  rw [chain_d, Fin.sum_univ_two, cone_comp_face_zero, h]
  simp [sub_eq_add_neg]

/-- The cone on the affine simplex with vertices `w₀, …, wₙ` is the affine simplex with vertices
`a, w₀, …, wₙ`. -/
theorem cone_linearSimplex (hZ : Convex ℝ Z) (w : Fin (n + 1) → Z) :
    cone a (hZ.starConvex a.2) (LinearChain.linearSimplex hZ w) =
      LinearChain.linearSimplex hZ (Matrix.vecCons a w) := by
  ext t
  obtain ⟨x, hx⟩ := exists_eq_mul t
  rw [cone_apply _ _ t x hx]
  simp only [LinearChain.linearSimplex, ContinuousMap.coe_mk, Finset.smul_sum, smul_smul]
  refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
  refine congrArg (t 0 • (a : V) + ·) (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (· • (w i : V)) (hx i).symm

end Chains

/-- The loop around the unit circle that starts and ends at `-1`, as a singular `1`-simplex of the
plane. -/
noncomputable def loop : C(stdSimplex ℝ (Fin 2), (univ : Set ℂ)) :=
  ⟨fun t => ⟨Complex.exp ((Real.pi * (t 1 - t 0) : ℝ) * Complex.I), mem_univ _⟩, by
    have h (i : Fin 2) : Continuous fun t : stdSimplex ℝ (Fin 2) => t i :=
      (continuous_apply i).comp continuous_subtype_val
    exact Continuous.subtype_mk (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul ((h 1).sub (h 0)))).mul continuous_const)) _⟩

/-- The cone with apex `0` on the loop around the unit circle fills the unit disc. -/
theorem range_cone_loop :
    range (fun t => (cone ⟨0, mem_univ _⟩ (starConvex_univ _) loop t : ℂ)) =
      Metric.closedBall 0 1 := by
  refine Subset.antisymm (range_subset_iff.2 fun t => ?_) fun z hz => ?_
  · obtain ⟨x, hx⟩ := exists_eq_mul t
    rw [cone_apply _ _ t x hx, mem_closedBall_zero_iff]
    have h : ‖(loop x : ℂ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [smul_zero, zero_add, norm_smul, h, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (stdSimplex.le_one t 0))]
    exact sub_le_self _ (stdSimplex.zero_le t 0)
  · rw [mem_closedBall_zero_iff] at hz
    have hpi := Real.pi_pos
    have ha := abs_le.1 ((abs_div z.arg Real.pi).trans_le ((div_le_one (abs_pos.2 hpi.ne')).2
      ((Complex.abs_arg_le_pi z).trans (le_abs_self _))))
    let x : stdSimplex ℝ (Fin 2) := ⟨![(1 - z.arg / Real.pi) / 2, (1 + z.arg / Real.pi) / 2], by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · exact div_nonneg (sub_nonneg.2 ha.2) zero_le_two
        · exact div_nonneg (neg_le_iff_add_nonneg'.1 ha.1) zero_le_two
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩
    let t : stdSimplex ℝ (Fin 3) := ⟨Fin.cons (1 - ‖z‖) fun i => ‖z‖ * x i, by
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.cases (sub_nonneg.2 hz) (fun i => ?_) i
        exact mul_nonneg (norm_nonneg z) (stdSimplex.zero_le x i)
      · rw [Fin.sum_univ_succ]
        simp [← Finset.mul_sum]⟩
    have ht : 1 - t 0 = ‖z‖ := sub_sub_cancel 1 _
    refine ⟨t, (cone_apply _ _ t x fun i => ?_).trans ?_⟩
    · rw [ht]
      rfl
    · have hx : Real.pi * (x 1 - x 0) = z.arg := by
        show Real.pi * ((1 + z.arg / Real.pi) / 2 - (1 - z.arg / Real.pi) / 2) = z.arg
        field_simp
        ring
      rw [ht, smul_zero, zero_add]
      show ‖z‖ • Complex.exp ((Real.pi * (x 1 - x 0) : ℝ) * Complex.I) = z
      rw [hx, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

end Published2.SingularSimplex.ConeSanity
