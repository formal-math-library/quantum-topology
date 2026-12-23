import Canon.TangleGeneral.Higher.Proofs.Members.MovingMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.Models
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The marks at the top axis

At the top axis every coordinate but the first has a row.  The first runs along the line of the
plane where the rows vanish, on which the cofactors of the rows of a frame give a vector
continuously.  So a mark whose first covector is this vector, scaled, of either sign, and whose
others are the directions of the rows, moves with the frame and reads a flat birth member at the
top axis in an aligned basis.

## Main definitions

* `TangleGeneral.Higher.lineVector D`: the vector of the line, from cofactors.
* `TangleGeneral.Higher.topCovectors b D`: the covectors of a frame and a sign.
* `TangleGeneral.Higher.topMarks`: **the marks of sheared families, natural in the parameters.**

## Main results

* `TangleGeneral.Higher.topMarks_app_fst`: the marks are those of the directions of the births.
* `TangleGeneral.Higher.exists_basis_topCovectors`: **the covectors read an aligned basis.**
* `TangleGeneral.Higher.Member.IsFlatBirth.readsBasis_of_topCovectors`: **so at each parameter
  they read a basis of the member**, and its tangle has the data of its profile.
-/

open CategoryTheory Opposite Function Canon.Bordism HigherBord HigherTangle CobordismGeneral
open Matrix
open HigherCat (extSimplexTop)
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap ofTang)
open TangleGeneral.Generation (chirality)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- The rows of a frame at the top axis, as a matrix. -/
def rowMatrix (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ :=
  Matrix.of fun a j ↦ readRows (Fin.last (n + 1)) (D (Pi.single j 1)) a.succ

/-- The cofactors of the rows. -/
def rowCofactors (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) : Fin (n + 2) → ℝ :=
  fun j ↦ (-1) ^ (j : ℕ) * ((rowMatrix D).submatrix id j.succAbove).det

/-- **The vector of the line where the rows vanish.** -/
def lineVector (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) : Fin (k + (n + 1)) → ℝ :=
  D (rowCofactors D)

/-- Pairing with the cofactors completes the rows to a determinant. -/
theorem sum_mul_rowCofactors (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (c : Fin (n + 2) → ℝ) :
    ∑ j, c j * rowCofactors D j = (Matrix.of (Matrix.vecCons c (rowMatrix D))).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e : (Matrix.of (Matrix.vecCons c (rowMatrix D))).submatrix Fin.succ j.succAbove =
      (rowMatrix D).submatrix id j.succAbove := by
    ext a b
    rfl
  rw [rowCofactors, e,
    show Matrix.of (Matrix.vecCons c (rowMatrix D)) 0 j = c j from rfl]
  ring

/-- Every coordinate but the first has a row at the top axis. -/
theorem hasRow_last_succ (a : Fin (n + 1)) : HasRow (Fin.last (n + 1)) a.succ :=
  ⟨Fin.le_last _, by simp⟩

/-- The rows read the values of the matrix. -/
theorem readRows_succ_eq (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (v : Fin (n + 2) → ℝ) (a : Fin (n + 1)) :
    readRows (Fin.last (n + 1)) (D v) a.succ = ∑ j, rowMatrix D a j * v j := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [rowMatrix, mul_comm]

/-- The rows vanish on the vector of the line. -/
theorem readRows_lineVector (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    readRows (Fin.last (n + 1)) (lineVector D) = 0 := by
  funext a
  cases a using Fin.cases with
  | zero => exact readRows_of_not_hasRow (fun h ↦ by have := h.2; simp at this) _
  | succ a =>
    rw [lineVector, readRows_succ_eq, sum_mul_rowCofactors]
    exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero a).symm rfl

/-- The scale of the first covector. -/
def lineScale (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) : ℝ :=
  Real.sqrt (3 * ((n : ℝ) + 2)) / Real.sqrt (∑ r, lineVector D r ^ 2)

/-- **The covectors of a frame and a sign at the top axis.** -/
def topCovectors (b : Bool) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (a : Fin (n + 2)) : Fin (k + (n + 2)) → ℝ :=
  if a = 0 then horizontalIncl k (n + 1) ((chirality b * lineScale D) • lineVector D)
  else rowCovectors (Fin.last (n + 1)) a

variable {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}

/-- In a basis of coordinates read in the rows the cofactors have a nonzero first coordinate and
no other. -/
theorem exists_rowCofactors_eq_smul {A : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ)}
    (hrow : ∀ τ r, IsRow (Fin.last (n + 1)) r →
      D (A τ) r = τ (rowCoord (Fin.last (n + 1)) r)) :
    ∃ c : ℝ, c ≠ 0 ∧ rowCofactors D = c • A (Pi.single 0 1) := by
  have hread : ∀ v (a : Fin (n + 1)),
      readRows (Fin.last (n + 1)) (D v) a.succ = A.symm v a.succ := fun v a ↦ by
    have hr : IsRow (Fin.last (n + 1))
        (coordRow (k := k) (Fin.last (n + 1)) a.succ (hasRow_last_succ a).1) :=
      ⟨by simp; omega, by simp; omega⟩
    rw [readRows_apply (hasRow_last_succ a) _ (coordRow _ _ (hasRow_last_succ a).1)
      (by simp; omega)]
    have := hrow (A.symm v) _ hr
    rw [A.apply_symm_apply] at this
    exact this.trans (congrArg (A.symm v) (Fin.ext (by simp; omega)))
  let c : Fin (n + 2) → ℝ := fun j ↦ A.symm (Pi.single j 1) 0
  have hM : Matrix.of (Matrix.vecCons c (rowMatrix D)) =
      LinearMap.toMatrix' (A.symm : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ)) := by
    ext a j
    cases a using Fin.cases with
    | zero =>
      rw [LinearMap.toMatrix'_apply]
      rfl
    | succ a =>
      rw [LinearMap.toMatrix'_apply]
      exact hread _ _
  have hsum : A.symm (rowCofactors D) 0 = (Matrix.of (Matrix.vecCons c (rowMatrix D))).det := by
    rw [← sum_mul_rowCofactors]
    conv_lhs => rw [pi_eq_sum_univ' (rowCofactors D)]
    simp [c, mul_comm]
  refine ⟨A.symm (rowCofactors D) 0, ?_, A.symm.injective ?_⟩
  · rw [hsum, hM, LinearMap.det_toMatrix']
    exact (A.symm.toLinearEquiv.isUnit_det').ne_zero
  · rw [map_smul, A.symm_apply_apply]
    funext a
    cases a using Fin.cases with
    | zero => simp
    | succ a =>
      rw [← hread, show D (rowCofactors D) = lineVector D from rfl, readRows_lineVector]
      simp

/-- **The covectors read an aligned flat basis of a plane through the axes.** -/
theorem exists_basis_topCovectors (b : Bool) (hD : Injective D)
    (hax : HasRowAxes (Fin.last (n + 1)) D) :
    ∃ A : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ),
      (∀ τ r, IsRow (Fin.last (n + 1)) r →
        D (A τ) r = τ (rowCoord (Fin.last (n + 1)) r)) ∧
      (∀ τ, (∑ r, if IsRow (Fin.last (n + 1)) r then 0 else
          3 * ((n : ℝ) + 2) * D (A τ) r ^ 2) =
        ∑ a, if HasRow (Fin.last (n + 1)) a then 0 else τ a ^ 2) ∧
      ∀ τ a, topCovectors b D a ⬝ᵥ horizontalIncl k (n + 1) (D (A τ)) = τ a := by
  obtain ⟨A, hrow, hsum⟩ := exists_basis_of_hasRowAxes hD hax
  obtain ⟨c, hc, hk⟩ := exists_rowCofactors_eq_smul hrow
  set w := D (A (Pi.single 0 1)) with hw
  have h0 : ¬ HasRow (Fin.last (n + 1)) (0 : Fin (n + 2)) := fun h ↦ by
    have := h.2
    simp at this
  have hrhs : ∀ τ : Fin (n + 2) → ℝ,
      (∑ a, if HasRow (Fin.last (n + 1)) a then 0 else τ a ^ 2) = τ 0 ^ 2 := fun τ ↦ by
    rw [Fin.sum_univ_succ, if_neg h0, Finset.sum_eq_zero fun a _ ↦ if_pos (hasRow_last_succ a),
      add_zero]
  have hwrow : ∀ r, IsRow (Fin.last (n + 1)) r → w r = 0 := fun r hr ↦ by
    rw [hw, hrow _ r hr, Pi.single_eq_of_ne fun e ↦ ?_]
    have := congrArg Fin.val e
    simp at this
    have := hr.1
    omega
  set K := 3 * ((n : ℝ) + 2) with hKdef
  have hK : 0 < K := by positivity
  have hw2 : K * ∑ r, w r ^ 2 = 1 := by
    have h := hsum (Pi.single 0 1)
    rw [hrhs, Pi.single_eq_same, one_pow] at h
    rw [Finset.mul_sum, ← h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · simp [hwrow r hr]
    · rw [hw]
  have hoff : ∀ τ r, ¬ IsRow (Fin.last (n + 1)) r → D (A τ) r = τ 0 * w r := fun τ r hr ↦ by
    have h := hsum (τ - τ 0 • Pi.single 0 1)
    rw [hrhs] at h
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ?_).1 h r (Finset.mem_univ r)
    · rw [if_neg hr, mul_eq_zero, or_iff_right hK.ne', sq_eq_zero_iff, map_sub, map_sub,
        map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h'
      exact h'
    · split_ifs <;> positivity
  have hdot : ∀ τ, ∑ r, lineVector D r * D (A τ) r = c * τ 0 / K := fun τ ↦ by
    have : ∀ r, lineVector D r * D (A τ) r = c * τ 0 * w r ^ 2 := fun r ↦ by
      rw [lineVector, hk, map_smul, Pi.smul_apply, smul_eq_mul, ← hw]
      by_cases hr : IsRow (Fin.last (n + 1)) r
      · simp [hwrow r hr]
      · rw [hoff τ r hr]; ring
    rw [Finset.sum_congr rfl fun r _ ↦ this r, ← Finset.mul_sum, eq_div_iff hK.ne', mul_assoc,
      mul_comm _ K, hw2, mul_one]
  have hscale : lineScale D = K / |c| := by
    have h : (∑ r, lineVector D r ^ 2) = c ^ 2 / K := by
      rw [eq_div_iff hK.ne', Finset.sum_mul]
      calc ∑ r, lineVector D r ^ 2 * K = c ^ 2 * (K * ∑ r, w r ^ 2) := by
            simp only [Finset.mul_sum, lineVector, hk, map_smul, Pi.smul_apply, smul_eq_mul, ← hw]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = c ^ 2 := by rw [hw2, mul_one]
    rw [lineScale, ← hKdef, h, Real.sqrt_div (sq_nonneg c), Real.sqrt_sq_eq_abs, div_div_eq_mul_div,
      Real.mul_self_sqrt hK.le]
  set ε : ℝ := chirality b * c / |c| with hε
  have hε2 : ε * ε = 1 := by
    have hb : chirality b * chirality b = 1 := by cases b <;> simp [chirality]
    rw [hε, div_mul_div_comm, abs_mul_abs_self, div_eq_one_iff_eq (mul_ne_zero hc hc)]
    linear_combination (c * c) * hb
  let u : ℝˣ := ⟨ε, ε, hε2, hε2⟩
  let F : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ) :=
    (LinearEquiv.piCongrRight fun a : Fin (n + 2) ↦
      LinearEquiv.smulOfUnit (if a = 0 then u else 1)).toContinuousLinearEquiv
  have hF : ∀ τ a, F τ a = (if a = 0 then ε else 1) * τ a := fun τ a ↦ by
    show ((if a = 0 then u else 1 : ℝˣ) : ℝ) * τ a = _
    split_ifs <;> rfl
  refine ⟨F.trans A, fun τ r hr ↦ ?_, fun τ ↦ ?_, fun τ a ↦ ?_⟩
  · rw [ContinuousLinearEquiv.trans_apply, hrow _ r hr, hF, if_neg fun e ↦ ?_, one_mul]
    have := congrArg Fin.val e
    simp at this
    have := hr.1
    omega
  · rw [hrhs]
    simp only [ContinuousLinearEquiv.trans_apply]
    rw [hsum, hrhs, hF, if_pos rfl, mul_pow, sq ε, hε2, one_mul]
  · rw [ContinuousLinearEquiv.trans_apply]
    cases a using Fin.cases with
    | zero =>
      rw [topCovectors, if_pos rfl]
      show ∑ i : Fin (k + (n + 1) + 1), _ * _ = _
      rw [Fin.sum_univ_castSucc]
      simp only [horizontalIncl_last, mul_zero, add_zero]
      have e : ∀ (x : Fin (k + (n + 1)) → ℝ) r, horizontalIncl k (n + 1) x r.castSucc = x r :=
        fun x r ↦ by simp [horizontalIncl]
      simp only [e, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [hdot, hscale, hF, if_pos rfl]
      calc chirality b * (K / |c| * (c * (ε * τ 0) / K))
          = (chirality b * c / |c|) * (ε * τ 0) * (K / K) := by ring
        _ = τ 0 := by rw [← hε, div_self hK.ne', mul_one, ← mul_assoc, hε2, one_mul]
    | succ a =>
      have hlt : k + (n + 1) + (a : ℕ) + 1 - (n + 2) < k + (n + 1) := by omega
      let r : Fin (k + (n + 1)) := ⟨_, hlt⟩
      rw [topCovectors, if_neg (Fin.succ_ne_zero a)]
      show ∑ i : Fin (k + (n + 1) + 1), rowCovectors (Fin.last (n + 1)) a.succ i * _ = _
      rw [Finset.sum_eq_single r.castSucc (fun i _ hi ↦ ?_) (by simp)]
      · have hr : IsRow (Fin.last (n + 1)) r := ⟨by simp [r]; omega, by simp [r]; omega⟩
        rw [show horizontalIncl k (n + 1) (D (A (F τ))) r.castSucc = D (A (F τ)) r by
          simp [horizontalIncl], hrow _ r hr,
          show rowCoord (Fin.last (n + 1)) r = a.succ from Fin.ext (by simp [r]; omega),
          hF, if_neg (Fin.succ_ne_zero a), one_mul]
        rw [rowCovectors, if_pos (by simp [r]; omega), one_mul]
      · rw [rowCovectors, if_neg fun e ↦ hi (Fin.ext (by simp [r] at e ⊢; omega)), zero_mul]

/-- The vector of the line moves continuously. -/
theorem continuous_lineVector : Continuous (lineVector (k := k) (n := n)) := by
  have hM : Continuous fun D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) ↦ rowMatrix D :=
    continuous_matrix fun a j ↦ (continuous_apply a.succ).comp
      ((readRows (Fin.last (n + 1))).continuous.comp (continuous_id.clm_apply continuous_const))
  exact continuous_id.clm_apply (continuous_pi fun j ↦
    continuous_const.mul ((hM.matrix_submatrix id j.succAbove).matrix_det))

/-- The covectors move continuously over the planes through the axes. -/
theorem continuous_topCovectors (b : Bool) :
    Continuous fun D : {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) //
      Injective D ∧ HasRowAxes (Fin.last (n + 1)) D} ↦ topCovectors b D.1 := by
  refine continuous_pi fun a ↦ ?_
  by_cases ha : a = 0
  · simp only [topCovectors, if_pos ha]
    have hv := continuous_lineVector.comp
      (continuous_subtype_val (p := fun D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) ↦
        Injective D ∧ HasRowAxes (Fin.last (n + 1)) D))
    refine (horizontalIncl k (n + 1)).continuous.comp ((continuous_const.mul
      (continuous_const.div (Real.continuous_sqrt.comp (continuous_finsetSum _ fun r _ ↦
        ((continuous_apply r).comp hv).pow 2)) fun D hD ↦ ?_)).smul hv)
    obtain ⟨A, hrow, -⟩ := exists_basis_of_hasRowAxes D.2.1 D.2.2
    obtain ⟨c, hc, hk⟩ := exists_rowCofactors_eq_smul hrow
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg (lineVector D.1 r)).1
      ((Real.sqrt_eq_zero (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)).1 hD)
    have h' : D.1 (rowCofactors D.1) = D.1 0 := by
      rw [map_zero]
      exact funext fun r ↦ sq_eq_zero_iff.1 (h r (Finset.mem_univ r))
    rw [hk] at h'
    simpa [hc] using A.injective ((smul_eq_zero.1 (D.2.1 h')).resolve_left hc |>.trans
      (map_zero _).symm)
  · simp only [topCovectors, if_neg ha]
    exact continuous_const

/-- **The marks of sheared families at the top axis**, with an inner product and a sign. -/
def topMarks {S : SSet.{0}} (G : InnerProduct (k + (n + 2))) (b : Bool)
    (ι : S ⟶ (rowFrameSet k (n + 1) (Fin.last (n + 1)) : SSet.{0})) :
    S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)) where
  app L := ↾fun z ↦
    let x : C(ExtSimplex L.unop.len, CapFrames k (n + 1)) :=
      ((ι ≫ shearedFrames (Fin.last (n + 1))).app L z).1
    (⟨fun s ↦ (topCovectors b (frameDir x s.1), G, 0),
      ((continuous_topCovectors b).comp
        (((contDiff_frameDir ((ι ≫ shearedFrames (Fin.last (n + 1))).app L z)).continuous.comp
          continuous_subtype_val).subtype_mk fun s : ExtSimplex L.unop.len ↦
            (⟨injective_of_horizontalIncl (frameTurn_zero x s ▸ injective_frameTurn x (s, 0)),
              hasRowAxes_shearedFrames (ι.app L z) s⟩ :
              Injective (frameDir x s.1) ∧ HasRowAxes (Fin.last (n + 1)) (frameDir x s.1)))).prodMk
        continuous_const⟩ : C(ExtSimplex L.unop.len, Mark k (n + 1)))
  naturality L L' φ := by
    ext z
    refine ContinuousMap.ext fun s ↦ ?_
    show (topCovectors b (frameDir ((ι ≫ shearedFrames (Fin.last (n + 1))).app L'
        (S.map φ z)).1 s.1), G, 0) =
      (topCovectors b (frameDir ((ι ≫ shearedFrames (Fin.last (n + 1))).app L z).1
        (ExtSimplex.map φ.unop.toOrderHom s).1), G, 0)
    rw [NatTrans.naturality_apply (ι ≫ shearedFrames (Fin.last (n + 1))) φ z]
    exact congrArg (fun D ↦ (topCovectors b D, G, 0)) (frameDir_map _ φ.unop.toOrderHom s)

/-- **The top marks of the parameters read the members of their births.** -/
theorem topMarks_app_fst {S : SSet.{0}} (G : InnerProduct (k + (n + 2))) (b : Bool)
    (ι : S ⟶ (rowFrameSet k (n + 1) (Fin.last (n + 1)) : SSet.{0})) (c : Bool)
    (T : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (hT : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (T z))
    (hTmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
      (s : ExtSimplex L'.unop.len),
      T (S.map φ z) s.1 = T z (ExtSimplex.map φ.unop.toOrderHom s).1)
    {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len) :
    ((show C(ExtSimplex L.unop.len, Mark k (n + 1)) from (topMarks G b ι).app L z) s).1 =
      topCovectors b (((birthFamily ι c T hT hTmap).member z).dir s.1) :=
  rfl

namespace Member

variable {M : Member k (n + 1) l} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **The top marks at a parameter read an aligned flat basis there.** -/
theorem IsFlatBirth.readsBasis_of_topCovectors (h : M.IsFlatBirth (Fin.last (n + 1)) μ)
    {b : Bool} {v : Mark k (n + 1)} {s : ExtSimplex l} (hv : v.1 = topCovectors b (M.dir s.1)) :
    ReadsBasis (Fin.last (n + 1)) v (M.dir s.1) := by
  obtain ⟨A, hrow, hsum, hread⟩ := exists_basis_topCovectors b
    (injective_of_horizontalIncl (M.turn_zero s ▸ M.injective_turn (s, 0))) (h.hasRowAxes s)
  exact ⟨A, hrow, hsum, fun a _ τ ↦ hv ▸ hread τ a⟩

end Member

end TangleGeneral.Higher
