import Canon.Lemmas.CobordismGeneral.Sites.SaddleBox
import Canon.Lemmas.CobordismGeneral.Sites.SaddleFunction
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Size
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Saddle
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Staged
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedPath

/-!
# The saddle functions of the stages of straightening

Before the centre moves each stage of straightening a saddle is at each parameter the stage frozen
at two numbers: the progresses of flattening and of turning the form, which run through a compact
set.  In the coordinates given by the rows and the vectors with vanishing rows, the heights of
these stages form one family of saddle functions over the parameters and the stages.

## Main definitions

* `TangleGeneral.Higher.stagePairs`, `Progress.frozen`: the frozen stages.
* `TangleGeneral.Higher.SaddleGraph.negLift`: the negative direction with given rows.
* `TangleGeneral.Higher.SaddleGraph.saddleFun`: the saddle functions.

## Main results

* `TangleGeneral.Higher.SaddleGraph.isSaddleFamily_saddleFun`: **the family.**
* `TangleGeneral.Higher.SaddleGraph.saddleFun_coords`: it reads the heights.
-/

open Set Function HigherBord Matrix
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j l : ℕ}

/-- The pairs of a progress of flattening and a progress of turning the form, the second only
when the first is over. -/
def stagePairs : Set (ℝ × ℝ) :=
  {w | w.1 ∈ Icc (0 : ℝ) 1 ∧ w.2 ∈ Icc (0 : ℝ) 1 ∧ (w.2 = 0 ∨ w.1 = 1)}

/-- They form a compact set. -/
theorem isCompact_stagePairs : IsCompact stagePairs := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ).of_isClosed_subset ?_ fun w hw ↦ ⟨hw.1, hw.2.1⟩
  exact (isClosed_Icc.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter
    ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_fst continuous_const)))

instance : CompactSpace stagePairs :=
  isCompact_iff_compactSpace.1 isCompact_stagePairs

instance : Nonempty stagePairs :=
  ⟨⟨(0, 0), by norm_num, by norm_num, Or.inl rfl⟩⟩

/-- The pair of a progress at a parameter. -/
def Progress.pairAt (ξ : Progress l) (s : ExtSimplex l) : stagePairs :=
  ⟨(ξ.step 0 s, ξ.step 3 s), ξ.mem_Icc 0 s, ξ.mem_Icc 3 s,
    (em (ξ.step 3 s = 0)).imp_right fun h ↦ ξ.eq_one_of_ne_zero (i := 0) (j := 3) (by decide) h⟩

/-- **The progress frozen at a pair**, before the last stage. -/
def Progress.frozen (l : ℕ) (w : stagePairs) : Progress l where
  step i _ :=
    if (i : ℕ) = 0 then w.1.1 else if (i : ℕ) = 3 then w.1.2 else
      if (i : ℕ) = 4 then 0 else if w.1.1 = 1 then 1 else 0
  smooth _ := ExtSimplex.isSmooth_const _
  mem_Icc i _ := by
    split_ifs
    exacts [w.2.1, w.2.2.1, by norm_num, by norm_num, by norm_num]
  chain i j _ hij h := by
    have hlt : (i : ℕ) < j := hij
    have := j.isLt
    rcases w.2.2.2 with h₃ | h₁
    · split_ifs at h ⊢ <;> first | rfl | exact h₃ | (exfalso; omega) | exact absurd rfl h |
        simp_all
    · split_ifs at h ⊢ <;> first | rfl | (exfalso; omega) | exact absurd rfl h | simp_all

namespace SaddleGraph

variable (Γ : SaddleGraph k n j l) (P : Γ.StraightPath) (hj : j ≤ n)

/-- **A stage is the stage frozen at its pair.** -/
theorem rest_staged_eq_frozen (ξ : Progress l) (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    (Γ.staged P ξ).rest v s = (Γ.staged P (Progress.frozen l (ξ.pairAt s))).rest v s := by
  simp [staged, stagedRest, Progress.frozen, Progress.pairAt]

/-- So are the heights. -/
theorem height_staged_eq_frozen (ξ : Progress l) (s : ExtSimplex l) :
    (Γ.staged P ξ).height s = (Γ.staged P (Progress.frozen l (ξ.pairAt s))).height s :=
  funext fun v ↦ congrFun (Γ.rest_staged_eq_frozen P ξ v s) _

section Rows

/-- The rows, as coordinates. -/
def rowIndex (i : Fin j) : Fin (k + n) := ⟨k + n - j + i, by omega⟩

include hj in
/-- Each row is one of them. -/
theorem exists_rowIndex_eq {r : Fin (k + n)} (hr : k + n ≤ (r : ℕ) + j) :
    ∃ i, rowIndex (k := k) hj i = r :=
  ⟨⟨(r : ℕ) - (k + n - j), by omega⟩, Fin.ext (by simp [rowIndex]; omega)⟩

/-- **The values of the rows** of a vector of the plane. -/
def rowValues (s : ExtSimplex l) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin j → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (rowIndex hj i).castSucc).comp (Γ.frame s)

/-- The others are the vectors without rows. -/
theorem rowValues_eq_zero_iff (s : ExtSimplex l) (z : Fin (n + 1) → ℝ) :
    Γ.rowValues hj s z = 0 ↔ z ∈ Γ.others s := by
  refine ⟨fun h r hr ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · by_cases hrow : k + n ≤ (r : ℕ) + j
    · obtain ⟨i, rfl⟩ := exists_rowIndex_eq hj hrow
      exact congrFun h i
    · rw [morseWeight_other hj hrow] at hr
      have : (0 : ℝ) < 40 * ((n : ℝ) + 1) := by positivity
      linarith
  · refine h (rowIndex hj i) ?_
    rw [morseWeight_row hj (by simp [rowIndex]; omega)]
    norm_num

/-- The vectors of the plane along the axes of the rows. -/
def rowAxes (s : ExtSimplex l) : (Fin j → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j ↦ ℝ) i).smulRight
    (leftInverse (Γ.frame s) (Pi.single (rowIndex hj i).castSucc 1))

/-- They have the given rows. -/
theorem rowValues_rowAxes (s : ExtSimplex l) (p : Fin j → ℝ) :
    Γ.rowValues hj s (Γ.rowAxes hj s p) = p := by
  have hax : ∀ i, Γ.frame s (leftInverse (Γ.frame s)
      (Pi.single (rowIndex hj i).castSucc 1)) = Pi.single (rowIndex hj i).castSucc 1 := fun i ↦ by
    obtain ⟨z, hz⟩ := Γ.exists_row_axis s hj (rowIndex hj i) (by simp [rowIndex]; omega)
    conv_lhs => rw [← hz]
    rw [leftInverse_apply (Γ.injective_frame s), hz]
  funext i
  simp only [rowValues, rowAxes, ContinuousLinearMap.coe_pi', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, map_sum, map_smul, hax, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne fun e ↦ hb ?_, mul_zero]
    exact Fin.ext (by simpa [rowIndex] using (congrArg Fin.val e).symm)
  · simp

/-- The part without rows along these axes. -/
def othersPart (s : ExtSimplex l) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.id ℝ _ - (Γ.rowAxes hj s).comp (Γ.rowValues hj s)

/-- Its values are others. -/
theorem othersPart_mem (s : ExtSimplex l) (z : Fin (n + 1) → ℝ) :
    Γ.othersPart hj s z ∈ Γ.others s :=
  (Γ.rowValues_eq_zero_iff hj s _).1 (by simp [othersPart, rowValues_rowAxes])

/-- It fixes the others. -/
theorem othersPart_of_mem {s : ExtSimplex l} {z : Fin (n + 1) → ℝ} (h : z ∈ Γ.others s) :
    Γ.othersPart hj s z = z := by
  simp [othersPart, (Γ.rowValues_eq_zero_iff hj s z).2 h]

/-- The frames are continuous. -/
theorem continuous_frame : Continuous Γ.frame :=
  ExtSimplex.IsSmooth.continuous Γ.smooth_frame

/-- The rows move continuously. -/
theorem continuous_rowValues : Continuous (Γ.rowValues hj) := by
  refine continuous_clm_apply.2 fun z ↦ continuous_pi fun i ↦ ?_
  exact (((continuous_apply _).comp (Γ.continuous_frame.clm_apply continuous_const)) :)

/-- The axes move continuously. -/
theorem continuous_rowAxes : Continuous (Γ.rowAxes hj) := by
  have h : Continuous fun s : ExtSimplex l ↦ leftInverse (Γ.frame s) := by
    refine (Γ.contDiff_leftInverse_frame.continuous.comp continuous_subtype_val).congr fun s ↦ ?_
    simp only [Function.comp_apply]
    rw [toSimplex_val s]
  refine continuous_clm_apply.2 fun p ↦ ?_
  simp only [rowAxes, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact ((h.clm_apply continuous_const).const_smul (p i) :)

/-- So do the parts without rows. -/
theorem continuous_othersPart : Continuous (Γ.othersPart hj) :=
  continuous_const.sub ((Γ.continuous_rowAxes hj).clm_comp (Γ.continuous_rowValues hj))

end Rows

section Lift

/-- The frozen saddle. -/
abbrev stageSaddle (w : stagePairs) : SaddleGraph k n j l :=
  Γ.staged P (Progress.frozen l w)

/-- The forms of the frozen stages at the centre. -/
def stageForm (z : ExtSimplex l × stagePairs) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  (1 - z.2.1.1) • Γ.hessian z.1 0 + z.2.1.1 • P.form z.2.1.2 z.1

/-- They are the Hessians. -/
theorem hessian_stageSaddle (z : ExtSimplex l × stagePairs) :
    (Γ.stageSaddle P z.2).hessian z.1 0 = Γ.stageForm P z :=
  Γ.hessian_stagedRest P _ 0 z.1

/-- They move continuously. -/
theorem continuous_stageForm : Continuous (Γ.stageForm P) := by
  have h₀ : Continuous fun z : ExtSimplex l × stagePairs ↦ Γ.hessian z.1 0 :=
    (Γ.contDiff_hessian_zero.continuous.comp
      (continuous_subtype_val.comp (continuous_fst (X := ExtSimplex l) (Y := stagePairs)))).congr
        fun z ↦ by simp only [Function.comp_apply]; rw [toSimplex_val z.1]
  have h₁ : Continuous fun z : ExtSimplex l × stagePairs ↦ P.form z.2.1.2 z.1 :=
    (P.contDiff_form.continuous.comp
      ((continuous_subtype_val.snd.comp (continuous_snd (X := ExtSimplex l) (Y := stagePairs))
        ).prodMk (continuous_subtype_val.comp continuous_fst))).congr
        fun z ↦ by simp only [Function.comp_apply]; rw [toSimplex_val z.1]
  have hw : Continuous fun z : ExtSimplex l × stagePairs ↦ z.2.1.1 :=
    continuous_subtype_val.fst.comp continuous_snd
  exact ((continuous_const.sub hw).smul h₀).add (hw.smul h₁)

/-- The form on the others with the inner product of the rows. -/
def rowGramAt (z : ExtSimplex l × stagePairs) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun b ↦
    (Γ.stageForm P z).flip (Γ.othersPart hj z.1 (Pi.single b 1)) +
      ∑ i, Γ.rowValues hj z.1 (Pi.single b 1) i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (Γ.rowValues hj z.1))

/-- Its pairing with a vector. -/
theorem dotProduct_rowGramAt (z : ExtSimplex l × stagePairs) (x y : Fin (n + 1) → ℝ) :
    y ⬝ᵥ Γ.rowGramAt P hj z x = Γ.stageForm P z x (Γ.othersPart hj z.1 y) +
      Γ.rowValues hj z.1 y ⬝ᵥ Γ.rowValues hj z.1 x := by
  conv_rhs => rw [pi_eq_sum_univ' y]
  simp only [rowGramAt, dotProduct, ContinuousLinearMap.coe_pi', _root_.add_apply, map_sum,
    map_smul, ContinuousLinearMap.flip_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  simp [mul_assoc]

/-- It is invertible. -/
theorem isUnit_rowGramAt (z : ExtSimplex l × stagePairs) : IsUnit (Γ.rowGramAt P hj z) := by
  have hinj : Injective (Γ.rowGramAt P hj z) := (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    have h : ∀ y, Γ.stageForm P z x (Γ.othersPart hj z.1 y) +
        Γ.rowValues hj z.1 y ⬝ᵥ Γ.rowValues hj z.1 x = 0 := fun y ↦ by
      rw [← dotProduct_rowGramAt, hx, dotProduct_zero]
    have hp : Γ.rowValues hj z.1 x = 0 := dotProduct_eq_zero _ fun c ↦ by
      have := h (Γ.rowAxes hj z.1 c)
      rw [rowValues_rowAxes, show Γ.othersPart hj z.1 (Γ.rowAxes hj z.1 c) = 0 by
        simp [othersPart, rowValues_rowAxes], map_zero, zero_add, dotProduct_comm] at this
      exact this
    by_contra hne
    have hmem := (Γ.rowValues_eq_zero_iff hj z.1 x).1 hp
    have := h x
    rw [hp, dotProduct_zero, add_zero, Γ.othersPart_of_mem hj hmem,
      ← hessian_stageSaddle] at this
    exact ((Γ.stageSaddle P z.2).hessian_pos z.1 0 x hne hmem).ne' this
  exact ⟨ContinuousLinearEquiv.toUnit (LinearEquiv.ofInjectiveEndo
    (Γ.rowGramAt P hj z).toLinearMap hinj).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- It moves continuously. -/
theorem continuous_rowGramAt : Continuous (Γ.rowGramAt P hj) := by
  have h₀ := Γ.continuous_stageForm P
  have h₁ : Continuous fun z : ExtSimplex l × stagePairs ↦ Γ.rowValues hj z.1 :=
    (Γ.continuous_rowValues hj).comp continuous_fst
  have h₂ : Continuous fun z : ExtSimplex l × stagePairs ↦ Γ.othersPart hj z.1 :=
    (Γ.continuous_othersPart hj).comp continuous_fst
  refine continuous_clm_apply.2 fun x ↦ continuous_pi fun b ↦ ?_
  simp only [rowGramAt, ContinuousLinearMap.coe_pi', _root_.add_apply,
    ContinuousLinearMap.flip_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact ((h₀.clm_apply continuous_const).clm_apply (h₂.clm_apply continuous_const)).add
    (continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp
      (h₁.clm_apply continuous_const)).mul ((continuous_apply i).comp
        (h₁.clm_apply continuous_const)))

/-- **The negative direction with given rows** of a frozen stage. -/
def negLift (z : ExtSimplex l × stagePairs) : (Fin j → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (Ring.inverse (Γ.rowGramAt P hj z)).comp (ContinuousLinearMap.pi fun b ↦
    ∑ i, Γ.rowValues hj z.1 (Pi.single b 1) i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j ↦ ℝ) i)

/-- It moves continuously. -/
theorem continuous_negLift : Continuous (Γ.negLift P hj) := by
  refine Continuous.clm_comp ?_ ?_
  · refine continuous_iff_continuousAt.2 fun z ↦ ?_
    obtain ⟨u, hu⟩ := Γ.isUnit_rowGramAt P hj z
    exact ContinuousAt.comp (g := Ring.inverse) (hu ▸ NormedRing.inverse_continuousAt u)
      (Γ.continuous_rowGramAt P hj).continuousAt
  · refine continuous_clm_apply.2 fun p ↦ continuous_pi fun b ↦ ?_
    simp only [ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp
      (((Γ.continuous_rowValues hj).comp continuous_fst).clm_apply continuous_const)).mul
        continuous_const

/-- Its pairing. -/
theorem stageForm_negLift (z : ExtSimplex l × stagePairs) (p : Fin j → ℝ)
    (y : Fin (n + 1) → ℝ) :
    Γ.stageForm P z (Γ.negLift P hj z p) (Γ.othersPart hj z.1 y) +
      Γ.rowValues hj z.1 y ⬝ᵥ Γ.rowValues hj z.1 (Γ.negLift P hj z p) =
      Γ.rowValues hj z.1 y ⬝ᵥ p := by
  rw [← dotProduct_rowGramAt, negLift, ContinuousLinearMap.comp_apply,
    show ∀ x, Γ.rowGramAt P hj z (Ring.inverse (Γ.rowGramAt P hj z) x) = x from fun x ↦
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (Γ.isUnit_rowGramAt P hj z)) x]
  conv_rhs => rw [pi_eq_sum_univ' y]
  simp only [dotProduct, ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_sum,
    map_smul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mul_assoc]

/-- It has the given rows. -/
theorem rowValues_negLift (z : ExtSimplex l × stagePairs) (p : Fin j → ℝ) :
    Γ.rowValues hj z.1 (Γ.negLift P hj z p) = p := by
  refine sub_eq_zero.1 (dotProduct_eq_zero _ fun c ↦ ?_)
  have h := Γ.stageForm_negLift P hj z p (Γ.rowAxes hj z.1 c)
  rw [show Γ.othersPart hj z.1 (Γ.rowAxes hj z.1 c) = 0 by simp [othersPart, rowValues_rowAxes],
    map_zero, zero_add, rowValues_rowAxes] at h
  rw [sub_dotProduct, dotProduct_comm, h, dotProduct_comm c p, sub_self]

/-- It lies in the complement of the others. -/
theorem negLift_mem (z : ExtSimplex l × stagePairs) (p : Fin j → ℝ) :
    Γ.negLift P hj z p ∈ (Γ.stageSaddle P z.2).negatives z.1 := fun y hy ↦ by
  have h := Γ.stageForm_negLift P hj z p y
  rw [Γ.othersPart_of_mem hj hy, (Γ.rowValues_eq_zero_iff hj z.1 y).2 hy, zero_dotProduct,
    zero_dotProduct, add_zero] at h
  rw [hessian_stageSaddle]
  exact h

end Lift

/-- Above its tangent along a direction in which the height is convex. -/
theorem height_add_fderiv_lt (s : ExtSimplex l) (u d : Fin (n + 1) → ℝ)
    (h : ∀ v, 0 < Γ.hessian s v d d) :
    Γ.height s u + fderiv ℝ (Γ.height s) u d < Γ.height s (u + d) := by
  have hc : ContDiffOn ℝ 2 (-Γ.height s) univ :=
    ((Γ.contDiff_height s).of_le (WithTop.coe_le_coe.2 le_top)).neg.contDiffOn
  have := CobordismGeneral.lt_add_of_fderiv2_neg convex_univ isOpen_univ hc (x := u) (y := u + d)
    trivial trivial fun t _ ↦ by
      rw [add_sub_cancel_left,
        show fderiv ℝ (-Γ.height s) = -fderiv ℝ (Γ.height s) from funext fun v ↦ fderiv_neg,
        fderiv_neg]
      exact neg_neg_iff_pos.2 (h _)
  simp only [Pi.neg_apply, fderiv_neg, _root_.neg_apply, add_sub_cancel_left] at this
  linarith

/-- Below it along one in which it is concave. -/
theorem height_lt_add_fderiv (s : ExtSimplex l) (u d : Fin (n + 1) → ℝ)
    (h : ∀ v, Γ.hessian s v d d < 0) :
    Γ.height s (u + d) < Γ.height s u + fderiv ℝ (Γ.height s) u d := by
  simpa using CobordismGeneral.lt_add_of_fderiv2_neg convex_univ isOpen_univ
    (((Γ.contDiff_height s).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn) (x := u)
    (y := u + d) trivial trivial fun t _ ↦ by rw [add_sub_cancel_left]; exact h _

/-- The height is zero at the origin. -/
theorem height_zero (s : ExtSimplex l) : Γ.height s 0 = 0 := by
  simp [height, Γ.rest_zero]

/-- Where it is critical off the rows it is least along the others. -/
theorem height_le_of_critical {s : ExtSimplex l} {v z : Fin (n + 1) → ℝ}
    (hv : ∀ y ∈ Γ.others s, fderiv ℝ (Γ.height s) v y = 0) (hz : z ∈ Γ.others s) :
    Γ.height s v ≤ Γ.height s (v + z) := by
  rcases eq_or_ne z 0 with rfl | hne
  · simp
  · have := Γ.height_add_fderiv_lt s v z fun v ↦ Γ.hessian_pos s v z hne hz
    rw [hv z hz, add_zero] at this
    exact this.le

/-- **The saddle functions of the frozen stages**: the height at the negative lift of the rows
plus the part without rows, and the square of the rest. -/
def saddleFun : (ExtSimplex l × stagePairs) × (Fin j → ℝ) × (Fin (n + 1) → ℝ) → ℝ := fun x ↦
  (Γ.stageSaddle P x.1.2).height x.1.1 (Γ.negLift P hj x.1 x.2.1 + Γ.othersPart hj x.1.1 x.2.2) +
    sqLength (x.2.2 - Γ.othersPart hj x.1.1 x.2.2)

/-- They are continuous. -/
theorem continuous_saddleFun : Continuous (Γ.saddleFun P hj) := by
  let X := (ExtSimplex l × stagePairs) × (Fin j → ℝ) × (Fin (n + 1) → ℝ)
  have hs : Continuous fun x : X ↦ x.1.1 := continuous_fst.comp continuous_fst
  have hq : Continuous fun x : X ↦ Γ.othersPart hj x.1.1 x.2.2 :=
    ((Γ.continuous_othersPart hj).comp hs).clm_apply (continuous_snd.comp continuous_snd)
  have hv : Continuous fun x : X ↦
      Γ.negLift P hj x.1 x.2.1 + Γ.othersPart hj x.1.1 x.2.2 :=
    (((Γ.continuous_negLift P hj).comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).add hq
  have ha : Continuous fun x : X ↦ x.1.2.1.1 :=
    continuous_subtype_val.fst.comp (continuous_snd.comp continuous_fst)
  have hh : Continuous fun x : (Fin (n + 1) → ℝ) × ExtSimplex l ↦ Γ.height x.2 x.1 :=
    ((continuous_apply (Fin.last (k + n))).comp
      (Γ.contDiff_rest.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)))).congr fun x ↦ by
          simp only [height, Function.comp_apply]; rw [toSimplex_val x.2]
  have hf : Continuous fun x : X ↦ P.form x.1.2.1.2 x.1.1 :=
    (P.contDiff_form.continuous.comp
      ((continuous_subtype_val.snd.comp (continuous_snd.comp
        (continuous_fst : Continuous (Prod.fst : X → _)))).prodMk
          (continuous_subtype_val.comp hs))).congr fun x ↦ by
          simp only [Function.comp_apply]; rw [toSimplex_val x.1.1]
  refine Continuous.add ?_ (contDiff_sqLength.continuous.comp
    ((continuous_snd.comp continuous_snd).sub hq))
  simp only [stageSaddle, height, staged, stagedRest_last]
  exact ((continuous_const.sub ha).mul (hh.comp (hv.prodMk hs))).add
    (ha.mul (continuous_const.mul ((hf.clm_apply hv).clm_apply hv)))

/-- The squares of a sum. -/
theorem sqLength_add {N : ℕ} (e d : Fin N → ℝ) :
    sqLength (e + d) = sqLength e + 2 * (e ⬝ᵥ d) + sqLength d := by
  simp only [sqLength, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Only the origin has length zero. -/
theorem sqLength_pos {N : ℕ} {w : Fin N → ℝ} (h : w ≠ 0) : 0 < sqLength w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact (pow_two_pos_of_ne_zero hi).trans_le (sq_le_sqLength w i)

/-- Strictly above its tangents along the others. -/
theorem saddleFun_tangent_lt (z : ExtSimplex l × stagePairs) (p : Fin j → ℝ)
    {q q' : Fin (n + 1) → ℝ} (hne : q' ≠ q) :
    Γ.saddleFun P hj (z, p, q) +
      (fderiv ℝ ((Γ.stageSaddle P z.2).height z.1)
          (Γ.negLift P hj z p + Γ.othersPart hj z.1 q) (Γ.othersPart hj z.1 (q' - q)) +
        2 * ((q - Γ.othersPart hj z.1 q) ⬝ᵥ (q' - q - Γ.othersPart hj z.1 (q' - q)))) <
      Γ.saddleFun P hj (z, p, q') := by
  set Γ' := Γ.stageSaddle P z.2
  set π := Γ.othersPart hj z.1
  set u := Γ.negLift P hj z p + π q
  set d := q' - q - π (q' - q) with hd
  have he : q' - π q' = q - π q + d := by rw [hd, map_sub]; abel
  have hu : Γ.negLift P hj z p + π q' = u + π (q' - q) := by
    simp only [u, map_sub]; abel
  show Γ'.height z.1 u + sqLength (q - π q) + (fderiv ℝ (Γ'.height z.1) u (π (q' - q)) +
    2 * ((q - π q) ⬝ᵥ d)) < Γ'.height z.1 (Γ.negLift P hj z p + π q') + sqLength (q' - π q')
  rw [he, hu, sqLength_add]
  rcases eq_or_ne (π (q' - q)) 0 with h0 | h0
  · have : d ≠ 0 := by rw [hd, h0, sub_zero]; exact sub_ne_zero.2 hne
    have := sqLength_pos this
    simp only [h0, map_zero, add_zero]
    linarith
  · have := Γ'.height_add_fderiv_lt z.1 u _ fun v ↦
      Γ'.hessian_pos z.1 v _ h0 (Γ.othersPart_mem hj z.1 (q' - q))
    have := sqLength_nonneg d
    linarith

/-- Strictly below its tangents along the negative lifts. -/
theorem saddleFun_lt_tangent (z : ExtSimplex l × stagePairs) {p p' : Fin j → ℝ} (hne : p' ≠ p) :
    Γ.saddleFun P hj (z, p', 0) < Γ.saddleFun P hj (z, p, 0) +
      fderiv ℝ ((Γ.stageSaddle P z.2).height z.1) (Γ.negLift P hj z p)
        (Γ.negLift P hj z (p' - p)) := by
  set Γ' := Γ.stageSaddle P z.2
  have h0 : Γ.negLift P hj z (p' - p) ≠ 0 := fun e ↦ sub_ne_zero.2 hne <| by
    rw [← Γ.rowValues_negLift P hj z (p' - p), e, map_zero]
  have := Γ'.height_lt_add_fderiv z.1 (Γ.negLift P hj z p) _ fun v ↦
    Γ'.hessian_neg z.1 v _ h0 (Γ.negLift_mem P hj z (p' - p))
  rw [← map_add, add_sub_cancel] at this
  simpa [saddleFun, Γ', sqLength] using this

/-- **The saddle functions form a saddle family** about the origin. -/
theorem isSaddleFamily_saddleFun : IsSaddleFamily (Γ.saddleFun P hj) fun _ ↦ 0 where
  continuous := Γ.continuous_saddleFun P hj
  continuous_centre := continuous_const
  strictConvex z p := CobordismGeneral.strictConvexOn_of_tangent
    (fun q ↦ ((fderiv ℝ ((Γ.stageSaddle P z.2).height z.1)
        (Γ.negLift P hj z p + Γ.othersPart hj z.1 q)).comp (Γ.othersPart hj z.1)).toLinearMap +
      (2 : ℝ) • ((dotProductBilin ℝ ℝ (q - Γ.othersPart hj z.1 q)).comp
        (LinearMap.id - (Γ.othersPart hj z.1).toLinearMap)))
    fun q q' hne ↦ by
      have := Γ.saddleFun_tangent_lt P hj z p hne
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, dotProductBilin_apply_apply, smul_eq_mul] using this
  concave z := by
    have := (CobordismGeneral.strictConvexOn_of_tangent
      (f := fun p ↦ -Γ.saddleFun P hj (z, p, 0)) (fun p ↦ -((fderiv ℝ
        ((Γ.stageSaddle P z.2).height z.1) (Γ.negLift P hj z p)).comp
          (Γ.negLift P hj z)).toLinearMap) fun p p' hne ↦ by
        have := Γ.saddleFun_lt_tangent P hj z hne
        simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply]
        linarith).convexOn.neg
    simpa [Pi.neg_def] using this
  centre_min z q := by
    rcases eq_or_ne q 0 with rfl | hne
    · exact le_rfl
    · have := Γ.saddleFun_tangent_lt P hj z 0 hne
      simp only [map_zero, add_zero, sub_zero, zero_dotProduct, mul_zero,
        fderiv_height_zero, _root_.zero_apply] at this
      exact this.le
  lt_centre z p hne := by
    have := Γ.saddleFun_lt_tangent P hj z (p := 0) hne
    simpa [fderiv_height_zero, Prod.zero_eq_mk] using this

/-- **The coordinates of a vector** of the plane read its height. -/
theorem saddleFun_coords (z : ExtSimplex l × stagePairs) (v : Fin (n + 1) → ℝ) :
    Γ.saddleFun P hj (z, Γ.rowValues hj z.1 v,
        v - Γ.negLift P hj z (Γ.rowValues hj z.1 v)) =
      (Γ.stageSaddle P z.2).height z.1 v := by
  have h : v - Γ.negLift P hj z (Γ.rowValues hj z.1 v) ∈ Γ.others z.1 :=
    (Γ.rowValues_eq_zero_iff hj z.1 _).1 (by rw [map_sub, rowValues_negLift, sub_self])
  simp [saddleFun, Γ.othersPart_of_mem hj h, sqLength]

end SaddleGraph

end TangleGeneral.Higher

end
