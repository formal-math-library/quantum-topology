import Canon.TangleGeneral.Higher.Proofs.Meets.TopMark
import Canon.TangleGeneral.Higher.Proofs.Meets.TopSignedReading

/-!
# Oriented dual framings at the top index of a meet

A dual framing of a meet at the top index is completed to a basis by the vector of its minors,
whose determinant with the framing is a sum of squares.  So the bases over paths of frames which
end in a dual framing are, up to homotopy, paths from the frames of the meet with a sign: the sign
of the basis against the lift of the turn.

## Main definitions

* `TangleGeneral.Higher.topDual F`: the last rows of a matrix as a framing.
* `TangleGeneral.Higher.crossRow F`: the vector of their minors.
* `TangleGeneral.Higher.SignedDuals g`: the paths of frames with bases ending in dual framings.
* `TangleGeneral.Higher.dualSign`: their frames and signs.

## Main results

* `TangleGeneral.Higher.det_withFirst`: the determinant with the completed first row.
* `TangleGeneral.Higher.exists_homotopyEquiv_dualSign`: **they are the frames with a sign.**
-/

open Matrix Set HigherBord HigherTangle
open scoped unitInterval

noncomputable section


namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The last rows of a matrix as a framing over the rows of the top index. -/
def topDual (F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  LinearMap.toContinuousLinearMap ((Matrix.toLin' Fᵀ).comp topLift)

/-- Its values. -/
theorem topDual_apply (F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (z : Fin (rowCount (Fin.last (n + 1))) → ℝ) : topDual F z = Fᵀ *ᵥ topLift z :=
  rfl

/-- It is linear in the matrix. -/
theorem topDual_add (F F' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    topDual (F + F') = topDual F + topDual F' :=
  ContinuousLinearMap.ext fun z ↦ by simp [topDual_apply, add_mulVec]

/-- It is homogeneous in the matrix. -/
theorem topDual_smul (c : ℝ) (F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    topDual (c • F) = c • topDual F :=
  ContinuousLinearMap.ext fun z ↦ by simp [topDual_apply, smul_mulVec]

/-- It does not see the first row. -/
theorem topDual_updateRow (F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (v : Fin (n + 2) → ℝ) :
    topDual (F.updateRow 0 v) = topDual F :=
  ContinuousLinearMap.ext fun _ ↦ funext fun i ↦ by
    simp only [topDual_apply, mulVec, dotProduct, transpose_apply, Fin.sum_univ_succ (n := n + 1),
      updateRow_ne (Fin.succ_ne_zero _)]
    simp [topLift]

/-- It moves continuously with the matrix. -/
theorem continuous_topDual : Continuous (topDual (n := n)) :=
  continuous_clm_apply.2 fun _ ↦ continuous_id.matrix_transpose.matrix_mulVec continuous_const

/-- The matrix with a framing as its last rows and no first row. -/
def dualMatrix (L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of (Fin.cons 0 fun a : Fin (n + 1) ↦ L (Pi.single (Fin.cast (by simp [rowCount]) a) 1))

/-- Its last rows are the framing. -/
theorem topDual_dualMatrix
    (L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) :
    topDual (dualMatrix L) = L := by
  refine ContinuousLinearMap.ext fun z ↦ funext fun i ↦ ?_
  have hq : n + 1 = rowCount (Fin.last (n + 1)) := by simp [rowCount]
  rw [topDual_apply]
  simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_succ (n := n + 1)]
  simp only [dualMatrix, topLift, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Fin.cons_zero,
    Pi.zero_apply, zero_mul, zero_add, Fin.cons_succ]
  conv_rhs => rw [pi_eq_sum_univ' z, map_sum, Finset.sum_apply]
  refine Fintype.sum_equiv (finCongr hq) _ _ fun a ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- It moves continuously with the framing. -/
theorem continuous_dualMatrix : Continuous (dualMatrix (n := n)) :=
  continuous_matrix fun a i ↦ by
    cases a using Fin.cases with
    | zero => simpa [dualMatrix] using continuous_const
    | succ a =>
      simp only [dualMatrix, of_apply, Fin.cons_succ]
      exact (continuous_apply i).comp (continuous_id.clm_apply continuous_const)

/-- **The vector of the minors** of the last rows. -/
def crossRow (F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) : Fin (n + 2) → ℝ :=
  fun i ↦ F.adjugate i 0

/-- It pairs to the determinant. -/
theorem det_updateRow_zero (F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (v : Fin (n + 2) → ℝ) :
    (F.updateRow 0 v).det = v ⬝ᵥ crossRow F := by
  rw [det_eq_sum_mul_adjugate_row _ 0]
  simp [dotProduct, crossRow, adjugate_apply]

/-- It moves continuously with the matrix. -/
theorem continuous_crossRow : Continuous (crossRow (n := n)) :=
  continuous_pi fun i ↦ continuous_id.matrix_adjugate.matrix_elem i 0

/-- The matrix with a multiple of the minors as first row. -/
def withFirst (μ : ℝ) (F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  F.updateRow 0 (μ • crossRow F)

/-- **Its determinant is the multiple of their square.** -/
theorem det_withFirst (μ : ℝ) (F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    (withFirst μ F).det = μ * (crossRow F ⬝ᵥ crossRow F) := by
  rw [withFirst, det_updateRow_zero, smul_dotProduct, smul_eq_mul]

variable {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}

/-- **The minors of a dual framing do not all vanish.** -/
theorem crossRow_dot_pos [Nonempty ι] {F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (h : IsMeetDual (Fin.last (n + 1)) g D (topDual F)) : 0 < crossRow F ⬝ᵥ crossRow F := by
  have hli : LinearIndependent ℝ fun a : Fin (n + 1) ↦ F a.succ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hq : rowCount (Fin.last (n + 1)) = n + 1 := by simp [rowCount]
    set z : Fin (rowCount (Fin.last (n + 1))) → ℝ := fun b ↦ c (Fin.cast hq b)
    have hz : topDual F z = 0 := funext fun i ↦ by
      have e := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [topDual_apply, mulVec, dotProduct, transpose_apply,
        Fin.sum_univ_succ (n := n + 1)]
      simp only [topLift, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, mul_zero, zero_add,
        Fin.cons_succ]
      refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans e
      rw [mul_comm]
      rfl
    have hz0 : z = 0 := by_contra fun hne ↦ by
      have hpos := h (Classical.arbitrary ι) z hne
      simp [meetPairing, hz] at hpos
    exact congrFun hz0 (Fin.cast hq.symm a)
  obtain ⟨v, hv⟩ := exists_linearIndependent_cons_of_lt_finrank hli (by simp)
  have hne : crossRow F ≠ 0 := fun h0 ↦ by
    have hrows : (F.updateRow 0 v).row = Fin.cons v fun a : Fin (n + 1) ↦ F a.succ :=
      funext fun a ↦ by cases a using Fin.cases <;> simp [Matrix.row]
    have hu := (Matrix.linearIndependent_rows_iff_isUnit (A := F.updateRow 0 v)).1 (hrows ▸ hv)
    rw [Matrix.isUnit_iff_isUnit_det, det_updateRow_zero, h0, dotProduct_zero] at hu
    exact hu.ne_zero rfl
  exact (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (crossRow F i)).lt_of_ne fun e ↦
    hne (funext fun i ↦ mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_self_nonneg (crossRow F i)).1 e.symm i (Finset.mem_univ i)))

/-- The determinant of the change from the lift of the turn at the start. -/
def changeDet : C(CapFrames k (n + 1), ℝ) :=
  ContinuousMap.comp
    ⟨fun C : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ) ↦ C.det,
      ContinuousLinearMap.continuous_det⟩
    ⟨fun f ↦ f.change 0, Continuous.comp (g := fun p : CapFrames k (n + 1) × I ↦ p.1.change p.2)
      (f := fun f ↦ (f, (0 : I))) CapFrames.continuous_change
      (continuous_id.prodMk continuous_const)⟩

/-- Its value. -/
theorem changeDet_apply (f : CapFrames k (n + 1)) :
    changeDet f = (f.change 0).toLinearMap.toMatrix'.det :=
  (LinearMap.det_toMatrix' (f.change 0).toLinearMap).symm

/-- It does not vanish. -/
theorem changeDet_ne_zero (f : CapFrames k (n + 1)) : changeDet f ≠ 0 := fun h ↦ by
  rw [changeDet_apply] at h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hv (f.injective_change 0 ?_)
  rw [map_zero]
  exact (LinearMap.toMatrix'_mulVec _ v).symm.trans h0

/-- The sign of a truth value as a number. -/
def signVal (b : Bool) : ℝ :=
  bif b then 1 else -1

/-- It is not zero. -/
theorem signVal_ne_zero (b : Bool) : signVal b ≠ 0 := by
  cases b <;> simp [signVal]

/-- A positive multiple of a sign has that sign. -/
theorem signOf_eq_of_eq_signVal_mul {a : {x : ℝ // x ≠ 0}} {b : Bool} {c : ℝ} (hc : 0 < c)
    (h : a.1 = signVal b * c) : signOf a = b := by
  cases b <;> simp [signVal, signOf, h, hc, hc.le]

/-- A number times its sign is positive. -/
theorem signVal_signOf_mul_pos (a : {x : ℝ // x ≠ 0}) : 0 < signVal (signOf a) * a.1 := by
  rcases a.2.lt_or_gt with h | h
  · simp [signVal, signOf, h, h.not_gt]
  · simp [signVal, signOf, h]

/-- Numbers have the same sign just when their product is positive. -/
theorem signOf_eq_iff_mul_pos (a b : {x : ℝ // x ≠ 0}) : signOf a = signOf b ↔ 0 < a.1 * b.1 := by
  rcases a.2.lt_or_gt with ha | ha <;> rcases b.2.lt_or_gt with hb | hb <;>
    simp [signOf, ha, hb, ha.not_gt, hb.not_gt, mul_pos_iff]

/-- Numbers between two of the same sign do not vanish. -/
theorem combo_ne_zero {a b t : ℝ} (h : 0 < a * b) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 - t) * a + t * b ≠ 0 := fun e ↦ by
  have e' : (1 - t) * (a * a) + t * (a * b) = 0 := by linear_combination a * e
  rcases ht₀.eq_or_lt with rfl | ht
  · exact left_ne_zero_of_mul h.ne' (by linarith)
  · linarith [mul_pos ht h, mul_nonneg (sub_nonneg.2 ht₁) (mul_self_nonneg a)]

variable (g) in
/-- **Paths of frames with bases ending in dual framings** of the meet at their starts. -/
abbrev SignedDuals : Type :=
  {p : CapFrames k (n + 1) × Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ //
    p.2.det ≠ 0 ∧ IsMeetDual (Fin.last (n + 1)) g (startDir p.1) (topDual p.2)}

variable (g) in
/-- The matrix of such a base. -/
def dualBase : C(SignedDuals g, Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :=
  ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩

variable (g) in
/-- Its path of frames. -/
def dualPath : C(SignedDuals g, CapFrames k (n + 1)) :=
  ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩

variable (g) in
/-- The determinant of such a base against the lift, not zero. -/
def dualDet : C(SignedDuals g, {x : ℝ // x ≠ 0}) :=
  ⟨fun p ↦ ⟨(dualBase g p).det * changeDet (dualPath g p),
      mul_ne_zero p.2.1 (changeDet_ne_zero _)⟩,
    ((dualBase g).continuous.matrix_det.mul
      (changeDet.continuous.comp (dualPath g).continuous)).subtype_mk _⟩

variable (g) in
/-- **Their frames and signs.** -/
def dualSign (hone : ∃ i, g i = 1) : C(SignedDuals g,
    {f : CapFrames k (n + 1) // startDir f ∈ meetFrames (Fin.last (n + 1)) g} × Bool) :=
  ⟨fun p ↦ (⟨dualPath g p, isOntoRows_of_isMeetDual hone p.2.2, _, p.2.2⟩, signOf (dualDet g p)),
    ((dualPath g).continuous.subtype_mk _).prodMk
      (signOf.continuous.comp (dualDet g).continuous)⟩

/-- **The first rows turn to multiples of the minors.** -/
theorem homotopic_crossed [Nonempty ι] :
    ∃ mid : C(SignedDuals g, SignedDuals g), (ContinuousMap.id _).Homotopic mid ∧
      ∀ p, (mid p).1 = (p.1.1, withFirst p.1.2.det p.1.2) := by
  let F : I × SignedDuals g → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun z ↦
    (dualBase g z.2).updateRow 0 ((1 - (z.1 : ℝ)) • dualBase g z.2 0 +
      (z.1 : ℝ) • (dualBase g z.2).det • crossRow (dualBase g z.2))
  have h : ∀ z, (F z).det ≠ 0 ∧
      IsMeetDual (Fin.last (n + 1)) g (startDir z.2.1.1) (topDual (F z)) := fun z ↦ by
    refine ⟨?_, (topDual_updateRow _ _).symm ▸ z.2.2.2⟩
    have he : dualBase g z.2 0 ⬝ᵥ crossRow (dualBase g z.2) = (dualBase g z.2).det := by
      rw [← det_updateRow_zero, updateRow_eq_self]
    rw [det_updateRow_zero, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, he]
    simp only [smul_eq_mul]
    refine combo_ne_zero ?_ z.1.2.1 z.1.2.2
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.2 z.2.2.1) (crossRow_dot_pos z.2.2.2)
  have hF : Continuous fun z : I × SignedDuals g ↦ dualBase g z.2 :=
    (dualBase g).continuous.comp continuous_snd
  have ht : Continuous fun z : I × SignedDuals g ↦ (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hc : Continuous F := hF.matrix_updateRow 0 (((continuous_const.sub ht).smul
    ((continuous_apply 0).comp hF)).add (ht.smul (hF.matrix_det.smul
      (continuous_crossRow.comp hF))))
  let G : C(I × SignedDuals g, SignedDuals g) :=
    ⟨fun z ↦ ⟨(dualPath g z.2, F z), h z⟩,
      (((dualPath g).continuous.comp continuous_snd).prodMk hc).subtype_mk _⟩
  refine ⟨G.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)),
    ⟨{ toContinuousMap := G
       map_zero_left := fun p ↦ Subtype.ext (Prod.ext rfl ?_)
       map_one_left := fun p ↦ rfl }⟩, fun p ↦ Prod.ext rfl ?_⟩
  · show F (0, p) = p.1.2
    simp [F, dualBase]
  · show F (1, p) = _
    simp [F, dualBase, withFirst]

/-- **Completed dual framings move straight**, the multiples between numbers of the same sign. -/
theorem homotopic_withFirst [Nonempty ι]
    (A : C(SignedDuals g, Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ))
    (hA : ∀ p, IsMeetDual (Fin.last (n + 1)) g (startDir p.1.1) (topDual (A p)))
    (μ : C(SignedDuals g, ℝ)) (hμ : ∀ p, 0 < p.1.2.det * μ p)
    (u v : C(SignedDuals g, SignedDuals g))
    (hu : ∀ p, (u p).1 = (p.1.1, withFirst p.1.2.det p.1.2))
    (hv : ∀ p, (v p).1 = (p.1.1, withFirst (μ p) (A p))) : u.Homotopic v := by
  let A₂ : I × SignedDuals g → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun z ↦
    (1 - (z.1 : ℝ)) • dualBase g z.2 + (z.1 : ℝ) • A z.2
  let F : I × SignedDuals g → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun z ↦
    withFirst ((1 - (z.1 : ℝ)) * (dualBase g z.2).det + (z.1 : ℝ) * μ z.2) (A₂ z)
  have hA₂ : ∀ z, IsMeetDual (Fin.last (n + 1)) g (startDir z.2.1.1) (topDual (A₂ z)) := fun z ↦ by
    rw [topDual_add, topDual_smul, topDual_smul]
    exact convex_setOf_isMeetDual _ g _ z.2.2.2 (hA z.2)
      (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel 1 _)
  have h : ∀ z, (F z).det ≠ 0 ∧
      IsMeetDual (Fin.last (n + 1)) g (startDir z.2.1.1) (topDual (F z)) := fun z ↦ by
    refine ⟨?_, (topDual_updateRow _ _).symm ▸ hA₂ z⟩
    rw [det_withFirst]
    exact mul_ne_zero (combo_ne_zero (hμ z.2) z.1.2.1 z.1.2.2) (crossRow_dot_pos (hA₂ z)).ne'
  have hF : Continuous fun z : I × SignedDuals g ↦ dualBase g z.2 :=
    (dualBase g).continuous.comp continuous_snd
  have ht : Continuous fun z : I × SignedDuals g ↦ (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hA₂c : Continuous A₂ :=
    ((continuous_const.sub ht).smul hF).add (ht.smul (A.continuous.comp continuous_snd))
  have hc : Continuous F := hA₂c.matrix_updateRow 0 ((((continuous_const.sub ht).mul
    hF.matrix_det).add (ht.mul (μ.continuous.comp continuous_snd))).smul
      (continuous_crossRow.comp hA₂c))
  exact ⟨{
    toFun := fun z ↦ ⟨(dualPath g z.2, F z), h z⟩
    continuous_toFun := (((dualPath g).continuous.comp continuous_snd).prodMk hc).subtype_mk _
    map_zero_left := fun p ↦ Subtype.ext (by
      show (dualPath g p, F (0, p)) = (u p).1
      rw [hu]
      simp [F, A₂, dualPath, dualBase])
    map_one_left := fun p ↦ Subtype.ext (by
      show (dualPath g p, F (1, p)) = (v p).1
      rw [hv]
      simp [F, A₂, dualPath]) }⟩

/-- **They are the frames of the meet with a sign.** -/
theorem exists_homotopyEquiv_dualSign [Finite ι] (hone : ∃ i, g i = 1) :
    ∃ e : ContinuousMap.HomotopyEquiv (SignedDuals g)
      ({f : CapFrames k (n + 1) // startDir f ∈ meetFrames (Fin.last (n + 1)) g} × Bool),
        e.toFun = dualSign g hone := by
  have : Nonempty ι := ⟨hone.choose⟩
  obtain ⟨L₀, hL₀c, hL₀⟩ := exists_contDiffOn_isMeetDual (Fin.last (n + 1)) g
  let H := {f : CapFrames k (n + 1) // startDir f ∈ meetFrames (Fin.last (n + 1)) g}
  let base : C(H, Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :=
    ⟨fun f ↦ dualMatrix (L₀ (startDir f.1)), continuous_dualMatrix.comp
      (hL₀c.continuousOn.comp_continuous (startDir.continuous.comp continuous_subtype_val)
        fun f ↦ f.2)⟩
  have hbase : ∀ f : H, IsMeetDual (Fin.last (n + 1)) g (startDir f.1) (topDual (base f)) :=
    fun f ↦ (topDual_dualMatrix (L₀ (startDir f.1))).symm ▸ hL₀ _ f.2
  let sign : C(H × Bool, ℝ) :=
    (⟨signVal, continuous_of_discreteTopology⟩ : C(Bool, ℝ)).comp ContinuousMap.snd
  let size : C(H × Bool, ℝ) :=
    sign * changeDet.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(H, CapFrames k (n + 1))).comp
      ContinuousMap.fst)
  have hdet : ∀ x : H × Bool, (withFirst (size x) (base x.1)).det ≠ 0 := fun x ↦ by
    rw [det_withFirst]
    exact mul_ne_zero (mul_ne_zero (signVal_ne_zero _) (changeDet_ne_zero _))
      (crossRow_dot_pos (hbase x.1)).ne'
  let back : C(H × Bool, SignedDuals g) :=
    ⟨fun x ↦ ⟨(x.1.1, withFirst (size x) (base x.1)), hdet x,
        (topDual_updateRow _ _).symm ▸ hbase x.1⟩,
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((base.continuous.comp continuous_fst).matrix_updateRow 0 (size.continuous.smul
          (continuous_crossRow.comp (base.continuous.comp continuous_fst))))).subtype_mk _⟩
  have hright : ∀ x, dualSign g hone (back x) = x := fun x ↦ by
    refine Prod.ext rfl (signOf_eq_of_eq_signVal_mul
      (c := changeDet x.1.1 * changeDet x.1.1 * (crossRow (base x.1) ⬝ᵥ crossRow (base x.1)))
      (mul_pos (mul_self_pos.2 (changeDet_ne_zero _)) (crossRow_dot_pos (hbase x.1))) ?_)
    have e : (withFirst (size x) (base x.1)).det * changeDet x.1.1 = signVal x.2 *
        (changeDet x.1.1 * changeDet x.1.1 * (crossRow (base x.1) ⬝ᵥ crossRow (base x.1))) := by
      have es : size x = signVal x.2 * changeDet x.1.1 := rfl
      rw [det_withFirst, es]
      ring
    exact e
  let μ : C(SignedDuals g, ℝ) := size.comp (dualSign g hone)
  have hμ : ∀ p, 0 < p.1.2.det * μ p := fun p ↦ by
    have h := signVal_signOf_mul_pos (dualDet g p)
    have es : μ p = signVal (signOf (dualDet g p)) * changeDet (dualPath g p) := rfl
    have ed : (dualDet g p).1 = (dualBase g p).det * changeDet (dualPath g p) := rfl
    rw [ed] at h
    rw [es]
    exact h.trans_eq (mul_left_comm _ _ _)
  obtain ⟨mid, hmid, hmid'⟩ := homotopic_crossed (g := g)
  have hback : mid.Homotopic (back.comp (dualSign g hone)) :=
    homotopic_withFirst (base.comp (ContinuousMap.fst.comp (dualSign g hone)))
      (fun p ↦ hbase (dualSign g hone p).1) μ hμ mid _ hmid' fun p ↦ rfl
  exact ⟨{
    toFun := dualSign g hone
    invFun := back
    left_inv := (hmid.trans hback).symm
    right_inv := by
      rw [show (dualSign g hone).comp back = ContinuousMap.id _ from ContinuousMap.ext hright] },
    rfl⟩

end TangleGeneral.Higher

end
