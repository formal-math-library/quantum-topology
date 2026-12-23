import Canon.Other.Proofs.TQFT.Extended.Submanifold
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Cylinders on signed submanifolds and finite signed point sets

The cylinder `ℝ × S` on a signed submanifold takes its signs from frames whose first vector
points along the line. A finite set with a sign at each point is a signed submanifold of
dimension zero.
-/

open Set Filter Topology
open scoped ContDiff Matrix

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {S : Set V}

/-- The frame of the cylinder at a point made of the unit vector along the line followed by a
frame of the base. -/
def cylinderFrame (v : Fin d → V) : Fin (d + 1) → ℝ × V :=
  Fin.cons (1, 0) fun i ↦ (0, v i)

/-- The block matrix of `1` and `B`, by which frames of the base change the frames of a cylinder. -/
def cylinderMatrix (B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun i ↦ Fin.cons 0 (B i))

theorem det_cylinderMatrix (B : Matrix (Fin d) (Fin d) ℝ) : (cylinderMatrix B).det = B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [cylinderMatrix, Matrix.submatrix]
  rfl

theorem cylinderFrame_frameComb (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → V) :
    cylinderFrame (frameComb B v) = frameComb (cylinderMatrix B) (cylinderFrame v) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;>
    simp [cylinderFrame, cylinderMatrix, frameComb, Fin.sum_univ_succ, Prod.ext_iff, Prod.fst_sum,
      Prod.snd_sum]

theorem frameComb_injective {v : Fin d → V} (hv : LinearIndependent ℝ v) :
    Function.Injective fun A : Matrix (Fin d) (Fin d) ℝ ↦ frameComb A v := by
  intro A B h
  ext i j
  have := congrFun h i
  simp only [frameComb, ← sub_eq_zero (b := ∑ j, B i j • v j), ← Finset.sum_sub_distrib,
    ← sub_smul] at this
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hv _ this j)

/-- The chart of a cylinder given by a chart of its base: the first parameter is the height. -/
noncomputable def SubmanifoldChart.cylinder (c : SubmanifoldChart d S) :
    SubmanifoldChart (d + 1) ((univ : Set ℝ) ×ˢ S) where
  domain := (fun x : Fin (d + 1) → ℝ ↦ Fin.tail x) ⁻¹' c.domain
  source := univ ×ˢ c.source
  param x := (x 0, c.param (Fin.tail x))
  coord q := Fin.cons q.1 (c.coord q.2)
  isOpen_domain := c.isOpen_domain.preimage
    (continuous_pi fun i : Fin d ↦ continuous_apply i.succ)
  isOpen_source := isOpen_univ.prod c.isOpen_source
  contDiffOn_param := (contDiff_apply ℝ ℝ (0 : Fin (d + 1))).contDiffOn.prodMk
    (c.contDiffOn_param.comp
      (contDiff_pi.2 fun i : Fin d ↦ contDiff_apply ℝ ℝ i.succ).contDiffOn fun _ hx ↦ hx)
  contDiffOn_coord := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using contDiff_fst.contDiffOn
    · refine ((contDiff_apply ℝ ℝ j).comp_contDiffOn
        (c.contDiffOn_coord.comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2)).congr fun q _ ↦ ?_
      simp
  param_mem x hx := ⟨⟨trivial, (c.param_mem _ hx).1⟩, trivial, (c.param_mem _ hx).2⟩
  coord_mem q hq := by
    simpa using c.coord_mem _ hq.2
  coord_param x hx := by
    rw [c.coord_param _ hx]
    exact Fin.cons_self_tail x
  param_coord q hq := by
    simp [c.param_coord _ ⟨hq.1.2, hq.2.2⟩]

/-- A frame of the base gives one of the cylinder. -/
theorem IsTangentFrame.cylinder {p : V} {v : Fin d → V} (hv : IsTangentFrame S p v) (t : ℝ) :
    IsTangentFrame ((univ : Set ℝ) ×ˢ S) (t, p) (cylinderFrame v) := by
  refine ⟨⟨trivial, hv.1⟩, ?_, fun i ↦ ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
    simp only [cylinderFrame, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Prod.ext_iff,
      Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      smul_zero, zero_add, smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
      Prod.fst_zero, Prod.snd_zero] at hg
    exact Fin.cases hg.1 (Fintype.linearIndependent_iff.1 hv.2.1 _ hg.2)
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h := (((hasFDerivAt_id t).prodMk (hasFDerivAt_const p t)).hasFDerivWithinAt
        (s := univ)).mapsTo_tangent_cone (show (1 : ℝ) ∈ tangentConeAt ℝ (univ : Set ℝ) t by
          rw [tangentConeAt_univ]; trivial)
      refine Submodule.subset_span (tangentConeAt_mono ?_ h)
      rintro _ ⟨s, -, rfl⟩
      exact ⟨trivial, hv.1⟩
    · have h := ((hasFDerivAt_const (𝕜 := ℝ) t p).prodMk (hasFDerivAt_id p)).hasFDerivWithinAt
        (s := S)
      refine Submodule.map_span_le
        ((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V)).toLinearMap _ _ |>.2
        (fun z hz ↦ Submodule.subset_span (tangentConeAt_mono ?_ (h.mapsTo_tangent_cone hz)))
        ⟨v j, hv.2.2 j, rfl⟩
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨trivial, hy⟩

/-- The projection of a tangent vector of a cylinder is tangent to the base. -/
theorem snd_mem_span {q : ℝ × V} {w : ℝ × V}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ ((univ : Set ℝ) ×ˢ S) q)) :
    w.2 ∈ Submodule.span ℝ (tangentConeAt ℝ S q.2) := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).hasFDerivWithinAt
    (s := (univ : Set ℝ) ×ˢ S) |>.mapsTo_tangent_cone
  refine (Submodule.map_span_le (ContinuousLinearMap.snd ℝ ℝ V).toLinearMap _ _).2
    (fun z hz ↦ Submodule.subset_span (tangentConeAt_mono ?_ (h hz))) ⟨w, hw, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hy.2

/-- The matrix writing a frame of a cylinder in the frame of a chart of the base. -/
noncomputable def SubmanifoldChart.cylinderCoordMatrix (c : SubmanifoldChart d S) (q : ℝ × V)
    (w : Fin (d + 1) → ℝ × V) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.cons (w i).1 (fderiv ℝ c.coord q.2 (w i).2)

theorem SubmanifoldChart.frameComb_cylinderCoordMatrix (c : SubmanifoldChart d S) {q : ℝ × V}
    (hq : q.2 ∈ S ∩ c.source) {w : Fin (d + 1) → ℝ × V}
    (hw : IsTangentFrame ((univ : Set ℝ) ×ˢ S) q w) :
    (c.cylinderCoordMatrix q w).det ≠ 0 ∧
      w = frameComb (c.cylinderCoordMatrix q w) (cylinderFrame (c.frame q.2)) := by
  have he : w = frameComb (c.cylinderCoordMatrix q w) (cylinderFrame (c.frame q.2)) := by
    funext i
    have h := c.fderiv_param_coord hq (snd_mem_span (hw.2.2 i))
    rw [pi_eq_sum_univ' (fderiv ℝ c.coord q.2 (w i).2)] at h
    refine Prod.ext ?_ ?_
    · simp [frameComb, cylinderCoordMatrix, cylinderFrame, SubmanifoldChart.frame,
        Fin.sum_univ_succ, Prod.fst_sum]
    · refine Eq.trans h.symm ?_
      simp [frameComb, cylinderCoordMatrix, cylinderFrame, SubmanifoldChart.frame,
        Fin.sum_univ_succ, Prod.snd_sum]
  refine ⟨IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 ?_), he⟩
  rw [← Matrix.linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
  intro g hg i
  refine Fintype.linearIndependent_iff.1 hw.2.1 g ?_ i
  rw [he]
  simp only [frameComb, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  have := congrFun hg j
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row, smul_eq_mul, Pi.zero_apply] at this
  rw [this, zero_smul]

/-- The determinant of a frame in the coordinates of a chart varies continuously with the frame. -/
theorem SubmanifoldChart.continuousAt_det_cylinderCoordMatrix (c : SubmanifoldChart d S)
    {q : ℝ × V} (hc : q.2 ∈ c.source) (w : Fin (d + 1) → ℝ × V) :
    ContinuousAt (fun x : (ℝ × V) × (Fin (d + 1) → ℝ × V) ↦ (c.cylinderCoordMatrix x.1 x.2).det)
      (q, w) := by
  refine ContinuousOn.continuousAt (s := ((univ : Set ℝ) ×ˢ c.source) ×ˢ univ) ?_
    (((isOpen_univ.prod c.isOpen_source).prod isOpen_univ).mem_nhds ⟨⟨trivial, hc⟩, trivial⟩)
  refine Continuous.comp_continuousOn
    (g := fun A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦ A.det) continuous_id.matrix_det
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_)
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · exact (continuous_fst.comp
      ((continuous_apply i).comp continuous_snd)).continuousOn.congr fun x _ ↦ by
        simp [SubmanifoldChart.cylinderCoordMatrix]
  · have hd : ContinuousOn (fun x : (ℝ × V) × (Fin (d + 1) → ℝ × V) ↦
        fderiv ℝ c.coord x.1.2) (((univ : Set ℝ) ×ˢ c.source) ×ˢ univ) :=
      (c.contDiffOn_coord.continuousOn_fderiv_of_isOpen c.isOpen_source (by simp)).comp
        (continuous_snd.comp continuous_fst).continuousOn fun _ hx ↦ hx.1.2
    exact ((continuous_apply k).comp_continuousOn (hd.clm_apply
      (continuous_snd.comp ((continuous_apply i).comp continuous_snd)).continuousOn)).congr
        fun x _ ↦ by simp [SubmanifoldChart.cylinderCoordMatrix]

namespace SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε]

/-- The cylinder `ℝ × M` on a signed submanifold: the frame made of the unit vector along the
line followed by a frame of `M` has the sign of the latter.



-/
def cylinder (M : SignedSubmanifold ε d V) : SignedSubmanifold ε (d + 1) (ℝ × V) where
  carrier := univ ×ˢ M.carrier
  HasSign q w a := IsTangentFrame ((univ : Set ℝ) ×ˢ M.carrier) q w ∧ ∃ v b A,
    M.HasSign q.2 v b ∧ w = frameComb A (cylinderFrame v) ∧
      (0 < A.det ∧ a = b ∨ A.det < 0 ∧ a = -b)
  isSubmanifold := by
    rintro ⟨t, p⟩ ⟨-, hp⟩
    obtain ⟨c, hc⟩ := M.isSubmanifold p hp
    exact ⟨c.cylinder, trivial, hc⟩
  isTangentFrame h := h.1
  existsUnique_hasSign {q w} hw := by
    obtain ⟨c, hc⟩ := M.isSubmanifold q.2 hw.1.2
    obtain ⟨hA, he⟩ := c.frameComb_cylinderCoordMatrix ⟨hw.1.2, hc⟩ hw
    obtain ⟨b, hb, -⟩ := M.existsUnique_hasSign (c.isTangentFrame_frame ⟨hw.1.2, hc⟩)
    have key : ∀ a, (IsTangentFrame ((univ : Set ℝ) ×ˢ M.carrier) q w ∧ ∃ v b A,
        M.HasSign q.2 v b ∧ w = frameComb A (cylinderFrame v) ∧
          (0 < A.det ∧ a = b ∨ A.det < 0 ∧ a = -b)) ↔
        (0 < (c.cylinderCoordMatrix q w).det ∧ a = b ∨
          (c.cylinderCoordMatrix q w).det < 0 ∧ a = -b) := by
      refine fun a ↦ ⟨?_, fun h ↦ ⟨hw, _, b, _, hb, he, h⟩⟩
      rintro ⟨-, v, b', A, hv, hwA, h⟩
      obtain ⟨B, hB, hvB⟩ :=
        M.isSubmanifold.exists_frameComb (M.isTangentFrame hb) (M.isTangentFrame hv)
      have hM : c.cylinderCoordMatrix q w = A * cylinderMatrix B := by
        refine frameComb_injective
          ((c.isTangentFrame_frame ⟨hw.1.2, hc⟩).cylinder q.1).2.1 ?_
        simp only [← he, frameComb_mul, ← cylinderFrame_frameComb, ← hvB]
        exact hwA
      rw [hM, Matrix.det_mul, det_cylinderMatrix]
      rcases hB.lt_or_gt with hB | hB
      · obtain rfl := hasSign_unique (hvB ▸ hv) (M.hasSign_of_det_neg hb hB)
        rcases h with ⟨hA', rfl⟩ | ⟨hA', rfl⟩
        · exact Or.inr ⟨mul_neg_of_pos_of_neg hA' hB, rfl⟩
        · exact Or.inl ⟨mul_pos_of_neg_of_neg hA' hB, neg_neg b⟩
      · obtain rfl := hasSign_unique (hvB ▸ hv) (M.hasSign_of_det_pos hb hB)
        rcases h with ⟨hA', rfl⟩ | ⟨hA', rfl⟩
        · exact Or.inl ⟨mul_pos hA' hB, rfl⟩
        · exact Or.inr ⟨mul_neg_of_neg_of_pos hA' hB, rfl⟩
    simp_rw [key]
    rcases hA.lt_or_gt with hA | hA <;> simp [hA, hA.not_gt]
  hasSign_of_det_pos {q w a C} := by
    rintro ⟨hw, v, b, A, hv, rfl, h⟩ hC
    refine ⟨⟨hw.1, ?_, fun i ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hw.2.2 j)⟩,
      v, b, C * A, hv, (frameComb_mul C A _).symm, ?_⟩
    · exact linearIndependent_frameComb hw.2.1 hC.ne'
    · rw [Matrix.det_mul]
      rcases h with ⟨hA, rfl⟩ | ⟨hA, rfl⟩
      · exact Or.inl ⟨mul_pos hC hA, rfl⟩
      · exact Or.inr ⟨mul_neg_of_pos_of_neg hC hA, rfl⟩
  hasSign_of_det_neg {q w a C} := by
    rintro ⟨hw, v, b, A, hv, rfl, h⟩ hC
    refine ⟨⟨hw.1, ?_, fun i ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hw.2.2 j)⟩,
      v, b, C * A, hv, (frameComb_mul C A _).symm, ?_⟩
    · exact linearIndependent_frameComb hw.2.1 hC.ne
    · rw [Matrix.det_mul]
      rcases h with ⟨hA, rfl⟩ | ⟨hA, rfl⟩
      · exact Or.inr ⟨mul_neg_of_neg_of_pos hC hA, rfl⟩
      · exact Or.inl ⟨mul_pos_of_neg_of_neg hC hA, neg_neg b⟩
  eventually_hasSign {q w a} := by
    rintro ⟨hw, v, b', A', hv, hwA, h⟩
    obtain ⟨c, hc⟩ := M.isSubmanifold q.2 hw.1.2
    obtain ⟨b, hb, -⟩ := M.existsUnique_hasSign (c.isTangentFrame_frame ⟨hw.1.2, hc⟩)
    obtain ⟨B, hB, hvB⟩ :=
      M.isSubmanifold.exists_frameComb (M.isTangentFrame hb) (M.isTangentFrame hv)
    have hA : c.cylinderCoordMatrix q w = A' * cylinderMatrix B := by
      refine frameComb_injective ((c.isTangentFrame_frame ⟨hw.1.2, hc⟩).cylinder q.1).2.1 ?_
      simp only [← (c.frameComb_cylinderCoordMatrix ⟨hw.1.2, hc⟩ hw).2, frameComb_mul,
        ← cylinderFrame_frameComb, ← hvB]
      exact hwA
    have hsign : 0 < (c.cylinderCoordMatrix q w).det ∧ a = b ∨
        (c.cylinderCoordMatrix q w).det < 0 ∧ a = -b := by
      rw [hA, Matrix.det_mul, det_cylinderMatrix]
      rcases hB.lt_or_gt with hB | hB
      · obtain rfl := hasSign_unique (hvB ▸ hv) (M.hasSign_of_det_neg hb hB)
        rcases h with ⟨hA', rfl⟩ | ⟨hA', rfl⟩
        · exact Or.inr ⟨mul_neg_of_pos_of_neg hA' hB, rfl⟩
        · exact Or.inl ⟨mul_pos_of_neg_of_neg hA' hB, neg_neg b⟩
      · obtain rfl := hasSign_unique (hvB ▸ hv) (M.hasSign_of_det_pos hb hB)
        rcases h with ⟨hA', rfl⟩ | ⟨hA', rfl⟩
        · exact Or.inl ⟨mul_pos hA' hB, rfl⟩
        · exact Or.inr ⟨mul_neg_of_neg_of_pos hA' hB, rfl⟩
    have hev : ∀ᶠ y in 𝓝 q.2, y ∈ M.carrier → M.HasSign y (c.frame y) b := by
      have hcont : ContinuousWithinAt (fun y ↦ (y, c.frame y)) (M.carrier ∩ c.source) q.2 :=
        continuousWithinAt_id.prodMk (c.continuousOn_frame q.2 ⟨hw.1.2, hc⟩)
      have ht : Tendsto (fun y ↦ (y, c.frame y)) (𝓝[M.carrier ∩ c.source] q.2)
          (𝓝[{x : V × (Fin d → V) | IsTangentFrame M.carrier x.1 x.2}] (q.2, c.frame q.2)) :=
        tendsto_nhdsWithin_iff.2 ⟨hcont, eventually_nhdsWithin_of_forall
          fun y hy ↦ c.isTangentFrame_frame hy⟩
      have := eventually_nhdsWithin_iff.1 (ht.eventually (M.eventually_hasSign hb))
      filter_upwards [this, c.isOpen_source.mem_nhds hc] with y hy hyc hyM
      exact hy ⟨hyM, hyc⟩
    have hdet := c.continuousAt_det_cylinderCoordMatrix hc w
    rw [eventually_nhdsWithin_iff]
    have hsrc : ∀ᶠ x : (ℝ × V) × (Fin (d + 1) → ℝ × V) in 𝓝 (q, w), x.1.2 ∈ c.source :=
      (continuous_snd.comp continuous_fst).continuousAt.eventually (c.isOpen_source.mem_nhds hc)
    have hb' : ∀ᶠ x : (ℝ × V) × (Fin (d + 1) → ℝ × V) in 𝓝 (q, w),
        x.1.2 ∈ M.carrier → M.HasSign x.1.2 (c.frame x.1.2) b :=
      (continuous_snd.comp continuous_fst).continuousAt.tendsto.eventually
        (p := fun y ↦ y ∈ M.carrier → M.HasSign y (c.frame y) b) hev
    rcases hsign with ⟨hpos, hab⟩ | ⟨hneg, hab⟩
    · filter_upwards [hsrc, hb', hdet.eventually (eventually_gt_nhds hpos)] with x hxc hxb hx hxw
      exact ⟨hxw, _, b, _, hxb hxw.1.2,
        (c.frameComb_cylinderCoordMatrix ⟨hxw.1.2, hxc⟩ hxw).2, Or.inl ⟨hx, hab⟩⟩
    · filter_upwards [hsrc, hb', hdet.eventually (eventually_lt_nhds hneg)] with x hxc hxb hx hxw
      exact ⟨hxw, _, b, _, hxb hxw.1.2,
        (c.frameComb_cylinderCoordMatrix ⟨hxw.1.2, hxc⟩ hxw).2, Or.inr ⟨hx, hab⟩⟩

end SignedSubmanifold

/-- The chart at a point of a finite set. -/
noncomputable def pointChart (hS : S.Finite) {p : V} (hp : p ∈ S) : SubmanifoldChart 0 S where
  domain := univ
  source := (S \ {p})ᶜ
  param _ := p
  coord _ := 0
  isOpen_domain := isOpen_univ
  isOpen_source := (hS.subset sdiff_subset).isClosed.isOpen_compl
  contDiffOn_param := contDiffOn_const
  contDiffOn_coord := contDiffOn_const
  param_mem _ _ := ⟨hp, fun h ↦ h.2 rfl⟩
  coord_mem _ _ := trivial
  coord_param _ _ := Subsingleton.elim _ _
  param_coord q hq := by
    by_contra h
    exact hq.2 ⟨hq.1, fun hqp ↦ h hqp.symm⟩

/-- A finite set with a sign at each point, as a signed submanifold of dimension zero. -/
def SignedSubmanifold.ofFinite {ε : Type*} [InvolutiveNeg ε] (hS : S.Finite) (s : V → ε) :
    SignedSubmanifold ε 0 V where
  carrier := S
  HasSign p _ a := p ∈ S ∧ a = s p
  isSubmanifold p hp := ⟨pointChart hS hp, fun h ↦ h.2 rfl⟩
  isTangentFrame h := ⟨h.1, linearIndependent_empty_type, fun i ↦ i.elim0⟩
  existsUnique_hasSign hw := ⟨_, ⟨hw.1, rfl⟩, fun _ h ↦ h.2⟩
  hasSign_of_det_pos h _ := h
  hasSign_of_det_neg {_ _ _ A} _ hA := absurd hA (by simp [Matrix.det_fin_zero])
  eventually_hasSign {p v a} h := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [continuous_fst.continuousAt.eventually
      ((pointChart hS h.1).isOpen_source.mem_nhds (fun hp ↦ hp.2 rfl))] with x hx hxS
    have := (pointChart hS h.1).param_coord x.1 ⟨hxS.1, hx⟩
    exact ⟨hxS.1, h.2.trans (congrArg s this)⟩

end Canon
