import Canon.Other.Proofs.TQFT.Extended.SubmanifoldChart
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Smooth submanifolds of normed spaces and signs on their tangent frames

The calculus of charts and tangent frames of submanifolds, and submanifolds with signs on their
tangent frames.

A signed submanifold carries a sign in a type `ε` with an involutive negation on each tangent
frame, locally constant and changed by the negation under changes of frame of negative
determinant. For `ε = ℤˣ` these are oriented submanifolds, for a one-point `ε` submanifolds
without further structure.

## Main definitions

* `SignedSubmanifold ε d V`: submanifolds with signs on their tangent frames.
* `SignedSubmanifold.map`: the image under a smooth map with a smooth left inverse.
-/

open Set Filter Topology Module
open scoped ContDiff Matrix

namespace Canon

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {d : ℕ} {S T : Set V}

/-- The family of linear combinations of `v` by the rows of the matrix `A`. -/
def frameComb (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → V) : Fin d → V :=
  fun i ↦ ∑ j, A i j • v j

theorem frameComb_one (v : Fin d → V) : frameComb 1 v = v := by
  funext i
  simp [frameComb, Matrix.one_apply, ite_smul]

theorem frameComb_mul (A B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → V) :
    frameComb (A * B) v = frameComb A (frameComb B v) := by
  funext i
  simp only [frameComb, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem map_frameComb (L : V →ₗ[ℝ] V') (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → V) :
    L ∘ frameComb A v = frameComb A (L ∘ v) := by
  funext i
  simp [frameComb]

theorem linearIndependent_frameComb {A : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → V}
    (hv : LinearIndependent ℝ v) (hA : A.det ≠ 0) : LinearIndependent ℝ (frameComb A v) := by
  have hr : LinearIndependent ℝ A.row :=
    Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det A).2 hA.isUnit)
  have h := Fintype.linearIndependent_iff.1 hr
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ h g (funext fun j ↦ ?_)
  simp only [frameComb, Finset.smul_sum, smul_smul] at hg
  rw [Finset.sum_comm] at hg
  simp only [← Finset.sum_smul] at hg
  simpa [Matrix.row] using Fintype.linearIndependent_iff.1 hv _ hg j

/-- The tangent cone of a set only depends on the set near the point. -/
theorem tangentConeAt_eq_of_eventually {p : V} (h : ∀ᶠ q in 𝓝 p, q ∈ S ↔ q ∈ T) :
    tangentConeAt ℝ S p = tangentConeAt ℝ T p :=
  tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 h))

theorem isTangentFrame_congr {p : V} {v : Fin d → V} (h : ∀ᶠ q in 𝓝 p, q ∈ S ↔ q ∈ T) :
    IsTangentFrame S p v ↔ IsTangentFrame T p v := by
  rw [IsTangentFrame, IsTangentFrame, tangentConeAt_eq_of_eventually h, h.self_of_nhds]

namespace SubmanifoldChart

variable (c : SubmanifoldChart d S) {p : V}

theorem differentiableAt_param {x : Fin d → ℝ} (hx : x ∈ c.domain) :
    DifferentiableAt ℝ c.param x :=
  ((c.contDiffOn_param.differentiableOn (by simp)) x hx).differentiableAt
    (c.isOpen_domain.mem_nhds hx)

theorem differentiableAt_coord (hp : p ∈ c.source) : DifferentiableAt ℝ c.coord p :=
  ((c.contDiffOn_coord.differentiableOn (by simp)) p hp).differentiableAt
    (c.isOpen_source.mem_nhds hp)

theorem fderiv_coord_param {x : Fin d → ℝ} (hx : x ∈ c.domain) (a : Fin d → ℝ) :
    fderiv ℝ c.coord (c.param x) (fderiv ℝ c.param x a) = a := by
  have h : HasFDerivAt (c.coord ∘ c.param)
      ((fderiv ℝ c.coord (c.param x)).comp (fderiv ℝ c.param x)) x :=
    (c.differentiableAt_coord (c.param_mem x hx).2).hasFDerivAt.comp x
      (c.differentiableAt_param hx).hasFDerivAt
  have h' : HasFDerivAt (c.coord ∘ c.param) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (eventuallyEq_of_mem (c.isOpen_domain.mem_nhds hx) c.coord_param)
  exact DFunLike.congr_fun (h.unique h') a

theorem fderiv_param_coord (hp : p ∈ S ∩ c.source) {w : V}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) :
    fderiv ℝ c.param (c.coord p) (fderiv ℝ c.coord p w) = w := by
  have h : HasFDerivWithinAt (c.param ∘ c.coord)
      ((fderiv ℝ c.param (c.coord p)).comp (fderiv ℝ c.coord p)) (S ∩ c.source) p :=
    ((c.differentiableAt_param (c.coord_mem p hp.2)).hasFDerivAt.comp p
      (c.differentiableAt_coord hp.2).hasFDerivAt).hasFDerivWithinAt
  have h' : HasFDerivWithinAt (c.param ∘ c.coord) (ContinuousLinearMap.id ℝ V) (S ∩ c.source) p :=
    (hasFDerivWithinAt_id p _).congr c.param_coord (c.param_coord p hp)
  have he := h.unique_on h'
  rw [tangentConeAt_eq_of_eventually (T := S)
    (by filter_upwards [c.isOpen_source.mem_nhds hp.2] with q hq using ⟨And.left, fun h ↦ ⟨h, hq⟩⟩)]
    at he
  induction hw using Submodule.span_induction with
  | mem x hx => exact he hx
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => simp only [map_smul, hx]

theorem fderiv_param_mem_span (hp : p ∈ S ∩ c.source) (a : Fin d → ℝ) :
    fderiv ℝ c.param (c.coord p) a ∈ Submodule.span ℝ (tangentConeAt ℝ S p) := by
  apply Submodule.subset_span
  have h := ((c.differentiableAt_param (c.coord_mem p hp.2)).hasFDerivAt.hasFDerivWithinAt
    (s := c.domain)).mapsTo_tangent_cone
  rw [c.param_coord p hp] at h
  refine tangentConeAt_mono (fun q ↦ ?_) (h ?_)
  · rintro ⟨x, hx, rfl⟩
    exact (c.param_mem x hx).1
  · rw [tangentConeAt_of_mem_nhds (c.isOpen_domain.mem_nhds (c.coord_mem p hp.2))]
    trivial

/-- The tangent frame at a point of `S` given by the coordinate directions of a chart. -/
noncomputable def frame (p : V) : Fin d → V :=
  fun j ↦ fderiv ℝ c.param (c.coord p) (Pi.single j 1)

/-- The matrix writing `w` in the frame of a chart. -/
noncomputable def coordMatrix (p : V) (w : Fin d → V) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ c.coord p (w i) j

theorem coordMatrix_frame (hp : p ∈ S ∩ c.source) : c.coordMatrix p (c.frame p) = 1 := by
  ext i j
  have h := c.fderiv_coord_param (c.coord_mem p hp.2) (Pi.single i (1 : ℝ))
  rw [c.param_coord p hp] at h
  simp [coordMatrix, frame, h, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem coordMatrix_frameComb (A : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → V) :
    c.coordMatrix p (frameComb A w) = A * c.coordMatrix p w := by
  ext i j
  simp [coordMatrix, frameComb, Matrix.mul_apply]

theorem frameComb_coordMatrix (hp : p ∈ S ∩ c.source) {w : Fin d → V}
    (hw : ∀ i, w i ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) :
    frameComb (c.coordMatrix p w) (c.frame p) = w := by
  funext i
  conv_rhs => rw [← c.fderiv_param_coord hp (hw i), pi_eq_sum_univ' (fderiv ℝ c.coord p (w i))]
  simp [frameComb, coordMatrix, frame]

theorem isTangentFrame_frame (hp : p ∈ S ∩ c.source) : IsTangentFrame S p (c.frame p) := by
  refine ⟨hp.1, ?_, fun j ↦ c.fderiv_param_mem_span hp _⟩
  refine LinearIndependent.of_comp (fderiv ℝ c.coord p).toLinearMap ?_
  have he : (fderiv ℝ c.coord p).toLinearMap ∘ c.frame p = Pi.basisFun ℝ (Fin d) := by
    funext j
    have h := c.fderiv_coord_param (c.coord_mem p hp.2) (Pi.single j (1 : ℝ))
    rw [c.param_coord p hp] at h
    simpa [frame] using h
  rw [he]
  exact (Pi.basisFun ℝ (Fin d)).linearIndependent

theorem det_coordMatrix_ne_zero (hp : p ∈ S ∩ c.source) {w : Fin d → V}
    (hw : IsTangentFrame S p w) : (c.coordMatrix p w).det ≠ 0 := by
  refine IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 ?_)
  rw [← Matrix.linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
  intro g hg i
  refine Fintype.linearIndependent_iff.1 hw.2.1 g ?_ i
  have := congrArg (fderiv ℝ c.param (c.coord p)) hg
  have he : ∀ k, Matrix.row (c.coordMatrix p w) k = fderiv ℝ c.coord p (w k) := fun _ ↦ rfl
  simpa only [he, map_sum, map_smul, map_zero, c.fderiv_param_coord hp (hw.2.2 _)] using this

theorem continuousOn_frame : ContinuousOn c.frame (S ∩ c.source) := by
  refine continuousOn_pi.2 fun j ↦ ?_
  exact ((c.contDiffOn_param.continuousOn_fderiv_of_isOpen c.isOpen_domain (by simp)).comp
    (c.contDiffOn_coord.continuousOn.mono inter_subset_right)
    fun q hq ↦ c.coord_mem q hq.2).clm_apply continuousOn_const

theorem continuousOn_det_coordMatrix :
    ContinuousOn (fun x : V × (Fin d → V) ↦ (c.coordMatrix x.1 x.2).det)
      (c.source ×ˢ univ) := by
  refine Continuous.comp_continuousOn
    (g := fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.det) (continuous_id.matrix_det)
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_)
  exact (continuous_apply j).comp_continuousOn
    (((c.contDiffOn_coord.continuousOn_fderiv_of_isOpen c.isOpen_source (by simp)).comp
      continuousOn_fst fun _ hx ↦ hx.1).clm_apply (by fun_prop))

/-- A chart restricted to an open set in which two sets agree is a chart of the other set. -/
noncomputable def congr {W : Set V} (hW : IsOpen W) (h : ∀ q ∈ W, q ∈ S ↔ q ∈ T) :
    SubmanifoldChart d T where
  domain := c.domain ∩ c.param ⁻¹' W
  source := c.source ∩ W ∩ c.coord ⁻¹' (c.domain ∩ c.param ⁻¹' W)
  param := c.param
  coord := c.coord
  isOpen_domain := c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_domain hW
  isOpen_source := (c.contDiffOn_coord.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (c.isOpen_source.inter hW)
    (c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_domain hW)
  contDiffOn_param := c.contDiffOn_param.mono inter_subset_left
  contDiffOn_coord := c.contDiffOn_coord.mono (inter_subset_left.trans inter_subset_left)
  param_mem x hx := ⟨(h _ hx.2).1 (c.param_mem x hx.1).1,
    ⟨(c.param_mem x hx.1).2, hx.2⟩, by simpa [c.coord_param x hx.1] using hx⟩
  coord_mem p hp := hp.2
  coord_param x hx := c.coord_param x hx.1
  param_coord p hp := c.param_coord p ⟨(h _ hp.2.1.2).2 hp.1, hp.2.1.1⟩

theorem mem_congr_source {W : Set V} (hW : IsOpen W) (h : ∀ q ∈ W, q ∈ S ↔ q ∈ T)
    (hp : p ∈ S ∩ c.source) (hpW : p ∈ W) : p ∈ (c.congr hW h).source :=
  ⟨⟨hp.2, hpW⟩, c.coord_mem p hp.2, by simpa [c.param_coord p hp] using hpW⟩

end SubmanifoldChart

/-- A set which is near each of its points equal to some submanifold is a submanifold. -/
theorem IsSubmanifold.of_local
    (h : ∀ p ∈ S, ∃ T, IsSubmanifold d T ∧ ∀ᶠ q in 𝓝 p, q ∈ S ↔ q ∈ T) : IsSubmanifold d S := by
  intro p hp
  obtain ⟨T, hT, hST⟩ := h p hp
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 hST
  obtain ⟨c, hc⟩ := hT p (hST.self_of_nhds.1 hp)
  exact ⟨c.congr hWo fun q hq ↦ (hW hq).symm,
    c.mem_congr_source hWo _ ⟨hST.self_of_nhds.1 hp, hc⟩ hpW⟩

/-- Two tangent frames at a point of a submanifold differ by an invertible change of frame. -/
theorem IsSubmanifold.exists_frameComb (hS : IsSubmanifold d S) {p : V} {v w : Fin d → V}
    (hv : IsTangentFrame S p v) (hw : IsTangentFrame S p w) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A.det ≠ 0 ∧ w = frameComb A v := by
  obtain ⟨c, hc⟩ := hS p hv.1
  have hA := c.det_coordMatrix_ne_zero ⟨hv.1, hc⟩ hv
  refine ⟨c.coordMatrix p w * (c.coordMatrix p v)⁻¹, ?_, ?_⟩
  · simp [Matrix.det_mul, Matrix.det_nonsing_inv, hA, c.det_coordMatrix_ne_zero ⟨hv.1, hc⟩ hw]
  · calc w = frameComb (c.coordMatrix p w) (c.frame p) :=
        (c.frameComb_coordMatrix ⟨hv.1, hc⟩ hw.2.2).symm
      _ = frameComb (c.coordMatrix p w * (c.coordMatrix p v)⁻¹ * c.coordMatrix p v) (c.frame p) :=
        by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hA), Matrix.mul_one]
      _ = frameComb (c.coordMatrix p w * (c.coordMatrix p v)⁻¹) v := by
        rw [frameComb_mul, c.frameComb_coordMatrix ⟨hv.1, hc⟩ hv.2.2]

variable {ε : Type*} [InvolutiveNeg ε]

/-- A `d`-dimensional submanifold of `V` with a sign in `ε` on each tangent frame. Each tangent
frame has exactly one sign; a change of frame of positive determinant keeps it and one of negative
determinant negates it, and it is constant on the nearby tangent frames. For `ε = ℤˣ` this is an
oriented submanifold, for a one-point `ε` it is a submanifold alone, and for `d = 0` it attaches a
sign to each point.



-/
@[ext]
structure SignedSubmanifold (ε : Type*) [InvolutiveNeg ε] (d : ℕ) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The underlying set. -/
  carrier : Set V
  /-- The relation between tangent frames and their signs. -/
  HasSign : V → (Fin d → V) → ε → Prop
  isSubmanifold : IsSubmanifold d carrier
  isTangentFrame : ∀ {p v a}, HasSign p v a → IsTangentFrame carrier p v
  existsUnique_hasSign : ∀ {p v}, IsTangentFrame carrier p v → ∃! a, HasSign p v a
  hasSign_of_det_pos : ∀ {p v a} {A : Matrix (Fin d) (Fin d) ℝ},
    HasSign p v a → 0 < A.det → HasSign p (frameComb A v) a
  hasSign_of_det_neg : ∀ {p v a} {A : Matrix (Fin d) (Fin d) ℝ},
    HasSign p v a → A.det < 0 → HasSign p (frameComb A v) (-a)
  eventually_hasSign : ∀ {p v a}, HasSign p v a →
    ∀ᶠ x in 𝓝[{x : V × (Fin d → V) | IsTangentFrame carrier x.1 x.2}] (p, v),
      HasSign x.1 x.2 a

namespace SignedSubmanifold

variable {M N P : SignedSubmanifold ε d V} {U U' : Set V} {p : V} {v : Fin d → V} {a b : ε}

theorem hasSign_unique (ha : M.HasSign p v a) (hb : M.HasSign p v b) : a = b :=
  (M.existsUnique_hasSign (M.isTangentFrame ha)).unique ha hb

/-- Two signed submanifolds agree on `U` if they have the same points in `U` and give the frames
at those points the same signs. -/
def AgreeOn (U : Set V) (M N : SignedSubmanifold ε d V) : Prop :=
  ∀ p ∈ U, (p ∈ M.carrier ↔ p ∈ N.carrier) ∧ ∀ v a, M.HasSign p v a ↔ N.HasSign p v a

theorem AgreeOn.refl (U : Set V) (M : SignedSubmanifold ε d V) : AgreeOn U M M :=
  fun _ _ ↦ ⟨Iff.rfl, fun _ _ ↦ Iff.rfl⟩

theorem AgreeOn.symm (h : AgreeOn U M N) : AgreeOn U N M :=
  fun p hp ↦ ⟨(h p hp).1.symm, fun v a ↦ ((h p hp).2 v a).symm⟩

theorem AgreeOn.trans (h : AgreeOn U M N) (h' : AgreeOn U N P) : AgreeOn U M P :=
  fun p hp ↦ ⟨(h p hp).1.trans (h' p hp).1, fun v a ↦ ((h p hp).2 v a).trans ((h' p hp).2 v a)⟩

theorem AgreeOn.mono (h : AgreeOn U M N) (hU : U' ⊆ U) : AgreeOn U' M N :=
  fun p hp ↦ h p (hU hp)

theorem eq_of_agreeOn_univ (h : AgreeOn univ M N) : M = N := by
  ext p
  · exact (h p trivial).1
  · exact (h _ trivial).2 _ _

/-- A set with a relation on frames which near each point agree with a signed submanifold is a
signed submanifold. -/
def ofLocal (S : Set V) (rel : V → (Fin d → V) → ε → Prop)
    (hrel : ∀ {p v a}, rel p v a → p ∈ S)
    (h : ∀ p ∈ S, ∃ M : SignedSubmanifold ε d V,
      ∀ᶠ q in 𝓝 p, (q ∈ S ↔ q ∈ M.carrier) ∧ ∀ v a, rel q v a ↔ M.HasSign q v a) :
    SignedSubmanifold ε d V where
  carrier := S
  HasSign := rel
  isSubmanifold := IsSubmanifold.of_local fun p hp ↦
    let ⟨M, hM⟩ := h p hp
    ⟨M.carrier, M.isSubmanifold, hM.mono fun _ h ↦ h.1⟩
  isTangentFrame {p v a} ha := by
    obtain ⟨M, hM⟩ := h p (hrel ha)
    exact (isTangentFrame_congr (hM.mono fun _ h ↦ h.1)).2
      (M.isTangentFrame ((hM.self_of_nhds.2 v a).1 ha))
  existsUnique_hasSign {p v} hv := by
    obtain ⟨M, hM⟩ := h p hv.1
    simp_rw [hM.self_of_nhds.2 v]
    exact M.existsUnique_hasSign ((isTangentFrame_congr (hM.mono fun _ h ↦ h.1)).1 hv)
  hasSign_of_det_pos {p v a A} ha hA := by
    obtain ⟨M, hM⟩ := h p (hrel ha)
    exact (hM.self_of_nhds.2 _ _).2 (M.hasSign_of_det_pos ((hM.self_of_nhds.2 v a).1 ha) hA)
  hasSign_of_det_neg {p v a A} ha hA := by
    obtain ⟨M, hM⟩ := h p (hrel ha)
    exact (hM.self_of_nhds.2 _ _).2 (M.hasSign_of_det_neg ((hM.self_of_nhds.2 v a).1 ha) hA)
  eventually_hasSign {p v a} ha := by
    obtain ⟨M, hM⟩ := h p (hrel ha)
    have hev := M.eventually_hasSign ((hM.self_of_nhds.2 v a).1 ha)
    rw [eventually_nhdsWithin_iff] at hev ⊢
    filter_upwards [hev, continuousAt_fst.eventually hM.eventually_nhds] with x hx hxM hxS
    exact (hxM.self_of_nhds.2 _ _).2
      (hx (by simpa only [mem_ofPred_eq, isTangentFrame_congr (hxM.mono fun _ h ↦ h.1)] using hxS))

/-- The union of two signed submanifolds that agree where the open sets `U` and `U'` overlap,
each cut down to its open set. -/
def glue (M N : SignedSubmanifold ε d V) (hU : IsOpen U) (hU' : IsOpen U')
    (hMN : AgreeOn (U ∩ U') M N) : SignedSubmanifold ε d V :=
  ofLocal (M.carrier ∩ U ∪ N.carrier ∩ U')
    (fun p v a ↦ p ∈ U ∧ M.HasSign p v a ∨ p ∈ U' ∧ N.HasSign p v a)
    (fun {p v a} h ↦ h.imp (fun h ↦ ⟨(M.isTangentFrame h.2).1, h.1⟩)
      (fun h ↦ ⟨(N.isTangentFrame h.2).1, h.1⟩))
    (by
      rintro p (⟨-, hp⟩ | ⟨-, hp⟩)
      · refine ⟨M, mem_of_superset (hU.mem_nhds hp) fun q hq ↦ ⟨?_, fun v a ↦ ?_⟩⟩
        · exact ⟨fun h ↦ h.elim And.left fun h ↦ (hMN q ⟨hq, h.2⟩).1.2 h.1,
            fun h ↦ Or.inl ⟨h, hq⟩⟩
        · exact ⟨fun h ↦ h.elim And.right fun h ↦ ((hMN q ⟨hq, h.1⟩).2 v a).2 h.2,
            fun h ↦ Or.inl ⟨hq, h⟩⟩
      · refine ⟨N, mem_of_superset (hU'.mem_nhds hp) fun q hq ↦ ⟨?_, fun v a ↦ ?_⟩⟩
        · exact ⟨fun h ↦ h.elim (fun h ↦ (hMN q ⟨h.2, hq⟩).1.1 h.1) And.left,
            fun h ↦ Or.inr ⟨h, hq⟩⟩
        · exact ⟨fun h ↦ h.elim (fun h ↦ ((hMN q ⟨h.1, hq⟩).2 v a).1 h.2) And.right,
            fun h ↦ Or.inr ⟨hq, h⟩⟩)

variable (G : Retractable V V')

theorem Retractable.hasFDerivAt {x : V} (hx : x ∈ G.source) :
    HasFDerivAt G.toFun (fderiv ℝ G.toFun x) x :=
  (((G.contDiffOn_toFun.differentiableOn (by simp)) x hx).differentiableAt
    (G.isOpen_source.mem_nhds hx)).hasFDerivAt

theorem Retractable.hasFDerivAt_inv {y : V'} (hy : y ∈ G.target) :
    HasFDerivAt G.invFun (fderiv ℝ G.invFun y) y :=
  (((G.contDiffOn_invFun.differentiableOn (by simp)) y hy).differentiableAt
    (G.isOpen_target.mem_nhds hy)).hasFDerivAt

theorem Retractable.fderiv_inv_fderiv {x : V} (hx : x ∈ G.source) (w : V) :
    fderiv ℝ G.invFun (G.toFun x) (fderiv ℝ G.toFun x w) = w := by
  have h := (G.hasFDerivAt_inv (G.map_source x hx)).comp x (G.hasFDerivAt hx)
  have h' : HasFDerivAt (G.invFun ∘ G.toFun) (ContinuousLinearMap.id ℝ V) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (eventuallyEq_of_mem (G.isOpen_source.mem_nhds hx) G.left_inv)
  exact DFunLike.congr_fun (h.unique h') w

theorem Retractable.mapsTo_span (hS : S ⊆ G.source) {x : V} (hx : x ∈ S) {w : V}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ S x)) :
    fderiv ℝ G.toFun x w ∈ Submodule.span ℝ (tangentConeAt ℝ (G.toFun '' S) (G.toFun x)) := by
  have h := (G.hasFDerivAt (hS hx)).hasFDerivWithinAt.mapsTo_tangent_cone (s := S)
  refine (Submodule.map_span_le (fderiv ℝ G.toFun x).toLinearMap _ _).2
    (fun z hz ↦ Submodule.subset_span (h hz)) ⟨w, hw, rfl⟩

theorem Retractable.mapsTo_span_inv (hS : S ⊆ G.source) {x : V} (hx : x ∈ S) {w : V'}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ (G.toFun '' S) (G.toFun x))) :
    fderiv ℝ G.invFun (G.toFun x) w ∈ Submodule.span ℝ (tangentConeAt ℝ S x) ∧
      fderiv ℝ G.toFun x (fderiv ℝ G.invFun (G.toFun x) w) = w := by
  have hinv := G.hasFDerivAt_inv (G.map_source x (hS hx))
  have hto := G.hasFDerivAt (hS hx)
  have h := hinv.hasFDerivWithinAt.mapsTo_tangent_cone (s := G.toFun '' S)
  have himg : G.invFun '' (G.toFun '' S) = S := by
    rw [← Set.image_comp]
    exact (image_congr fun y hy ↦ G.left_inv y (hS hy)).trans (image_id S)
  rw [himg, G.left_inv x (hS hx)] at h
  have hid : HasFDerivWithinAt (G.toFun ∘ G.invFun)
      (ContinuousLinearMap.id ℝ V') (G.toFun '' S) (G.toFun x) := by
    refine (hasFDerivWithinAt_id _ _).congr ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      simp [G.left_inv y (hS hy)]
    · simp [G.left_inv x (hS hx)]
  have hcomp : HasFDerivWithinAt (G.toFun ∘ G.invFun)
      ((fderiv ℝ G.toFun x).comp (fderiv ℝ G.invFun (G.toFun x))) (G.toFun '' S) (G.toFun x) :=
    (HasFDerivAt.comp _ (by rwa [G.left_inv x (hS hx)]) hinv).hasFDerivWithinAt
  refine ⟨(Submodule.map_span_le (fderiv ℝ G.invFun (G.toFun x)).toLinearMap _ _).2
    (fun z hz ↦ Submodule.subset_span (h hz)) ⟨w, hw, rfl⟩, ?_⟩
  induction hw using Submodule.span_induction with
  | mem z hz => exact hcomp.unique_on hid hz
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul r z _ hz => simp only [map_smul, hz]

theorem Retractable.isTangentFrame_iff (hS : S ⊆ G.source) {x : V} (hx : x ∈ S)
    {w : Fin d → V'} :
    IsTangentFrame (G.toFun '' S) (G.toFun x) w ↔
      IsTangentFrame S x (fderiv ℝ G.invFun (G.toFun x) ∘ w) ∧
        fderiv ℝ G.toFun x ∘ (fderiv ℝ G.invFun (G.toFun x) ∘ w) = w := by
  constructor
  · rintro ⟨-, hli, hw⟩
    have hinv := funext fun i ↦ (G.mapsTo_span_inv hS hx (hw i)).2
    refine ⟨⟨hx, ?_, fun i ↦ (G.mapsTo_span_inv hS hx (hw i)).1⟩, hinv⟩
    refine LinearIndependent.of_comp (fderiv ℝ G.toFun x).toLinearMap ?_
    have he : ⇑(fderiv ℝ G.toFun x).toLinearMap ∘ (fderiv ℝ G.invFun (G.toFun x) ∘ w) = w := hinv
    rw [he]
    exact hli
  · rintro ⟨⟨-, hli, hw⟩, hinv⟩
    refine ⟨mem_image_of_mem _ hx, LinearIndependent.of_comp
      (fderiv ℝ G.invFun (G.toFun x)).toLinearMap hli, fun i ↦ ?_⟩
    rw [← congrFun hinv i]
    exact G.mapsTo_span hS hx (hw i)

/-- The chart of the image given by a chart of a set. -/
noncomputable def Retractable.chart (hS : S ⊆ G.source) (c : SubmanifoldChart d S) :
    SubmanifoldChart d (G.toFun '' S) where
  domain := c.domain
  source := G.target ∩ G.invFun ⁻¹' c.source
  param := G.toFun ∘ c.param
  coord := c.coord ∘ G.invFun
  isOpen_domain := c.isOpen_domain
  isOpen_source := G.contDiffOn_invFun.continuousOn.isOpen_inter_preimage G.isOpen_target
    c.isOpen_source
  contDiffOn_param := G.contDiffOn_toFun.comp c.contDiffOn_param
    fun x hx ↦ hS (c.param_mem x hx).1
  contDiffOn_coord := c.contDiffOn_coord.comp (G.contDiffOn_invFun.mono inter_subset_left)
    fun _ hq ↦ hq.2
  param_mem x hx := by
    refine ⟨mem_image_of_mem _ (c.param_mem x hx).1, G.map_source _ (hS (c.param_mem x hx).1), ?_⟩
    simp [G.left_inv _ (hS (c.param_mem x hx).1), (c.param_mem x hx).2]
  coord_mem q hq := c.coord_mem _ hq.2
  coord_param x hx := by
    simp [G.left_inv _ (hS (c.param_mem x hx).1), c.coord_param x hx]
  param_coord := by
    rintro _ ⟨⟨p, hp, rfl⟩, -, hq⟩
    simp only [mem_preimage, G.left_inv p (hS hp)] at hq
    simp [G.left_inv p (hS hp), c.param_coord p ⟨hp, hq⟩]

/-- The image of a signed submanifold under a smooth map with a smooth left inverse: a frame has
the sign of the frame it comes from.

-/
def map (M : SignedSubmanifold ε d V) (hM : M.carrier ⊆ G.source) :
    SignedSubmanifold ε d V' where
  carrier := G.toFun '' M.carrier
  HasSign q w a := ∃ x ∈ M.carrier, q = G.toFun x ∧ IsTangentFrame (G.toFun '' M.carrier) q w ∧
    M.HasSign x (fderiv ℝ G.invFun q ∘ w) a
  isSubmanifold := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := M.isSubmanifold x hx
    exact ⟨G.chart hM c, G.map_source x (hM hx), by simpa [G.left_inv x (hM hx)] using hc⟩
  isTangentFrame := fun ⟨_, _, _, h, _⟩ ↦ h
  existsUnique_hasSign {q w} hw := by
    obtain ⟨x, hx, rfl⟩ := hw.1
    obtain ⟨a, ha, hu⟩ := M.existsUnique_hasSign ((G.isTangentFrame_iff hM hx).1 hw).1
    refine ⟨a, ⟨x, hx, rfl, hw, ha⟩, ?_⟩
    rintro b ⟨y, hy, hyx, -, hb⟩
    refine hu b ?_
    rwa [← G.left_inv x (hM hx), hyx, G.left_inv y (hM hy), ← hyx]
  hasSign_of_det_pos {q w a A} := by
    rintro ⟨x, hx, rfl, hw, ha⟩ hA
    have h := M.hasSign_of_det_pos ha hA
    have he : fderiv ℝ G.invFun (G.toFun x) ∘ frameComb A w =
        frameComb A (fderiv ℝ G.invFun (G.toFun x) ∘ w) :=
      map_frameComb (fderiv ℝ G.invFun (G.toFun x)).toLinearMap A w
    refine ⟨x, hx, rfl, (G.isTangentFrame_iff hM hx).2 ⟨?_, ?_⟩, ?_⟩
    · rw [he]; exact M.isTangentFrame h
    · rw [he]
      exact (map_frameComb (fderiv ℝ G.toFun x).toLinearMap A _).trans
        (congrArg (frameComb A) ((G.isTangentFrame_iff hM hx).1 hw).2)
    · rw [he]; exact h
  hasSign_of_det_neg {q w a A} := by
    rintro ⟨x, hx, rfl, hw, ha⟩ hA
    have h := M.hasSign_of_det_neg ha hA
    have he : fderiv ℝ G.invFun (G.toFun x) ∘ frameComb A w =
        frameComb A (fderiv ℝ G.invFun (G.toFun x) ∘ w) :=
      map_frameComb (fderiv ℝ G.invFun (G.toFun x)).toLinearMap A w
    refine ⟨x, hx, rfl, (G.isTangentFrame_iff hM hx).2 ⟨?_, ?_⟩, ?_⟩
    · rw [he]; exact M.isTangentFrame h
    · rw [he]
      exact (map_frameComb (fderiv ℝ G.toFun x).toLinearMap A _).trans
        (congrArg (frameComb A) ((G.isTangentFrame_iff hM hx).1 hw).2)
    · rw [he]; exact h
  eventually_hasSign {q w a} := by
    rintro ⟨x, hx, rfl, hw, ha⟩
    let Ψ : V' × (Fin d → V') → V × (Fin d → V) :=
      fun y ↦ (G.invFun y.1, fderiv ℝ G.invFun y.1 ∘ y.2)
    have hq := G.map_source x (hM hx)
    have hΨ : ContinuousAt Ψ (G.toFun x, w) := by
      have hs : G.target ×ˢ (univ : Set (Fin d → V')) ∈ 𝓝 (G.toFun x, w) :=
        (G.isOpen_target.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩
      refine ContinuousOn.continuousAt ?_ hs
      have hc : ContinuousOn (fun y : V' × (Fin d → V') ↦ fderiv ℝ G.invFun y.1)
          (G.target ×ˢ univ) :=
        (G.contDiffOn_invFun.continuousOn_fderiv_of_isOpen G.isOpen_target (by simp)).comp
          continuousOn_fst fun _ hy ↦ hy.1
      exact (G.contDiffOn_invFun.continuousOn.comp continuousOn_fst fun _ hy ↦ hy.1).prodMk
        (continuousOn_pi.2 fun i ↦ hc.clm_apply
          ((continuous_apply i).comp continuous_snd).continuousOn)
    have hev := eventually_nhdsWithin_iff.1 (M.eventually_hasSign ha)
    rw [show (x, fderiv ℝ G.invFun (G.toFun x) ∘ w) = Ψ (G.toFun x, w) by
      simp [Ψ, G.left_inv x (hM hx)]] at hev
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hΨ.eventually hev] with ⟨y, u⟩ hy hyu
    obtain ⟨z, hz, rfl⟩ := hyu.1
    simp only [Ψ, G.left_inv z (hM hz)] at hy
    exact ⟨z, hz, rfl, hyu, hy ((G.isTangentFrame_iff hM hz).1 hyu).1⟩

end SignedSubmanifold

end Canon
