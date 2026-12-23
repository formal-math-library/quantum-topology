import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.VectorBundle.Basic

/-!
# The orientation line bundle of a real vector bundle

* `Module.orientationLine V`: the orientation line of a real vector space `V`, the functions
  on the ordered bases of `V` that change by the sign of the determinant under a change of
  basis.
* `Bundle.IsRealVectorBundle F V`: the family `V` is locally trivial with linear charts, whose
  rank may vary from chart to chart.
* `Bundle.orientationLineBundle hV`: the orientation lines of the fibres of a real vector
  bundle, with the charts given by the frames of linear charts of `V`; the transition
  functions are signs of determinants, hence locally constant, and the degree is the rank.
-/

open Module Bundle Topology

noncomputable section

namespace Module.Basis

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]

/-- The right action of an invertible matrix on an ordered basis: the `j`-th vector of
`b.rightGL A` is `∑ i, A i j • b i`. -/
def rightGL (b : Basis ι R M) (A : GL ι R) : Basis ι R M :=
  b.map (Matrix.toLinearEquiv b A ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit))

theorem rightGL_apply (b : Basis ι R M) (A : GL ι R) (j : ι) :
    b.rightGL A j = ∑ i, (A : Matrix ι ι R) i j • b i := by
  simp [rightGL, Matrix.toLinearEquiv, Matrix.toLin_self]

theorem toMatrix_rightGL (b : Basis ι R M) (A : GL ι R) :
    b.toMatrix (b.rightGL A) = (A : Matrix ι ι R) := by
  ext i j
  simp [Basis.toMatrix_apply, rightGL_apply, Finset.sum_apply', Finsupp.single_apply]

theorem det_rightGL (b : Basis ι R M) (A : GL ι R) :
    b.det (b.rightGL A) = (A : Matrix ι ι R).det := by
  rw [Basis.det_apply, toMatrix_rightGL]

theorem exists_rightGL_eq (b b' : Basis ι R M) : ∃ A : GL ι R, b.rightGL A = b' := by
  refine ⟨⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b',
    b'.toMatrix_mul_toMatrix_flip b⟩, Basis.eq_of_apply_eq fun j => ?_⟩
  rw [rightGL_apply]
  exact b.sum_toMatrix_smul_self b' j

end Module.Basis

namespace Real

theorem sign_mul_sign (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [sign_of_neg hx, sign_of_neg hy, sign_of_pos (mul_pos_of_neg_of_neg hx hy)]
      norm_num
    · rw [mul_zero, sign_zero, mul_zero]
    · rw [sign_of_neg hx, sign_of_pos hy, sign_of_neg (mul_neg_of_neg_of_pos hx hy), mul_one]
  · rw [zero_mul, sign_zero, zero_mul]
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [sign_of_pos hx, sign_of_neg hy, sign_of_neg (mul_neg_of_pos_of_neg hx hy), one_mul]
    · rw [mul_zero, sign_zero, mul_zero]
    · rw [sign_of_pos hx, sign_of_pos hy, sign_of_pos (mul_pos hx hy), mul_one]

end Real

namespace Module

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

/-- The orientation line `o(V)` of a real vector space `V` of dimension `r`: the functions `f`
on the ordered bases of `V` with `f (b · A) = sign (det A) * f b` for every basis `b` and
every invertible `r × r` matrix `A`. When `V` is not finite-dimensional it has no basis indexed
by `Fin (finrank ℝ V)`, and the orientation line is zero. -/
def orientationLine : Submodule ℝ (Basis (Fin (finrank ℝ V)) ℝ V → ℝ) where
  carrier := {f | ∀ (b : Basis (Fin (finrank ℝ V)) ℝ V) (A : GL (Fin (finrank ℝ V)) ℝ),
    f (b.rightGL A) = Real.sign (A : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ).det * f b}
  add_mem' {f g} hf hg b A := by
    simp only [Pi.add_apply, hf b A, hg b A]
    ring
  zero_mem' b A := by simp
  smul_mem' c {f} hf b A := by
    simp only [Pi.smul_apply, smul_eq_mul, hf b A]
    ring

variable {V}

theorem mem_orientationLine_iff {f : Basis (Fin (finrank ℝ V)) ℝ V → ℝ} :
    f ∈ orientationLine V ↔
      ∀ b b' : Basis (Fin (finrank ℝ V)) ℝ V, f b' = Real.sign (b.det b') * f b := by
  constructor
  · intro hf b b'
    obtain ⟨A, rfl⟩ := b.exists_rightGL_eq b'
    rw [hf b A, Basis.det_rightGL]
  · intro hf b A
    rw [hf b (b.rightGL A), Basis.det_rightGL]

namespace orientationLine

theorem apply_eq (f : orientationLine V) (b b' : Basis (Fin (finrank ℝ V)) ℝ V) :
    f.1 b' = Real.sign (b.det b') * f.1 b :=
  mem_orientationLine_iff.1 f.2 b b'

/-- The element of the orientation line whose value at the basis `b` is `t`. -/
def ofValue (b : Basis (Fin (finrank ℝ V)) ℝ V) (t : ℝ) : orientationLine V :=
  ⟨fun b' => Real.sign (b.det b') * t, mem_orientationLine_iff.2 fun b₁ b₂ => by
    rw [← mul_assoc, ← Real.sign_mul_sign, mul_comm (b₁.det b₂), Basis.det_mul_det]⟩

theorem ofValue_apply (b b' : Basis (Fin (finrank ℝ V)) ℝ V) (t : ℝ) :
    (ofValue b t).1 b' = Real.sign (b.det b') * t :=
  rfl

theorem ofValue_apply_self (b : Basis (Fin (finrank ℝ V)) ℝ V) (t : ℝ) :
    (ofValue b t).1 b = t := by
  rw [ofValue_apply, Basis.det_self, Real.sign_one, one_mul]

theorem ofValue_apply_eq (b : Basis (Fin (finrank ℝ V)) ℝ V) (f : orientationLine V) :
    ofValue b (f.1 b) = f :=
  Subtype.ext (funext fun b' => (apply_eq f b b').symm)

/-- Evaluation at a basis identifies the orientation line with `ℝ`. -/
def evalEquiv (b : Basis (Fin (finrank ℝ V)) ℝ V) : orientationLine V ≃ₗ[ℝ] ℝ where
  toFun f := f.1 b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ofValue b
  left_inv := ofValue_apply_eq b
  right_inv := ofValue_apply_self b

theorem continuous_eval (b : Basis (Fin (finrank ℝ V)) ℝ V) :
    Continuous fun f : orientationLine V => f.1 b :=
  (continuous_apply b).comp continuous_subtype_val

theorem continuous_ofValue (b : Basis (Fin (finrank ℝ V)) ℝ V) : Continuous (ofValue b) :=
  continuous_induced_rng.2 (continuous_pi fun _ => continuous_const.mul continuous_id)

theorem finrank_eq_one [FiniteDimensional ℝ V] : finrank ℝ (orientationLine V) = 1 := by
  rw [(evalEquiv (Module.finBasis ℝ V)).finrank_eq, Module.finrank_self]

end orientationLine

end Module

namespace Bundle

variable {B : Type*} [TopologicalSpace B] (F : Type*) (V : B → Type*)
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]

/-- A local trivialisation of the family `V` with fibre `ℝⁿ` is a linear chart when it is
linear on the fibre over each point of its base set. -/
def IsLinearChart {n : ℕ} (e : Trivialization (Fin n → ℝ) (π F V)) : Prop :=
  ∀ x ∈ e.baseSet, IsLinearMap ℝ fun v : V x => (e ⟨x, v⟩).2

/-- The family `V` of real vector spaces, with the given topology on its total space, is a real
vector bundle: every point of the base has a linear chart around it. The rank `n` may depend
on the chart, so it is locally constant but need not be constant. -/
def IsRealVectorBundle : Prop :=
  ∀ x : B, ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π F V)),
    x ∈ e.baseSet ∧ IsLinearChart F V e

variable {F V}

namespace IsLinearChart

variable {n n' : ℕ} {e : Trivialization (Fin n → ℝ) (π F V)}
  {e' : Trivialization (Fin n' → ℝ) (π F V)}

/-- The linear isomorphism of the fibre over a point of the base set with `ℝⁿ` that a linear
chart gives. -/
def equivAt (he : IsLinearChart F V e) {x : B} (hx : x ∈ e.baseSet) : V x ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofBijective (he x hx).mk' <| by
    refine ⟨fun v w hvw => ?_, fun w => ?_⟩
    · have h : e ⟨x, v⟩ = e ⟨x, w⟩ :=
        Prod.ext ((e.coe_fst' (x := ⟨x, v⟩) hx).trans (e.coe_fst' (x := ⟨x, w⟩) hx).symm) hvw
      exact TotalSpace.mk_inj.1 (e.injOn (e.mem_source.2 hx) (e.mem_source.2 hx) h)
    · have h₁ := e.proj_symm_apply' (x := w) hx
      have h₂ := e.apply_symm_apply' (x := w) hx
      generalize e.toOpenPartialHomeomorph.symm (x, w) = p at h₁ h₂
      obtain ⟨y, v⟩ := p
      obtain rfl : y = x := h₁
      exact ⟨v, congrArg Prod.snd h₂⟩

theorem equivAt_apply (he : IsLinearChart F V e) {x : B} (hx : x ∈ e.baseSet) (v : V x) :
    he.equivAt hx v = (e ⟨x, v⟩).2 :=
  rfl

theorem mk_equivAt_symm (he : IsLinearChart F V e) {x : B} (hx : x ∈ e.baseSet)
    (w : Fin n → ℝ) :
    (⟨x, (he.equivAt hx).symm w⟩ : TotalSpace F V) = e.toOpenPartialHomeomorph.symm (x, w) := by
  have h : e ⟨x, (he.equivAt hx).symm w⟩ = (x, w) :=
    Prod.ext (e.coe_fst' hx) ((he.equivAt hx).apply_symm_apply w)
  rw [← h]
  exact (e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 hx)).symm

theorem finrank_eq (he : IsLinearChart F V e) {x : B} (hx : x ∈ e.baseSet) :
    finrank ℝ (V x) = n := by
  rw [(he.equivAt hx).finrank_eq, Module.finrank_fin_fun]

theorem finiteDimensional (he : IsLinearChart F V e) {x : B} (hx : x ∈ e.baseSet) :
    FiniteDimensional ℝ (V x) :=
  Module.Finite.equiv (he.equivAt hx).symm

/-- The frame of the fibre over a point of the base set that a linear chart gives: the basis
of `V x` in which the coordinates of a vector are those of the chart. -/
def frameAt (he : IsLinearChart F V e) {x : B} (hx : x ∈ e.baseSet) :
    Basis (Fin (finrank ℝ (V x))) ℝ (V x) :=
  (Basis.ofEquivFun (he.equivAt hx)).reindex (finCongr (he.finrank_eq hx).symm)

/-- The matrix of the change of coordinates between two linear charts of the same rank: its
`j`-th column holds the `e`-coordinates of the `j`-th frame vector of `e'`. -/
def changeMatrix (e e' : Trivialization (Fin n → ℝ) (π F V)) (x : B) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (e (e'.toOpenPartialHomeomorph.symm (x, Pi.single j 1))).2 i

omit [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] in
theorem continuousOn_changeMatrix (e e' : Trivialization (Fin n → ℝ) (π F V)) :
    ContinuousOn (changeMatrix e e') (e.baseSet ∩ e'.baseSet) := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  have h₁ : ContinuousOn (fun x => e'.toOpenPartialHomeomorph.symm (x, Pi.single j (1 : ℝ)))
      (e.baseSet ∩ e'.baseSet) :=
    e'.continuousOn_symm_prodMk_left.mono Set.inter_subset_right
  have h₂ : ContinuousOn (fun x => e (e'.toOpenPartialHomeomorph.symm (x, Pi.single j (1 : ℝ))))
      (e.baseSet ∩ e'.baseSet) :=
    e.toOpenPartialHomeomorph.continuousOn.comp h₁ fun x hx => e.mem_source.2 <| by
      show TotalSpace.proj (e'.toOpenPartialHomeomorph.symm (x, Pi.single j (1 : ℝ))) ∈ e.baseSet
      rw [e'.proj_symm_apply' hx.2]
      exact hx.1
  exact (continuous_apply i).comp_continuousOn (continuous_snd.comp_continuousOn h₂)

theorem det_frameAt (he : IsLinearChart F V e) {e' : Trivialization (Fin n → ℝ) (π F V)}
    (he' : IsLinearChart F V e') {x : B} (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) :
    (he.frameAt hx).det (he'.frameAt hx') = (changeMatrix e e' x).det := by
  have h : ⇑(he'.frameAt hx') ∘ finCongr (he.finrank_eq hx).symm =
      ⇑(Basis.ofEquivFun (he'.equivAt hx')) := by
    funext j
    simp [frameAt]
  rw [frameAt, Basis.det_reindex, h, Basis.det_apply]
  congr 1
  ext i j
  rw [Basis.toMatrix_apply, Basis.ofEquivFun_repr_apply, Basis.coe_ofEquivFun, equivAt_apply,
    mk_equivAt_symm, changeMatrix]

/-- The transition function between the charts of the orientation lines given by two linear
charts: on the overlap, the coordinate in the second chart of the element whose coordinate in
the first chart is `1` (and `0` off the overlap). -/
def transitionSign (he : IsLinearChart F V e) (he' : IsLinearChart F V e') (x : B) : ℝ :=
  open Classical in
  if h : x ∈ e.baseSet ∩ e'.baseSet then
    (orientationLine.ofValue (he.frameAt h.1) 1).1 (he'.frameAt h.2)
  else 0

/-- The transition function is the sign of the determinant of the change of frame. -/
theorem transitionSign_of_mem (he : IsLinearChart F V e) (he' : IsLinearChart F V e') {x : B}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) :
    transitionSign he he' x = Real.sign ((he.frameAt hx).det (he'.frameAt hx')) :=
  (dif_pos ⟨hx, hx'⟩).trans (by rw [orientationLine.ofValue_apply, mul_one])

theorem eventually_transitionSign_eq (he : IsLinearChart F V e) (he' : IsLinearChart F V e')
    {x : B} (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    ∀ᶠ y in 𝓝 x, transitionSign he he' y = transitionSign he he' x := by
  obtain rfl : n = n' := (he.finrank_eq hx.1).symm.trans (he'.finrank_eq hx.2)
  have hopen : IsOpen (e.baseSet ∩ e'.baseSet) := e.open_baseSet.inter e'.open_baseSet
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet ∩ e'.baseSet := hopen.mem_nhds hx
  have hcont : ContinuousAt (fun y => (changeMatrix e e' y).det) x :=
    (continuous_id.matrix_det.comp_continuousOn (continuousOn_changeMatrix e e')).continuousAt
      (hopen.mem_nhds hx)
  have hne : (changeMatrix e e' x).det ≠ 0 := by
    rw [← det_frameAt he he' hx.1 hx.2]
    exact ((he.frameAt hx.1).isUnit_det _).ne_zero
  rcases hne.lt_or_gt with h | h
  · filter_upwards [hmem, hcont.eventually (gt_mem_nhds h)] with y hy hy'
    rw [transitionSign_of_mem he he' hy.1 hy.2, transitionSign_of_mem he he' hx.1 hx.2,
      det_frameAt, det_frameAt, Real.sign_of_neg h, Real.sign_of_neg hy']
  · filter_upwards [hmem, hcont.eventually (lt_mem_nhds h)] with y hy hy'
    rw [transitionSign_of_mem he he' hy.1 hy.2, transitionSign_of_mem he he' hx.1 hx.2,
      det_frameAt, det_frameAt, Real.sign_of_pos h, Real.sign_of_pos hy']

theorem continuousOn_transitionSign (he : IsLinearChart F V e) (he' : IsLinearChart F V e') :
    ContinuousOn (transitionSign he he') (e.baseSet ∩ e'.baseSet) := fun _ hx =>
  (continuousAt_const.congr ((eventually_transitionSign_eq he he' hx).mono
    fun _ hy => hy.symm)).continuousWithinAt

open Classical in
/-- The chart of the family of orientation lines that a linear chart `e` of `V` gives: over
the base set of `e`, an element `f` of `o(V x)` has the coordinate `f b`, for `b` the frame of
`e` at `x`. -/
def orientationChart (he : IsLinearChart F V e) :
    Pretrivialization ℝ (π ℝ fun x : B => orientationLine (V x)) where
  toFun p := (p.1, if h : p.1 ∈ e.baseSet then p.2.1 (he.frameAt h) else 0)
  invFun p := ⟨p.1, if h : p.1 ∈ e.baseSet then orientationLine.ofValue (he.frameAt h) p.2
    else 0⟩
  source := π ℝ (fun x : B => orientationLine (V x)) ⁻¹' e.baseSet
  target := e.baseSet ×ˢ Set.univ
  map_source' _ h := ⟨h, Set.mem_univ _⟩
  map_target' _ h := h.1
  left_inv' := fun ⟨x, f⟩ h => by
    have hx : x ∈ e.baseSet := h
    simp only [dif_pos hx, orientationLine.ofValue_apply_eq]
  right_inv' := fun ⟨x, t⟩ h => by
    simp only [dif_pos h.1, orientationLine.ofValue_apply_self]
  open_target := e.open_baseSet.prod isOpen_univ
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem orientationChart_apply (he : IsLinearChart F V e) {x : B} (hx : x ∈ e.baseSet)
    (f : orientationLine (V x)) :
    he.orientationChart ⟨x, f⟩ = (x, f.1 (he.frameAt hx)) :=
  Prod.ext rfl (dif_pos hx)

theorem orientationChart_symm_apply (he : IsLinearChart F V e) {x : B} (hx : x ∈ e.baseSet)
    (t : ℝ) :
    he.orientationChart.toPartialEquiv.symm (x, t) =
      ⟨x, orientationLine.ofValue (he.frameAt hx) t⟩ :=
  congrArg (TotalSpace.mk x) (dif_pos hx)

theorem orientationChart_isLinear (he : IsLinearChart F V e) :
    he.orientationChart.IsLinear ℝ :=
  ⟨fun x (hx : x ∈ e.baseSet) => ⟨fun f g => by
      rw [orientationChart_apply he hx, orientationChart_apply he hx,
        orientationChart_apply he hx]
      rfl, fun c f => by
      rw [orientationChart_apply he hx, orientationChart_apply he hx]
      rfl⟩⟩

/-- On the overlap of two linear charts, the two coordinates of an element of the orientation
line differ by the transition sign. -/
theorem orientationChart_eq_transitionSign_mul (he : IsLinearChart F V e)
    (he' : IsLinearChart F V e') {x : B} (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet)
    (f : orientationLine (V x)) :
    (he'.orientationChart ⟨x, f⟩).2 = transitionSign he he' x * (he.orientationChart ⟨x, f⟩).2 := by
  rw [orientationChart_apply he hx, orientationChart_apply he' hx',
    transitionSign_of_mem he he' hx hx']
  exact orientationLine.apply_eq f _ _

end IsLinearChart

variable (F V)

/-- The charts of the family of orientation lines of the fibres of `V`: one for each linear
chart of `V`. -/
def orientationAtlas : Set (Pretrivialization ℝ (π ℝ fun x : B => orientationLine (V x))) :=
  {P | ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π F V)) (he : IsLinearChart F V e),
    P = he.orientationChart}

variable {F V}

theorem exists_coordChange_orientationAtlas
    {P : Pretrivialization ℝ (π ℝ fun x : B => orientationLine (V x))}
    (hP : P ∈ orientationAtlas F V)
    {P' : Pretrivialization ℝ (π ℝ fun x : B => orientationLine (V x))}
    (hP' : P' ∈ orientationAtlas F V) :
    ∃ f : B → ℝ →L[ℝ] ℝ, ContinuousOn f (P.baseSet ∩ P'.baseSet) ∧
      ∀ x ∈ P.baseSet ∩ P'.baseSet, ∀ t : ℝ, f x t = (P' ⟨x, P.symm x t⟩).2 := by
  obtain ⟨n, e, he, rfl⟩ := hP
  obtain ⟨n', e', he', rfl⟩ := hP'
  refine ⟨fun x => IsLinearChart.transitionSign he he' x • ContinuousLinearMap.id ℝ ℝ,
    (IsLinearChart.continuousOn_transitionSign he he').smul continuousOn_const, fun x hx t => ?_⟩
  have hx₁ : x ∈ e.baseSet := hx.1
  have hx₂ : x ∈ e'.baseSet := hx.2
  rw [Pretrivialization.mk_symm _ hx.1, IsLinearChart.orientationChart_symm_apply he hx₁,
    IsLinearChart.orientationChart_apply he' hx₂]
  show IsLinearChart.transitionSign he he' x * t =
    (orientationLine.ofValue (he.frameAt hx₁) t).1 (he'.frameAt hx₂)
  rw [IsLinearChart.transitionSign_of_mem he he' hx₁ hx₂, orientationLine.ofValue_apply]

theorem flat_orientationAtlas
    {P : Pretrivialization ℝ (π ℝ fun x : B => orientationLine (V x))}
    (hP : P ∈ orientationAtlas F V)
    {P' : Pretrivialization ℝ (π ℝ fun x : B => orientationLine (V x))}
    (hP' : P' ∈ orientationAtlas F V) {x : B} (hx : x ∈ P.baseSet ∩ P'.baseSet) :
    ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ∀ f : orientationLine (V y), (P' ⟨y, f⟩).2 = c * (P ⟨y, f⟩).2 := by
  obtain ⟨n, e, he, rfl⟩ := hP
  obtain ⟨n', e', he', rfl⟩ := hP'
  refine ⟨IsLinearChart.transitionSign he he' x, ?_⟩
  have hopen : IsOpen (e.baseSet ∩ e'.baseSet) := e.open_baseSet.inter e'.open_baseSet
  filter_upwards [hopen.mem_nhds hx, IsLinearChart.eventually_transitionSign_eq he he' hx]
    with y hy hy' f
  rw [← hy']
  exact IsLinearChart.orientationChart_eq_transitionSign_mul he he' hy.1 hy.2 f

namespace IsRealVectorBundle

/-- The rank of a real vector bundle is locally constant. -/
theorem isLocallyConstant_finrank (hV : IsRealVectorBundle F V) :
    IsLocallyConstant fun x : B => (finrank ℝ (V x) : ℤ) :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => by
    obtain ⟨n, e, hx, he⟩ := hV x
    exact ⟨e.baseSet, e.open_baseSet, hx, fun y hy => by rw [he.finrank_eq hy, he.finrank_eq hx]⟩

/-- The fibres of a real vector bundle are finite-dimensional. -/
theorem finiteDimensional (hV : IsRealVectorBundle F V) (x : B) : FiniteDimensional ℝ (V x) := by
  obtain ⟨n, e, hx, he⟩ := hV x
  exact he.finiteDimensional hx

/-- Around every point of the base there is a chart of the orientation lines, and it induces
the topology of the orientation line of the fibre over the point. -/
theorem exists_orientationChart (hV : IsRealVectorBundle F V) (x : B) :
    ∃ P ∈ orientationAtlas F V, x ∈ P.baseSet ∧
      IsInducing (P ∘ TotalSpace.mk (F := ℝ) (E := fun x : B => orientationLine (V x)) x) := by
  obtain ⟨n, e, hx, he⟩ := hV x
  refine ⟨he.orientationChart, ⟨n, e, he, rfl⟩, hx, ?_⟩
  have hfun : Prod.snd ∘ (he.orientationChart ∘
      TotalSpace.mk (F := ℝ) (E := fun x : B => orientationLine (V x)) x) =
        fun f : orientationLine (V x) => f.1 (he.frameAt hx) :=
    funext fun f => congrArg Prod.snd (IsLinearChart.orientationChart_apply he hx f)
  have hev := orientationLine.continuous_eval (he.frameAt hx)
  refine IsInducing.of_comp (g := Prod.snd) ?_ continuous_snd ?_
  · exact continuous_const.prodMk ((congrArg Continuous hfun).mpr hev)
  · rw [hfun]
    exact (Function.LeftInverse.isEmbedding (orientationLine.ofValue_apply_eq (he.frameAt hx))
      (orientationLine.continuous_ofValue _) hev).isInducing

end IsRealVectorBundle

section VectorBundle

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : B → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V]

variable {F V} in
/-- A trivialisation of the atlas of a vector bundle in Mathlib's sense, followed by the
coordinates of the model fibre in a basis, is a linear chart. -/
theorem isLinearChart_transFiberHomeomorph (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] :
    IsLinearChart F V (e.transFiberHomeomorph
      (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv.toHomeomorph) :=
  fun _ hy => ((Module.finBasis ℝ F).equivFun.toLinearMap.comp ((e.linear ℝ hy).mk' _)).isLinear

/-- A vector bundle in Mathlib's sense whose model fibre is a finite-dimensional real normed
space is a real vector bundle. -/
theorem isRealVectorBundle_of_vectorBundle : IsRealVectorBundle F V :=
  fun x => ⟨finrank ℝ F, _, mem_baseSet_trivializationAt F V x,
    isLinearChart_transFiberHomeomorph (trivializationAt F V x)⟩

end VectorBundle

/-- A prebundle of real lines is flat when any two charts of its atlas differ, near each point
of their overlap, by a constant factor: the transition functions are locally constant. -/
def IsFlatLinePrebundle {L : B → Type*} [∀ x, AddCommGroup (L x)] [∀ x, Module ℝ (L x)]
    [∀ x, TopologicalSpace (L x)] (a : VectorPrebundle ℝ ℝ L) : Prop :=
  ∀ e ∈ a.pretrivializationAtlas, ∀ e' ∈ a.pretrivializationAtlas,
    ∀ x ∈ e.baseSet ∩ e'.baseSet, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ∀ v : L y,
      (e' ⟨y, v⟩).2 = c * (e ⟨y, v⟩).2

/-- The prebundle of the orientation lines of the fibres of a real vector bundle `V`: its
atlas consists of the charts given by the linear charts of `V`, and it gives the total space
of the orientation lines its topology. -/
def orientationPrebundle (hV : IsRealVectorBundle F V) :
    VectorPrebundle ℝ ℝ fun x : B => orientationLine (V x) where
  pretrivializationAtlas := orientationAtlas F V
  pretrivialization_linear' := by
    rintro _ ⟨n, e, he, rfl⟩
    exact he.orientationChart_isLinear
  pretrivializationAt x := (hV.exists_orientationChart x).choose
  mem_base_pretrivializationAt x := (hV.exists_orientationChart x).choose_spec.2.1
  pretrivialization_mem_atlas x := (hV.exists_orientationChart x).choose_spec.1
  exists_coordChange _ hP _ hP' := exists_coordChange_orientationAtlas hP hP'
  totalSpaceMk_isInducing x := (hV.exists_orientationChart x).choose_spec.2.2

/-- The orientation line bundle `o(V) → B` of a real vector bundle `V → B`: the flat
`ℤ`-graded real line bundle whose fibre over `x` is the orientation line `o(V x)`, placed in
degree the rank of `V` at `x`. It is given as the flat prebundle of the orientation lines,
in which a linear chart of `V` gives the chart `f ↦ f (frame at x)`, together with the
locally constant degree.

See more: fht-consistent-orientation-moduli p.7
Convention: `F` only labels Mathlib's total space `TotalSpace F V`; the model fibre of a linear chart is `ℝⁿ`, with `n` depending on the chart, so the rank is locally constant and need not be constant. -/
def orientationLineBundle (hV : IsRealVectorBundle F V) :
    {a : VectorPrebundle ℝ ℝ fun x : B => orientationLine (V x) // IsFlatLinePrebundle a} ×
      LocallyConstant B ℤ :=
  (⟨orientationPrebundle hV, fun _ hP _ hP' _ hx => flat_orientationAtlas hP hP' hx⟩,
    ⟨fun x => finrank ℝ (V x), hV.isLocallyConstant_finrank⟩)

end Bundle
