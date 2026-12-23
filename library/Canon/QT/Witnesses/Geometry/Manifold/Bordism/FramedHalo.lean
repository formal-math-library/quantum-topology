import Canon.Geometry.Manifold.Bordism.FramedHalo.Sanity

open Set Topology Manifold CategoryTheory Module TopologicalSpace
open scoped ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.Bordism.FramedHalo

open SmoothManifoldCat SmoothManifoldCat.CoorientedHalation FramedHaloedBordism
  FramedHaloedBordism.PointInterval FramedHaloedBordism.EmptyBordism

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

namespace EmptyBordism

/-- The empty vertical germ of the empty haloed `0`-manifold. -/
def emptyVerticalGerm (Y : SmoothManifoldCat) (f : emptyObj.X.M × unitInterval → Y.M)
    (R : Set Y.M) (s : ℝ) : emptyObj.VerticalGerm Y f R s where
  nbhd := ⊤
  mem_nbhd a := isEmptyElim a
  toEmb := ⟨fun (p : (⊤ : Opens (emptyObj.X.M × (ℝ × ℝ)))) => isEmptyElim p.1.1,
    @isSmoothEmbedding_of_isEmpty _ _
      ⟨fun (p : (⊤ : Opens (emptyObj.X.M × (ℝ × ℝ)))) => isEmptyElim p.1.1⟩ _,
    fun _ ⟨p, _⟩ => isEmptyElim p.1.1⟩
  apply_zero a := isEmptyElim a
  mem a := isEmptyElim a

/-- The empty haloed 2-bordism from the empty haloed 1-bordism to itself, untwisted: the
degenerate witness of `TwoBordism`. -/
def emptyTwoBordism : emptyBord.TwoBordism emptyBord (HaloedObject.HaloDiffeo.refl emptyObj)
    (HaloedObject.HaloDiffeo.refl emptyObj) where
  S := emptyCat 2
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstanceAs (CompactSpace Empty)
  halo := emptyHalation (emptyCat 2) 2
  gV := isEmptyElim
  gW := isEmptyElim
  fA p := isEmptyElim p.1
  fB p := isEmptyElim p.1
  isEmbedding := ⟨isSmoothClosedEmbedding_of_isEmpty _, isSmoothClosedEmbedding_of_isEmpty _,
    @isSmoothClosedEmbedding_of_isEmpty ⟨_, _, _, emptyObj.X.M × unitInterval⟩ _
      ⟨fun p => isEmptyElim p.1⟩ _,
    @isSmoothClosedEmbedding_of_isEmpty ⟨_, _, _, emptyObj.X.M × unitInterval⟩ _
      ⟨fun p => isEmptyElim p.1⟩ _⟩
  disjoint := ⟨Set.disjoint_left.2 fun _ ⟨x, _⟩ => isEmptyElim x,
    Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.1⟩
  union_eq := by ext x; exact isEmptyElim x
  inter_eq := by ext x; exact isEmptyElim x
  corner := ⟨fun a => isEmptyElim a, fun b => isEmptyElim b⟩
  germV := emptyGerm _ _ _
  germV_normal x := isEmptyElim x
  germW := emptyGerm _ _ _
  germW_normal x := isEmptyElim x
  germA := emptyVerticalGerm _ _ _ _
  germB := emptyVerticalGerm _ _ _ _
  germ_corner_A := ⟨emptyGerm _ _ _, ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩,
    ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩⟩
  germ_corner_B := ⟨emptyGerm _ _ _, ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩,
    ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩⟩

end EmptyBordism

open EmptyBordism

/-- The interval `[0, 1] ⊆ ℝ ⊆ ℝ²` with its 2-halo, the top halation `X̂₂` (the germ of
`ℝ²` at the interval) framed by the standard frame `(e₁, e₂)` (Pstrągowski, Definition 5.3 and
Fig. 10). -/
def intervalFramedHalo : intervalCat.FramedHalo :=
  ⟨intervalTwoHalo, stdFraming intervalTopEmb⟩

/-- The vertical scaling `(x, y) ↦ (x, s y)` of `ℝ²`, `s ≠ 0`, read on `ℝ² × E₀`. -/
def vScale (s : ℝ) (hs : s ≠ 0) : ((ℝ × ℝ) × E₀) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀).trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ s hs).toContinuousLinearEquiv)

theorem vScale_apply (s : ℝ) (hs : s ≠ 0) (p : ℝ × ℝ) (z : E₀) :
    vScale s hs (p, z) = (p.1, s * p.2) := rfl

/-- Vertical scalings by `s` and then by `t`, `t s = 1`, compose to the identity. -/
theorem vScale_comp (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (hst : t * s = 1) (p : ℝ × ℝ) :
    vScale t ht (vScale s hs (p, 0) + 0, 0) + 0 = p := by
  rw [add_zero, add_zero, vScale_apply, vScale_apply]
  refine Prod.ext rfl ?_
  show t * (s * p.2) = p.2
  rw [← mul_assoc, hst, one_mul]

/-- The germ of the vertical scaling by `s` of the interval's top halation `ℝ²`. -/
def vScaleGerm (s : ℝ) (hs : s ≠ 0) :
    intervalHalo.top.Germ intervalHalo.top.Y intervalHalo.top.emb.toFun :=
  ⟨topNbhd intervalTopEmb, affineGerm (vScale s hs) 0, fun z => by
    change vScale s hs ((((z : ℝ), (0 : ℝ)) : ℝ × ℝ), 0) + 0 = ((z : ℝ), 0)
    rw [vScale_apply, mul_zero, add_zero]⟩

/-- The vertical scaling `(x, y) ↦ (x, 2y)` of the top halation `[0, 1] ⊆ ℝ²` of the interval,
with its inverse `(x, y) ↦ (x, y / 2)`. This is an isomorphism of halations as pro-surfaces
other than the identity (Pstrągowski p. 56). -/
def intervalTopIso : ProSurfaceIso intervalHalo.top intervalHalo.top where
  toGerm := vScaleGerm 2 two_ne_zero
  invGerm := vScaleGerm 2⁻¹ (inv_ne_zero two_ne_zero)
  inv_comp := ⟨univ, Filter.univ_mem, fun y _ _ _ _ =>
    vScale_comp 2 2⁻¹ two_ne_zero _ (inv_mul_cancel₀ two_ne_zero) y⟩
  comp_inv := ⟨univ, Filter.univ_mem, fun y _ _ _ _ =>
    vScale_comp 2⁻¹ 2 _ two_ne_zero (mul_inv_cancel₀ two_ne_zero) y⟩

/-- The frame `(1 + t) (e₁, e₂)` of `ℝ²`, `t ∈ [0, 1]`. -/
def scaleBasis (t : unitInterval) : Basis (Fin 2) ℝ (ℝ × ℝ) :=
  (Basis.finTwoProd ℝ).isUnitSMul (w := fun _ => 1 + (t : ℝ)) fun _ =>
    (ne_of_gt (by linarith [t.2.1])).isUnit

/-- `scaleBasis t` is `(1 + t) e_i`. -/
theorem scaleBasis_apply (t : unitInterval) (i : Fin 2) :
    scaleBasis t i = (1 + (t : ℝ)) • Basis.finTwoProd ℝ i :=
  Basis.isUnitSMul_apply _ _

/-- The scaling isotopy `t ↦ (1 + t) (e₁, e₂)` of framings of the neighbourhood pro-surface
`[0, 1] ⊆ ℝ²`. This is the top halation of the interval, whose transition maps are the
inclusions of neighbourhoods. The isotopy runs through the stage `ℝ²`, from the standard framing
to `(2e₁, 2e₂)` (Pstrągowski, Definition 5.2: a path in `colim Fr(Xᵢ)`). -/
def scaleIsotopy : ProManifold.TwoFraming.Isotopy (X := intervalTopEmb.nbhd)
    (stdFraming intervalTopEmb) (Quot.mk _ ⟨topNbhd intervalTopEmb, planeFrameOf (scaleBasis 1) ⊤⟩)
    where
  stage := topNbhd intervalTopEmb
  toFun t := planeFrameOf (scaleBasis t) ⊤
  continuous_toFun i := continuous_vecFamily_opens ⊤ (fun p : unitInterval × (⊤ : Opens (ℝ × ℝ)) =>
      p.2) (fun p => scaleBasis p.1 i) continuous_snd (by
    simp only [scaleBasis_apply]
    exact (continuous_const.add (continuous_subtype_val.comp continuous_fst)).smul continuous_const)
  mk_zero := by
    congr 2
    ext i x : 3
    simp only [planeFrameOf, planeFrame, scaleBasis_apply, Set.Icc.coe_zero, add_zero, one_smul]
    rfl
  mk_one := rfl

/-- The empty framed 1-bordism (degenerate). -/
def emptyFramedBord : FramedHaloedBordism emptyFramedObj emptyFramedObj where
  toHaloedBordism := emptyBord
  framing := emptyNbhdFraming _
  framing_in := ⟨univ, Filter.univ_mem, _, _, _, _, rfl, rfl, fun _ _ h₁ => h₁.elim⟩
  framing_out := ⟨univ, Filter.univ_mem, _, _, _, _, rfl, rfl, fun _ _ h₁ => h₁.elim⟩

instance : IsEmpty emptyTwoBordism.S.M := inferInstanceAs (IsEmpty Empty)

/-- Degenerate: the framing of the empty 2-bordism from the empty framed 1-bordism to itself. -/
def emptyTwoFraming :
    FramedHaloedBordism.TwoFraming emptyFramedBord emptyFramedBord emptyTwoBordism where
  framing := emptyNbhdFraming _
  eq_src := ⟨_, _, _, _, rfl, rfl, fun _ ⟨x, _⟩ => Empty.elim x⟩
  eq_tgt := ⟨_, _, _, _, rfl, rfl, fun _ ⟨x, _⟩ => Empty.elim x⟩
  constA a := Empty.elim a
  constB b := Empty.elim b
  eq_const := ⟨_, _, rfl, fun a => Empty.elim a, fun b => Empty.elim b⟩

/-- Degenerate: the constant isotopy of the framing of the empty 2-bordism. -/
def emptyTwoFramingIsotopy : emptyTwoFraming.Isotopy emptyTwoFraming where
  stage := emptyIndex _
  toFun _ := emptyStageFraming _
  continuous_toFun _ := continuous_def.2 fun s _ => by
    rw [eq_empty_of_forall_notMem (s := _ ⁻¹' s) fun p _ => p.2.2.elim]; exact isOpen_empty
  mk_zero := rfl
  mk_one := rfl
  rel_boundary _ := ⟨emptyTwoFraming, rfl⟩

end QT.Witnesses.Geometry.Manifold.Bordism.FramedHalo
