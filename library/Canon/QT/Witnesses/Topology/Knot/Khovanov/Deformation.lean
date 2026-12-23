import Canon.Topology.Knot.Khovanov.Deformation
import Canon.Topology.Knot.Khovanov.Deformation.Sanity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set Real
open CategoryTheory Limits
open scoped TensorProduct

namespace QT.Witnesses.Topology.Knot.Khovanov.Deformation

noncomputable section

open _root_.Khovanov
open _root_.Khovanov.PlaneDiagram

section ZeroDifferential

variable {K : PlaneDiagram} (W : K.CubeOfResolutions) (q : ℤ)

/-- The quotient `F_p C̄^s_j / F_{p+1} C̄^s_j` of successive steps in the filtration by powers
of `c`. -/
abbrev gradedPiece (a m : ℤ) : Type :=
  W.cFiltration q a m ⧸ (W.cFiltration q (a + 1) m).comap (W.cFiltration q a m).subtype

/-- The `r`-th page, with `E_r^{p,q} = F_p C̄^{p+q}_j / F_{p+1}` in bidegree `(p, q)` and all
differentials zero. -/
def pageComplex (k : ℤ) :
    HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.up' ((k, 1 - k) : ℤ × ℤ)) where
  X x := ModuleCat.of ℤ (gradedPiece W q x.1 (x.1 + x.2))
  d _ _ := 0

/-- The pages `pageComplex` assembled into a spectral sequence: since their differentials vanish,
each page is its own homology, hence the next page. -/
def spectralSequence :
    CohomologicalSpectralSequence (ModuleCat.{0} ℤ) 1 where
  page k _ := pageComplex W q k
  iso k _ x _ _ := ((pageComplex W q k).isoHomologyπ _ x rfl rfl).symm ≪≫
    (pageComplex W q k).iCyclesIso x _ rfl rfl

variable (hvan : ∀ m n, W.shiftedCubeComplex.d m n = 0)
include hvan

lemma deformationCycles_eq (k a m : ℤ) :
    W.deformationCycles q k a m = W.cFiltration q a m := by
  refine le_antisymm inf_le_left ?_
  intro x hx
  refine Submodule.mem_inf.2 ⟨hx, (Submodule.mem_iInf _).2 fun n => ?_⟩
  refine Submodule.mem_comap.2 ?_
  change (W.shiftedCubeComplex.d m n).hom x ∈ _
  rw [hvan]
  exact zero_mem _

lemma deformationBoundaries_eq (k a m : ℤ) :
    W.deformationBoundaries q k a m = W.cFiltration q (a + 1) m := by
  rw [CubeOfResolutions.deformationBoundaries]
  rw [deformationCycles_eq W q hvan, deformationCycles_eq W q hvan]
  refine sup_eq_left.2 ?_
  rintro _ ⟨x, -, rfl⟩
  change (W.shiftedCubeComplex.d (m - 1) m).hom x ∈ _
  rw [hvan]
  exact zero_mem _

/-- When the differential vanishes, `E_r^{p, s-p} = Z_r / B_r` is identified with
`F_p / F_{p+1}`. -/
def pageEquiv (k a m : ℤ) :
    W.deformationPage q k a m ≃ₗ[ℤ] gradedPiece W q a m :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq _ _ (deformationCycles_eq W q hvan k a m)) <| by
    ext ⟨x, hx⟩
    simp only [deformationBoundaries_eq W q hvan, Submodule.mem_comap, Submodule.mem_map,
      Submodule.subtype_apply]
    constructor
    · rintro ⟨⟨y, hy'⟩, hy, hyx⟩
      have hval : y = x := congrArg Subtype.val hyx
      exact hval ▸ hy
    · intro hmem
      exact ⟨⟨x, (deformationCycles_eq W q hvan k a m).symm ▸ hx⟩, hmem, rfl⟩

end ZeroDifferential

lemma hasDerivAt_angle (x : ℝ) : HasDerivAt (fun y => 2 * π * y) (2 * π) x := by
  have hlin := (hasDerivAt_id x).const_mul (2 * π)
  rw [mul_one] at hlin
  exact hlin

lemma angle_add_one (x : ℝ) : 2 * π * (x + 1) = 2 * π * x + 2 * π := by
  ring

lemma exists_int_of_sin_cos {x y : ℝ} (hsin : sin (2 * π * x) = sin (2 * π * y))
    (hcos : cos (2 * π * x) = cos (2 * π * y)) : ∃ m : ℤ, y = x + m := by
  have hcircle : Circle.exp (2 * π * x) = Circle.exp (2 * π * y) := by
    ext : 1
    refine Complex.ext ?_ ?_ <;>
      simp only [hsin, hcos, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hcircle
  have hscaled : (2 * π) * x = (2 * π) * (y + n) := by linear_combination hn
  have hxy : x = y + n := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) hscaled
  refine ⟨-n, ?_⟩
  rw [Int.cast_neg]
  linarith

/-- The unit circle in the plane at height zero, parametrised by `t ↦ ((cos 2πt, sin 2πt), 0)`. -/
noncomputable def roundFun (x : ℝ) : (ℝ × ℝ) × ℝ :=
  ((cos (2 * π * x), sin (2 * π * x)), 0)

lemma round_velocity (x : ℝ) : deriv (fun y => (roundFun y).1) x =
    (-sin (2 * π * x) * (2 * π), cos (2 * π * x) * (2 * π)) := by
  have hfst := (hasDerivAt_angle x).cos
  have hsnd := (hasDerivAt_angle x).sin
  exact (hfst.prodMk hsnd).deriv

lemma round_proj_eq {x y : ℝ} (hxy : (roundFun x).1 = (roundFun y).1) :
    roundFun x = roundFun y :=
  Prod.ext hxy rfl

/-- The diagram of the round unknot: a single component that never crosses itself. -/
noncomputable def roundUnknot :
    PlaneDiagram where
  n := 1
  toFun _ := roundFun
  smooth _ := by
    unfold roundFun
    fun_prop
  periodic _ x := by
    simp only [roundFun, angle_add_one, sin_add_two_pi, cos_add_two_pi]
  eq _ _ _ _ hxy := ⟨Subsingleton.elim _ _, exists_int_of_sin_cos (congrArg (·.1.2) hxy)
    (congrArg (·.1.1) hxy)⟩
  deriv_ne_zero _ x := by
    show deriv (fun y => (roundFun y).1) x ≠ 0
    rw [round_velocity]
    intro hzero
    have htwo : (2 * π) ≠ 0 := by positivity
    have hfst : -sin (2 * π * x) * (2 * π) = 0 := (Prod.ext_iff.1 hzero).1
    have hsnd : cos (2 * π * x) * (2 * π) = 0 := (Prod.ext_iff.1 hzero).2
    have hsin : sin (2 * π * x) = 0 := neg_eq_zero.1 ((mul_eq_zero.1 hfst).resolve_right htwo)
    have hcos : cos (2 * π * x) = 0 := (mul_eq_zero.1 hsnd).resolve_right htwo
    have hpyth := sin_sq_add_cos_sq (2 * π * x)
    rw [hsin, hcos] at hpyth
    norm_num at hpyth
  no_triple _ _ _ _ _ _ hxy _ := Or.inl (round_proj_eq hxy)
  transverse _ _ _ _ hxy hdiff := False.elim (hdiff (round_proj_eq hxy))
  finite := Set.finite_empty.subset fun _ ⟨_, _, _, _, hx, hy, hdiff⟩ =>
    hdiff (round_proj_eq (hx.trans hy.symm))

lemma roundUnknot_crossings : roundUnknot.crossings = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨_, _, x, y, hx, hy, hdiff⟩
  exact hdiff (round_proj_eq (hx.trans hy.symm))

lemma roundUnknot_crossingFinset :
    roundUnknot.crossingFinset = ∅ :=
  Set.Finite.toFinset_eq_empty.mpr roundUnknot_crossings

instance : IsEmpty roundUnknot.crossingFinset := by
  refine ⟨?_⟩
  rintro ⟨z, hz⟩
  rw [roundUnknot_crossingFinset] at hz
  exact Finset.notMem_empty _ hz

lemma roundUnknot_image : roundUnknot.image = range fun x => (roundFun x).1 := by
  change (⋃ _ : Fin 1, range fun y => (roundFun y).1) = _
  exact iUnion_const _

lemma isConnected_roundUnknot_image :
    _root_.IsConnected roundUnknot.image := by
  rw [roundUnknot_image]
  refine isConnected_range ?_
  unfold roundFun
  fun_prop

lemma one_mem_roundUnknot_image :
    ((1 : ℝ), (0 : ℝ)) ∈ roundUnknot.image := by
  rw [roundUnknot_image]
  exact ⟨0, by simp [roundFun]⟩

lemma card_eq_zero_of_isEmpty {K : PlaneDiagram} [IsEmpty K.crossingFinset]
    (S : Finset K.crossingFinset) : S.card = 0 :=
  Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty S)

/-- Resolutions of the round unknot: with nothing to smooth, the only one is the circle itself. -/
def roundResolutionCube :
    roundUnknot.ResolutionCube where
  disc _ := ∅
  res _ := roundUnknot.image
  pairwiseDisjoint := by
    rw [roundUnknot_crossings]
    exact Set.pairwiseDisjoint_empty
  isResolution _ :=
    ⟨fun z hz => by simp [PlaneDiagram.oneResolved] at hz,
      fun _ => ∅,
      by
        rw [roundUnknot_crossings]
        exact Set.pairwiseDisjoint_empty,
      rfl,
      fun z hz => absurd hz (by
        rw [roundUnknot_crossings]
        exact Set.notMem_empty z)⟩
  isSmoothingAt _ z := isEmptyElim z
  eq_off _ z := isEmptyElim z
  eq_image_off _ := rfl
  finite _ := by
    have hpre := isConnected_roundUnknot_image.isPreconnected
    haveI := isPreconnected_iff_preconnectedSpace.1 hpre
    exact Finite.of_subsingleton

instance (v : roundUnknot.crossingFinset → Bool) :
    Subsingleton (ConnectedComponents (roundResolutionCube.res v)) := by
  have hpre : _root_.IsPreconnected (roundResolutionCube.res v) :=
    isConnected_roundUnknot_image.isPreconnected
  haveI := isPreconnected_iff_preconnectedSpace.1 hpre
  exact ConnectedComponents.subsingleton

/-- The unique component of a resolution of the round unknot, namely that of the point `(1, 0)`. -/
def theCircle (v : roundUnknot.crossingFinset → Bool) :
    ConnectedComponents (roundResolutionCube.res v) :=
  ConnectedComponents.mk
    ⟨((1 : ℝ), (0 : ℝ)), one_mem_roundUnknot_image⟩

/-- The tensor power of `A` over the circles of the only vertex has one factor, so it is `A`. -/
def roundVertexEquiv (S : Finset roundUnknot.crossingFinset) :
    DualNumber GroundRing ≃ₗ[GroundRing]
      ⨂[GroundRing] _ : ConnectedComponents (roundResolutionCube.res fun z => decide (z ∈ S)),
        DualNumber GroundRing :=
  (PiTensorProduct.subsingletonEquiv (s := fun _ => DualNumber GroundRing) (R := GroundRing)
    (theCircle fun z => decide (z ∈ S))).symm

/-- The cube `V_O` of the round unknot, carrying `A = A^{⊗1}` at its single vertex. -/
def roundCube :
    roundUnknot.CubeOfResolutions where
  resolutions := roundResolutionCube
  toCommCube :=
    (Functor.const _).obj frobeniusModule
  vertexEquiv S := roundVertexEquiv S
  mem_grading S x e hx := by
    have hempty : (S.card : ℤ) = 0 := by exact_mod_cast card_eq_zero_of_isEmpty S
    have hone : ∑ i, e i = e (theCircle fun z => decide (z ∈ S)) := Fintype.sum_subsingleton _ _
    rw [hempty, hone, add_zero]
    change (roundVertexEquiv S).symm (⨂ₜ[GroundRing] i, x i) ∈ frobeniusGrading _
    rw [roundVertexEquiv]
    rw [LinearEquiv.symm_symm, PiTensorProduct.subsingletonEquiv_apply_tprod]
    exact hx _
  isSaddle _ z := isEmptyElim z

instance (v : roundUnknot.crossingFinset → Bool) :
    Subsingleton (ConnectedComponents (roundCube.resolutions.res v)) :=
  inferInstanceAs (Subsingleton (ConnectedComponents (roundResolutionCube.res v)))

lemma isZero_complex_X {K : PlaneDiagram} [IsEmpty K.crossingFinset] (W : K.CubeOfResolutions)
    (m : ℤ) (hm : m ≠ 0) : IsZero (W.signedCubeComplex.X m) := by
  show IsZero (⨁ fun S : {S : Finset K.crossingFinset // (S.card : ℤ) = m} => W.signedCube.obj S.1)
  refine (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun S => ?_)
  refine absurd S.2 ?_
  rw [card_eq_zero_of_isEmpty]
  omega

/-- If `D` has no crossings then `C̄(D)` lives only in degree `-n₋`, so its differential is zero. -/
lemma normalizedComplex_d_eq_zero {K : PlaneDiagram} [IsEmpty K.crossingFinset]
    (W : K.CubeOfResolutions) (m n : ℤ) : W.shiftedCubeComplex.d m n = 0 := by
  by_cases hmn : m + 1 = n
  · by_cases hm : m + (K.numNeg : ℤ) = 0
    · have htgt : IsZero (W.shiftedCubeComplex.X n) :=
        isZero_complex_X W (n + K.numNeg) (by omega)
      exact htgt.eq_of_tgt _ _
    · have hsrc : IsZero (W.shiftedCubeComplex.X m) := isZero_complex_X W (m + K.numNeg) hm
      exact hsrc.eq_of_src _ _
  · exact W.shiftedCubeComplex.shape _ _ hmn

lemma roundUnknot_numNeg :
    roundUnknot.numNeg = 0 := by
  simp [roundUnknot_crossingFinset, PlaneDiagram.numNeg]

lemma roundUnknot_numPos :
    roundUnknot.numPos = 0 := by
  simp [roundUnknot_crossingFinset, PlaneDiagram.numPos]

/-- The sole vertex of the cube of `O`, the empty set of crossings, sitting in cohomological
degree `0`. -/
def emptyVertex :
    {S : Finset roundUnknot.crossingFinset // (S.card : ℤ) = 0 + 0 + roundUnknot.numNeg} :=
  ⟨∅, by simp [roundUnknot_numNeg]⟩

/-- The generator `v₊`, that is, the unit of `A = C̄^0(O)`. -/
def vPlus :
    roundCube.shiftedCubeComplex.X (0 + 0) :=
  (biproduct.ι (fun S : {S : Finset roundUnknot.crossingFinset //
    (S.card : ℤ) = 0 + 0 + roundUnknot.numNeg} => roundCube.signedCube.obj S.1) emptyVertex).hom
      (1 : DualNumber GroundRing)

lemma vPlus_mem :
    vPlus ∈ roundCube.cFiltration 1 0 (0 + 0) := by
  have hshift : (1 : ℤ) + 2 * roundUnknot.numNeg - roundUnknot.numPos = 1 := by
    simp [roundUnknot_numPos, roundUnknot_numNeg]
  rw [CubeOfResolutions.DeformationSanity.cFiltration_of_nonpos
    roundCube 1 0 _ le_rfl]
  change vPlus ∈ roundCube.chainGrading
    (0 + 0 + roundUnknot.numNeg) (1 + 2 * roundUnknot.numNeg - roundUnknot.numPos)
  rw [hshift, CubeOfResolutions.chainGrading]
  exact Submodule.mem_iSup_of_mem
    (M := roundCube.signedCubeComplex.X (0 + 0 + roundUnknot.numNeg)) emptyVertex
    ⟨(1 : DualNumber GroundRing), ⟨by
      simpa using SetLike.GradedOne.one_mem (A := GroundRing.grading), zero_mem _⟩, rfl⟩

lemma vPlus_not_mem :
    vPlus ∉ roundCube.cFiltration 1 1 (0 + 0) := by
  intro hv
  obtain ⟨x, hx⟩ := LinearMap.mem_range.1
    ((Submodule.restrictScalars_mem ℤ _ _).1 (Submodule.mem_inf.1 hv).2)
  let coord : roundCube.shiftedCubeComplex.X (0 + 0) →ₗ[GroundRing] DualNumber GroundRing :=
    (biproduct.π (fun S : {S : Finset roundUnknot.crossingFinset //
      (S.card : ℤ) = 0 + 0 + roundUnknot.numNeg} => roundCube.signedCube.obj S.1) emptyVertex).hom
  have hcoord : coord vPlus = 1 :=
    congrArg (fun f => ModuleCat.Hom.hom f (1 : DualNumber GroundRing))
      (biproduct.ι_π_self (fun S : {S : Finset roundUnknot.crossingFinset //
        (S.card : ℤ) = 0 + 0 + roundUnknot.numNeg} => roundCube.signedCube.obj S.1) emptyVertex)
  have hmul : GroundRing.c ^ Int.toNat 1 • coord x = 1 := by
    rw [← map_smul, ← hcoord]
    exact congrArg coord hx
  -- Setting `c = 0` in the constant part turns this divisibility into `0 = 1`.
  have hconst := congrArg (fun u : DualNumber GroundRing => MvPolynomial.eval 0 u.fst) hmul
  simp [GroundRing.c] at hconst

end

end QT.Witnesses.Topology.Knot.Khovanov.Deformation
