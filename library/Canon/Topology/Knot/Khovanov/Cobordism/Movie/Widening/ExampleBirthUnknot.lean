import Canon.Topology.Knot.Khovanov.Cobordism.Movie
import Canon.Models.CableModels

noncomputable section

namespace Khovanov.MovieBirthExample

open CategoryTheory Limits Set PlaneDiagram CableModels
open scoped TensorProduct

/-- The empty diagram has no crossings (finset form). -/
lemma emptyDiagram_crossingFinset : emptyDiagram.crossingFinset = ∅ :=
  crossingFinset_eq_empty _ emptyDiagram_crossings

/-- The empty diagram has no crossing. -/
instance : IsEmpty emptyDiagram.crossingFinset :=
  ⟨fun ⟨y, hy⟩ => by rw [emptyDiagram_crossingFinset] at hy; exact Finset.notMem_empty _ hy⟩

/-- The graded ring `R = ℤ[c]` as an object of `R-mod0`. -/
def groundModule : GradedModule.{0} where
  carrier := GroundRing
  grading := GroundRing.grading
  isInternal := DirectSum.Decomposition.isInternal (ℳ := GroundRing.grading)

/-- The resolution cube of the empty diagram: every resolution is empty. -/
def emptyResolutionCube : emptyDiagram.ResolutionCube where
  disc _ := ∅
  res _ := ∅
  pairwiseDisjoint := by rw [emptyDiagram_crossings]; exact Set.pairwiseDisjoint_empty
  isResolution J := ⟨fun y hy => by simp [PlaneDiagram.oneResolved] at hy, fun _ => ∅,
    by rw [emptyDiagram_crossings]; exact Set.pairwiseDisjoint_empty, by rw [emptyDiagram_image],
    fun x hx => absurd hx (by rw [emptyDiagram_crossings]; exact Set.notMem_empty x)⟩
  isSmoothingAt _ x := isEmptyElim x
  eq_off _ x := isEmptyElim x
  eq_image_off _ := by rw [emptyDiagram_image]
  finite _ := Finite.of_surjective _ ConnectedComponents.surjective_coe

/-- The resolutions of the empty diagram have no circles. -/
instance (J : emptyDiagram.crossingFinset → Bool) :
    IsEmpty (ConnectedComponents (emptyResolutionCube.res J)) :=
  ⟨fun c => by
    obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
    exact Set.notMem_empty _ x.2⟩

/-- `V_∅`: the one vertex is `R = A^{⊗0}`, with its grading. -/
def emptyCube : emptyDiagram.CubeOfResolutions where
  resolutions := emptyResolutionCube
  toCommCube := (Functor.const _).obj groundModule
  vertexEquiv _ := (PiTensorProduct.isEmptyEquiv _).symm
  mem_grading L w d _ := by
    have h1 : (L.card : ℤ) = 0 := by simp [Finset.eq_empty_of_isEmpty L]
    have h2 : ∑ k, d k = 0 := by rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [h1, h2, add_zero]
    exact (congrArg (· ∈ GroundRing.grading 0)
      (PiTensorProduct.isEmptyEquiv_apply_tprod (R := GroundRing) (f := w))).mpr
        SetLike.GradedOne.one_mem
  isSaddle _ a := isEmptyElim a

/-- The empty diagram's cube has no circles. -/
instance (J : emptyDiagram.crossingFinset → Bool) :
    IsEmpty (ConnectedComponents (emptyCube.resolutions.res J)) :=
  inferInstanceAs (IsEmpty (ConnectedComponents (emptyResolutionCube.res J)))

/-- The round unknot has no crossings (finset form). -/
lemma roundDiagram_crossingFinset : roundDiagram.crossingFinset = ∅ :=
  crossingFinset_eq_empty _ roundDiagram_crossings

/-- The round unknot has no crossing. -/
instance : IsEmpty roundDiagram.crossingFinset :=
  ⟨fun ⟨y, hy⟩ => by rw [roundDiagram_crossingFinset] at hy; exact Finset.notMem_empty _ hy⟩

/-- The picture of the round unknot is the range of its plane part. -/
lemma roundDiagram_image : roundDiagram.image = range fun t => (roundFun t).1 :=
  show (⋃ _ : Fin 1, range fun t => (roundFun t).1) = _ from iUnion_const _

/-- The picture of the round unknot is connected. -/
lemma isConnected_roundDiagram_image : _root_.IsConnected roundDiagram.image := by
  rw [roundDiagram_image]
  exact isConnected_range (by unfold roundFun; fun_prop)

/-- The point `(1, 0)` lies on the round unknot. -/
lemma one_mem_roundDiagram_image : ((1 : ℝ), (0 : ℝ)) ∈ roundDiagram.image := by
  rw [roundDiagram_image]
  exact ⟨0, by simp [roundFun]⟩

/-- The resolution cube of the round unknot: no crossings, the one resolution its picture. -/
def roundResolutionCube : roundDiagram.ResolutionCube where
  disc _ := ∅
  res _ := roundDiagram.image
  pairwiseDisjoint := by rw [roundDiagram_crossings]; exact Set.pairwiseDisjoint_empty
  isResolution J := ⟨fun y hy => by simp [PlaneDiagram.oneResolved] at hy, fun _ => ∅,
    by rw [roundDiagram_crossings]; exact Set.pairwiseDisjoint_empty, rfl,
    fun x hx => absurd hx (by rw [roundDiagram_crossings]; exact Set.notMem_empty x)⟩
  isSmoothingAt _ x := isEmptyElim x
  eq_off _ x := isEmptyElim x
  eq_image_off _ := rfl
  finite _ :=
    haveI : PreconnectedSpace roundDiagram.image :=
      isPreconnected_iff_preconnectedSpace.1 isConnected_roundDiagram_image.isPreconnected
    Finite.of_subsingleton

/-- Each resolution of the round unknot has one circle. -/
instance (J : roundDiagram.crossingFinset → Bool) :
    Subsingleton (ConnectedComponents (roundResolutionCube.res J)) :=
  haveI : PreconnectedSpace (roundResolutionCube.res J) :=
    isPreconnected_iff_preconnectedSpace.1 isConnected_roundDiagram_image.isPreconnected
  ConnectedComponents.subsingleton

/-- The one circle of the round unknot, through `(1, 0)`. -/
def theCircle (J : roundDiagram.crossingFinset → Bool) :
    ConnectedComponents (roundResolutionCube.res J) :=
  ConnectedComponents.mk ⟨((1 : ℝ), (0 : ℝ)), one_mem_roundDiagram_image⟩

/-- `A ≅ A^{⊗1}` at the one vertex of the round unknot. -/
def roundVertexEquiv (L : Finset roundDiagram.crossingFinset) :
    DualNumber GroundRing ≃ₗ[GroundRing] ⨂[GroundRing] _ : ConnectedComponents
      (roundResolutionCube.res fun x => decide (x ∈ L)), DualNumber GroundRing :=
  (PiTensorProduct.subsingletonEquiv (R := GroundRing)
    (s := fun _ => DualNumber GroundRing) (theCircle fun x => decide (x ∈ L))).symm

/-- `V_O`: the one vertex is `A = A^{⊗1}`. -/
def roundCube : roundDiagram.CubeOfResolutions where
  resolutions := roundResolutionCube
  toCommCube := (Functor.const _).obj frobeniusModule
  vertexEquiv L := roundVertexEquiv L
  mem_grading L w d hw := by
    have h1 : (L.card : ℤ) = 0 := by simp [Finset.eq_empty_of_isEmpty L]
    have h2 : ∑ k, d k = d (theCircle fun x => decide (x ∈ L)) := Fintype.sum_subsingleton _ _
    rw [h1, h2, add_zero]
    show (roundVertexEquiv L).symm (⨂ₜ[GroundRing] k, w k) ∈ frobeniusGrading _
    rw [roundVertexEquiv, LinearEquiv.symm_symm, PiTensorProduct.subsingletonEquiv_apply_tprod]
    exact hw _
  isSaddle _ a := isEmptyElim a

/-- Each resolution of the round unknot's cube has one circle. -/
instance (J : roundDiagram.crossingFinset → Bool) :
    Subsingleton (ConnectedComponents (roundCube.resolutions.res J)) :=
  inferInstanceAs (Subsingleton (ConnectedComponents (roundResolutionCube.res J)))

/-- Each resolution of the round unknot's cube has a circle. -/
instance (J : roundDiagram.crossingFinset → Bool) :
    Nonempty (ConnectedComponents (roundCube.resolutions.res J)) :=
  ⟨theCircle J⟩

/-- The resolutions of the empty diagram have no circles. -/
lemma card_circles_empty (L : Finset emptyDiagram.crossingFinset) :
    Nat.card (ConnectedComponents (emptyCube.resolutions.res fun x => decide (x ∈ L))) = 0 :=
  Nat.card_of_isEmpty

/-- The resolutions of the round unknot have one circle. -/
lemma card_circles_round (L : Finset roundDiagram.crossingFinset) :
    Nat.card (ConnectedComponents (roundCube.resolutions.res fun x => decide (x ∈ L))) = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

/-- The circle of the round unknot's cube at the vertex `L`. -/
def roundCircle (L : Finset roundDiagram.crossingFinset) :
    ConnectedComponents (roundCube.resolutions.res fun x => decide (x ∈ L)) :=
  theCircle _

/-- The label `1` on the circle of the round unknot is not `0`. -/
lemma one_ne_zero_round (L : Finset roundDiagram.crossingFinset) :
    (⨂ₜ[GroundRing] _ : ConnectedComponents (roundCube.resolutions.res fun x => decide (x ∈ L)),
      (1 : DualNumber GroundRing)) ≠ 0 := by
  intro h
  have := congrArg (PiTensorProduct.subsingletonEquiv (R := GroundRing)
    (s := fun _ => DualNumber GroundRing) (roundCircle L)) h
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at this
  exact one_ne_zero this

/-- The label `1` on the circle of the round unknot is not the label `X`. -/
lemma one_ne_eps_round (L : Finset roundDiagram.crossingFinset) :
    (⨂ₜ[GroundRing] _ : ConnectedComponents (roundCube.resolutions.res fun x => decide (x ∈ L)),
      (1 : DualNumber GroundRing)) ≠ ⨂ₜ[GroundRing] _, DualNumber.eps := by
  intro h
  have := congrArg (PiTensorProduct.subsingletonEquiv (R := GroundRing)
    (s := fun _ => DualNumber GroundRing) (roundCircle L)) h
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod,
    PiTensorProduct.subsingletonEquiv_apply_tprod] at this
  have h1 := congrArg TrivSqZeroExt.fst this
  simp at h1

/-- A vertex of a cube of a diagram without crossings sits in degree `0`. -/
lemma eq_zero_of_vertex {D : PlaneDiagram} [IsEmpty D.crossingFinset] {n : ℤ}
    (L : {L : Finset D.crossingFinset // (L.card : ℤ) = n}) : n = 0 := by
  rw [← L.2, Finset.eq_empty_of_isEmpty L.1]
  rfl

/-- `mulAlong` along a map out of no circles sends the empty pure tensor (the unit of
`A^{⊗0} = R`) to the label `1` on every circle of the target. -/
lemma mulAlong_tprod_of_isEmpty {ι κ : Type*} [Fintype ι] [IsEmpty ι] [DecidableEq κ]
    (φ : ι → κ) (w : ι → DualNumber GroundRing) :
    mulAlong GroundRing φ (⨂ₜ[GroundRing] i, w i) =
      ⨂ₜ[GroundRing] _ : κ, (1 : DualNumber GroundRing) := by
  rw [mulAlong, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Finset.univ_eq_empty, Finset.prod_empty]
  rfl

open Classical in
/-- The component `V_∅(L₀) = R → V_O(L₁) = A` of the birth: `mulAlong` along the (empty) map of
circles, read through `V(L) ≅ A^{⊗ circles}`. -/
def birthVertex (L₀ : Finset emptyDiagram.crossingFinset)
    (L₁ : Finset roundDiagram.crossingFinset) :
    emptyCube.signedCube.obj L₀ ⟶ roundCube.signedCube.obj L₁ :=
  ModuleCat.ofHom ((roundCube.vertexEquiv L₁).symm.toLinearMap ∘ₗ
    mulAlong GroundRing
      (isEmptyElim : ConnectedComponents (emptyCube.resolutions.res fun x => decide (x ∈ L₀)) →
        ConnectedComponents (roundCube.resolutions.res fun x => decide (x ∈ L₁))) ∘ₗ
    (emptyCube.vertexEquiv L₀).toLinearMap)

/-- The birth of the round unknot as a map of complexes `C(∅) → C(O)`: in degree `0` the unit
`ι : R → A`; all other degrees of both complexes are zero. -/
def birthMap : emptyCube.signedCubeComplex ⟶ roundCube.signedCubeComplex where
  f n := biproduct.matrix fun (L₀ : {L : Finset emptyDiagram.crossingFinset // (L.card : ℤ) = n})
    (L₁ : {L : Finset roundDiagram.crossingFinset // (L.card : ℤ) = n}) => birthVertex L₀.1 L₁.1
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    by_cases hi : i = 0
    · refine biproduct.hom_ext (f := fun L : {L : Finset roundDiagram.crossingFinset //
        (L.card : ℤ) = j} => roundCube.signedCube.obj L.1) _ _ fun L₁ => ?_
      have := eq_zero_of_vertex L₁
      omega
    · refine biproduct.hom_ext' (f := fun L : {L : Finset emptyDiagram.crossingFinset //
        (L.card : ℤ) = i} => emptyCube.signedCube.obj L.1) _ _ fun L₀ => ?_
      exact absurd (eq_zero_of_vertex L₀) hi

/-- The matrix entry of `birthMap` from the vertex `L₀` to the vertex `L₁` is `birthVertex`. -/
lemma birthMap_entry (n : ℤ) (L₀ : {L : Finset emptyDiagram.crossingFinset // (L.card : ℤ) = n})
    (L₁ : {L : Finset roundDiagram.crossingFinset // (L.card : ℤ) = n}) :
    biproduct.ι (fun L : {L : Finset emptyDiagram.crossingFinset // (L.card : ℤ) = n} =>
        emptyCube.signedCube.obj L.1) L₀ ≫ birthMap.f n ≫
      biproduct.π (fun L : {L : Finset roundDiagram.crossingFinset // (L.card : ℤ) = n} =>
        roundCube.signedCube.obj L.1) L₁ = birthVertex L₀.1 L₁.1 := by
  show biproduct.ι _ L₀ ≫ biproduct.matrix _ ≫ biproduct.π _ L₁ = _
  erw [biproduct.matrix_π, biproduct.ι_desc]

open Classical in
/-- The linear map underlying `birthVertex`. -/
lemma birthVertex_hom (L₀ : Finset emptyDiagram.crossingFinset)
    (L₁ : Finset roundDiagram.crossingFinset) :
    (birthVertex L₀ L₁).hom = (roundCube.vertexEquiv L₁).symm.toLinearMap ∘ₗ
      mulAlong GroundRing
        (isEmptyElim : ConnectedComponents (emptyCube.resolutions.res fun x => decide (x ∈ L₀)) →
          ConnectedComponents (roundCube.resolutions.res fun x => decide (x ∈ L₁))) ∘ₗ
      (emptyCube.vertexEquiv L₀).toLinearMap :=
  rfl

/-- The component of `birthMap` from the vertex `∅` of `C⁰(∅)` to the vertex `∅` of `C⁰(O)`. -/
def birthComponent : emptyCube.signedCube.obj ∅ ⟶ roundCube.signedCube.obj ∅ :=
  biproduct.ι (fun L : {L : Finset emptyDiagram.crossingFinset // (L.card : ℤ) = 0} =>
      emptyCube.signedCube.obj L.1) ⟨∅, by simp⟩ ≫ birthMap.f 0 ≫
    biproduct.π (fun L : {L : Finset roundDiagram.crossingFinset // (L.card : ℤ) = 0} =>
      roundCube.signedCube.obj L.1) ⟨∅, by simp⟩

/-- The empty pure tensor of `A^{⊗0}` at the vertex `∅` of the empty diagram (the unit of `R`). -/
def emptyTensor :
    ⨂[GroundRing] _ : ConnectedComponents (emptyCube.resolutions.res fun x =>
      decide (x ∈ (∅ : Finset emptyDiagram.crossingFinset))), DualNumber GroundRing :=
  ⨂ₜ[GroundRing] i, isEmptyElim i

/-- `emptyTensor` is the unit `1` of `R` under `A^{⊗0} ≅ R`. -/
theorem emptyTensor_eq_one : PiTensorProduct.isEmptyEquiv _ emptyTensor = (1 : GroundRing) :=
  PiTensorProduct.isEmptyEquiv_apply_tprod _ _

/-- Read through the vertex isomorphisms, `mulAlong` along any map of the no circles of `∅` into
the circle of `O` sends the unit of `R` to the label `1` on the circle. -/
lemma vertex_value [inst : DecidableEq (ConnectedComponents (roundCube.resolutions.res fun x =>
      decide (x ∈ (∅ : Finset roundDiagram.crossingFinset))))]
    (φ : ConnectedComponents (emptyCube.resolutions.res fun x =>
        decide (x ∈ (∅ : Finset emptyDiagram.crossingFinset))) →
      ConnectedComponents (roundCube.resolutions.res fun x =>
        decide (x ∈ (∅ : Finset roundDiagram.crossingFinset)))) :
    roundCube.vertexEquiv ∅ (((roundCube.vertexEquiv ∅).symm.toLinearMap ∘ₗ
      mulAlong GroundRing φ ∘ₗ (emptyCube.vertexEquiv ∅).toLinearMap)
        ((emptyCube.vertexEquiv ∅).symm emptyTensor)) =
      ⨂ₜ[GroundRing] _, (1 : DualNumber GroundRing) := by
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rw [emptyTensor, mulAlong_tprod_of_isEmpty]

/-- `birthMap` is `ι` at the vertex `∅`: read through `V(∅) ≅ A^{⊗ circles}`, it sends the unit
of `A^{⊗0} = R` to the label `1` on the new circle. -/
theorem birthComponent_one :
    roundCube.vertexEquiv ∅ (birthComponent.hom ((emptyCube.vertexEquiv ∅).symm emptyTensor)) =
      ⨂ₜ[GroundRing] _, (1 : DualNumber GroundRing) := by
  rw [birthComponent, birthMap_entry, birthVertex_hom]
  exact vertex_value (inst := fun a b => Classical.propDecidable (a = b)) _

/-- Non-degenerate: the newborn circle is labelled `1`, which is not `0`. -/
theorem birthComponent_one_ne_zero :
    roundCube.vertexEquiv ∅ (birthComponent.hom ((emptyCube.vertexEquiv ∅).symm emptyTensor)) ≠
      0 := by
  rw [birthComponent_one]
  exact one_ne_zero_round ∅

/-- Non-degenerate: the newborn circle is labelled `1`, not `X` (the birth is `ι`, not `X ↦`). -/
theorem birthComponent_one_ne_eps :
    roundCube.vertexEquiv ∅ (birthComponent.hom ((emptyCube.vertexEquiv ∅).symm emptyTensor)) ≠
      ⨂ₜ[GroundRing] _, DualNumber.eps := by
  rw [birthComponent_one]
  exact one_ne_eps_round ∅

/-- Non-degenerate: `birthMap` is not the zero map of complexes. -/
theorem birthMap_ne_zero : birthMap ≠ 0 := by
  intro h
  have h0 : birthComponent = 0 := by
    have hf : birthMap.f 0 = 0 := by rw [h]; rfl
    unfold birthComponent
    erw [hf, Limits.zero_comp, Limits.comp_zero]
  have h1 := birthComponent_one
  rw [h0] at h1
  erw [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at h1
  exact one_ne_zero_round ∅ h1.symm

end Khovanov.MovieBirthExample
