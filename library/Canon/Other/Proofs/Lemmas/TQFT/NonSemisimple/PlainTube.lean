import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Canon.Other.Proofs.Manifold.RelativeCohomology
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedSurface
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph
import Canon.Other.Proofs.TQFT.Bordism

/-!
# The tube over the plain sphere

The cylinder over the sphere without marked points, with the empty graph or one coupon without
ports, and the class that takes a given value along it: parts from which example cobordisms are
assembled.

## Main definitions

* `Canon.PlainTube.plainSphere`, `Canon.PlainTube.noGraph`, `Canon.PlainTube.couponGraph`;
* `Canon.PlainTube.endFunction`.
-/

noncomputable section

open CategoryTheory Set Metric Module
open scoped Manifold ContDiff

namespace Canon.PlainTube

variable {r : ℕ} [r.AtLeastTwo]

variable (r) in
/-- The sphere without marked points, with the south pole as base point. -/
@[reducible]
def plainSphere : DecoratedSurface r where
  surface := SphereCurves.sphere₂
  lagrangian := (DecoratedSurface.gradingSphere r 0).lagrangian
  isLagrangian := (DecoratedSurface.gradingSphere r 0).isLagrangian
  numComponents := 1
  basePoint := fun _ ↦ SphereCurves.southPole
  bijective_component := (DecoratedSurface.gradingSphere r 0).bijective_component
  numPoints := 0
  point := Fin.elim0
  vector_ne_zero i := i.elim0
  injective_point i := i.elim0
  point_ne_basePoint i := i.elim0
  sign := Fin.elim0
  colour := Fin.elim0
  omega := 0
  omega_meridian i := i.elim0

/-- The ribbon graph with nothing in it. -/
@[reducible]
def noGraph (W : Type) [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel 2) ∞ W] :
    EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) W where
  numLoops := 0
  numEdges := 0
  numCoupons := 0
  numEnds := 0
  loop := Fin.elim0
  edge := Fin.elim0
  coupon := Fin.elim0
  loopColour := Fin.elim0
  edgeColour := Fin.elim0
  label := Fin.elim0
  endpoint := Equiv.equivOfIsEmpty _ _
  isFramedLinkBand :=
    { smooth := Fin.rec0
      periodic := Fin.rec0
      independent := Fin.rec0
      injective := fun i ↦ i.elim0 }
  smooth_edge i := i.elim0
  independent_edge i := i.elim0
  smooth_coupon i := i.elim0
  immersed_coupon i := i.elim0
  injOn_edge p := p.1.elim0
  injOn_coupon p := p.1.elim0
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon i := i.elim0
  end_notMem_coupon i := i.elim0
  attached i := i.elim0

lemma image_noGraph {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel 2) ∞ W] : (noGraph (r := r) W).image = ∅ := by
  simp [EmbeddedRibbonGraph.image]

/-- A connecting class restricts to zero along a map on whose base points the function is
constant. -/
lemma map_connecting_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Type}
    [AddCommGroup A] {s : Set X} {t : Set Y} (f : C(X, Y)) (h : MapsTo f s t)
    (g : LocallyConstant t A) (c : A) (hg : ∀ x, ∀ hx : x ∈ s, g ⟨f x, h hx⟩ = c) :
    RelativeCohomologyOne.map f h (RelativeCohomologyOne.connecting g) = 0 := by
  refine RelativeCohomologyOne.mk_eq_zero.2
    ⟨RelativeCohomologyOne.cochainPullback f 0 (RelativeCohomologyOne.extendCochain g) -
      fun _ ↦ c, fun σ hσ ↦ ?_, ?_⟩
  · have hx : σ (stdSimplex.vertex 0) ∈ s := hσ ⟨_, rfl⟩
    simp [RelativeCohomologyOne.cochainPullback, RelativeCohomologyOne.extendCochain, h hx,
      hg _ hx]
  · rw [map_sub, show singularCoboundary X A 0 (fun _ ↦ c) = 0 from funext fun σ ↦ by
      simp [singularCoboundary, Fin.sum_univ_two], sub_zero]
    exact (RelativeCohomologyOne.cochainPullback_coboundary f 0 _).symm

/-- The cylinder over the sphere as a bordism. -/
abbrev tube : Bordism SphereCurves.sphere₂ SphereCurves.sphere₂ :=
  Bordism.cylinder (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)

/-- The underlying product. -/
abbrev Product : Type := UnitSphere 2 × Icc (0 : ℝ) 1

lemma preconnectedSpace : PreconnectedSpace tube.carrier := by
  have : ConnectedSpace (UnitSphere 2) := SpherePlane.connectedSpace
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  exact inferInstanceAs (PreconnectedSpace (UnitSphere 2 × Icc (0 : ℝ) 1))

/-- Every component of the tube meets its lower end. -/
lemma not_disjoint_inBoundary (x : tube.carrier) :
    ¬ Disjoint (connectedComponent x) tube.inBoundary := fun h ↦ by
  refine disjoint_left.1 h ?_ ⟨SphereCurves.southPole, rfl⟩
  have := preconnectedSpace
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

/-- The vertical path above the south pole, in any part of the tube that holds it. -/
def verticalPath {A : Set tube.carrier} (hA : ∀ t, (SphereCurves.southPole, t) ∈ A) :
    Path (⟨tube.inCollar (SphereCurves.southPole, 0), by
        simpa [tube, Bordism.cylinder, Manifold.cylinderCollarBot_zero] using hA 0⟩ : A)
      ⟨tube.outCollar (SphereCurves.southPole, 0), by
        simpa [tube, Bordism.cylinder, Manifold.cylinderCollarTop_zero] using hA 1⟩ where
  toFun t := ⟨(SphereCurves.southPole, t), hA t⟩
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  source' := Subtype.ext (by
    simp [tube, Bordism.cylinder, Manifold.cylinderCollarBot_zero])
  target' := Subtype.ext (by
    simp [tube, Bordism.cylinder, Manifold.cylinderCollarTop_zero])

/-- The base points at the two ends of the tube, off the empty graph. -/
abbrev ends : Set ↥(noGraph (r := r) Product).imageᶜ :=
  Subtype.val ⁻¹' ((fun x ↦ tube.inCollar (x, 0)) '' range (plainSphere r).basePoint ∪
    (fun x ↦ tube.outCollar (x, 0)) '' range (plainSphere r).basePoint)

/-- The function on the two base points of the tube that is zero below and `c` above. -/
def endFunction (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    LocallyConstant ↥(ends (r := r)) (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) where
  toFun p := if (((p.1.1 : Product).2 : Icc (0 : ℝ) 1) : ℝ) = 0 then 0 else c
  isLocallyConstant :=
    have : Finite ↥(ends (r := r)) :=
      ((((finite_range _).image _).union ((finite_range _).image _)).preimage
        Subtype.val_injective.injOn).to_subtype
    IsLocallyConstant.of_discrete _

lemma endFunction_inFace (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (p : ↥(ends (r := r)))
    (x : UnitSphere 2) (h : p.1.1 = tube.inCollar (x, 0)) : endFunction (r := r) c p = 0 := by
  show (if _ then _ else _) = _
  rw [h]
  simp [tube, Bordism.cylinder, Manifold.cylinderCollarBot_zero]

lemma endFunction_outFace (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (p : ↥(ends (r := r)))
    (x : UnitSphere 2) (h : p.1.1 = tube.outCollar (x, 0)) : endFunction (r := r) c p = c := by
  show (if _ then _ else _) = _
  rw [h]
  simp [tube, Bordism.cylinder, Manifold.cylinderCollarTop_zero]

/-- The value of a connecting class on a path is the increment of its function. -/
lemma pathValue_connecting {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]
    {s : Set X} (φ : LocallyConstant s A) {p q : X} (γ : Path p q) (hp : p ∈ s) (hq : q ∈ s) :
    RelativeCohomologyOne.pathValue γ hp hq (RelativeCohomologyOne.connecting φ) =
      φ ⟨q, hq⟩ - φ ⟨p, hp⟩ := by
  show singularCoboundary X A 0 (RelativeCohomologyOne.extendCochain φ)
    (Hurewicz.pathSimplex γ) = _
  have h0 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (0 : Fin 2)) = 0 :=
    Subtype.ext (by simp)
  have h1 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (1 : Fin 2)) = 1 :=
    Subtype.ext (by simp)
  simp [singularCoboundary, RelativeCohomologyOne.extendCochain, SingularSimplex.face,
    Hurewicz.pathSimplex, Fin.sum_univ_two, stdSimplex.map_vertex, h0, h1, hp, hq, sub_eq_add_neg]

/-- A coupon without ports across the middle of the tube. -/
def couponSquare (p : ℝ × ℝ) : UnitSphere 2 × Icc (0 : ℝ) 1 :=
  (SpherePlane.point !₂[p.1, p.2], ⟨1 / 2, by norm_num, by norm_num⟩)

lemma injective_couponSquare : Function.Injective couponSquare := fun p q h ↦ by
  have h' := congrArg (fun x : UnitSphere 2 ↦ SpherePlane.projection x.1) (congrArg Prod.fst h)
  change SpherePlane.projection (SpherePlane.embedding !₂[p.1, p.2]) =
    SpherePlane.projection (SpherePlane.embedding !₂[q.1, q.2]) at h'
  rw [SpherePlane.projection_embedding, SpherePlane.projection_embedding] at h'
  exact Prod.ext (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h')
    (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h')

variable (r) in
/-- The graph that is one coupon without ports, coloured by the identity. -/
@[reducible]
def couponGraph : EmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) (collarModel 2)
    (UnitSphere 2 × Icc (0 : ℝ) 1) :=
  let l : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
    ⟨[], [], 𝟙 _⟩
  have : IsEmpty ((Σ _ : Fin 1, l.Port) ⊕ Fin 0) :=
    ⟨fun p ↦ p.elim (fun q ↦ q.2.elim Fin.elim0 Fin.elim0) Fin.elim0⟩
  { numLoops := 0
    numEdges := 0
    numCoupons := 1
    numEnds := 0
    loop := Fin.elim0
    edge := Fin.elim0
    coupon := fun _ ↦ couponSquare
    loopColour := Fin.elim0
    edgeColour := Fin.elim0
    label := fun _ ↦ l
    endpoint := Equiv.equivOfIsEmpty _ _
    isFramedLinkBand :=
      { smooth := Fin.rec0
        periodic := Fin.rec0
        independent := Fin.rec0
        injective := fun i ↦ i.elim0 }
    smooth_edge := fun i ↦ i.elim0
    independent_edge := fun i ↦ i.elim0
    smooth_coupon := fun _ ↦ smooth_couponSquare
    immersed_coupon := fun _ p _ ↦ injective_differential_couponSquare p
    injOn_edge := fun p ↦ p.1.elim0
    injOn_coupon := fun p _ q _ h ↦ Prod.ext (Subsingleton.elim _ _) (injective_couponSquare h)
    loop_ne_edge := fun i ↦ i.elim0
    loop_notMem_coupon := fun i ↦ i.elim0
    edge_notMem_coupon := fun i ↦ i.elim0
    end_notMem_coupon := fun i ↦ i.elim0
    attached := fun i ↦ i.elim0 }
where
  /-- The square is smooth. -/
  smooth_couponSquare :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (collarModel 2) ∞ couponSquare :=
    (SpherePlane.contMDiff_point.comp
      (contMDiff_iff_contDiff.2 (contDiff_euclidean.2 fun i ↦ by
        fin_cases i <;> simp <;> fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦
          (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))))).prodMk contMDiff_const
  /-- The square is immersed. -/
  injective_differential_couponSquare (p : ℝ × ℝ) : Function.Injective
      (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) couponSquare p) := by
    set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ !₂[q.1, q.2]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun a b ↦ by ext i; fin_cases i <;> simp }
    have hL : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) L p :=
      mdifferentiableAt_iff_differentiableAt.2 L.differentiableAt
    have hs : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (SpherePlane.point ∘ L) p :=
      (SpherePlane.contMDiff_point.mdifferentiableAt (by simp)).comp p hL
    have e : ∀ v, differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) couponSquare p v =
        ((differential (𝓡 2) (𝓡 2) SpherePlane.point (L p) (L v) : EuclideanSpace ℝ (Fin 2)),
          (0 : EuclideanSpace ℝ (Fin 1))) := fun v ↦ by
      show mfderiv 𝓘(ℝ, ℝ × ℝ) (collarModel 2)
        (fun q ↦ ((SpherePlane.point ∘ L) q, (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)))
        p v = _
      rw [mfderiv_prodMk hs mdifferentiableAt_const, mfderiv_const,
        mfderiv_comp p (SpherePlane.contMDiff_point.mdifferentiableAt (by simp)) hL,
        mfderiv_eq_fderiv, L.fderiv]
      rfl
    intro v w hvw
    rw [e, e] at hvw
    by_contra hne
    refine SpherePlane.differential_point_ne_zero (L p) (L v - L w) (fun h0 ↦ hne ?_) ?_
    · have h0' := sub_eq_zero.1 h0
      exact Prod.ext (by simpa [L] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0')
        (by simpa [L] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0')
    · erw [map_sub, sub_eq_zero]
      exact (Prod.mk.inj hvw).1

end Canon.PlainTube

end
