/-
Balls with a drawing under the sphere with the points of a face of the cube.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CouponBall
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Balls with a drawn graph

The top face of the cube, turned by a quarter turn, is carried to the sphere by the central
projection of a plane, and the cube to the ball by the cone over it.  So a drawing without points
on its bottom face gives a filling of the sphere with the points of its top face.  The turn sends
rows along the second coordinate, framed by the first, to rows framed to the front.

## Main definitions

* `BordismPresentation.ModularFunctor.facePoint`: the map of a face of the cube to the sphere.
* `BordismPresentation.ModularFunctor.faceSphere`: the sphere with the points of a face.
* `BordismPresentation.ModularFunctor.faceChart`: the cube in a model of the ball.
* `BordismPresentation.ModularFunctor.drawnBall`: the ball with a drawing.

## Main results

* `BordismPresentation.ModularFunctor.isAdmissible_drawnBall`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The quarter turn of the square. -/
def quarterTurn (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2, 1 - q.1)

/-- The map of a face of the cube to the sphere. -/
def facePoint (q : ℝ × ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  squarePoint (quarterTurn q)

theorem contDiff_quarterTurn : ContDiff ℝ ∞ quarterTurn :=
  contDiff_snd.prodMk (contDiff_const.sub contDiff_fst)

theorem contMDiff_facePoint : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ facePoint :=
  contMDiff_planePoint.comp
    ((contDiff_quarterTurn.fst.sub contDiff_const).prodMk
      (contDiff_quarterTurn.snd.sub contDiff_const)).contMDiff

theorem injective_facePoint : Function.Injective facePoint := fun q q' h => by
  have h' := planeOfSquare_injective (injective_planePoint h)
  simp only [quarterTurn, Prod.mk.injEq, sub_right_inj] at h'
  exact Prod.ext h'.2 h'.1

theorem injective_mfderiv_facePoint (q : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) facePoint q) := by
  have hA : HasFDerivAt (planeOfSquare ∘ quarterTurn)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    (hasFDerivAt_snd.sub_const _).prodMk ((hasFDerivAt_fst.const_sub _).sub_const _)
  rw [show facePoint = planePoint ∘ (planeOfSquare ∘ quarterTurn) from rfl,
    mfderiv_comp q (contMDiff_planePoint.mdifferentiable (by simp) _)
      hA.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hA.fderiv]
  intro a b h
  have h' : ((a.2, -a.1) : ℝ × ℝ) = (b.2, -b.1) := injective_mfderiv_planePoint _ h
  exact Prod.ext (neg_inj.1 (congrArg Prod.snd h')) (congrArg Prod.fst h' :)

variable {C : Type u}

/-- A point of a face, seen on the sphere. -/
def faceMark (B : Boundary C) (a : B.pts) :
    MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  pt := facePoint a.1.1
  positive := a.1.2.2.2
  vec := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) facePoint a.1.1 a.1.2.1
  vec_ne_zero h := B.framing_ne_zero _ a.2
    (injective_mfderiv_facePoint _ (h.trans (map_zero _).symm))
  colour := a.1.2.2.1

theorem injective_faceMark_pt (B : Boundary C) :
    Function.Injective fun a => (faceMark B a).pt := fun a b h =>
  Subtype.ext (B.position_injective _ a.2 _ b.2 (injective_facePoint h))

/-- **The sphere with the points of a face.** -/
def faceSphere (B : Boundary C) : DecoratedSurface C where
  surface := ClosedOrientedManifold.sphere 2
  lagrangian := ⊥
  isLagrangian := ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥
  marks := range (faceMark B)
  finite_marks := by
    have := B.finite.to_subtype
    exact finite_range _
  injOn_pt := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [injective_faceMark_pt B h]

/-- The quarter turn of space about the vertical. -/
def turnSpace (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.1, 1 - p.1, p.2.2)

theorem contDiff_turnSpace : ContDiff ℝ ∞ turnSpace := by
  unfold turnSpace
  fun_prop

theorem injective_turnSpace : Function.Injective turnSpace := fun p q h => by
  simp only [turnSpace, Prod.mk.injEq, sub_right_inj] at h
  exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)

theorem turnSpace_mem_coneSlab {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) : turnSpace p ∈ coneSlab :=
  hp

theorem det3_fderiv_turnSpace (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ turnSpace p (1, 0, 0)) (fderiv ℝ turnSpace p (0, 1, 0))
      (fderiv ℝ turnSpace p (0, 0, 1)) := by
  have h : HasFDerivAt turnSpace
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    (hasFDerivAt_fst.comp p (hasFDerivAt_snd (𝕜 := ℝ))).prodMk
      ((hasFDerivAt_fst.const_sub _).prodMk (hasFDerivAt_snd.comp p (hasFDerivAt_snd (𝕜 := ℝ))))
  rw [h.fderiv]
  simp [det3]

variable (M : CGP.UnitBall.Model)

/-- The cube in the ball, the top face to the boundary sphere. -/
def faceChart (p : ℝ × ℝ × ℝ) : M.W.carrier :=
  ballChart M true (turnSpace p)

theorem contMDiffOn_faceChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (faceChart M) coneSlab :=
  (contMDiffOn_ballChart M true).comp contDiff_turnSpace.contMDiff.contMDiffOn
    fun _ hp => turnSpace_mem_coneSlab hp

theorem injOn_faceChart : InjOn (faceChart M) coneSlab := fun _ hp _ hq h =>
  injective_turnSpace
    (injOn_ballChart M true (turnSpace_mem_coneSlab hp) (turnSpace_mem_coneSlab hq) h)

theorem preservesAt_faceChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      M.W.orientation (faceChart M) p :=
  (preservesAt_ballChart M (turnSpace_mem_coneSlab hp)).1.comp
    (preservesAt_space_of_det3_pos (det3_fderiv_turnSpace p))
    (((contMDiffOn_ballChart M true).contMDiffAt
      (isOpen_coneSlab.mem_nhds (turnSpace_mem_coneSlab hp))).mdifferentiableAt (by simp))
    ((contDiff_turnSpace.differentiable (by simp)) p).mdifferentiableAt

variable {M} in
/-- The cube in the ball is regular. -/
theorem isLocalDiffeomorphAt_faceChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (faceChart M) p := by
  obtain ⟨A, hA, -⟩ := preservesAt_faceChart M hp
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (isOpen_coneSlab.mem_nhds hp) fun q hq =>
      (contMDiffOn_faceChart M).contMDiffAt (isOpen_coneSlab.mem_nhds hq))
    ((funext hA : ⇑A = _) ▸ A.bijective)

/-- Near the top face the cube runs along the collar of the ball. -/
theorem isProductEnd_faceChart (B : Boundary C) (a : B.pts) :
    IsProductEnd M.W.outCollar coneSlab (faceChart M) true a.1 (faceMark B a) := by
  refine ⟨rfl, rfl, facePoint, fun u => 1 - u, univ, 1 / 16, isOpen_univ, mem_univ _,
    by norm_num, (continuous_const.sub continuous_id).continuousOn, fun u hu => ?_, ?_, rfl, rfl,
    fun q _ u hu => ?_⟩
  · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · have h : Tendsto (fun u : ℝ => 1 - u) (𝓝 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa [level] using h.mono_left nhdsWithin_le_nhds
  · have hmem : ((q.1, q.2, 1 - u) : ℝ × ℝ × ℝ) ∈ coneSlab :=
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ⟨hmem, M.isSpaceModel.2.1 ?_⟩
    have hc : (Manifold.halfLineMk u).1 0 = u := by
      simp [Manifold.halfLineMk, hu.1.le]
    rw [faceChart, ι_ballChart M (turnSpace_mem_coneSlab hmem),
      M.ι_outCollar _ (by rw [hc]; linarith [hu.2]), hc, ballCone_eq]
    simp [coneTime, spacePoint, facePoint, squarePoint, quarterTurn, turnSpace]

/-- The closed unit ball of space is convex. -/
private theorem convex_spaceBall :
    Convex ℝ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
  intro x hx y hy a b ha hb hab
  have hx' : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 ≤ 1 := hx
  have hy' : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ 1 := hy
  obtain rfl : b = 1 - a := by linarith
  change (a • x + (1 - a) • y).1 ^ 2 + (a • x + (1 - a) • y).2.1 ^ 2 +
    (a • x + (1 - a) • y).2.2 ^ 2 ≤ 1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.1 - y.1)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2.1 - y.2.1)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2.2 - y.2.2)),
    mul_nonneg ha (sub_nonneg.2 hx'), mul_nonneg hb (sub_nonneg.2 hy')]

/-- The manifold of a model of the ball is connected. -/
private theorem connectedSpace_model : ConnectedSpace M.W.carrier := by
  obtain ⟨hsmooth, hinj, hrange, -⟩ := M.isSpaceModel
  have hemb : Topology.IsClosedEmbedding M.ι := hsmooth.continuous.isClosedEmbedding hinj
  have hpre : IsPreconnected (univ : Set M.W.carrier) := by
    rw [← hemb.isInducing.isPreconnected_image, image_univ, hrange]
    exact convex_spaceBall.isPreconnected
  exact { isPreconnected_univ := hpre, toNonempty := ⟨M.σ 0⟩ }

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {B : Boundary C}

/-- The graph of a drawing in the ball. -/
def drawnGraph (D : Diagram (Boundary.empty : Boundary C) B) :
    CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := faceSphere B)
      M.W where
  bottom := Boundary.empty
  top := B
  diagram := D
  nhd := coneSlab
  chart _ := faceChart M
  isOpen_nhd := isOpen_coneSlab
  support_subset_nhd _ hp := hp.2.2
  contMDiffOn_chart _ := contMDiffOn_faceChart M
  injOn_chart _ := injOn_faceChart M
  preservesAt_chart _ _ hp := preservesAt_faceChart M hp
  bottom_end a ha := ha.elim
  marks_bottom p hp := hp.elim
  top_end a ha := ⟨_, ⟨⟨a, ha⟩, rfl⟩, ⟨(0, 0, 1 / 2), by norm_num [coneSlab]⟩,
    isProductEnd_faceChart M B ⟨a, ha⟩⟩
  marks_top := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, a.2, ⟨(0, 0, 1 / 2), by norm_num [coneSlab]⟩, isProductEnd_faceChart M B a⟩

/-- **The ball with a drawing.** -/
def drawnBall (D : Diagram (Boundary.empty : Boundary C) B) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (faceSphere B) :=
  ⟨M.W, drawnGraph M D, 0⟩

/-- The figure of the graph of a drawing. -/
theorem figure_drawnGraph (D : Diagram (Boundary.empty : Boundary C) B) :
    (drawnGraph M D).figure =
      Figure.image (𝓡∂ (2 + 1)) (faceChart M)
        ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2) := by
  have : Nonempty (drawnGraph M D).nhd.Nonempty :=
    ⟨⟨(0, 0, 1 / 2), by norm_num [drawnGraph, coneSlab]⟩⟩
  show (⨆ _ : (drawnGraph M D).nhd.Nonempty,
    Figure.image (𝓡∂ (2 + 1)) (faceChart M)
      ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2)) = _
  exact iSup_const

/-- **Admissibility**: the drawing has an inner point with a projective colour. -/
theorem isAdmissible_drawnBall (D : Diagram (Boundary.empty : Boundary C) B)
    (h : ∃ z ∈ D.figure.1, z.1 ∈ openCube ∧ Projective z.2.2.2) :
    (drawnBall M D).IsAdmissible := by
  refine (DecoratedCobordism.isAdmissible_iff _).2 fun x _ => ?_
  obtain ⟨z, hz, hc, hP⟩ := h
  refine ⟨pushPoint (faceChart M) z, ?_, ?_, hP⟩
  · show _ ∈ (drawnGraph M D).figure.1
    rw [figure_drawnGraph]
    exact ⟨z, ⟨hz, hc⟩, rfl⟩
  · have : PreconnectedSpace (drawnBall M D).toBordismB.carrier :=
      (connectedSpace_model M).toPreconnectedSpace
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _

end BordismPresentation.ModularFunctor

end
