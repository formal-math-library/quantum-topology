/-
The ball read backwards with a drawing.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.DrawnBall

/-!
# The cofilling of a sphere with a drawing

The cube is carried to the ball read backwards with the bottom face on the boundary sphere, so a
drawing without points on its top face gives a cobordism from the sphere with the points of its
bottom face to the empty surface.

## Main definitions

* `BordismPresentation.ModularFunctor.capChart`: the cube in the ball read backwards.
* `BordismPresentation.ModularFunctor.drawnCap`: that ball with a drawing.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable (M : CGP.UnitBall.Model)

/-- The cube in the ball read backwards, the bottom face to the boundary sphere. -/
def capChart (p : ℝ × ℝ × ℝ) : M.W.carrier :=
  ballChart M false (turnSpace p)

theorem contMDiffOn_capChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (capChart M) coneSlab :=
  (contMDiffOn_ballChart M false).comp contDiff_turnSpace.contMDiff.contMDiffOn
    fun _ hp => turnSpace_mem_coneSlab hp

theorem injOn_capChart : InjOn (capChart M) coneSlab := fun _ hp _ hq h =>
  injective_turnSpace
    (injOn_ballChart M false (turnSpace_mem_coneSlab hp) (turnSpace_mem_coneSlab hq) h)

theorem preservesAt_capChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      M.W.reverse.orientation (capChart M) p :=
  (preservesAt_ballChart M (turnSpace_mem_coneSlab hp)).2.comp
    (preservesAt_space_of_det3_pos (det3_fderiv_turnSpace p))
    (((contMDiffOn_ballChart M false).contMDiffAt
      (isOpen_coneSlab.mem_nhds (turnSpace_mem_coneSlab hp))).mdifferentiableAt (by simp))
    ((contDiff_turnSpace.differentiable (by simp)) p).mdifferentiableAt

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
  have hpre : IsPreconnected (Set.univ : Set M.W.carrier) := by
    rw [← hemb.isInducing.isPreconnected_image, Set.image_univ, hrange]
    exact convex_spaceBall.isPreconnected
  exact { isPreconnected_univ := hpre, toNonempty := ⟨M.σ 0⟩ }

variable {C : Type u}

/-- Near the bottom face the cube runs along the collar of the ball read backwards. -/
theorem isProductEnd_capChart (B : Boundary C) (a : B.pts) :
    IsProductEnd M.W.reverse.inCollar coneSlab (capChart M) false a.1 (faceMark B a) := by
  refine ⟨rfl, rfl, facePoint, fun u => u, univ, 1 / 16, isOpen_univ, mem_univ _,
    by norm_num, continuousOn_id, fun u hu => ⟨hu.1, by linarith [hu.2]⟩, ?_, rfl, rfl,
    fun q _ u hu => ?_⟩
  · have h : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) := tendsto_id
    simpa [level] using h.mono_left nhdsWithin_le_nhds
  · have hmem : ((q.1, q.2, u) : ℝ × ℝ × ℝ) ∈ coneSlab := ⟨hu.1, by linarith [hu.2]⟩
    refine ⟨hmem, M.isSpaceModel.2.1 ?_⟩
    have hc : (Manifold.halfLineMk u).1 0 = u := by simp [Manifold.halfLineMk, hu.1.le]
    show M.ι (capChart M _) = M.ι (M.W.outCollar _)
    rw [capChart, ι_ballChart M (turnSpace_mem_coneSlab hmem),
      M.ι_outCollar _ (by rw [hc]; linarith [hu.2]), hc, ballCone_eq]
    simp [coneTime, spacePoint, facePoint, squarePoint, quarterTurn, turnSpace]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {B : Boundary C}

/-- The graph of a drawing in the ball read backwards. -/
def capDrawnGraph (D : Diagram B (Boundary.empty : Boundary C)) :
    CobordismGraph (S := faceSphere B) (S' := (DecoratedSurface.empty : DecoratedSurface C))
      M.W.reverse where
  bottom := B
  top := Boundary.empty
  diagram := D
  nhd := coneSlab
  chart _ := capChart M
  isOpen_nhd := isOpen_coneSlab
  support_subset_nhd _ hp := hp.2.2
  contMDiffOn_chart _ := contMDiffOn_capChart M
  injOn_chart _ := injOn_capChart M
  preservesAt_chart _ _ hp := preservesAt_capChart M hp
  bottom_end a ha := ⟨_, ⟨⟨a, ha⟩, rfl⟩, ⟨(0, 0, 1 / 2), by norm_num [coneSlab]⟩,
    isProductEnd_capChart M B ⟨a, ha⟩⟩
  marks_bottom := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, a.2, ⟨(0, 0, 1 / 2), by norm_num [coneSlab]⟩, isProductEnd_capChart M B a⟩
  top_end a ha := ha.elim
  marks_top p hp := hp.elim

/-- **The ball read backwards with a drawing.** -/
def drawnCap (D : Diagram B (Boundary.empty : Boundary C)) :
    DecoratedCobordism (faceSphere B) (DecoratedSurface.empty : DecoratedSurface C) :=
  ⟨M.W.reverse, capDrawnGraph M D, 0⟩

/-- The figure of the graph. -/
theorem figure_capDrawnGraph (D : Diagram B (Boundary.empty : Boundary C)) :
    (capDrawnGraph M D).figure =
      Figure.image (𝓡∂ (2 + 1)) (capChart M)
        ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2) := by
  have : Nonempty (capDrawnGraph M D).nhd.Nonempty :=
    ⟨⟨(0, 0, 1 / 2), by norm_num [capDrawnGraph, coneSlab]⟩⟩
  show (⨆ _ : (capDrawnGraph M D).nhd.Nonempty,
    Figure.image (𝓡∂ (2 + 1)) (capChart M)
      ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2)) = _
  exact iSup_const

/-- It is admissible, as it meets the incoming sphere. -/
theorem isAdmissible_drawnCap (D : Diagram B (Boundary.empty : Boundary C)) :
    (drawnCap M D).IsAdmissible := by
  intro x hx
  have : PreconnectedSpace (drawnCap M D).toBordismB.carrier :=
    (connectedSpace_model M).toPreconnectedSpace
  rw [PreconnectedSpace.connectedComponent_eq_univ x, Set.univ_disjoint] at hx
  have : Nonempty (faceSphere B).surface.carrier :=
    inferInstanceAs (Nonempty (ClosedOrientedManifold.sphere 2).carrier)
  exact absurd hx (range_nonempty _).ne_empty

end BordismPresentation.ModularFunctor

end
