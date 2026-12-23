import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.DoubledArc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ClosedCircleCobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DoubledBall.Arc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Rescale

/-!
# The two balls and the sphere they make

The ball with the orthogonal arc, its band scaled to the field towards the centre, and the
three-sphere with the round circle, as decorated cobordisms; the class of the sphere is the
winding about the circle.

## Main definitions

* `Canon.DoubledBall.ball`, `Canon.DoubledBall.closed`.
-/

noncomputable section

open CategoryTheory Set Function Metric Module Canon.Manifold
open scoped Manifold ContDiff Topology Real

namespace Canon.DoubledBall

open ClosedGreatCircle (toBordism)
open DecoratedSurface (turnDegree gradingSphere)

variable (r : ℕ) [r.AtLeastTwo]

/-- The ball with the arc, its band scaled. -/
def ball : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0) :=
  (BallArc.cobordism r).rescale (f := fun _ ↦ bandScale)
    ⟨fun _ ↦ contDiff_bandScale.contDiffOn, fun i ↦ i.elim0, fun _ t _ ↦ bandScale_pos t⟩

/-- It is the ball with the arc up to diffeomorphism. -/
theorem isDiffeomorphic_ball : (BallArc.cobordism r).IsDiffeomorphic (ball r) :=
  DecoratedCobordism.isDiffeomorphic_rescale _ _

/-- The round circle in the bordism between empty surfaces on the sphere. -/
def closedGraph : EmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) (collarModel 2) ClosedGreatCircle.bordism.carrier :=
  (DoubledArc.sphereGraph (BallArc.colour r)).map toBordism.contMDiff toBordism.injective
    fun x ↦ (toBordism.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The circle is the zero set of its equation. -/
theorem mem_sphereGraph_image {q : SphereThree} :
    q ∈ (DoubledArc.sphereGraph (BallArc.colour r)).image ↔ circleMap q.1 = 0 := by
  constructor
  · rintro (h | h)
    · obtain ⟨e | e, t, -, rfl⟩ := mem_iUnion.1 h
      · rw [DoubledArc.curve_sphereGraph]
        show circleMap (spherePoint (DoubledArc.curve t)) = 0
        rw [spherePoint_curve, circleMap_eq_zero_iff]
        simp
      · exact e.elim0
    · exact (mem_iUnion.1 h).choose.elim0
  · intro h
    obtain ⟨t, ht⟩ := exists_spherePoint_curve (mem_sphere_zero_iff_norm.1 q.2) h
    exact Or.inl (mem_iUnion.2 ⟨.inl (0 : Fin 1), t, trivial,
      (DoubledArc.curve_sphereGraph _ _ t).trans (Subtype.ext ht)⟩)

theorem mem_closedGraph_image {x : ClosedGreatCircle.bordism.carrier} :
    x ∈ (closedGraph r).image ↔ circleMap (toBordism.symm x).1 = 0 := by
  rw [← mem_sphereGraph_image r]
  refine (Set.ext_iff.1 (EmbeddedRibbonGraph.image_map _ _ _ _) x).trans ?_
  conv_lhs => rw [← toBordism.apply_symm_apply x]
  exact toBordism.injective.mem_set_image

theorem contDiff_circleMap : ContDiff ℝ ∞ circleMap := by
  have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) ↦ (5 / 3 * p 2 - 1, -p 1) := by fun_prop
  exact Complex.equivRealProdCLM.symm.contDiff.comp h

/-- The equation off the circle. -/
def unit : C(↥(closedGraph r).imageᶜ, {z : ℂ // z ≠ 0}) :=
  ⟨fun q ↦ ⟨circleMap (toBordism.symm q.1).1, fun h ↦ q.2 ((mem_closedGraph_image r).2 h)⟩,
    (contDiff_circleMap.continuous.comp (continuous_subtype_val.comp
      (toBordism.symm.continuous.comp continuous_subtype_val))).subtype_mk _⟩

theorem subsingleton_basePoints : (Subtype.val ⁻¹'
    (ClosedGreatCircle.bordism.inFace '' range (DecoratedSurface.empty r).basePoint ∪
      ClosedGreatCircle.bordism.outFace '' range (DecoratedSurface.empty r).basePoint) :
    Set ↥(closedGraph r).imageᶜ).Subsingleton := by
  simp [DecoratedSurface.empty]

/-- The class: the winding about the circle, with the degree of the colour on a turn. -/
def omega : RelativeCohomologyOne ↥(closedGraph r).imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹'
      (ClosedGreatCircle.bordism.inFace '' range (DecoratedSurface.empty r).basePoint ∪
        ClosedGreatCircle.bordism.outFace '' range (DecoratedSurface.empty r).basePoint)) :=
  CircleWinding.logClass (unit r) (subsingleton_basePoints r) (turnDegree r)

/-- At a point of the circle the equation is a submersion on the sphere. -/
theorem surjective_differential_circleMap {q : SphereThree} (h : circleMap q.1 = 0) :
    Surjective fun v ↦ fderiv ℝ circleMap q.1
      (differential (𝓡 3) (𝓡 4) (Subtype.val : SphereThree → _) q v) := fun w ↦ by
  obtain ⟨h1, h2⟩ := circleMap_eq_zero_iff.1 h
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set u : EuclideanSpace ℝ (Fin 4) :=
    (w.re * (3 / 4)) • centring q.1 + (-w.im) • EuclideanSpace.single 1 1 with hu
  obtain ⟨v, hv⟩ :
      u ∈ (mvfderiv (𝓡 3) (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) q).range := by
    refine (range_mvfderiv_subtypeVal (n := 3) q).ge ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hn := EuclideanSpace.norm_sq_eq q.1
    simp [Fin.sum_univ_four, mem_sphere_zero_iff_norm.1 q.2, h1, h2] at hn
    simp [hu, PiLp.inner_apply, Fin.sum_univ_four, centring, h1, h2]
    linear_combination (3 / 4 * w.re * (3 / 4)) * hn
  refine ⟨v, ?_⟩
  refine (congrArg (fderiv ℝ circleMap q.1) (hv : _ = u)).trans ?_
  have hd : HasDerivAt (fun a : ℝ ↦ circleMap (q.1 + a • u)) w 0 := by
    have hx : HasDerivAt (fun a : ℝ ↦ 5 / 3 * (q.1 2 + a * u 2) - 1) w.re 0 := by
      refine (((((hasDerivAt_id' (0 : ℝ)).mul_const (u 2)).const_add (q.1 2)).const_mul
        (5 / 3)).sub_const 1).congr_deriv ?_
      simp [hu, centring]
      ring
    have hy : HasDerivAt (fun a : ℝ ↦ -(q.1 1 + a * u 1)) w.im 0 := by
      refine ((((hasDerivAt_id' (0 : ℝ)).mul_const (u 1)).const_add (q.1 1)).fun_neg).congr_deriv ?_
      simp [hu, centring]
    refine ((hx.ofReal_comp.add (hy.ofReal_comp.mul_const Complex.I)).congr_deriv ?_)
      |>.congr_of_eventuallyEq (.of_forall fun a ↦ ?_)
    · exact Complex.re_add_im w
    · apply Complex.ext <;> simp [circleMap]
  exact ((contDiff_circleMap.differentiable (by simp) q.1).hasFDerivAt.hasLineDerivAt u).unique hd

/-- A meridian of the circle has the degree of the colour. -/
theorem omega_meridian (γ : C(Circle, ↥(closedGraph r).imageᶜ))
    (hγ : IsMeridianLoop ClosedGreatCircle.bordism.orientation (closedGraph r).image
      ((closedGraph r).curve (Sum.inl (0 : Fin 1))) univ γ) :
    UnrolledWeightModule.weightDegree
      (RelativeCohomologyOne.toHomologyHom (omega r) (loopHomologyClass γ)) (BallArc.colour r) := by
  obtain ⟨φ, hφ, -, -, hK, -, hw⟩ := hγ
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set g : EuclideanSpace ℝ (Fin 3) → SphereThree := toBordism.symm ∘ φ
  have hval : ContMDiff (𝓡 3) (𝓡 4) ∞ (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_coe_sphere
  have hg : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x := fun x ↦
    (hφ x).comp _ _ (toBordism.symm.isLocalDiffeomorph _)
  have hgd : ContMDiff (𝓡 3) (𝓡 3) ∞ g := fun x ↦ (hg x).contMDiffAt
  set F : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ circleMap (g x).1
  have hF : ContDiff ℝ ∞ F :=
    contDiff_circleMap.comp (hval.comp hgd).contDiff
  have h0 : circleMap (g 0).1 = 0 := (mem_closedGraph_image r).1 ((hK 0).2 (by simp))
  have hsurj : Surjective (fderiv ℝ F 0) := fun w ↦ by
    obtain ⟨v, hv⟩ := surjective_differential_circleMap h0 w
    obtain ⟨u, hu⟩ := ((hg 0).mfderivToContinuousLinearEquiv (by simp)).surjective v
    refine ⟨u, ?_⟩
    have hc := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 3))
      ((hval (g 0)).mdifferentiableAt (by simp))
      ((hg 0).contMDiffAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    have hcF := fderiv_comp (0 : EuclideanSpace ℝ (Fin 3))
      (contDiff_circleMap.differentiable (by simp) _)
      ((hval.comp hgd).contDiff.differentiable (by simp) 0)
    refine (DFunLike.congr_fun hcF u).trans (Eq.trans ?_ hv)
    show fderiv ℝ circleMap (g 0).1 _ = fderiv ℝ circleMap (g 0).1 _
    refine congrArg _ ((DFunLike.congr_fun hc u).trans ?_)
    exact congrArg _ hu
  have haxis (z : ℝ) : F (id (z • EuclideanSpace.single 2 1)) = 0 :=
    (mem_closedGraph_image r).1 ((hK _).2 (by simp))
  obtain ⟨ε, hε, hfinj⟩ := exists_injOn_horizontal (F := F) contDiff_id
    (by simpa [fderiv_id] using surjective_id) hF.contDiffAt hsurj haxis
  have hzero : ∀ x, F (horizontal x) = 0 ↔ x = 0 := fun x ↦ by
    refine (mem_closedGraph_image r).symm.trans ((hK _).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
    · ext i; fin_cases i <;> simp [horizontal_apply] at h ⊢
      exacts [h.1, h.2]
    · subst h; simp
  set a : C(Circle, {z : ℂ // z ≠ 0}) := (unit r).comp γ with ha
  have hav : ∀ z, (a z : ℂ) = F (horizontal (CircleWinding.unitVector z)) := fun z ↦
    (congrArg (fun q ↦ circleMap (toBordism.symm q).1) (hw z)).trans
      (congrArg (fun v ↦ F v)
        (by ext i; fin_cases i <;> simp [horizontal_apply, CircleWinding.unitVector]))
  rw [omega, CircleWinding.toHomologyHom_logClass, ← ha]
  obtain ⟨m, hm⟩ := CircleWinding.exists_odd_increment_of_zero
    (hF.continuous.comp horizontal.continuous) hzero hε hfinj a hav
  rw [hm, show (2 * (m : ℂ) + 1) = ((2 * m + 1 : ℤ) : ℂ) by push_cast; ring,
    DecoratedSurface.turnDegree_mul]
  refine UnrolledWeightModule.weightDegree_highestWeightModule ?_
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨((r : ℤ) - 1) * m, ?_⟩)
  simp [UnrolledQuantumGroup.hwWeight]
  ring

theorem projective_colour : Projective (BallArc.colour r) := by
  have h := UnrolledWeightModule.projective_highestWeightModule_of_mul (r := r) 0
  rw [Int.cast_zero, zero_mul] at h
  exact h

/-- The sphere with the round circle coloured by `V₀`, of weight zero. -/
@[reducible]
def closed : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) where
  bordism := ClosedGreatCircle.bordism
  weight := 0
  graph := closedGraph r
  endEquiv := Equiv.equivOfIsEmpty (Fin 0) (Fin 0 ⊕ Fin 0)
  isMarkedEnd i := Fin.elim0 i
  image_inter_boundary := by
    have : IsEmpty (DecoratedSurface.empty r).surface.carrier := inferInstanceAs (IsEmpty Empty)
    have hb : (collarModel 2).boundary ClosedGreatCircle.bordism.carrier = ∅ := by
      rw [← toBordism.image_boundary (by simp),
        ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]
    rw [hb, inter_empty]
    simp [eq_empty_of_isEmpty]
  omega := omega r
  omega_inFace f h _ := DecoratedCobordism.ClosedExample.eq_of_empty _ _
  omega_outFace f h _ := DecoratedCobordism.ClosedExample.eq_of_empty _ _
  omega_meridian e γ hγ := by
    rcases e with e | e
    · obtain rfl : e = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact omega_meridian r γ hγ
    · exact e.elim0
  admissible x _ := by
    refine Or.inl ⟨Sum.inl (0 : Fin 1), projective_colour r, ?_⟩
    have hs : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
    have : ConnectedSpace GreatCircle.sphereManifold.carrier :=
      inferInstanceAs (ConnectedSpace SphereThree)
    have := ClosedManifold.preconnectedSpace GreatCircle.sphereManifold
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

end Canon.DoubledBall

end
