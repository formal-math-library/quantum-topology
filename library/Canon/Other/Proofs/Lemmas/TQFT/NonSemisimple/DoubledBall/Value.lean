import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DoubledBall.Cobordism
import Canon.Other.Proofs.TQFT.NonSemisimple.ClosedValue

/-!
# The value of the sphere with the round circle

The sphere with the round circle of colour `V₀` is its one component, whose invariant is the
modified dimension of `V₀`; so its value is not zero.

## Main results

* `Canon.DoubledBall.exists_isZValue_closed`.
-/

noncomputable section

open CategoryTheory Set Function Canon.Manifold
open scoped Manifold ContDiff

namespace Canon.DoubledBall

open UnrolledWeightModule
open ClosedGreatCircle (toBordism)

variable (r : ℕ) [r.AtLeastTwo]

/-- The complement of the circle in the sphere, in that of the bordism. -/
private def push :
    C(↥(DoubledArc.sphereGraph (BallArc.colour r)).imageᶜ, (closed r).Complement) :=
  ⟨fun q ↦ ⟨toBordism q.1, fun h ↦ q.2 <| (mem_sphereGraph_image r).2 <| by
      rw [← toBordism.symm_apply_apply q.1]
      exact (mem_closedGraph_image r).1 h⟩,
    (toBordism.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The component: the sphere with the circle and the class pulled back. -/
private def component : ColouredTriple r :=
  ⟨GreatCircle.sphereManifold, DoubledArc.sphereGraph (BallArc.colour r), rfl,
    (RelativeCohomologyOne.toHomologyHom (closed r).omega).comp
      (singularHomologyMap 1 (push r))⟩

private theorem isCompatible_component : (component r).IsCompatible := by
  rintro (e | e) γ hγ
  swap
  · exact e.elim0
  obtain rfl : e = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hc, hsa⟩, hw⟩ := hγ
  have hm : IsMeridianLoop ClosedGreatCircle.bordism.orientation (closedGraph r).image
      ((closedGraph r).curve (Sum.inl (0 : Fin 1))) univ ((push r).comp γ) := by
    refine ⟨toBordism ∘ φ, fun x ↦ (hloc x).comp _ _ (toBordism.isLocalDiffeomorph _),
      toBordism.injective.comp hinj,
      (isOrientationPreserving_closedBordismDiffeomorph 2 GreatCircle.sphereManifold).comp hor
        (toBordism.mdifferentiable (by simp))
        (fun x ↦ (hloc x).contMDiffAt.mdifferentiableAt (by simp)),
      fun x ↦ ((Set.ext_iff.1 (EmbeddedRibbonGraph.image_map _ _ _ _) _).trans
        toBordism.injective.mem_set_image).trans (hK x),
      ⟨s, hs, hc, fun z ↦ ⟨(hsa z).1, (congrArg toBordism (hsa z).2).trans
        ((DoubledArc.sphereGraph (BallArc.colour r)).curve_map _ _ _ _ _).symm⟩⟩,
      fun w ↦ congrArg toBordism (hw w)⟩
  have h := (closed r).omega_meridian (Sum.inl (0 : Fin 1)) _ hm
  show weightDegree (RelativeCohomologyOne.toHomologyHom (closed r).omega
    (singularHomologyMap 1 (push r) (loopHomologyClass γ))) _
  exact Eq.mpr (congrArg (fun x ↦ weightDegree
    (RelativeCohomologyOne.toHomologyHom (closed r).omega x) _)
    (singularHomologyMap_loopHomologyClass (push r) γ)) h

/-- The sphere is the one component of the closed cobordism. -/
private theorem isComponentDecomposition_component :
    (closed r).IsComponentDecomposition (n := 1) (fun _ ↦ component r) fun _ ↦ toBordism := by
  have hs : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  refine ⟨fun _ ↦ inferInstanceAs (ConnectedSpace SphereThree),
    fun _ ↦ toBordism.isLocalDiffeomorph,
    fun _ ↦ isOrientationPreserving_closedBordismDiffeomorph 2 GreatCircle.sphereManifold,
    ⟨fun a b h ↦ ?_, fun x ↦ ⟨⟨0, toBordism.symm x⟩, toBordism.apply_symm_apply x⟩⟩, ?_, ?_, ?_,
    fun _ ↦ ⟨push r, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    obtain rfl : i = j := Subsingleton.elim _ _
    obtain rfl : x = y := toBordism.injective h
    rfl
  · refine Eq.trans (b := toBordism '' (DoubledArc.sphereGraph (BallArc.colour r)).image) ?_
      (iUnion_const _).symm
    exact (DoubledArc.sphereGraph (BallArc.colour r)).image_map toBordism.contMDiff
      toBordism.injective fun x ↦ (toBordism.mfderivToContinuousLinearEquiv (by simp) x).injective
  · have h1 : IsEmpty (Fin (closed r).graph.numCoupons) := inferInstanceAs (IsEmpty (Fin 0))
    have h2 : IsEmpty (Fin (component r).graph.numCoupons) := inferInstanceAs (IsEmpty (Fin 0))
    exact (range_eq_empty _).trans (iUnion_eq_empty.2 fun _ ↦ range_eq_empty _).symm
  refine Eq.trans (b := (DoubledArc.sphereGraph (BallArc.colour r)).strandsAlong (collarModel 2)
    toBordism univ) ?_ (iUnion_const _).symm
  let T := DoubledArc.sphereGraph (BallArc.colour r)
  have key : ∀ e : T.Strand, ∀ t ∈ T.domain e,
      ((closed r).graph.strandColour e,
        (⟨id ((closed r).graph.curve e t), differential (collarModel 2) (collarModel 2) id
          ((closed r).graph.curve e t) ((closed r).graph.band e t).2⟩ :
            TangentBundle (collarModel 2) (closed r).Carrier),
        (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2) id
          ((closed r).graph.curve e t) ((closed r).graph.velocity e t)) '' Ioi 0) =
      (T.strandColour e,
        (⟨toBordism (T.curve e t), differential (𝓡 3) (collarModel 2) toBordism (T.curve e t)
          (T.band e t).2⟩ : TangentBundle (collarModel 2) (closed r).Carrier),
        (fun a : ℝ ↦ a • differential (𝓡 3) (collarModel 2) toBordism (T.curve e t)
          (T.velocity e t)) '' Ioi 0) := by
    intro e t ht
    have hid : ∀ (p : (closed r).Carrier) (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (collarModel 2) id p v = v :=
      fun p v ↦ DFunLike.congr_fun mfderiv_id v
    refine Prod.ext (by rcases e with e | e <;> rfl) (Prod.ext ?_ ?_)
    · refine Eq.trans (b := (closedGraph r).band e t) ?_ ((T.band_map _ _ _ e t).trans rfl)
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (hid _ _))
    · exact image_congr fun a _ ↦ congrArg (a • ·) ((hid _ _).trans
        (T.velocity_map (f := toBordism) toBordism.contMDiff toBordism.injective
          (fun x ↦ (toBordism.mfderivToContinuousLinearEquiv (by simp) x).injective) e ht))
  ext q
  constructor
  · rintro ⟨e, t, ht, -, rfl⟩
    exact ⟨e, t, ht, trivial, key e t ht⟩
  · rintro ⟨e, t, ht, -, rfl⟩
    exact ⟨e, t, ht, trivial, (key e t ht).symm⟩

/-- For `r` not divisible by `4` the sphere with the round circle has a value other than zero. -/
theorem exists_isZValue_closed (hr : ¬ 4 ∣ r) : ∃ z ≠ 0, (closed r).IsZValue z := by
  have h0 : (0 : ℂ) ∈ typicalParameters r := Or.inr ⟨0, by simp⟩
  refine ⟨_, ?_, 1, fun _ ↦ component r, fun _ ↦ toBordism, fun _ ↦ modifiedDim r 0,
    isComponentDecomposition_component r,
    fun _ ↦ DoubledArc.isExtendedCGPInvariant hr h0 _ (isCompatible_component r), rfl⟩
  have h : (Real.sqrt (halfOrder r) : ℂ) ≠ 0 := by
    have : halfOrder r ≠ 0 := by
      have : 2 ≤ r := Nat.AtLeastTwo.prop
      rw [halfOrder]; split_ifs <;> omega
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ ?_) (pow_ne_zero _ ?_))
    (pow_ne_zero _ ?_)) (Finset.prod_ne_zero_iff.2 fun _ _ ↦ modifiedDim_ne_zero h0)
  · simp [cgpDelta, qPow, Complex.exp_ne_zero]
  · simp [cgpEta, h, hr0]
  · simp [cgpLambda, h, hr0]

end Canon.DoubledBall

end
