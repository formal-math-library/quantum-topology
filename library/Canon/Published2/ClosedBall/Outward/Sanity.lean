/-
Tests for the outward normal in front of the frames of the unit sphere.
-/
import Canon.Lemmas.Links2.SpinStructure.OpenFrames
import Canon.Lemmas.Links2.SpinStructure.VectorSpace
import Canon.Lemmas.Manifold.CircleSpinCount
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Manifold.Models.ClosedBallOutward
import Canon.Manifold.SpinBoundary
import Canon.Published2.ClosedBall.Basic.Sanity
import Canon.Published2.ClosedBall.Outward

/-!
# Tests for the unit sphere as the boundary of the closed unit ball

* the outward normal points out of the ball; the vectors of a frame with the outward normal in
  front;
* the sphere with the induced spin structure is the spin boundary of the ball in the sense of
  `Manifold.SpinStructureB.IsBoundaryOf`;
* the spin structure that the disc induces on the circle is `-1` on the loop of unit tangent
  vectors; the circle has another spin structure, which no spin structure of the disc induces.
-/

namespace Published2.ClosedBall.OutwardSanity

open scoped Manifold
open Manifold Module Published2.OrientedFrames

/-- Property. A tangent vector of the ball at a point `z` of the unit sphere points out of the ball
if its image in `ℝⁿ` is `z`. -/
theorem isOutwardPointing_of_mfderiv_val {n : ℕ} [NeZero n] {z : ClosedBall n} (hz : ‖z.val‖ = 1)
    {ν : TangentSpace (𝓡∂ n) z} (hν : mfderiv (𝓡∂ n) (𝓡 n) val z ν = z.val) :
    IsOutwardPointing (𝓡∂ n) z ν := by
  obtain ⟨Φ, hΦ, -⟩ := BasicSanity.exists_diffeomorph_closedBall (n := n)
  obtain ⟨y, rfl⟩ := Φ.symm.surjective z
  have hy : (Φ.symm y).val = y.val := by
    rw [← hΦ, Φ.apply_symm_apply]
  have hd : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) Φ.symm y := Φ.symm.mdifferentiable (by simp) y
  have h1 := (Manifold.ClosedBall.isOutwardPointing_outward (p := y) (hy ▸ hz)).map_mfderiv hd
    (Φ.symm.mfderivToContinuousLinearEquiv (by simp) y).bijective ((isBoundaryPoint_iff _).2 hz)
  have h2 : mfderiv (𝓡∂ n) (𝓡 n) val (Φ.symm y)
      (mfderiv (𝓡∂ n) (𝓡∂ n) Φ.symm y (Manifold.ClosedBall.outward y)) = y.val := by
    have h3 := mfderiv_comp y ((isSmoothDomain (n := n)).contMDiff.mdifferentiableAt (by simp)) hd
    have h4 : (val : ClosedBall n → _) ∘ Φ.symm = Manifold.ClosedBall.val := funext fun x => by
      rw [Function.comp_apply, ← hΦ, Φ.apply_symm_apply]
    rw [h4] at h3
    exact (congrArg (fun L => L (Manifold.ClosedBall.outward y)) h3).symm.trans
      (Manifold.ClosedBall.mvfderiv_val_outward y)
  rwa [OrientedFrameBundle.injective_mfderiv_of_preserves preserves_val _
    ((hν.trans hy).trans h2.symm)]

/-- Property. The outward normal points out of the ball. -/
theorem isOutwardPointing_outwardNormal {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsOutwardPointing (𝓡∂ (n + 1)) (ofSphere x) (outwardNormal x) :=
  isOutwardPointing_of_mfderiv_val (z := ofSphere x) (norm_eq_of_mem_sphere x)
    (mfderiv_val_outwardNormal x)

/-- Value. The first vector of a frame in the image is the outward normal, whose image in `ℝⁿ⁺¹` is
the point `x` of the sphere. -/
theorem vec_outwardFrame_zero {n : ℕ} (p : OrientedFrameBundle (sphereOrientation n))
    (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) (hk : (k : ℕ) = 0) :
    mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) val (ofSphere p.1.1) ((outwardFrame n p).vec k) =
      (p.1.1 : EuclideanSpace ℝ (Fin (n + 1))) := by
  obtain rfl : k = finCongr finrank_euclideanSpace_fin.symm 0 := Fin.ext hk
  exact mfderiv_val_outwardNormal p.1.1

/-- Value. The other vectors are the vectors of the frame of the sphere. -/
theorem vec_outwardFrame_succ {n : ℕ} (p : OrientedFrameBundle (sphereOrientation n))
    (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))))
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (hk : (k : ℕ) = i + 1) :
    (outwardFrame n p).vec k = mfderiv (𝓡 n) (𝓡∂ (n + 1)) ofSphere p.1.1 (p.vec i) := by
  obtain rfl : k = finCongr finrank_euclideanSpace_fin.symm
    (finCongr finrank_euclideanSpace_fin i).succ := Fin.ext hk
  refine congrArg (fun v : TangentBundle (𝓡∂ (n + 1)) (ClosedBall (n + 1)) =>
    (v.2 : EuclideanSpace ℝ (Fin (n + 1))))
      (a₁ := tangentMap (𝓡 n) (𝓡∂ (n + 1)) ofSphere (p.1.2 i))
      (a₂ := ⟨ofSphere p.1.1, mfderiv (𝓡 n) (𝓡∂ (n + 1)) ofSphere p.1.1 (p.vec i)⟩) ?_
  rw [← OrientedFrameBundle.totalSpaceMk_vec p]
  rfl

attribute [local instance] connectedSpace_sphere connectedSpace

/-- Link. The sphere with the induced spin structure is the spin boundary of the ball. -/
theorem isBoundaryOf_boundarySpin {n : ℕ} [NeZero n]
    {p₀ : OrientedFrameBundle (sphereOrientation n)}
    (σ : SpinStructureB (orientation (n + 1)) (outwardFrame n p₀)) :
    (boundarySpin σ).IsBoundaryOf ofSphere (outwardFrame n) σ := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  refine ⟨contMDiff_ofSphere.of_le (by simp), .of_comp contMDiff_ofSphere.continuous
    continuous_subtype_val Topology.IsEmbedding.subtypeVal, Set.ext fun z => ?_,
    ⟨hd, fun p => ⟨rfl, ?_, fun i => ?_⟩, fun x _ _ _ => OrientedFrameBundle.exists_proj_eq _ ?_ x⟩,
    fun g => rfl⟩
  · refine Iff.trans ?_ (isBoundaryPoint_iff z).symm
    exact ⟨by rintro ⟨x, rfl⟩; exact norm_eq_of_mem_sphere x, fun hz =>
      ⟨⟨z.val, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩
  · exact isOutwardPointing_of_mfderiv_val (z := ofSphere p.1.1) (norm_eq_of_mem_sphere p.1.1)
      (vec_outwardFrame_zero p _ rfl)
  · rw [← vec_outwardFrame_succ p (Fin.cast hd i.succ) i rfl]
    exact (OrientedFrameBundle.totalSpaceMk_vec _ _).symm
  · rw [finrank_euclideanSpace_fin]
    exact Nat.pos_of_neZero n

/-- Value. The spin structure that the disc induces on the circle is `-1` on the loop of unit
tangent vectors of the circle. -/
theorem boundarySpin_circleTangentLoop {p₀ : OrientedFrameBundle (sphereOrientation 1)}
    (σ : SpinStructureB (orientation 2) (outwardFrame 1 p₀))
    {g : FundamentalGroup (OrientedFrameBundle (sphereOrientation 1)) p₀}
    (hg : FundamentalGroup.RepresentsLoop g circleTangentLoop) : (boundarySpin σ).1 g = -1 := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr hn.symm)
  let q : OrientedFrameBundle (Manifold.Orientation.euclidean 2) :=
    ⟨((0 : EuclideanSpace ℝ (Fin 2)), fun i => ⟨0, b i⟩), b, Basis.orientation_reindex _ _,
      fun _ => rfl⟩
  have : ContractibleSpace (ClosedBall 2) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      (Metric.nonempty_closedBall.2 zero_le_one)
  let v : C(ClosedBall 2, EuclideanSpace ℝ (Fin 2)) := ⟨val, continuous_subtype_val⟩
  have hv : ContMDiff (𝓡∂ 2) (𝓡 2) 1 v := isSmoothDomain.contMDiff.of_le (by simp)
  have hve : Topology.IsEmbedding v := Topology.IsEmbedding.subtypeVal
  obtain ⟨s, hs⟩ := exists_lift_differential (preserves_val (n := 2)) hv hve
    ((SpinStructure.constantFraming q).comp v) fun x => ⟨x, rfl⟩
  have hs' : ∀ x, projection _ (s x) = x := fun x =>
    Subtype.ext (congrArg (fun c : C(ClosedBall 2, OrientedFrameBundle
      (Manifold.Orientation.euclidean 2)) => projection _ (c x)) hs)
  let i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := finCongr hn.symm 0
  let j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := finCongr hn.symm 1
  have hij : i ≠ j := fun e => absurd ((finCongr hn.symm).injective e) (by decide)
  refine SpinStructure.framing_apply_turned hs' (fun γ g hγ =>
    SpinStructure.apply_framing_of_simplyConnectedSpace hs' σ γ hγ) hij
    ⟨fun z => ofSphere (circlePoint z), contMDiff_ofSphere.continuous.comp continuous_circlePoint⟩
    (fun z => ?_) (hg.map (outwardFrame 1))
  refine (OrientedFrameBundle.isEmbedding_push preserves_val hv hve).injective ?_
  have h1 := congrArg (fun c => c z) (OrientedFrameBundle.pushMap_comp_rotationLoop
    (hf := preserves_val) (hc := hv) (h := rfl) (s (ofSphere (circlePoint z))) hij)
  refine Eq.trans ?_ h1.symm
  have h2 : OrientedFrameBundle.pushMap preserves_val hv rfl (s (ofSphere (circlePoint z))) =
      SpinStructure.constantFraming q (v (ofSphere (circlePoint z))) :=
    congrArg (fun c : C(ClosedBall 2, OrientedFrameBundle (Manifold.Orientation.euclidean 2)) =>
      c (ofSphere (circlePoint z))) hs
  rw [h2]
  have h3 : b i = EuclideanSpace.single 0 1 := by
    rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    exact EuclideanSpace.basisFun_apply _ _ _
  have h4 : b j = EuclideanSpace.single 1 1 := by
    rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    exact EuclideanSpace.basisFun_apply _ _ _
  refine OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun m => ?_
  refine (OrientedFrameBundle.vec_pushMap (hf := preserves_val) (hc := hv) (h := rfl)
    (outwardFrame 1 (circleTangentLoop z)) m).trans ?_
  have key : ∀ x y : ℝ, !₂[x, y] = x • b i + y • b j := fun x y => by
    rw [h3, h4]
    ext k
    fin_cases k <;> simp
  by_cases hm : m = i
  · subst hm
    refine (vec_outwardFrame_zero (circleTangentLoop z) i rfl).trans ((key _ _).trans ?_)
    change (z : ℂ).re • b i + (z : ℂ).im • b j = if i = i then (z : ℂ).re • b i + (z : ℂ).im • b j
      else if i = j then -(z : ℂ).im • b i + (z : ℂ).re • b j else b i
    rw [if_pos rfl]
  · obtain rfl : m = j := by
      have h5 := m.2
      have h6 : (m : ℕ) ≠ 0 := fun e => hm (Fin.ext e)
      exact Fin.ext (show (m : ℕ) = 1 by omega)
    refine (congrArg (mfderiv (𝓡∂ 2) (𝓡 2) val (ofSphere (circlePoint z)))
      (vec_outwardFrame_succ (circleTangentLoop z) j ⟨0, by simp⟩ rfl)).trans
        ((mfderiv_val_mfderiv_ofSphere (circlePoint z) _).trans
          ((mvfderiv_coe_circleVelocity z).trans ((key _ _).trans ?_)))
    change -(z : ℂ).im • b i + (z : ℂ).re • b j = if j = i then
      (z : ℂ).re • b i + (z : ℂ).im • b j
      else if j = j then -(z : ℂ).im • b i + (z : ℂ).re • b j else b j
    rw [if_neg hm, if_pos rfl]

/-- Non-example. The circle has a spin structure that no spin structure of the disc induces. -/
theorem exists_forall_boundarySpin_ne :
    ∃ τ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1), ∀ σ, boundarySpin σ ≠ τ := by
  have hg := FundamentalGroup.representsLoop_circleClass circleTangentLoop
  obtain ⟨τ₁, τ₂, hne, -⟩ := Nat.card_eq_two_iff.1
    (SpinStructureB.natCard_circle (circleTangentLoop 1))
  by_contra! h
  obtain ⟨σ₁, rfl⟩ := h τ₁
  obtain ⟨σ₂, rfl⟩ := h τ₂
  exact hne (SpinStructureB.eq_of_apply_circleClass_eq ((boundarySpin_circleTangentLoop σ₁ hg).trans
    (boundarySpin_circleTangentLoop σ₂ hg).symm))

end Published2.ClosedBall.OutwardSanity
