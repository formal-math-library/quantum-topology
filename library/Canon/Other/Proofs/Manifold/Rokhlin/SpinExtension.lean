import Canon.Other.Proofs.Manifold.ManifoldSpinStructure
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Spin structures extending over a bordism

A frame of the incoming boundary of a bordism is completed by the inward normal of the collar, and
a spin structure of the bordism is so restricted to the boundary.

## Main definitions

* `Canon.Bordism.boundaryFrame W e`: a frame of the incoming boundary followed by the inward
  normal of its collar;
* `Canon.Bordism.IsSpinExtension W τ σ`: the spin structure `τ` on `W` restricts to `σ` on the
  incoming boundary.
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

variable {M N : ClosedOrientedManifold 3} (W : Bordism M N)

/-- The inward unit vector of the half-line. -/
def halfLineUnit : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- The collar's differential of a pair made of a tangent vector of the incoming boundary and a
multiple `t` of the inward vector, at the zero section. -/
def collarTangent (v : TangentBundle (𝓡 3) M.carrier) (t : ℝ) :
    TangentBundle (collarModel 3) W.carrier :=
  tangentMap (collarModel 3) (collarModel 3) W.inCollar
    ((equivTangentBundleProd (𝓡 3) M.carrier (𝓡∂ 1) (EuclideanHalfSpace 1)).symm
      (v, ⟨0, t • halfLineUnit⟩))

/-- A frame of the incoming boundary, carried into the bordism by the collar and followed by the
inward normal. -/
def boundaryTuple (e : Fin 3 → TangentBundle (𝓡 3) M.carrier) :
    Fin 4 → TangentBundle (collarModel 3) W.carrier :=
  Fin.snoc (fun i => W.collarTangent (e i) 0)
    (W.collarTangent ⟨(e 0).proj, 0⟩ 1)

theorem continuous_boundaryTuple : Continuous W.boundaryTuple := by
  have hc : Continuous (tangentMap (collarModel 3) (collarModel 3) W.inCollar) :=
    W.isLocalDiffeomorph_inCollar.contMDiff.continuous_tangentMap (by simp)
  have hp : Continuous (equivTangentBundleProd (𝓡 3) M.carrier (𝓡∂ 1)
      (EuclideanHalfSpace 1)).symm :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  have h : ∀ t : ℝ, Continuous fun v => W.collarTangent v t := fun t =>
    hc.comp (hp.comp (continuous_id.prodMk continuous_const))
  refine continuous_pi fun i => Fin.lastCases ?_ (fun j => ?_) i
  · simp only [boundaryTuple, Fin.snoc_last]
    exact (h 1).comp ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3)) (n := 0)
      (IB := 𝓡 3)).continuous.comp
        ((FiberBundle.continuous_proj _ _).comp (continuous_apply 0)))
  · simp only [boundaryTuple, Fin.snoc_castSucc]
    exact (h 0).comp (continuous_apply j)

theorem collarTangent_proj (v : TangentBundle (𝓡 3) M.carrier) (t : ℝ) :
    (W.collarTangent v t).proj = W.inCollar (v.proj, 0) :=
  rfl

theorem collarTangent_snd {v : TangentBundle (𝓡 3) M.carrier} {x : M.carrier} (h : v.proj = x)
    (t : ℝ) :
    ((W.collarTangent v t).2 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) =
      differential (collarModel 3) (collarModel 3) W.inCollar (x, 0) (v.2, t • halfLineUnit) := by
  subst h
  rfl

theorem isPositiveTangentFrame_boundaryTuple {e : Fin 3 → TangentBundle (𝓡 3) M.carrier}
    (he : IsPositiveTangentFrame M.orientation e) :
    IsPositiveTangentFrame W.orientation (W.boundaryTuple e) := by
  obtain ⟨x, h3, hx, hpos⟩ := he
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) = 4 := by simp
  refine ⟨W.inCollar (x, 0), h4, fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [boundaryTuple, Fin.snoc_last, collarTangent_proj]; simp [hx]
    | cast j => rw [boundaryTuple, Fin.snoc_castSucc, collarTangent_proj, hx]
  · obtain ⟨hd, hA⟩ := W.isOrientationPreserving_inCollar (x, 0)
    set v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3) :=
      fun i => (e (Fin.cast h3 i)).2 with hv
    set w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) → EuclideanSpace ℝ (Fin 1) :=
      fun _ => halfLineUnit with hw
    have hwpos : IsPositiveFrame (euclideanOrientation 1) w := by
      have : w = (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
          (finCongr finrank_euclideanSpace_fin.symm) := by
        funext i
        simp [hw, halfLineUnit, Subsingleton.elim (Fin.cast (finrank_euclideanSpace_fin (n := 1) (𝕜 := ℝ)) i) 0]
      rw [this]
      exact isPositiveFrame_orientation_self _
    have key := (hA (prodFrame v w)).1
      ((isPositiveFrame_prodOrientation_iff _ _ v w).2 (Or.inl ⟨hpos, hwpos⟩))
    refine (iff_of_eq (congrArg _ (funext fun i => ?_))).2 key
    have hs : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    obtain ⟨s, hs'⟩ := (prodFrameEquiv (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 1))).surjective (Fin.cast hd i)
    rcases s with a | b
    · have hi : Fin.cast h4 i = Fin.castSucc (Fin.cast h3 a) := by
        apply Fin.ext
        have := congrArg Fin.val hs'
        simp [prodFrameEquiv] at this ⊢
        omega
      show ((W.boundaryTuple e (Fin.cast h4 i)).2 :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) = _
      rw [hi, boundaryTuple, Fin.snoc_castSucc, collarTangent_snd W (hx _), frameMap, ← hs']
      simp [prodFrame, hv, differential]
      rfl
    · have hi : Fin.cast h4 i = Fin.last 3 := by
        apply Fin.ext
        have := congrArg Fin.val hs'
        have hb := b.isLt
        simp [prodFrameEquiv] at this ⊢
        omega
      show ((W.boundaryTuple e (Fin.cast h4 i)).2 :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) = _
      rw [hi, boundaryTuple, Fin.snoc_last, collarTangent_snd W (x := x) (by simp [hx]), frameMap,
        ← hs']
      simp [prodFrame, hw, differential]
      rfl

/-- A positive frame of the incoming boundary followed by the inward normal of its collar, as a
positive frame of the bordism. -/
def boundaryFrame : C(PositiveFrames M.orientation 3, PositiveFrames W.orientation 4) :=
  ⟨fun e => ⟨W.boundaryTuple e.1, W.isPositiveTangentFrame_boundaryTuple e.2⟩,
    (W.continuous_boundaryTuple.comp continuous_subtype_val).subtype_mk _⟩

/-- The spin structure `τ` on the bordism restricts to `σ` on the incoming boundary: the
monodromy of a curve of boundary frames is that of the curve of frames followed by the inward
normal.


-/
def IsSpinExtension (τ : ManifoldSpinStructure W.orientation 4)
    (σ : ManifoldSpinStructure M.orientation 3) : Prop :=
  τ.monodromy.comp (singularHomologyMap 1 W.boundaryFrame) = σ.monodromy

end Bordism

end Canon

end
