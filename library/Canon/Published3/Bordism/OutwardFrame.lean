/-
Frames at the outgoing end of a bordism, outward normal first.
-/
import Canon.Lemmas.Links3.Bordism.OutwardFrame
import Canon.Manifold.FrameBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Frames of a bordism at its outgoing end

A positive frame of the outgoing end of a bordism, preceded by an outward vector, is a positive
frame of the bordism: the boundary is oriented with the outward normal first.

## Main definitions

* `Published3.outwardVector W y`: the outward vector at a point of the outgoing end.
* `Published3.outwardFrame W`: the map of oriented frame bundles.
-/

open scoped Manifold ContDiff
open BordismB Manifold Module

noncomputable section

namespace Published3

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The outward vector at the point `y` of the outgoing end of the bordism `W`: the velocity with
which the collar of the end leaves `W`. -/
def outwardVector (W : BordismB M N) (y : N.carrier) : TangentBundle (𝓡∂ (m + 1)) W.carrier :=
  ⟨W.outEnd y, mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (halfLineMk 0, y)
    (-EuclideanSpace.single 0 1, 0)⟩

/-- The outward vector depends continuously on the point. -/
theorem continuous_outwardVector (W : BordismB M N) : Continuous (outwardVector W) := by
  have h1 : Continuous fun y : N.carrier =>
      (⟨(halfLineMk 0, y), (-EuclideanSpace.single 0 1, 0)⟩ :
        TangentBundle ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × N.carrier)) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1) (I' := 𝓡 m)
      (M' := N.carrier) (n := 0)).continuous.comp
      ((continuous_const (y := (⟨halfLineMk 0, -EuclideanSpace.single 0 1⟩ :
        TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)))).prodMk
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 m) : N.carrier → Type _) (IB := 𝓡 m)
          (n := 0)).continuous)
  exact (W.isLocalDiffeomorph_outCollar.contMDiff.continuous_tangentMap (by simp)).comp h1

/-- The vectors `(ν, v_1, …, v_m)` of the bordism `W` given by a frame `(v_1, …, v_m)` of its
outgoing end, with `ν` the outward vector. -/
def outwardVectors (W : BordismB M N) (p : OrientedFrameBundle N.orientation) :
    Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1) → TangentBundle (𝓡∂ (m + 1)) W.carrier :=
  Fin.cons (outwardVector W p.1.1) fun i => tangentMap (𝓡 m) (𝓡∂ (m + 1)) W.outEnd (p.1.2 i)

/-- The vectors `(ν, v_1, …, v_m)` form a positive frame of `W`. -/
theorem isOrientedFrame_outwardVectors (W : BordismB M N) (p : OrientedFrameBundle N.orientation) :
    IsOrientedFrame W.orientation
      (W.outEnd p.1.1, outwardVectors W p ∘ Fin.cast (by simp)) := by
  have hm : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
    finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp
  obtain ⟨b, hb, hv⟩ := p.2
  obtain ⟨c, hc, h0, hs⟩ := Links.exists_basis_outward W (halfLineMk 0) p.1.1 hm b hb
  refine ⟨c, hc, fun k => ?_⟩
  obtain ⟨k, rfl⟩ := (finCongr hm).surjective k
  refine Fin.cases (congrArg _ h0.symm) (fun i => ?_) k
  refine Eq.trans ?_ (congrArg _ (hs i).symm)
  show tangentMap (𝓡 m) (𝓡∂ (m + 1)) W.outEnd (p.1.2 i) = _
  rw [hv i]
  rfl

/-- The vectors `(ν, v_1, …, v_m)` depend continuously on the frame `(v_1, …, v_m)`. -/
theorem continuous_outwardVectors (W : BordismB M N) :
    Continuous (outwardVectors W) := by
  have hout : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ W.outEnd :=
    W.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  refine continuous_pi (Fin.cases ?_ fun i => ?_)
  · exact (continuous_outwardVector W).comp (continuous_fst.comp continuous_subtype_val)
  · exact (hout.continuous_tangentMap (by simp)).comp
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

/-- The map from the oriented frame bundle of the outgoing end `N` of a bordism `W` to that of `W`
which puts the **outward normal first**: the frame `(v_1, …, v_m)` of `N` goes to the frame
`(ν, v_1, …, v_m)` of `W`, with `ν` the outward vector of the collar.

See more: standard textbooks
Convention: the frames are positive bases, not orthonormal ones, and `ν` is the outward vector of the collar of `W`; another outward vector field gives a homotopic map. -/
def outwardFrame (W : BordismB M N) :
    C(OrientedFrameBundle N.orientation, OrientedFrameBundle W.orientation) where
  toFun p := ⟨(W.outEnd p.1.1, outwardVectors W p ∘ Fin.cast (by simp)),
    isOrientedFrame_outwardVectors W p⟩
  continuous_toFun :=
    ((W.outEnd.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_pi fun k => (continuous_apply (Fin.cast (by simp) k)).comp
        (continuous_outwardVectors W))).subtype_mk _

end Published3
