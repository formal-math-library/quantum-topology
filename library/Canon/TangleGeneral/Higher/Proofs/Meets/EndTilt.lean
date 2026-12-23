import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.TiltedFrames

/-!
# Paths of frames at an end which keeps part of the tilt

Straightening a saddle in a meet may keep a multiple of the tilt at the centre, one for each
parameter.  The paths of frames of the tangent planes are then sheared back by the rest of the
tilt only, and start at the frames of the planes with the kept tilt added; the change of bases is
that of the end without tilt.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph.keptFrames`: the new paths of frames.

## Main results

* `TangleGeneral.Higher.SaddleGraph.startDir_keptFrames`: their starting frames.
* `TangleGeneral.Higher.SaddleGraph.plane_keptFrames`: their planes.
* `TangleGeneral.Higher.SaddleGraph.keptFrames_spatial`: naturality.
-/

open Set Function HigherBord HigherTangle
open scoped ContDiff unitInterval

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.SaddleGraph

variable {k n j l m : ℕ} (Γ : SaddleGraph k n j l)

/-- The shear of the tilt sends the plane by the tilt. -/
theorem centreTilt_comp_frame (s : ExtSimplex l) :
    (Γ.centreTilt s).comp (Γ.frame s) = Γ.restSlope 0 s :=
  ContinuousLinearMap.ext fun v ↦ by simp [centreTilt, leftInverse_apply (Γ.injective_frame s)]

/-- Part of the shear sends the sheared vectors of the planes to those with part of the tilt. -/
theorem sub_smul_centreTilt_eq {c : ℝ} {s : ExtSimplex l} {a : Fin (k + (n + 1)) → ℝ}
    {v : Fin (n + 1) → ℝ} (h : a - Γ.centreTilt s a = Γ.frame s v) :
    a - (1 - c) • Γ.centreTilt s a = Γ.frame s v + c • Γ.restSlope 0 s v := by
  rw [← Γ.centreTilt_comp_frame, ContinuousLinearMap.comp_apply, ← h, map_sub,
    Γ.centreTilt_centreTilt]
  module

variable {x : C(ExtSimplex l, CapFrames k n)}

/-- **The change of bases does not depend on the kept part of the tilt.** -/
theorem leftInverse_comp_keptFrame (hx : Γ.IsCentreFrames x) (c : ℝ) (s : ExtSimplex l) :
    (leftInverse ((1 - (1 - c) • Γ.centreTilt s).comp ((x s).1 0))).comp
        (Γ.frame s + c • Γ.restSlope 0 s) =
      (leftInverse ((1 - Γ.centreTilt s).comp ((x s).1 0))).comp (Γ.frame s) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨u, hu⟩ := (hx s).2 v
  have hinj : ∀ d : ℝ, Injective ((1 - d • Γ.centreTilt s).comp ((x s).1 0)) := fun d ↦ by
    have h := injective_shear (N := Γ.centreTilt s)
      (ContinuousLinearMap.ext (Γ.centreTilt_centreTilt s)) (-d)
    rw [neg_smul, ← sub_eq_add_neg] at h
    exact h.comp ((x s).2.1 0)
  have h₁ : (1 - Γ.centreTilt s).comp ((x s).1 0) u = Γ.frame s v := by simpa using hu
  have h₂ : (1 - (1 - c) • Γ.centreTilt s).comp ((x s).1 0) u =
      Γ.frame s v + c • Γ.restSlope 0 s v := by
    simpa using Γ.sub_smul_centreTilt_eq (c := c) hu
  have h₃ : Injective ((1 - Γ.centreTilt s).comp ((x s).1 0)) := by simpa using hinj 1
  exact (congrArg _ h₂.symm).trans ((leftInverse_apply (hinj _) u).trans
    ((leftInverse_apply h₃ u).symm.trans (congrArg _ h₁)))

variable (e : C(ExtSimplex l, ℝ)) (hx : Γ.IsCentreFrames x)

/-- The data of the new paths. -/
def keptData : C(ExtSimplex l, EndData k n) :=
  ⟨fun s ↦ ⟨(x s, (1 - e s) • Γ.centreTilt s, Γ.frame s + e s • Γ.restSlope 0 s),
      fun w ↦ by simp [Γ.centreTilt_centreTilt], fun w ↦ by simp [Γ.centreTilt_last],
      (congrArg (fun a ↦ ‖a - 1‖) (Γ.leftInverse_comp_keptFrame hx (e s) s)).trans_lt (hx s).1,
      fun v ↦ (hx s).2 v |>.imp fun _ hu ↦ by
        simpa using Γ.sub_smul_centreTilt_eq (c := e s) hu⟩,
    (x.continuous.prodMk (((continuous_const.sub e.continuous).smul Γ.continuous_centreTilt).prodMk
      (Γ.continuous_frame_simplex.add (e.continuous.smul
        ((Γ.continuous_centreTilt.clm_comp Γ.continuous_frame_simplex).congr
          Γ.centreTilt_comp_frame))))).subtype_mk _⟩

/-- **The new paths of frames.** -/
def keptFrames : C(ExtSimplex l, CapFrames k n) :=
  CapFrames.tilted.comp (Γ.keptData e hx)

/-- **They start at the frames of the planes with the kept tilt.** -/
theorem startDir_keptFrames (s : ExtSimplex l) :
    startDir (Γ.keptFrames e hx s) =
      (horizontal k n).comp (Γ.frame s + e s • Γ.restSlope 0 s) :=
  CapFrames.startDir_tilted _

/-- **Their planes are those of the paths pushed along the rest of the tilt, fading.** -/
theorem plane_keptFrames (s : ExtSimplex l) (t : I) :
    (CapFrames.plane (Γ.keptFrames e hx s)).1 t =
      pushPlane (1 + (-(1 - (t : ℝ))) • euclidShift ((1 - e s) • Γ.centreTilt s))
        ((CapFrames.plane (x s)).1 t) fun _ _ hv ↦
          injective_shear (euclidShift_mul_self fun w ↦ by simp [Γ.centreTilt_centreTilt]) _
            (hv.trans (map_zero _).symm) :=
  CapFrames.plane_tilted _ t

/-- **The new paths pull back.** -/
theorem keptFrames_spatial (f : Fin (m + 1) → Fin (l + 1)) {x' : C(ExtSimplex m, CapFrames k n)}
    (hx' : (Γ.spatial f).IsCentreFrames x') (h : ∀ s, x' s = x (ExtSimplex.map f s))
    (e' : C(ExtSimplex m, ℝ)) (he : ∀ s, e' s = e (ExtSimplex.map f s)) (s : ExtSimplex m) :
    (Γ.spatial f).keptFrames e' hx' s = Γ.keptFrames e hx (ExtSimplex.map f s) :=
  congrArg CapFrames.tilted (Subtype.ext (Prod.ext (h s) (Prod.ext
    (congrArg (fun c : ℝ ↦ (1 - c) • Γ.centreTilt (ExtSimplex.map f s)) (he s))
    (congrArg (fun c : ℝ ↦ Γ.frame (ExtSimplex.map f s) + c • Γ.restSlope 0 (ExtSimplex.map f s))
      (he s)))))

end TangleGeneral.Higher.SaddleGraph

end
