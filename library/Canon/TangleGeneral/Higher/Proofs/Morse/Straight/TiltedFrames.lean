import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.EndFrames
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.GraphFamily

/-!
# The paths of frames at the end of straightening a saddle

The tilt of a saddle at the centre shears its plane onto the tangent plane.  Paths of frames from
near frames of the tangent planes, sheared back by the fading tilt, give paths of frames from the
frames of the planes of the saddle, naturally; their planes are those of the paths pushed along
the tilt.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph.centreTilt`: the shear of the tilt at the centre.
* `TangleGeneral.Higher.SaddleGraph.endFrames`: the new paths of frames.

## Main results

* `TangleGeneral.Higher.SaddleGraph.startDir_endFrames`: they start at the frames of the planes.
* `TangleGeneral.Higher.SaddleGraph.plane_endFrames`: their planes.
* `TangleGeneral.Higher.SaddleGraph.endFrames_spatial`: naturality.
-/

open Set Function HigherBord HigherTangle
open scoped ContDiff unitInterval

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.SaddleGraph

variable {k n j l m : ℕ} (Γ : SaddleGraph k n j l)

/-- **The shear of the tilt at the centre**: the displacement read in the coordinates of the
plane. -/
def centreTilt (s : ExtSimplex l) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (Γ.restSlope 0 s).comp (leftInverse (Γ.frame s))

/-- Its square vanishes. -/
theorem centreTilt_centreTilt (s : ExtSimplex l) (w : Fin (k + (n + 1)) → ℝ) :
    Γ.centreTilt s (Γ.centreTilt s w) = 0 := by
  simp [centreTilt, Γ.leftInverse_restSlope]

/-- It is horizontal. -/
theorem centreTilt_last (s : ExtSimplex l) (w : Fin (k + (n + 1)) → ℝ) :
    Γ.centreTilt s w (Fin.last (k + n)) = 0 := by
  simp [centreTilt, Γ.restSlope_last, Γ.fderiv_height_zero]

/-- The frames move continuously. -/
theorem continuous_frame_simplex : Continuous Γ.frame :=
  (Γ.contDiff_frame.continuous.comp continuous_subtype_val).congr fun s ↦ by simp [toSimplex_val]

/-- So do the shears. -/
theorem continuous_centreTilt : Continuous Γ.centreTilt := by
  have hr : ContDiff ℝ ∞ fun y ↦ Γ.restSlope 0 (toSimplex y) :=
    ContDiff.fderiv (f := fun y v ↦ Γ.rest v (toSimplex y)) (n := ∞)
      (Γ.contDiff_rest.comp (contDiff_snd.prodMk contDiff_fst)) contDiff_const le_rfl
  exact ((hr.continuous.clm_comp Γ.contDiff_leftInverse_frame.continuous).comp
    continuous_subtype_val).congr fun s ↦ by simp [centreTilt, toSimplex_val]

/-- **Paths of frames of the tangent planes at the centres**, sheared back near the frames of the
planes and with their images. -/
def IsCentreFrames (x : C(ExtSimplex l, CapFrames k n)) : Prop :=
  ∀ s, ‖(leftInverse ((1 - Γ.centreTilt s).comp ((x s).1 0))).comp (Γ.frame s) - 1‖ < 1 ∧
    ∀ v, ∃ u, (x s).1 0 u - Γ.centreTilt s ((x s).1 0 u) = Γ.frame s v

variable {x : C(ExtSimplex l, CapFrames k n)} (hx : Γ.IsCentreFrames x)

/-- The data of the new paths. -/
def endData : C(ExtSimplex l, EndData k n) :=
  ⟨fun s ↦ ⟨(x s, Γ.centreTilt s, Γ.frame s), Γ.centreTilt_centreTilt s, Γ.centreTilt_last s,
      (hx s).1, (hx s).2⟩,
    (x.continuous.prodMk (Γ.continuous_centreTilt.prodMk Γ.continuous_frame_simplex)).subtype_mk _⟩

/-- **The new paths of frames.** -/
def endFrames : C(ExtSimplex l, CapFrames k n) :=
  CapFrames.tilted.comp (Γ.endData hx)

/-- They start at the frames of the planes. -/
theorem endFrames_zero (s : ExtSimplex l) : (Γ.endFrames hx s).1 0 = Γ.frame s :=
  CapFrames.tilted_zero _

/-- **So do their starting frames.** -/
theorem startDir_endFrames (s : ExtSimplex l) :
    startDir (Γ.endFrames hx s) = (horizontal k n).comp (Γ.frame s) :=
  CapFrames.startDir_tilted _

/-- The starts move smoothly. -/
theorem isSmooth_startDir_endFrames :
    ExtSimplex.IsSmooth fun s ↦ startDir (Γ.endFrames hx s) :=
  ⟨fun y ↦ (horizontal k n).comp (Γ.frame (toSimplex y)),
    contDiff_const.clm_comp Γ.contDiff_frame,
    fun s ↦ by simp only [toSimplex_val, Γ.startDir_endFrames hx]⟩

/-- **Their planes are those of the paths pushed along the fading tilt.** -/
theorem plane_endFrames (s : ExtSimplex l) (t : I) :
    (CapFrames.plane (Γ.endFrames hx s)).1 t =
      pushPlane (1 + (-(1 - (t : ℝ))) • euclidShift (Γ.centreTilt s))
        ((CapFrames.plane (x s)).1 t) fun _ _ hv ↦
          injective_shear (euclidShift_mul_self (Γ.centreTilt_centreTilt s)) _
            (hv.trans (map_zero _).symm) :=
  CapFrames.plane_tilted _ t

/-- **So do the new paths.** -/
theorem endFrames_spatial (f : Fin (m + 1) → Fin (l + 1)) {x' : C(ExtSimplex m, CapFrames k n)}
    (hx' : (Γ.spatial f).IsCentreFrames x') (h : ∀ s, x' s = x (ExtSimplex.map f s))
    (s : ExtSimplex m) : (Γ.spatial f).endFrames hx' s = Γ.endFrames hx (ExtSimplex.map f s) :=
  congrArg CapFrames.tilted (Subtype.ext (Prod.ext (h s) rfl))

end TangleGeneral.Higher.SaddleGraph

end
