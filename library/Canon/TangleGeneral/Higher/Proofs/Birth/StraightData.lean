import Canon.TangleGeneral.Higher.Proofs.Birth.Data
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightMember

/-!
# The planes of straight sheets

A sheet over an axis with affine positions stands over affine planes: its horizontal differential
is the frame of the plane at every point.

## Main definitions

* `TangleGeneral.Higher.straightPlane p e L`: the frames of the planes.

## Main results

* `TangleGeneral.Higher.fderiv_horizontal_axisSheet_affine`: the horizontal differential.
-/

open Set Function HigherBord
open CobordismGeneral.Generation (axisCross)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- The frames of the planes of affine positions over an axis. -/
def straightPlane (p : Fin (n + 1)) (e : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ)
    (L : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (w : Fin (l + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).smulRight (e w) +
    (L w).comp (axisCross p)

variable {c e : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {L : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {σ : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}

/-- The horizontal positions are affine in the coordinates. -/
theorem horizontal_axisSheet_affine (x : Fin (n + 1) → ℝ) (w : Fin (l + 1) → ℝ) :
    horizontal k n (axisSheet p (affineBase c e) (fun z ↦ L z.2) F (x, w)) =
      c w + straightPlane p e L w x := by
  rw [IsAxisSheet.horizontal_axisSheet, affineBase, add_assoc]
  rfl

variable (h : IsAxisSheet p (affineBase c e) (fun z ↦ L z.2) F σ)
include h

/-- **The horizontal differential** is the frame of the plane. -/
theorem fderiv_horizontal_axisSheet_affine (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    (horizontal k n).comp (sheetVelocity (axisSheet p (affineBase c e) (fun z ↦ L z.2) F) q) =
      straightPlane p e L q.2 := by
  obtain ⟨x, w⟩ := q
  let φ := axisSheet p (affineBase c e) (fun z ↦ L z.2) F
  have hd : HasFDerivAt (fun y ↦ φ (y, w)) (sheetVelocity φ (x, w)) x :=
    HasFDerivAt.comp (g := φ) (f := fun y : Fin (n + 1) → ℝ ↦ (y, w)) x
      ((h.contDiff_axisSheet.differentiable (by simp) (x, w)).hasFDerivAt :
        HasFDerivAt φ (fderiv ℝ φ (x, w)) (x, w))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x w)
  have h₁ := (horizontal k n).hasFDerivAt.comp x hd
  have h₂ : HasFDerivAt (fun y ↦ c w + straightPlane p e L w y) (straightPlane p e L w) x :=
    (straightPlane p e L w).hasFDerivAt.const_add (c w)
  exact h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun y ↦ horizontal_axisSheet_affine y w))

end TangleGeneral.Higher
