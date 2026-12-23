import Canon.TangleGeneral.Higher.Proofs.Birth.MovedTangle
import Canon.TangleGeneral.Higher.Proofs.Cover.Twist.Marks

/-!
# Marks pulled back along isotopies

An action of automorphisms of the coordinates on values pulls the values back along an isotopy by
the differential of its inverse, continuously in point and parameter and naturally in the simplex.
For marks this composes covectors with the differential and takes the congruent inner product.

## Main definitions

* `TangleGeneral.Generation.AmbientMove.followValue φ α`: the values following an isotopy.
* `TangleGeneral.Generation.AmbientMove.followMark φ`: the marks following an isotopy.

## Main results

* `TangleGeneral.Generation.AmbientMove.followValue_spatial`: naturality.
-/

open HigherBord
open TangleGeneral.Higher (TwistAction markTwistAction Mark)

noncomputable section

namespace TangleGeneral.Generation.AmbientMove

variable {k n l m : ℕ} (φ : AmbientMove 0 (k + n) l) {V : Type} [TopologicalSpace V]

/-- The differential of the inverse of an isotopy is invertible. -/
theorem isUnit_backMaps_zero (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :
    IsUnit (φ.backMaps s v 0) := by
  have h : φ.backMaps s v 0 = fderiv ℝ (φ.invFun s 1) (φ.toFun s 1 v) := by
    show fderiv ℝ (φ.invFun s (1 - ((0 : unitInterval) : ℝ))) _ = _
    rw [Set.Icc.coe_zero, sub_zero]
  rw [h]
  exact ⟨⟨_, fderiv ℝ (φ.toFun s 1) v,
    ContinuousLinearMap.ext (φ.fderiv_inv_apply_fderiv s 1 v),
    ContinuousLinearMap.ext (φ.fderiv_apply_fderiv_inv s 1 v)⟩, rfl⟩

/-- **The values following an isotopy** by an action of automorphisms of the coordinates. -/
def followValue (α : TwistAction k n V) :
    C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V) :=
  ⟨fun p ↦ α.act (φ.backMaps p.1.2 p.1.1 0) p.2,
    α.continuous_act
      (φ.continuous_backMaps.comp (((continuous_snd.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_fst)).prodMk continuous_const))
      (fun _ ↦ φ.isUnit_backMaps_zero _ _) continuous_snd⟩

/-- Following commutes with restriction along maps of vertices. -/
theorem followValue_spatial (α : TwistAction k n V) (f : Fin (m + 1) → Fin (l + 1))
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (s : ExtSimplex m) (a : V) :
    (φ.spatial f).followValue α ((v, s), a) =
      φ.followValue α ((v, ExtSimplex.map f s), a) :=
  rfl

/-- **The marks following an isotopy.** -/
def followMark (ψ : AmbientMove 0 (k + (n + 1)) l) :
    C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l) × Mark k n, Mark k n) :=
  ψ.followValue (markTwistAction k n)

end TangleGeneral.Generation.AmbientMove
