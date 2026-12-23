/-
Tests of the exchange of base and fibre in a plumbing.
-/
import Canon.Published3.FourManifold.PlumbingSwap
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The plumbing map, tested

The map is an involution that keeps the product of two discs and exchanges the two parts of its
boundary. It preserves the orientation, and the two surfaces it makes cross have the intersection
number `1` or `-1` that the sign asks for. In charts that reverse the orientation of both surfaces a
negative plumbing is a plain exchange of base and fibre.
-/

namespace Published3.PlumbingSwapSanity

open Metric ComplexConjugate

/-- The values of the map. -/
theorem plumbingSwap_apply (z w : ℂ) :
    plumbingSwap true (z, w) = (w, z) ∧ plumbingSwap false (z, w) = (conj w, conj z) :=
  ⟨rfl, rfl⟩

/-- The map is its own inverse. -/
theorem plumbingSwap_plumbingSwap (s : Bool) (p : ℂ × ℂ) :
    plumbingSwap s (plumbingSwap s p) = p := by
  cases s <;> simp [plumbingSwap]

/-- The product of two discs is kept, and the part of its boundary over the boundary of the base
goes to the part over the boundary of the fibre. -/
theorem plumbingSwap_image (s : Bool) :
    plumbingSwap s '' closedBall 0 1 ×ˢ closedBall 0 1 = closedBall 0 1 ×ˢ closedBall 0 1 ∧
      plumbingSwap s '' sphere 0 1 ×ˢ closedBall 0 1 = closedBall 0 1 ×ˢ sphere 0 1 := by
  have h : Function.Involutive (plumbingSwap s) := plumbingSwap_plumbingSwap s
  rw [Set.image_eq_preimage_of_inverse h h]
  constructor <;> ext ⟨z, w⟩ <;> cases s <;> simp [plumbingSwap, and_comm]

/-- The map preserves the orientation. -/
theorem det_plumbingSwap (s : Bool) :
    LinearMap.det (plumbingSwap s).toLinearEquiv.toLinearMap = 1 := by
  have h : LinearMap.det (LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have h1 : LinearMap.det (LinearEquiv.prodComm ℝ ℂ ℂ).toLinearMap = 1 := by
    change LinearMap.det ((LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap.restrictScalars ℝ) = 1
    rw [LinearMap.det_restrictScalars, h, Algebra.norm_complex_apply]
    simp
  cases s
  · change LinearMap.det (Complex.conjAe.toLinearMap.prodMap Complex.conjAe.toLinearMap ∘ₗ
      (LinearEquiv.prodComm ℝ ℂ ℂ).toLinearMap) = 1
    rw [LinearMap.det_comp, h1, LinearMap.det_prodMap, Complex.det_conjAe]
    norm_num
  · exact h1

/-- The first surface `z ↦ (z, 0)` and the second one, glued in by the map, cross at the origin with
the intersection number `1` for a positive double point and `-1` for a negative one. -/
theorem det_sheets (s : Bool) :
    LinearMap.det ((LinearMap.inl ℝ ℂ ℂ).coprod
      ((plumbingSwap s).toLinearEquiv.toLinearMap ∘ₗ LinearMap.inl ℝ ℂ ℂ)) =
        if s then 1 else -1 := by
  have h : (LinearMap.inl ℝ ℂ ℂ).coprod
      ((plumbingSwap s).toLinearEquiv.toLinearMap ∘ₗ LinearMap.inl ℝ ℂ ℂ) =
        LinearMap.id.prodMap (if s then LinearMap.id else Complex.conjAe.toLinearMap) := by
    ext <;> cases s <;> simp [plumbingSwap]
  rw [h, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  cases s <;> simp

/-- Two tubes glued by the map have base and fibre exchanged, in the charts that keep the
orientation of both surfaces or reverse that of both. -/
theorem exchange_of_plumbingSwap {M : Type*} {f g : ℂ × ℂ → M} {s : Bool}
    (h : ∀ p, f p = g (plumbingSwap s p)) (a b : ℂ) :
    f (if s then a else conj a, b) = g (if s then b else conj b, a) := by
  cases s <;> simp [h, plumbingSwap]

end Published3.PlumbingSwapSanity
