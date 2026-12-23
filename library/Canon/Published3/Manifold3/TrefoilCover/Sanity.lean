/-
Tests for the double covering of the three-sphere branched along the trefoil.
-/
import Canon.Lemmas.Knot.TwoBridgeTrefoilCover
import Canon.Published3.Manifold3.TrefoilCover

/-!
# Tests for the covering `L(3, 1) → S³`

* `isDoubleBranchedCover_lensTrefoilMap`: it is a double covering branched along the torus knot
  `T(-3, 2)` of the library, a trefoil.
* `lensTrefoilMap_eq_iff`: its fibres are the orbits of the involution `(z, w) ↦ (w̄, z̄)`.
* `lensTrefoilMap_mk_of_eq_zero`: the class of `(z, 0)` goes to `(0, z̄³)`.
-/

namespace Published3.TrefoilCoverSanity

open Manifold3 Knot Metric
open scoped ComplexConjugate

theorem lensTrefoilMap_eq : TrefoilCover.lensTrefoilMap = lensTrefoilMap := by
  ext e i
  obtain ⟨x, rfl⟩ := Quotient.exists_rep e
  have h (r s t : ℝ) : r / s * t = s⁻¹ * (r * t) := by rw [div_eq_inv_mul, mul_assoc]
  change OpenBook.pt (TrefoilCover.nu _ _) (TrefoilCover.nv _ _) i =
    _ * (!₂[_, _, _, _] : EuclideanSpace ℝ (Fin 4)) i
  fin_cases i
  · exact (Complex.re_ofReal_mul _ _).trans (h _ _ _)
  · exact (Complex.im_ofReal_mul _ _).trans (h _ _ _)
  · exact Complex.re_ofReal_mul _ _
  · exact Complex.im_ofReal_mul _ _

/-- The map is a double covering branched along a trefoil. -/
theorem isDoubleBranchedCover_lensTrefoilMap (h : Int.gcd (-3) 2 = 1) :
    IsDoubleBranchedCover lensTrefoilMap (torusKnot (-3) 2 h).carrier := by
  rw [← lensTrefoilMap_eq, TwoBridgeTrefoil.carrier_torusKnot_neg_three_two]
  exact TrefoilCover.isDoubleBranchedCover_lensTrefoilMap

/-- Two points of the lens space have the same image when they are equal or exchanged by the
involution `(z, w) ↦ (w̄, z̄)`. -/
theorem lensTrefoilMap_eq_iff {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h₀ : (y : EuclideanSpace ℂ (Fin 2)) 0 = conj ((x : EuclideanSpace ℂ (Fin 2)) 1))
    (h₁ : (y : EuclideanSpace ℂ (Fin 2)) 1 = conj ((x : EuclideanSpace ℂ (Fin 2)) 0))
    (e : LensSpace 3 1) : lensTrefoilMap e = lensTrefoilMap (LensSpace.mk 3 1 x) ↔
      e = LensSpace.mk 3 1 x ∨ e = LensSpace.mk 3 1 y := by
  have hy : y = TrefoilCover.involution x := ComplexSphere.ext h₀ h₁
  rw [eq_comm, hy, ← lensTrefoilMap_eq]
  exact TrefoilCover.lensTrefoilMap_eq_iff _ _

/-- The class of `(z, 0)` goes to `(0, z̄³)`. -/
theorem lensTrefoilMap_mk_of_eq_zero {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : (x : EuclideanSpace ℂ (Fin 2)) 1 = 0) :
    (lensTrefoilMap (LensSpace.mk 3 1 x) : EuclideanSpace ℝ (Fin 4)) =
      !₂[0, 0, ((x : EuclideanSpace ℂ (Fin 2)) 0 ^ 3).re,
        -((x : EuclideanSpace ℂ (Fin 2)) 0 ^ 3).im] := by
  have hn : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = 1 := by
    have h1 := ComplexSphere.norm_sq_add x
    rw [h, norm_zero] at h1
    nlinarith [norm_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 0)]
  have hs : trefoilInvariants x = (0, (x : EuclideanSpace ℂ (Fin 2)) 0 ^ 3) := by
    simp [trefoilInvariants, h]
  change (√(4 * ‖(trefoilInvariants x).1‖ ^ 3 + ‖(trefoilInvariants x).2‖ ^ 2))⁻¹ •
    !₂[_, _, _, _] = _
  rw [hs]
  simp [hn]

end Published3.TrefoilCoverSanity
