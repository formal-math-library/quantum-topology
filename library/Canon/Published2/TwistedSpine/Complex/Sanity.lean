/-
Tests for the twisted chain complex of the dual spine.
-/
import Canon.Lemmas.Links2.TwistedSpine.Ball
import Canon.Lemmas.Links2.TwistedSpine.Complex
import Canon.Lemmas.Links2.TwistedSpine.FigureEight
import Canon.Published2.TwistedSpine.Complex

/-!
# Tests for the twisted chain complex of the dual spine

* For the figure-eight knot and coefficients of rank one over a field, with monodromy `u`, the
  complex is exact if and only if `u` is neither `1` nor a root of the Alexander polynomial
  `t² - 3t + 1`.
* For a ball the complex is exact in the positive degrees.
* The differentials are the two boundary maps.
-/

namespace Published2.TwistedSpine.ComplexSanity

universe u v w

open CategoryTheory TuraevViro TuraevViro.GluedTetrahedra

/-- Example (figure-eight knot). The twisted homology of the complement with coefficients in a
field, a meridian acting as multiplication by `u`, vanishes if and only if `u` is neither `1` nor a
root of the Alexander polynomial `t² - 3t + 1` of the knot. -/
theorem acyclic_figureEight_iff {K : Type} [Field K] (u : Kˣ) :
    (chainComplex (figureEightCoefficients u)).Acyclic ↔
      ((u : K) - 1) * ((u : K) ^ 2 - 3 * u + 1) ≠ 0 := by
  rw [acyclic_iff, injective_edgeBoundary_figureEight_iff,
    surjective_faceBoundary_figureEight_iff, mul_ne_zero_iff, sub_ne_zero]
  exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, exact_figureEight u h.1 h.2, h.1⟩⟩

/-- Property. For the triangulation of the ball by one ideal tetrahedron the complex is exact in the
positive degrees. -/
theorem exactAt_ball (V : Type) [AddCommGroup V] (A : Coefficients SphereCusp.gluing ℤ fun _ => V)
    (n : ℕ) : (chainComplex A).ExactAt (n + 1) := by
  obtain ⟨hi, hs⟩ := bijective_edgeBoundary_ball A
  rw [exactAt_succ_iff]
  match n with
  | 0 => exact fun X _ => hs X
  | 1 => exact fun Y hY => ⟨0, ((injective_iff_map_eq_zero _).1 hi Y hY).symm⟩
  | n + 2 => exact fun x _ => ⟨0, rfl⟩

end Published2.TwistedSpine.ComplexSanity
