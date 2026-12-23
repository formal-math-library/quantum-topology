import Canon.PlanarAlgebra.AnnularTL.Representation
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Crossing

/-!
# The sign representation at loop value one

At loop value one every diagram may act on a line by the parity of the number of times that it
crosses the radial line: an example for the tests of representations of the unshaded category in
which the rotation by one point and the closed curve around the hole act as `-1`.
-/

namespace AnnularTL.Witnesses

/-- The sign of a parity. -/
def paritySign (a : ZMod 2) : ℂ :=
  if a = 0 then 1 else -1

theorem paritySign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  have h' : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  by_cases ha : a = 0
  · subst ha
    simp [paritySign]
  by_cases hb : b = 0
  · subst hb
    simp [paritySign]
  obtain rfl := h' a ha
  obtain rfl := h' b hb
  simp [paritySign, h]

/-- On a line each diagram acts by the sign of its crossing parity, at loop value one. -/
noncomputable def signRep : UnshadedRep.{0} 1 where
  space _ := ℂ
  map D := paritySign D.1.crossingParity • ContinuousLinearMap.id ℂ ℂ
  map_eq_of_looselyEquivalent {x y} D D' h := by
    obtain ⟨c, hc⟩ := h
    have e : ((c * (unshadedSize x : ℕ) : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, mul_zero]
    rw [← hc, Diagram.crossingParity_twist, e, add_zero]
  map_id x _ := by
    have e : (Diagram.id (unshadedSize x)).crossingParity = 0 := by
      have h := Diagram.crossingParity_comp (Diagram.id (unshadedSize x))
        (Diagram.id (unshadedSize x))
      rw [Diagram.id_comp] at h
      simpa using h
    simp [e, paritySign]
  map_comp E D _ := by
    ext
    simp [Diagram.crossingParity_comp, paritySign_add, mul_comm]
  inner_map D _ v w := by
    rw [Diagram.crossingParity_adjoint]
    by_cases h : D.1.crossingParity = 0 <;> simp [paritySign, h]

end AnnularTL.Witnesses
