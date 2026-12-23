import Canon.Lemmas.Links2.GNS.CommutationTheorem
import Canon.Published2.GNS.Trace.Sanity
import Canon.Published2.TracialConjugation

/-!
# Tests for the conjugation of the Hilbert space of a trace
-/

namespace Published2.TracialConjugationTest

open scoped InnerProductSpace

section General

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (τ : TracialState A)

/-- The conjugation is the only continuous map that extends the involution of the algebra. -/
theorem eq_conjugation_iff (f : τ.L2 → τ.L2) (hf : Continuous f) :
    f = τ.conjugation ↔ ∀ a, f (τ.toL2 a) = τ.toL2 (star a) := by
  refine ⟨fun h a => by rw [h, τ.conjugation_toL2], fun h => ?_⟩
  exact τ.denseRange_toL2.equalizer hf τ.conjugation.continuous (funext fun a => by simp [h])

/-- The conjugation is its own inverse. -/
theorem involutive : Function.Involutive τ.conjugation := τ.conjugation_conjugation

/-- The conjugation is antiunitary. -/
theorem inner_conjugation (x y : τ.L2) : ⟪τ.conjugation x, τ.conjugation y⟫_ℂ = ⟪y, x⟫_ℂ :=
  τ.inner_conjugation_conjugation x y

/-- Conjugation exchanges left and right multiplications. -/
theorem conjugation_leftMul (a : A) (x : τ.L2) :
    τ.conjugation (τ.leftMul a (τ.conjugation x)) = (τ.rightMul (star a)).unop x :=
  τ.conjugation_leftMul_conjugation a x

/-- The operators that commute with all left multiplications are the conjugates of the elements of
the von Neumann algebra that the left multiplications generate. -/
theorem commutation_theorem (x : τ.L2 →L[ℂ] τ.L2) :
    (∀ a, τ.leftMul a * x = x * τ.leftMul a) ↔
      ∃ y ∈ τ.leftMul.generatedVonNeumannAlgebra,
        ∀ ξ, x ξ = τ.conjugation (y (τ.conjugation ξ)) :=
  τ.mem_commutant_iff_forall.symm.trans (τ.mem_commutant_iff x)

end General

/-- On the algebra of complex numbers the conjugation is complex conjugation. -/
theorem conjugation_complex (τ : TracialState ℂ) (z : ℂ) :
    τ.conjugation (z • τ.toL2 1) = starRingEnd ℂ z • τ.toL2 1 := by
  rw [map_smulₛₗ, τ.conjugation_toL2, star_one]

/-- On the Hilbert space of a group the conjugation sends an element to its inverse. -/
theorem conjugation_translation {G : Type*} [Group G] (g : G) :
    (TraceGNSTest.groupState G).conjugation
        ((TraceGNSTest.groupState G).toL2 (TraceGNSTest.translation g)) =
      (TraceGNSTest.groupState G).toL2 (TraceGNSTest.translation g⁻¹) := by
  rw [TracialState.conjugation_toL2]
  exact congrArg _ (Subtype.ext (GroupVonNeumann.star_leftRegular g))

end Published2.TracialConjugationTest
