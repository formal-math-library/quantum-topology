import Canon.Published2.GNS.Sanity
import Canon.Published2.TracialConjugation
import Canon.Published2.TracialUnitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Tests for the unitary of an isomorphism that preserves a functional
-/

namespace Published2.TracialUnitaryTest

open AdmissibleFunctional

section Functional

variable {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
  {φ : AdmissibleFunctional A} {ψ : AdmissibleFunctional B} {χ : AdmissibleFunctional C}
  (e : A ≃⋆ₐ[ℂ] B) (h : ∀ a, ψ (e a) = φ a)

/-- The unitary is the only continuous map that extends the isomorphism. -/
theorem eq_congrL2_iff (f : φ.L2 → ψ.L2) (hf : Continuous f) :
    f = congrL2 e h ↔ ∀ a, f (φ.toL2 a) = ψ.toL2 (e a) := by
  refine ⟨fun h' a => by rw [h', congrL2_toL2], fun h' => ?_⟩
  exact φ.denseRange_toL2.equalizer hf (congrL2 e h).continuous (funext fun a => by simp [h'])

/-- Without the hypothesis on the functionals there is no such unitary. -/
theorem exists_isometry_iff :
    (∃ U : φ.L2 ≃ₗᵢ[ℂ] ψ.L2, ∀ a, U (φ.toL2 a) = ψ.toL2 (e a)) ↔ ∀ a, ψ (e a) = φ a := by
  refine ⟨fun ⟨U, hU⟩ a => ?_, fun h => ⟨congrL2 e h, congrL2_toL2 e h⟩⟩
  have := U.inner_map_map (φ.toL2 1) (φ.toL2 a)
  simpa [hU] using this

/-- The unitary intertwines the representations. -/
theorem congrL2_leftMul (a : A) (x : φ.L2) :
    congrL2 e h (φ.leftMul a x) = ψ.leftMul (e a) (congrL2 e h x) := by
  refine φ.denseRange_toL2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  simp

theorem congrL2_refl (h : ∀ a, φ (StarAlgEquiv.refl ℂ A a) = φ a) (x : φ.L2) :
    congrL2 (.refl ℂ A) h x = x := by
  refine φ.denseRange_toL2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  simp

theorem congrL2_trans (e' : B ≃⋆ₐ[ℂ] C) (h' : ∀ b, χ (e' b) = ψ b)
    (h'' : ∀ a, χ (e.trans e' a) = φ a) (x : φ.L2) :
    congrL2 (e.trans e') h'' x = congrL2 e' h' (congrL2 e h x) := by
  refine φ.denseRange_toL2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  rw [congrL2_toL2, congrL2_toL2, congrL2_toL2, StarAlgEquiv.trans_apply]

end Functional

section Trace

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {τ : TracialState A} {σ : TracialState B}
  (e : A ≃⋆ₐ[ℂ] B) (h : ∀ a, σ (e a) = τ a)

/-- For tracial states the unitary intertwines the right actions. -/
theorem congrL2_rightMul (a : A) (x : τ.L2) :
    congrL2 e h ((τ.rightMul a).unop x) = (σ.rightMul (e a)).unop (congrL2 e h x) := by
  refine τ.denseRange_toL2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  simp

/-- For tracial states the unitary intertwines the conjugations. -/
theorem congrL2_conjugation (x : τ.L2) :
    congrL2 e h (τ.conjugation x) = σ.conjugation (congrL2 e h x) := by
  refine τ.denseRange_toL2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  simp [map_star]

/-- The unitary of the inner automorphism `a ↦ u a u*` is `x ↦ u x u*`. -/
theorem congrL2_inner (u : unitary A) (x : τ.L2) :
    congrL2 (Unitary.conjStarAlgAut ℂ A u) (fun a => by
        rw [Unitary.conjStarAlgAut_apply, τ.map_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self,
          one_mul]) x =
      τ.leftMul u ((τ.rightMul (star (u : A))).unop x) := by
  refine τ.denseRange_toL2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  simp [mul_assoc]

end Trace

/-- The exchange of the two coordinates of `ℂ × ℂ` does not preserve the first coordinate, and is
not isometric for it. -/
theorem not_exists_isometry : ¬∃ U : GNSTest.firstCoordinate.L2 ≃ₗᵢ[ℂ] GNSTest.firstCoordinate.L2,
    ∀ a : ℂ × ℂ, U (GNSTest.firstCoordinate.toL2 a) = GNSTest.firstCoordinate.toL2 a.swap := by
  rintro ⟨U, hU⟩
  have h : GNSTest.firstCoordinate.toL2 (1, 0) = 0 := U.injective <| by
    rw [hU, GNSTest.firstCoordinate_toL2, Prod.fst_swap, zero_smul, map_zero]
  simpa [GNSTest.firstCoordinate, ofCStarAlgebra] using (GNSTest.toL2_eq_zero_iff _ _).1 h

end Published2.TracialUnitaryTest
