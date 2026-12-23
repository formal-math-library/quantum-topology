/-
Tests for the algebra underlying the small quantum group of sl₂.
-/
import Canon.QuantumGroup.SmallSlTwo
import Canon.QuantumGroup.SmallSlTwo.Algebra
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Rep
import Canon.Lemmas.QuantumGroup.SmallSlTwoCasimir
import Canon.Models.QuantumSl2.SmallBridge
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the algebra `u_ζ(sl₂)`

* It is the universal algebra with `K ^ ℓ = 1`, `E ^ ℓ = F ^ ℓ = 0` and the three commutation
  relations of the source: its algebra maps are exactly the triples that satisfy them.
* Its generators satisfy the relations, are non-zero for `ℓ > 1` and do not commute; the
  dimension is `ℓ³`, and it is the library's small quotient of `U_q(sl₂)`.
* The Casimir element `C = (ζ - ζ⁻¹) F E + (ζ K + ζ⁻¹ K⁻¹) / (ζ - ζ⁻¹)` is central, which fixes
  the normalisation of `E F - F E`.
-/

namespace QuantumGroup.SmallSlTwo.AlgebraSanity

open Module

attribute [local instance] isSmallRoot

/-- Example of the source's kind: `ℓ = 3`, where the dimension is `27`. -/
theorem exists_three :
    ∃ (ζ : ℂˣ) (_ : IsPrimitiveRoot (ζ : ℂ) 3), finrank ℂ (SmallSlTwo ζ 3) = 27 := by
  let ζ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)))
    (Complex.exp_ne_zero _)
  have h : IsPrimitiveRoot (ζ : ℂ) 3 := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have : Fact (Odd (3 : ℕ)) := ⟨by decide⟩
  have : Fact (IsPrimitiveRoot (ζ : ℂ) 3) := ⟨h⟩
  exact ⟨ζ, h, finrank_eq ζ 3⟩

variable {k : Type*} [Field k]

/-- The universal property: the algebra maps out of `u_ζ(sl₂)` are the triples that satisfy the
relations of the source. -/
theorem existsUnique_algHom (ζ : kˣ) (ℓ : ℕ) {A : Type*} [Ring A] [Algebra k A] (e f x : A)
    (hx : x ^ ℓ = 1) (he : e ^ ℓ = 0) (hf : f ^ ℓ = 0)
    (hxe : x * e = (ζ : k) ^ 2 • (e * x)) (hxf : x * f = ((ζ : k) ^ 2)⁻¹ • (f * x))
    (hef : e * f - f * e = ((ζ : k) - (ζ : k)⁻¹)⁻¹ • (x - x ^ (ℓ - 1))) :
    ∃! φ : SmallSlTwo ζ ℓ →ₐ[k] A, φ (E ζ ℓ) = e ∧ φ (F ζ ℓ) = f ∧ φ (K ζ ℓ) = x :=
  ⟨lift e f x hx he hf hxe hxf hef, ⟨lift_E .., lift_F .., lift_K ..⟩, fun φ ⟨h1, h2, h3⟩ =>
    algHom_ext ζ ℓ (by rw [h1, lift_E]) (by rw [h2, lift_F]) (by rw [h3, lift_K])⟩

/-- Values in the two-dimensional module: the generators are non-zero, `E F ≠ F E`, and `K` is not
`1`. -/
theorem generators_ne (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]
    (hℓ : 1 < ℓ) :
    E ζ ℓ ≠ 0 ∧ F ζ ℓ ≠ 0 ∧ K ζ ℓ ≠ 1 ∧ E ζ ℓ * F ζ ℓ ≠ F ζ ℓ * E ζ ℓ := by
  have hK : ∀ v, simpleRep ζ ℓ 1 hℓ (K ζ ℓ) v = ![(ζ : k) * v 0, (ζ : k)⁻¹ * v 1] :=
    fun v => funext fun i => by rw [simpleRep_K_apply]; fin_cases i <;> simp
  have hE : ∀ v, simpleRep ζ ℓ 1 hℓ (E ζ ℓ) v = ![v 1, 0] := fun v => funext fun i => by
    rw [simpleRep_E_apply]; fin_cases i <;> simp [eWeight, balancedInt]
  have hF : ∀ v, simpleRep ζ ℓ 1 hℓ (F ζ ℓ) v = ![0, v 0] := fun v => funext fun i => by
    rw [simpleRep_F_apply]; fin_cases i <;> simp
  refine ⟨fun h => ?_, fun h => ?_, fun h => hζ.out.ne_one hℓ ?_, fun h => ?_⟩
  · simpa [h] using congrFun (hE ![0, 1]) 0
  · simpa [h] using congrFun (hF ![1, 0]) 1
  · have h2 := congrFun (hK ![1, 0]) 0
    simp [h] at h2
    exact h2.symm
  · have h2 := congrFun (LinearMap.congr_fun (congrArg (simpleRep ζ ℓ 1 hℓ) h) ![1, 0]) 0
    simp [hE, hF] at h2

/-- The Casimir element `C = (ζ - ζ⁻¹) F E + (ζ K + ζ⁻¹ K⁻¹) / (ζ - ζ⁻¹)` of the source is
central. With `K - K⁻¹` for the commutator of `E` and `F`, without the denominator, it is not. -/
theorem casimir_central (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]
    (hℓ : 1 < ℓ) (x : SmallSlTwo ζ ℓ) :
    Commute (((ζ : k) - (ζ : k)⁻¹) • (F ζ ℓ * E ζ ℓ) + ((ζ : k) - (ζ : k)⁻¹)⁻¹ •
      ((ζ : k) • K ζ ℓ + (ζ : k)⁻¹ • K ζ ℓ ^ (ℓ - 1))) x :=
  commute_casimir ζ ℓ hℓ x

/-- The dimension is `ℓ³`, and the algebra is the library's small quotient of `U_q(sl₂)`. -/
theorem dimension_and_smallUqsl2 (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)]
    [Fact (IsPrimitiveRoot (ζ : k) ℓ)] :
    finrank k (SmallSlTwo ζ ℓ) = ℓ ^ 3 ∧
      Nonempty (SmallSlTwo ζ ℓ ≃ₐ[k] QuantumGroup.SmallUqsl2 ζ ℓ) :=
  ⟨finrank_eq ζ ℓ, ⟨(algEquivQuotient ζ ℓ).trans (UqSl2.equivSmallUqsl2 ζ ℓ)⟩⟩

end QuantumGroup.SmallSlTwo.AlgebraSanity
