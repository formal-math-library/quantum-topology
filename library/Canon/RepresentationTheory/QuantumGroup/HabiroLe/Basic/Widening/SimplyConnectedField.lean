import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Field.ZMod

namespace QuantumGroup.HabiroLeWidening.SimplyConnectedField

open DrinfeldJimbo

/-- The Cartan matrix of `sl₂` from its Gram matrix: `cartanOfGram (2) = (2)`.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem cartanOfGram_sl2 : cartanOfGram !![(2 : ℤ)] = !![2] := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

/-- Over `k = ZMod 2`, in `Ŭ_q(sl₂)`, the torus generator `K̆_ϖ` of the fundamental weight
`ϖ = e₀` acts on `E` by `v`: `K̆_ϖ E = v • E K̆_ϖ` (`d = (2)/2 = 1`).
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem uqSimplyConnected_zmod2_K_mul_E :
    (K (Pi.single 0 1) * E 0 : UqSimplyConnected (ZMod 2) !![(2 : ℤ)]) =
      ((ratParam (ZMod 2) : (RatFunc (ZMod 2))ˣ) : RatFunc (ZMod 2)) •
        (E 0 * K (Pi.single 0 1)) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc (ZMod 2))
    (DrinfeldJimbo.Rel.K_E (k := ZMod 2) (A := !![(2 : ℤ)])
      (P := Matrix.diagonal fun i => !![(2 : ℤ)] i i / 2) (C := cartanOfGram !![(2 : ℤ)])
      (Pi.single 0 1) 0)
  simp only [map_mul, map_smul] at h
  rw [h]
  congr 2
  simp

/-- There is no ring map `ℂ → (ZMod 2)(v)`: the scalar field of `UqSimplyConnected (ZMod 2) A` is no
`ℂ(v)`, which the source's `Ŭ_q` is an algebra over.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem isEmpty_ringHom_complex_ratFunc_zmod2 : IsEmpty (ℂ →+* RatFunc (ZMod 2)) := by
  refine ⟨fun f => ?_⟩
  have h : f 2 * f 2⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have h2 : (2 : RatFunc (ZMod 2)) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (RatFunc (ZMod 2))) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  rw [map_ofNat, h2, zero_mul] at h
  exact zero_ne_one h

/-- The field `k = ZMod 2` is not `ℂ`, the source's field.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem not_nonempty_ringEquiv_zmod2_complex : ¬ Nonempty (ZMod 2 ≃+* ℂ) := by
  rintro ⟨e⟩
  have h : (2 : ℂ) = 0 := by
    rw [← map_ofNat e 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  exact two_ne_zero h

/-- The probe: `UqSimplyConnected` over `k = ZMod 2` at the Gram matrix `(2)` of `sl₂` bears the
torus relation `K̆_ϖ E = v • E K̆_ϖ`, and its scalar field `k(v)` admits no ring map
from `ℂ`.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem widening_probe :
    (K (Pi.single 0 1) * E 0 : UqSimplyConnected (ZMod 2) !![(2 : ℤ)]) =
      ((ratParam (ZMod 2) : (RatFunc (ZMod 2))ˣ) : RatFunc (ZMod 2)) •
        (E 0 * K (Pi.single 0 1)) ∧
    IsEmpty (ℂ →+* RatFunc (ZMod 2)) :=
  ⟨uqSimplyConnected_zmod2_K_mul_E, isEmpty_ringHom_complex_ratFunc_zmod2⟩

end QuantumGroup.HabiroLeWidening.SimplyConnectedField
