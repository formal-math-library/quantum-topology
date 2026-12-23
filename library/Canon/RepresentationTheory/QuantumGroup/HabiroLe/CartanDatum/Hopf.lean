import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Datum
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

noncomputable section

open TensorProduct
open scoped Matrix

namespace QuantumGroup.HopfWitness

open DrinfeldJimbo

variable {k : Type*} [Field k]

local notation "𝕧" => ratParam k

section Relations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

/-- `K_μ K_ν = K_{μ+ν}`.
See more: Habiro–Lê, Unified WRT invariants for simple Lie algebras, §3.1.4–§3.1.5, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem K_mul_K (μ ν : ι → ℤ) : (K μ * K ν : DrinfeldJimbo k A P C) = K (μ + ν) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_add (k := k) (A := A) (P := P) (C := C) μ ν)
  rw [map_mul] at h
  exact h

/-- `K_0 = 1`.
See more: Habiro–Lê, Unified WRT invariants for simple Lie algebras, §3.1.4–§3.1.5, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem K_zero_eq_one : (K 0 : DrinfeldJimbo k A P C) = 1 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_zero (k := k) (A := A) (P := P) (C := C))
  rw [map_one] at h
  exact h

/-- `K_μ K_{-μ} = 1`.
See more: Habiro–Lê, Unified WRT invariants for simple Lie algebras, §3.1.4–§3.1.5, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem K_mul_K_neg (μ : ι → ℤ) : (K μ * K (-μ) : DrinfeldJimbo k A P C) = 1 := by
  rw [K_mul_K, add_neg_cancel, K_zero_eq_one]

/-- `K_{-μ} K_μ = 1`.
See more: Habiro–Lê, Unified WRT invariants for simple Lie algebras, §3.1.4–§3.1.5, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem K_neg_mul_K (μ : ι → ℤ) : (K (-μ) * K μ : DrinfeldJimbo k A P C) = 1 := by
  rw [K_mul_K, neg_add_cancel, K_zero_eq_one]

/-- `K_μ E_i = v^{(μ P)_i} E_i K_μ`.
See more: Habiro–Lê, Unified WRT invariants for simple Lie algebras, §3.1.4–§3.1.5, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem K_mul_E (μ : ι → ℤ) (i : ι) : (K μ * E i : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (E i * K μ) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_E (k := k) (A := A) (P := P) (C := C) μ i)
  simp only [map_mul, map_smul] at h
  exact h

/-- `K_μ F_i = v^{-(μ P)_i} F_i K_μ`.
See more: Habiro–Lê, Unified WRT invariants for simple Lie algebras, §3.1.4–§3.1.5, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem K_mul_F (μ : ι → ℤ) (i : ι) : (K μ * F i : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (F i * K μ) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_F (k := k) (A := A) (P := P) (C := C) μ i)
  simp only [map_mul, map_smul] at h
  exact h

/-- `[E_i, F_i] = (K_{α_i} - K_{α_i}⁻¹)/(v_i - v_i⁻¹)`, with the scalar written out.

See more: Habiro–Lê, Unified WRT invariants for simple Lie algebras, §3.1.4–§3.1.5, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem E_mul_F_sub_F_mul_E (i : ι) : (E i * F i - F i * E i : DrinfeldJimbo k A P C) =
    ((↑(𝕧 ^ (A i i / 2)) : RatFunc k) - ↑(𝕧 ^ (-(A i i / 2))))⁻¹ • (K (C i) - K (-C i)) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.E_F (k := k) (A := A) (P := P) (C := C) i i)
  simpa only [map_sub, map_mul, map_smul, if_true] using h

end Relations

end QuantumGroup.HopfWitness
