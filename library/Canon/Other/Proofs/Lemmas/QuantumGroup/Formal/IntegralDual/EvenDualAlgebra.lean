import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenDualLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.Halves
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenLattice

/-!
# The triangular decomposition of the even dual lattice

The even dual lattice is the product of `V^{ev,-}`, `ℤ[v, v⁻¹][K_i^{±2}]` and `V⁺`. The middle
factor moves past the first, and each factor is closed under products. So the lattice is closed
under products as soon as it is stable under the multiplications by `V⁺` from the left.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 5.5 and 5.8.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.evenDualLattice_eq_mul`: the decomposition.
* `Canon.FormalQuantumGroup.IsStandardData.evenDualLattice_mul_positiveHalf_le`,
  `evenDualLattice_mul_le`: products.
-/

open scoped Pointwise LaurentPolynomial
open LaurentPolynomial (T)

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

namespace IsStandardData

/-- The even dual lattice is the product of its negative, Cartan and positive parts. -/
theorem evenDualLattice_eq_mul (h : IsStandardData D d w) :
    evenDualLattice D d w =
      evenNegativeHalf D d w * evenCartanLattice D.a d * positiveHalf D d w := by
  rw [← span_scaled_evenCartanMonomial (a := D.a) h.coe_scaling fun i ↦ (D.d_pos i).ne',
    evenNegativeHalf, positiveHalf, evenDualLattice, scaledSpan, Submodule.span_mul_span,
    Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨J, rfl⟩
    exact ⟨_, ⟨_, ⟨J.1, rfl⟩, _, ⟨J.2.1, rfl⟩, rfl⟩, _, ⟨J.2.2, rfl⟩, by
      simp [evenMonomial, pbwScale, NegativeHalf.halfScale, smul_smul, mul_comm]⟩
  · rintro ⟨_, ⟨_, ⟨m, rfl⟩, _, ⟨κ, rfl⟩, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    exact ⟨(m, κ, n), by
      simp [evenMonomial, pbwScale, NegativeHalf.halfScale, smul_smul, mul_comm]⟩

/-- The Cartan part moves past the negative part. -/
theorem evenCartanLattice_mul_evenNegativeHalf_le (h : IsStandardData D d w) :
    evenCartanLattice D.a d * evenNegativeHalf D d w ≤
      evenNegativeHalf D d w * evenCartanLattice D.a d := by
  rw [evenCartanLattice, evenNegativeHalf, Submodule.span_mul_span, Submodule.span_mul_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
  have hwt := (isRootWeight_evenMonomial h (m, 0, 0)).K_mul h.coe_scaling (2 • γ)
  rw [← map_mul, ← map_mul, evenMonomial_cartan_zero, ← formalParameterHom_T, ← rootLeg_smul] at hwt
  simp only [SetLike.mem_coe]
  simp only [mul_smul_comm]
  rw [rootLeg_injective hwt, smul_comm, ← smul_mul_assoc]
  exact Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥formalParameterHom.range)
    (Submodule.subset_span (Set.mul_mem_mul ⟨m, rfl⟩ ⟨γ, rfl⟩))

/-- The even dual lattice is stable under the multiplications by `V⁺` from the right. -/
theorem evenDualLattice_mul_positiveHalf_le (h : IsStandardData D d w) :
    evenDualLattice D d w * positiveHalf D d w ≤ evenDualLattice D d w := by
  rw [h.evenDualLattice_eq_mul, mul_assoc]
  exact mul_le_mul' le_rfl <| Submodule.mul_le.2 fun x hx y hy ↦
    h.mul_mem_positiveHalf hx hy

/-- The even dual lattice is closed under products if it is stable under the multiplications by
`V⁺` from the left. -/
theorem evenDualLattice_mul_le (h : IsStandardData D d w)
    (hP : positiveHalf D d w * evenDualLattice D d w ≤ evenDualLattice D d w) :
    evenDualLattice D d w * evenDualLattice D d w ≤ evenDualLattice D d w := by
  have hN : evenNegativeHalf D d w * evenNegativeHalf D d w ≤ evenNegativeHalf D d w :=
    Submodule.mul_le.2 fun x hx y hy ↦ h.mul_mem_evenNegativeHalf hx hy
  calc evenDualLattice D d w * evenDualLattice D d w
      = evenNegativeHalf D d w * evenCartanLattice D.a d *
          (positiveHalf D d w * evenDualLattice D d w) := by
        conv_lhs => arg 1; rw [h.evenDualLattice_eq_mul]
        rw [mul_assoc]
    _ ≤ evenNegativeHalf D d w * evenCartanLattice D.a d * evenDualLattice D d w :=
        mul_le_mul' le_rfl hP
    _ = evenNegativeHalf D d w * (evenCartanLattice D.a d * evenNegativeHalf D d w) *
          (evenCartanLattice D.a d * positiveHalf D d w) := by
        rw [h.evenDualLattice_eq_mul]
        simp only [mul_assoc]
    _ ≤ evenNegativeHalf D d w * (evenNegativeHalf D d w * evenCartanLattice D.a d) *
          (evenCartanLattice D.a d * positiveHalf D d w) :=
        mul_le_mul'
          (mul_le_mul' le_rfl h.evenCartanLattice_mul_evenNegativeHalf_le) le_rfl
    _ = evenNegativeHalf D d w * evenNegativeHalf D d w *
          (evenCartanLattice D.a d * evenCartanLattice D.a d) * positiveHalf D d w := by
        simp only [mul_assoc]
    _ ≤ evenNegativeHalf D d w * evenCartanLattice D.a d * positiveHalf D d w :=
        mul_le_mul' (mul_le_mul' hN evenCartanLattice_mul_le) le_rfl
    _ = evenDualLattice D d w := h.evenDualLattice_eq_mul.symm

end IsStandardData

end Canon.FormalQuantumGroup

end
