import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Powers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.SymbolBound
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Symmetries

/-!
# Stability of the rescaled lattice

As the elements with divisible defects are exactly the sums of rescaled monomials of the word, the
antipode keeps them, and the rescaled lattice of one leg is closed under
products and under the antipode and the adjoint action (Habiro–Lê, Propositions
4.1 and 4.3).

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.mul_mem_rescaledLattice_one`
* `Canon.FormalQuantumGroup.IsStandardData.antipode_mem_defectLattice`
* `Canon.FormalQuantumGroup.IsStandardData.map_tensorLeg_mem_rescaledLattice`: from lattice
  preserving maps of `U_ℏ` to maps of the rescaled lattice.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

/-- The sums of rescaled monomials are all the elements with divisible defects. -/
theorem exists_hasAdicSum_of_mem_defectLattice {x : FormalQuantumGroup D.a d}
    (hx : x ∈ h.defectLattice) :
    ∃ c : PBWIndex w → PowerSeries k, HasAdicSum (X : PowerSeries k)
      (fun J ↦ (c J * X ^ J.degree) • pbwMonomial D d w J.1 J.2.1 J.2.2) x :=
  h.tensorLeg_mem_rescaledLattice_iff.1 (h.mem_defectLattice_iff_tensorLeg_mem.1 hx)

/-- The antipode keeps the elements with divisible defects. -/
theorem antipode_mem_defectLattice {x : FormalQuantumGroup D.a d} (hx : x ∈ h.defectLattice) :
    (h.antipode x).unop ∈ h.defectLattice := by
  obtain ⟨c, hc⟩ := h.exists_hasAdicSum_of_mem_defectLattice hx
  exact h.antipodeHom_mem_defectLattice _ _ hc

/-- A map of `U_ℏ` that keeps divisible defects keeps the rescaled lattice, read in the leg. -/
theorem map_tensorLeg_mem_rescaledLattice {f : FormalQuantumGroup D.a d → FormalQuantumGroup D.a d}
    (hf : ∀ x ∈ h.defectLattice, f x ∈ h.defectLattice) {x : FormalQuantumGroup D.a d}
    (hx : tensorLeg D.a d (0 : Fin 1) x ∈ rescaledLattice D d w h 1) :
    tensorLeg D.a d (0 : Fin 1) (f x) ∈ rescaledLattice D d w h 1 :=
  h.mem_defectLattice_iff_tensorLeg_mem.1 (hf x (h.mem_defectLattice_iff_tensorLeg_mem.2 hx))

/-- The rescaled lattice of one leg is closed under products. -/
theorem mul_mem_rescaledLattice_one {x y : TensorPower D.a d 1}
    (hx : x ∈ rescaledLattice D d w h 1) (hy : y ∈ rescaledLattice D d w h 1) :
    x * y ∈ rescaledLattice D d w h 1 := by
  obtain ⟨x, rfl⟩ := tensorLeg_bijective.2 x
  obtain ⟨y, rfl⟩ := tensorLeg_bijective.2 y
  rw [← map_mul]
  exact h.mem_defectLattice_iff_tensorLeg_mem.1 (h.defectLattice_mul_mem
    (h.mem_defectLattice_iff_tensorLeg_mem.2 hx) (h.mem_defectLattice_iff_tensorLeg_mem.2 hy))

end Canon.FormalQuantumGroup.IsStandardData

end
