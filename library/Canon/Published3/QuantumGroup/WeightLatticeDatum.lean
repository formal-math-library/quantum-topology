/-
The lattice data of the quantum group whose torus part is indexed by the weight lattice.
-/
import Canon.QuantumGroup.WeightLattice

/-!
# The weight lattice as lattice data of a quantum group

For a realization of a generalized Cartan matrix with symmetrizers `d i`, the quantized enveloping
algebra of Berenstein and Zelevinsky has the generators `E i`, `F i` and `K γ` for `γ` in the weight
lattice `P`, with `K γ E i = q ^ (α i | γ) E i K γ`.  The file gives the lattice data for which
`QuantumGroup.Uq` is this algebra.

## Main definition

* `Published3.weightLatticeDatum Rz`: the lattice data of the weight lattice of the realization
  `Rz`.
-/

noncomputable section

namespace Published3

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- The value of a weight on the `i`-th simple coroot, as an integer. -/
def corootValue (Rz : Realization C h) (i : I) : Rz.weightLattice →+ ℤ :=
  AddMonoidHom.mk' (fun γ => (γ.2 i).choose) fun γ δ => Int.cast_injective (α := ℂ) <| by
    rw [Int.cast_add, ← (γ.2 i).choose_spec, ← (δ.2 i).choose_spec, ← ((γ + δ).2 i).choose_spec]
    rfl

/-- The integer is the value of the linear form on the simple coroot. -/
theorem coe_corootValue (Rz : Realization C h) (i : I) (γ : Rz.weightLattice) :
    (corootValue Rz i γ : ℂ) = (γ : Module.Dual ℂ h) (Rz.coroot i) :=
  (γ.2 i).choose_spec.symm

/-- The **lattice data of the weight lattice** of a realization of the generalized Cartan matrix
`(a i j)` with symmetrizers `d i`: the group is the weight lattice `P`, which indexes the generators
`K γ` of the quantized enveloping algebra; the distinguished elements are the simple roots `α i`,
which lie in `P`; and the pairing of a weight `γ` with the `i`-th simple root is the integer
`(α i | γ) = d i * γ (α i ^∨)`, the exponent in the relation `K γ E i = q ^ (α i | γ) E i K γ`.

See more: berenstein-zelevinsky-quantum-cluster p.30 -/
def weightLatticeDatum (Rz : Realization C h) : LatticeDatum C Rz.weightLattice :=
  LatticeDatum.mk (fun i => ⟨Rz.root i, fun j => ⟨C.cartan j i, Rz.root_coroot j i⟩⟩)
    (fun i => C.d i • corootValue Rz i) fun i j => by
      rw [C.symm i j, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
      congr 1
      have := coe_corootValue Rz j ⟨Rz.root i, fun j => ⟨C.cartan j i, Rz.root_coroot j i⟩⟩
      rw [Rz.root_coroot] at this
      exact_mod_cast this

end Published3
