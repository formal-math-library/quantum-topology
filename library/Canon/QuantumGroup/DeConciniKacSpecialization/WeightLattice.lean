/-
The lattice data of the weight lattice of a semisimple Lie algebra.
-/
import Canon.Lemmas.RootSystem.LatticeMem
import Canon.RootSystem.RealWeightLattice

/-!
# The weight lattice as the lattice of a quantum group

The simply connected quantum group of a semisimple Lie algebra has a torus element `K_λ` for every
`λ` in the weight lattice `P`.  Its lattice data are `P`, the simple roots, which lie in `P`, and
the integers `(λ, α_i)`.

## Main definition

* `QuantumGroup.CartanDatum.realWeightDatum C hC`: the lattice data.
-/

noncomputable section

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The value `(λ, α_i) = d_i ⟨λ, α_i^∨⟩` of the invariant form at a weight and a simple root is an
integer. -/
theorem exists_realForm_single_eq (hC : C.IsFiniteType) (x : C.realWeightLattice) (i : I) :
    ∃ n : ℤ, C.realForm x (Pi.single i 1) = n := by
  obtain ⟨n, hn⟩ := (C.mem_realWeightLattice_iff hC.det_cartan_pos.ne' x).mp x.2 i
  exact ⟨C.d i * n, by rw [realForm_single_right, hn]; push_cast; rfl⟩

/-- The simple roots are weights. -/
theorem single_mem_realWeightLattice (hC : C.IsFiniteType) (i : I) :
    Pi.single i 1 ∈ C.realWeightLattice :=
  (C.mem_realWeightLattice_iff hC.det_cartan_pos.ne' _).mpr fun j =>
    ⟨C.cartan j i, by simp [Pi.single_apply]⟩

/-- The weight lattice `P` of a semisimple Lie algebra with Cartan datum `C`, as the lattice of its
simply connected quantum group: the lattice is `P`, a subgroup of the real span of the simple roots,
the distinguished elements are the simple roots `α_i`, and the pairing of a weight `λ` with `α_i` is
the integer `(λ, α_i)`, the value of the invariant form with `(α_i, α_j) = d_i a_ij`.

See more: habiro-le-unified-simple-lie p.36
See more: tanisaki-center-quantized-enveloping p.3
Convention: an element of `P` is the vector of its real coefficients on the simple roots; stated for every Cartan datum of finite type, with the form given by its symmetrizers, where the sources have a simple Lie algebra. -/
def realWeightDatum (hC : C.IsFiniteType) : LatticeDatum C C.realWeightLattice :=
  LatticeDatum.mk (fun i => ⟨Pi.single i 1, C.single_mem_realWeightLattice hC i⟩)
    (fun i => AddMonoidHom.mk' (fun x => ⌊C.realForm x (Pi.single i 1)⌋) fun x y => by
      obtain ⟨m, hm⟩ := C.exists_realForm_single_eq hC x i
      rw [AddSubgroup.coe_add, realForm_add_left, hm, Int.floor_intCast_add, Int.floor_intCast])
    fun i j => by
      simp only [AddMonoidHom.mk'_apply, realForm_single_single]
      exact_mod_cast Int.floor_intCast (R := ℝ) (C.d i * C.cartan i j)

end CartanDatum

end QuantumGroup

end
