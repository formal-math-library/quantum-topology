import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.LatticeStability
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootExtend

/-!
# Properties of the core subalgebra of every word

As the rescaled lattice of `U_ℏ` is the lattice of elements with divisible defects, the powers of
the core subalgebra do not depend on the word and are closed under products, and the core
subalgebra is stable under the antipode and the adjoint action.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.coreTensorPower_eq`: the word does not matter.
* `Canon.FormalQuantumGroup.IsStandardData.coreTensorPower_mul_mem`: products.
* `Canon.FormalQuantumGroup.IsStandardData.rootExtend_antipode_mem_coreTensorPower`: antipode.
* `Canon.FormalQuantumGroup.IsStandardData.rootExtend_adjoint_mem_coreTensorPower`: adjoint action.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w w' : List I} (h : IsStandardData D d w) {n : ℕ}

/-- The rescaled lattice does not depend on the word in any completed tensor power. -/
theorem rescaledLattice_eq (h' : IsStandardData D d w') :
    rescaledLattice D d w h n = rescaledLattice D d w' h' n :=
  le_antisymm (h'.rescaledLattice_le_of_one_le h fun _ hx ↦ h.rescaledLattice_one_eq h' ▸ hx)
    (h.rescaledLattice_le_of_one_le h' fun _ hx ↦ h'.rescaledLattice_one_eq h ▸ hx)

/-- The powers of the core subalgebra do not depend on the word. -/
theorem coreTensorPower_eq (h' : IsStandardData D d w') :
    coreTensorPower D d w h n = coreTensorPower D d w' h' n :=
  h'.coreTensorPower_eq_of_rescaledLattice_eq h (h.rescaledLattice_eq h')

/-- The powers of the core subalgebra are closed under products. -/
theorem coreTensorPower_mul_mem {x y : RootPower D.a d n} (hx : x ∈ coreTensorPower D d w h n)
    (hy : y ∈ coreTensorPower D d w h n) : x * y ∈ coreTensorPower D d w h n :=
  h.mul_mem_coreTensorPower_of_rescaledLattice
    (fun _ hx _ hy ↦ h.mul_mem_rescaledLattice_one hx hy) hx hy

/-- The extension of a map of `U_ℏ` keeping divisible defects keeps the core subalgebra. -/
theorem rootExtend_mem_coreTensorPower {f : Module.End (PowerSeries k) (FormalQuantumGroup D.a d)}
    (hf : ∀ x ∈ h.defectLattice, f x ∈ h.defectLattice) {x : RootPower D.a d 1}
    (hx : x ∈ coreTensorPower D d w h 1) : rootExtend f x ∈ coreTensorPower D d w h 1 :=
  h.map_mem_coreTensorPower_one_of_rescaledLattice f (rootExtend f) (rootExtend_rootLeg f)
    (fun _ hy ↦ h.map_tensorLeg_mem_rescaledLattice hf hy) hx

/-- The core subalgebra is stable under the antipode. -/
theorem rootExtend_antipode_mem_coreTensorPower {x : RootPower D.a d 1}
    (hx : x ∈ coreTensorPower D d w h 1) :
    rootExtend ((MulOpposite.opLinearEquiv (PowerSeries k)).symm.toLinearMap ∘ₗ
      h.antipode.toLinearMap) x ∈ coreTensorPower D d w h 1 :=
  h.rootExtend_mem_coreTensorPower (fun _ hy ↦ h.antipode_mem_defectLattice hy) hx

/-- The core subalgebra is stable under the adjoint action of `U_ℏ`. -/
theorem rootExtend_adjoint_mem_coreTensorPower (u : FormalQuantumGroup D.a d)
    {x : RootPower D.a d 1} (hx : x ∈ coreTensorPower D d w h 1) :
    rootExtend (h.adjoint u) x ∈ coreTensorPower D d w h 1 :=
  h.rootExtend_mem_coreTensorPower (fun _ hy ↦ h.adjoint_mem_defectLattice u hy) hx

end Canon.FormalQuantumGroup.IsStandardData

end
