import Canon.RepresentationTheory.QuantumGroup.Verlinde
import Mathlib.LinearAlgebra.Dimension.Constructions

open QuantumGroup

namespace RT.Witnesses.RepresentationTheory.QuantumGroup.Verlinde

/-- `q = 2 ∈ ℚˣ`, not a root of unity. -/
def qTwo : ℚˣ := Units.mk0 2 two_ne_zero

/-- The object `V_{1,0}` of `C_q` over `ℚ` with `q = 2`: the Jordan block `ℚ²`,
`g = diag(1, 2)`, `E e₀ = e₁`, `E e₁ = 0` (Etingof–Ostrik, *On semisimplification of tensor
categories*, 5.1). -/
def vOneZero : HqRep ℚ qTwo :=
  HqRep.jordanBlock qTwo 1 0 zero_le_one

/-- `V_{1,0}` is two-dimensional. -/
theorem finrank_vOneZero : Module.finrank ℚ vOneZero.V = 2 := by
  show Module.finrank ℚ (Fin (((1 : ℤ) - 0).toNat + 1) → ℚ) = 2
  simp

/-- `E` acts nontrivially on `V_{1,0}`: `E e₀ = e₁`. -/
theorem vOneZero_E_ne_zero : vOneZero.E ≠ 0 := by
  intro h0
  let x : vOneZero.V := fun i => if (i : ℕ) = 0 then (1 : ℚ) else 0
  have h1 := congrFun (LinearMap.congr_fun h0 x) ⟨1, by decide⟩
  have h2 : vOneZero.E x ⟨1, by decide⟩ = 1 := by
    show (if 0 < 1 then (if (0 : ℕ) = 0 then (1 : ℚ) else 0) else 0) = 1
    simp
  exact one_ne_zero (h2.symm.trans h1)

end RT.Witnesses.RepresentationTheory.QuantumGroup.Verlinde

