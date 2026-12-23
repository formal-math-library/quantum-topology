import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lee's variables `a`, `b` and the perturbed operations

The algebra `A = ℚ[x]/(x²)` of Khovanov's construction is Mathlib's algebra of dual numbers
`ℚ[ε]`, with `x = ε`. Lee perturbs its multiplication `m` and comultiplication `Δ` by the maps
`m^Φ` and `Δ^Φ`, and in the variables `a = x + 1`, `b = x - 1` the perturbed maps `m + m^Φ` and
`Δ + Δ^Φ` become diagonal.

## Main definitions

* `Khovanov.Lee.changeOfVariables`: the perturbed multiplication, the perturbed comultiplication
  and the basis `a`, `b` of `A`.
-/

open scoped TensorProduct DualNumber

noncomputable section

namespace Khovanov.Lee

/-- Khovanov's comultiplication `Δ` of `A = ℚ[ε]`: the linear map with `Δ 1 = 1 ⊗ ε + ε ⊗ 1` and
`Δ ε = ε ⊗ ε`. -/
def unperturbedComul : ℚ[ε] →ₗ[ℚ] ℚ[ε] ⊗[ℚ] ℚ[ε] :=
  (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap.smulRight ((1 : ℚ[ε]) ⊗ₜ[ℚ] ε + ε ⊗ₜ[ℚ] 1) +
    (TrivSqZeroExt.sndHom ℚ ℚ).smulRight ((ε : ℚ[ε]) ⊗ₜ[ℚ] ε)

/-- The multiplication part `m^Φ` of Lee's perturbation: the linear map `A ⊗ A → A` with
`ε ⊗ ε ↦ 1` that vanishes on `1 ⊗ 1`, `1 ⊗ ε` and `ε ⊗ 1`. -/
def phiMul : ℚ[ε] ⊗[ℚ] ℚ[ε] →ₗ[ℚ] ℚ[ε] :=
  LinearMap.toSpanSingleton ℚ ℚ[ε] 1 ∘ₗ LinearMap.mul' ℚ ℚ ∘ₗ
    TensorProduct.map (TrivSqZeroExt.sndHom ℚ ℚ) (TrivSqZeroExt.sndHom ℚ ℚ)

/-- The comultiplication part `Δ^Φ` of Lee's perturbation: the linear map `A → A ⊗ A` with
`1 ↦ 0` and `ε ↦ 1 ⊗ 1`. -/
def phiComul : ℚ[ε] →ₗ[ℚ] ℚ[ε] ⊗[ℚ] ℚ[ε] :=
  (TrivSqZeroExt.sndHom ℚ ℚ).smulRight ((1 : ℚ[ε]) ⊗ₜ[ℚ] (1 : ℚ[ε]))

/-- The two vectors `ε + 1` and `ε - 1` of `ℚ[ε]`, in this order. -/
def abVector : Fin 2 → ℚ[ε] := ![ε + 1, ε - 1]

/-- The vectors `ε + 1` and `ε - 1` are linearly independent over `ℚ`. -/
theorem linearIndependent_abVector : LinearIndependent ℚ abVector := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp at h1 h2
  constructor <;> linarith

/-- The vectors `ε + 1` and `ε - 1` span `ℚ[ε]`: the dual number `r + s ε` is
`(s + r) / 2 • (ε + 1) + (s - r) / 2 • (ε - 1)`. -/
theorem top_le_span_abVector : ⊤ ≤ Submodule.span ℚ (Set.range abVector) := by
  intro u _
  have hu : u = ((u.snd + u.fst) / 2) • abVector 0 + ((u.snd - u.fst) / 2) • abVector 1 := by
    ext <;> simp [abVector] <;> ring
  rw [hu]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Lee's change of variables on `A = ℚ[x]/(x²)`, the dual numbers `ℚ[ε]` with `x = ε` and the
grading forgotten. The three components are, in this order: the perturbed multiplication
`m + m^Φ : A ⊗ A → A`, where `m` is the multiplication of `A`; the perturbed comultiplication
`Δ + Δ^Φ : A → A ⊗ A`, where `Δ` is Khovanov's comultiplication; and the basis of `A` formed by
`a = x + 1` (index `0`) and `b = x - 1` (index `1`).

See more: standard textbooks -/
def changeOfVariables : (ℚ[ε] ⊗[ℚ] ℚ[ε] →ₗ[ℚ] ℚ[ε]) × (ℚ[ε] →ₗ[ℚ] ℚ[ε] ⊗[ℚ] ℚ[ε]) ×
    Module.Basis (Fin 2) ℚ ℚ[ε] :=
  (LinearMap.mul' ℚ ℚ[ε] + phiMul, unperturbedComul + phiComul,
    Module.Basis.mk linearIndependent_abVector top_le_span_abVector)

end Khovanov.Lee
