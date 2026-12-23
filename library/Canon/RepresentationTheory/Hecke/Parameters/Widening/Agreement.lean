import Canon.RepresentationTheory.Hecke.Parameters
import Mathlib.LinearAlgebra.Trace

namespace ParabolicHeckeDatum

variable {k Γ X : Type*} [DecidableEq X] {E : X → Type*} [Field k] [Group Γ] [MulAction Γ X]
  [∀ x, AddCommGroup (E x)] [∀ x, Module k (E x)] (D : ParabolicHeckeDatum k Γ E)

/-- `κ(φ)(x, x', gu) = κ(φ)(x, x', g)` for `u` in the radical `U_x`: `κ(φ)` is a function of the
coset `gU_x`, as printed in §27.7 (from `U_x` acting trivially on `E_x`). -/
theorem traceMap_mul_of_mem_radical (φ : Module.End k (Π₀ x, E x)) {x : X} (x' : X) (g : Γ)
    {u : Γ} (hu : u ∈ D.radical x) :
    D.traceMap φ x x' (g * u) = D.traceMap φ x x' g := by
  have h : D.ρ (g * u) ∘ₗ DFinsupp.lsingle x = D.ρ g ∘ₗ DFinsupp.lsingle x := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, map_mul, Module.End.mul_apply,
      D.radical_trivial x u hu v]
  simp only [DiscreteEquivariantBundle.traceMap]
  rw [h]

/-- `κ(φ)(x, x', g) = 0` when `gx ≠ x'`: the junk value off `Y₀`. -/
theorem traceMap_eq_zero_of_smul_ne (φ : Module.End k (Π₀ x, E x)) {x x' : X} {g : Γ}
    (h : g • x ≠ x') : D.traceMap φ x x' g = 0 := by
  have h0 : DFinsupp.lapply x' ∘ₗ D.ρ g ∘ₗ DFinsupp.lsingle x = (0 : E x →ₗ[k] E x') := by
    refine LinearMap.ext fun v ↦ ?_
    simpa using D.apply_single_eq_zero g x v x' (Ne.symm h)
  simp only [DiscreteEquivariantBundle.traceMap]
  rw [h0, LinearMap.comp_zero, LinearMap.comp_zero, LinearMap.comp_zero, map_zero]

/-- The scheme `orbitTraceFunction` is a function of the coset `gU_x` (§27.9 reads `f_w` on
`Y₀`). -/
theorem orbitTraceFunction_mul_of_mem_radical [Fintype X] (sqrtq : k) (n : ℕ) (x₀ : X)
    (O : Set (X × X)) (α : Γ → Γ → Module.End k (E x₀)) {x : X} (x' : X) (g : Γ) {u : Γ}
    (hu : u ∈ D.radical x) :
    D.orbitTraceFunction sqrtq n x₀ O α x x' (g * u) =
      D.orbitTraceFunction sqrtq n x₀ O α x x' g :=
  D.traceMap_mul_of_mem_radical _ x' g hu

/-- The scheme `orbitTraceFunction` vanishes at `(x, x', g)` when `gx ≠ x'`. -/
theorem orbitTraceFunction_eq_zero_of_smul_ne [Fintype X] (sqrtq : k) (n : ℕ) (x₀ : X)
    (O : Set (X × X)) (α : Γ → Γ → Module.End k (E x₀)) {x x' : X} {g : Γ} (h : g • x ≠ x') :
    D.orbitTraceFunction sqrtq n x₀ O α x x' g = 0 :=
  D.traceMap_eq_zero_of_smul_ne _ h

/-- At `sqrtq = 0` and `n ≥ 1` the scalar `(sqrtq ^ n)⁻¹` is `0⁻¹ = 0`, so the scheme is `0`. -/
theorem orbitTraceFunction_zero_sqrtq [Fintype X] {n : ℕ} (hn : n ≠ 0) (x₀ : X)
    (O : Set (X × X)) (α : Γ → Γ → Module.End k (E x₀)) (x x' : X) (g : Γ) :
    D.orbitTraceFunction 0 n x₀ O α x x' g = 0 := by
  simp only [orbitTraceFunction, zero_pow hn, inv_zero, zero_smul,
    DiscreteEquivariantBundle.traceMap, LinearMap.zero_comp, LinearMap.comp_zero, map_zero]

end ParabolicHeckeDatum

#print axioms ParabolicHeckeDatum.traceMap_mul_of_mem_radical
#print axioms ParabolicHeckeDatum.traceMap_eq_zero_of_smul_ne
#print axioms ParabolicHeckeDatum.orbitTraceFunction_mul_of_mem_radical
#print axioms ParabolicHeckeDatum.orbitTraceFunction_eq_zero_of_smul_ne
#print axioms ParabolicHeckeDatum.orbitTraceFunction_zero_sqrtq
