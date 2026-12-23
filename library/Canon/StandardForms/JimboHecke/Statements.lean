/-
Jimbo's R-matrix on tensor powers and the Hecke algebra: statement.
-/
import Canon.Braid.Positive
import Canon.Garside.Basic
import Canon.Hecke.BraidHom
import Canon.LinearAlgebra.TensorPowerSite
import Canon.QuantumGroup.JimboRMatrix
import Canon.StandardForms.JimboHecke
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Jimbo's R-matrix satisfies the Hecke relations at every parameter

Over any field and for any nonzero `t`, the operator `R̂`, which is `t⁻¹` times Jimbo's R-matrix at
`q = t^n`, makes `(F^n)^{⊗k}` a representation of the Hecke algebra `H_k` in the normalisation of
Sikora, and the standard basis of `H_k` acts by the positive permutation braids.

## Main statements

* `StandardForms.JimboHecke.rMatrix_hecke_relations`
-/

open scoped TensorProduct

namespace StandardForms.JimboHecke

/-- **Jimbo's R-matrix on `V^{⊗k}` satisfies the Hecke relations.** Let `F` be a field, `t ≠ 0`,
`n ≥ 2`, `k ≥ 1`, `V = F^n`, and `R̂` be `t⁻¹` times Jimbo's R-matrix at `q = t^n`; `R_i` is `R̂`
on the factors `i`, `i + 1` of `V^{⊗k}`; `H` is the algebra on generators `h_i` with the braid
relations and `(h_i - t^(n-1)) (h_i + t^(-n-1)) = 0`, the last in its expanded form
`h_i² = (t^(n-1) - t^(-n-1)) h_i + t⁻²`.

1. `R̂` has the three displayed values on `e_a ⊗ e_b`, is invertible, satisfies
   `t R̂ - t⁻¹ R̂⁻¹ = (t^n - t^(-n)) id` and `(R̂ - t^(n-1)) (R̂ + t^(-n-1)) = 0`.
2. The `h_i` satisfy that quadratic relation; every permutation has a reduced word, and the
   product `h_σ` of the generators along a reduced word of `σ` is the member at `σ` of a basis
   of `H`, so it does not depend on the word.
3. The `R_i` are invertible and satisfy the commuting, braid and quadratic relations.
4. Exactly one algebra map `ρ` sends `h_i` to `R_i`, and a representation `β` of the braid group
   sends `σ_i` to `R_i`. For such `ρ` and `β`, `ρ` sends `h_σ` to the product of the `R_i` along
   the word and to `β` of the positive permutation braid of `σ`, the one positive left divisor of
   the half twist with permutation `σ`; and `β` is `ρ` after `σ_i ↦ h_i`.

Catalogue: qt-thm-w-std-jimbo-s-r-matrix-on-v-n-satisfies-the-hecke-rela

Convention: factors, strands and generators are numbered from `0`; positive permutation braids are the simple elements of the classical Garside structure. -/
theorem rMatrix_hecke_relations {F : Type*} [Field F] (t : Fˣ) {n k : ℕ} (hn : 2 ≤ n)
    (hk : 1 ≤ k) :
    let R : Module.End F ((Fin n → F) ⊗[F] (Fin n → F)) :=
      ((t⁻¹ : Fˣ) : F) • QuantumGroup.jimboRMatrix (t ^ n) n
    let e : Fin n → Fin n → F := fun c => Pi.single c 1
    let α : F := ((t ^ ((n : ℤ) - 1) : Fˣ) : F)
    let β₀ : F := ((t ^ (-(n : ℤ) - 1) : Fˣ) : F)
    let Ri : Fin (k - 1) → Module.End F (⨂[F]^k (Fin n → F)) := fun i =>
      TensorPower.adjacentOperator F (Fin n → F) k i R
    let toH : Braid.BraidGroup k →* HeckeAlgebraB F (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) k :=
      @HeckeAlgebraB.braidHom F _ (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) (Units.invertible _) k
    let h : Fin (k - 1) → HeckeAlgebraB F (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) k := fun i =>
      toH (Braid.BraidGroup.σ i)
    ((∀ a, R (e a ⊗ₜ e a) = α • (e a ⊗ₜ e a)) ∧
      (∀ a b, a < b → R (e a ⊗ₜ e b) = ((t⁻¹ : Fˣ) : F) • (e b ⊗ₜ e a)) ∧
      (∀ a b, a < b → R (e b ⊗ₜ e a) =
        ((t⁻¹ : Fˣ) : F) • (e a ⊗ₜ e b) + (α - β₀) • (e b ⊗ₜ e a)) ∧
      (∃ R' : Module.End F ((Fin n → F) ⊗[F] (Fin n → F)), R * R' = 1 ∧ R' * R = 1 ∧
        (t : F) • R - ((t⁻¹ : Fˣ) : F) • R' =
          (((t ^ (n : ℤ) : Fˣ) : F) - ((t ^ (-(n : ℤ)) : Fˣ) : F)) • 1) ∧
      (R - α • 1) * (R + β₀ • 1) = 0) ∧
    ((∀ i, (h i - α • 1) * (h i + β₀ • 1) = 0) ∧
      (∀ π : Equiv.Perm (Fin k), ∃ w, IsReducedWord π w) ∧
      ∃ b : Module.Basis (Equiv.Perm (Fin k)) F
          (HeckeAlgebraB F (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) k),
        ∀ π w, IsReducedWord π w → (w.map h).prod = b π) ∧
    ((∀ i, IsUnit (Ri i)) ∧
      (∀ i j, i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val → Ri i * Ri j = Ri j * Ri i) ∧
      (∀ i j, i.val + 1 = j.val → Ri i * Ri j * Ri i = Ri j * Ri i * Ri j) ∧
      ∀ i, (Ri i - α • 1) * (Ri i + β₀ • 1) = 0) ∧
    (∃! ρ : HeckeAlgebraB F (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) k →ₐ[F]
        Module.End F (⨂[F]^k (Fin n → F)), ∀ i, ρ (h i) = Ri i) ∧
    (∃ β : Braid.BraidGroup k →* LinearMap.GeneralLinearGroup F (⨂[F]^k (Fin n → F)),
      ∀ i, (β (Braid.BraidGroup.σ i) : Module.End F (⨂[F]^k (Fin n → F))) = Ri i) ∧
    ∀ (ρ : HeckeAlgebraB F (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) k →ₐ[F]
        Module.End F (⨂[F]^k (Fin n → F)))
      (β : Braid.BraidGroup k →* LinearMap.GeneralLinearGroup F (⨂[F]^k (Fin n → F))),
      (∀ i, ρ (h i) = Ri i) →
      (∀ i, (β (Braid.BraidGroup.σ i) : Module.End F (⨂[F]^k (Fin n → F))) = Ri i) →
      (∀ π w, IsReducedWord π w → ρ (w.map h).prod = (w.map Ri).prod) ∧
      (∀ π : Equiv.Perm (Fin k),
        (∃! P, P ∈ Garside.simples (Set.range Braid.BraidGroup.σ) (Braid.garside k) ∧
          Braid.BraidGroup.toPerm k P = π) ∧
        ∀ P, P ∈ Garside.simples (Set.range Braid.BraidGroup.σ) (Braid.garside k) →
          Braid.BraidGroup.toPerm k P = π → ∀ w, IsReducedWord π w →
            ρ (w.map h).prod = (β P : Module.End F (⨂[F]^k (Fin n → F)))) ∧
      ∀ x, (β x : Module.End F (⨂[F]^k (Fin n → F))) = ρ (toH x) :=
  sorry

end StandardForms.JimboHecke
