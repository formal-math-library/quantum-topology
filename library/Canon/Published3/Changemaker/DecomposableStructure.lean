import Canon.Published3.Changemaker.Expansion

/-!
# Standard bases of decomposable changemaker lattices

A changemaker lattice that is a sum of two linear lattices has a standard basis of a special form:
it is built by expansions from the empty basis or from a member of one of three families.

## Main definitions

* `Published3.Changemaker.IsFamilyA σ s m`, `Published3.Changemaker.IsFamilyB σ m`,
  `Published3.Changemaker.IsFamilyC σ s m`: the vectors `v₁, …, v_m` belong to the family `A_{s,m}`,
  `B_m` or `C_{s,m}`.
* `Published3.Changemaker.HasDecomposableStructure σ`: the standard basis is built from one of these
  families, or from the empty basis, by expansions.
-/

namespace Published3.Changemaker

open Matrix

variable {n : ℕ}

/-- The vectors `v₁, …, v_m` of the standard basis for the changemaker `σ` belong to the **family
`A_{s,m}`**, for `2 ≤ s` and `s + 1 < m`: they are `v_s = -e_s + e_{s-1} + ⋯ + e₀`,
`v_{s+1} = -e_{s+1} + e_s + e_{s-1}` and `v_m = -e_m + e_{m-1} + ⋯ + e_{s-1}`, and all others have
norm `2`.

See more: greene-lens-space-realization p.26 ; greene-lens-space-realization p.27 -/
def IsFamilyA (σ : Fin (n + 1) → ℤ) (s m : Fin (n + 1)) : Prop :=
  2 ≤ (s : ℕ) ∧ (s : ℕ) + 1 < m ∧ standardVector σ s = runVector 0 s ∧
    standardVector σ (s + 1) = runVector (s - 1) (s + 1) ∧
      standardVector σ m = runVector (s - 1) m ∧
      ∀ k < m, k ≠ 0 → k ≠ s → k ≠ s + 1 → standardVector σ k ⬝ᵥ standardVector σ k = 2
deriving Decidable

/-- The vectors `v₁, …, v_m` of the standard basis for the changemaker `σ` belong to the **family
`B_m`**, for `2 < m`: they are `v₂ = -e₂ + e₁ + e₀` and `v_m = -e_m + e_{m-1} + ⋯ + e₀`, and all
others have norm `2`.

See more: greene-lens-space-realization p.26 ; greene-lens-space-realization p.27 -/
def IsFamilyB (σ : Fin (n + 1) → ℤ) (m : Fin (n + 1)) : Prop :=
  2 < (m : ℕ) ∧ standardVector σ 2 = runVector 0 2 ∧ standardVector σ m = runVector 0 m ∧
    ∀ k < m, k ≠ 0 → k ≠ 2 → standardVector σ k ⬝ᵥ standardVector σ k = 2
deriving Decidable

/-- The vectors `v₁, …, v_m` of the standard basis for the changemaker `σ` belong to the **family
`C_{s,m}`**, for `2 ≤ s < m`: they are `v_s = -e_s + e_{s-1} + ⋯ + e₀` and
`v_m = -e_m + e_{m-1} + ⋯ + e_s`, and all others have norm `2`.

See more: greene-lens-space-realization p.26 ; greene-lens-space-realization p.27 -/
def IsFamilyC (σ : Fin (n + 1) → ℤ) (s m : Fin (n + 1)) : Prop :=
  2 ≤ (s : ℕ) ∧ s < m ∧ standardVector σ s = runVector 0 s ∧ standardVector σ m = runVector s m ∧
    ∀ k < m, k ≠ 0 → k ≠ s → standardVector σ k ⬝ᵥ standardVector σ k = 2
deriving Decidable

/-- The standard basis for the changemaker `σ` has the **structure of a decomposable lattice**: it
is built by a sequence of expansions, possibly none, from a member of one of the families `A_{s,m}`,
`B_m` and `C_{s,m}`, or from the empty basis. The standard basis has this structure whenever its
lattice is isomorphic to a sum of two or more linear lattices.

See more: greene-lens-space-realization p.27 -/
def HasDecomposableStructure (σ : Fin (n + 1) → ℤ) : Prop :=
  ∃ m : Fin (n + 1), (m = 0 ∨ IsFamilyB σ m ∨ ∃ s, IsFamilyA σ s m ∨ IsFamilyC σ s m) ∧
    ∀ j, m < j → IsExpansionAt σ j
deriving Decidable

end Published3.Changemaker
