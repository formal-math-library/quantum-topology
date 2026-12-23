/-
The standard bases with a tight vector of the changemaker lattices that are linear.
-/
import Canon.Published3.Changemaker.Expansion

/-!
# Standard bases with a tight vector

Greene lists the standard bases `v₁, …, vₙ` of the changemaker lattices that are linear lattices.
This file contains those with a tight vector `v_t`.

## Main definitions

* `Published3.Changemaker.IsTightLastForm σ`: the tight vector is the last one, and a vector before
  it has a norm other than `2`.
* `Published3.Changemaker.IsTightExpandedForm σ`: the forms built by expansions after the tight
  vector.
* `Published3.Changemaker.IsTightBreakableForm₁ σ`, `IsTightBreakableForm₂ σ` and
  `IsTightBreakableForm₃ σ`: the forms with a gappy vector.
* `Published3.Changemaker.IsTightForm σ`: one of these forms.
-/

namespace Published3.Changemaker

open Matrix

variable {n : ℕ}

/-- In the standard basis for the changemaker `σ` the vector `v_t` is tight, and the others are
`vⱼ = -eⱼ + ∑ i ∈ A j, eᵢ`. -/
def HasChangeSets (σ : Fin (n + 1) → ℤ) (t : ℕ) (A : ℕ → Finset ℕ) : Prop :=
  ∀ j : Fin (n + 1), j ≠ 0 → if (j : ℕ) = t then IsTight σ j else
    ¬ IsTight σ j ∧ (changeSet σ j).map Fin.valEmbedding = A j
deriving Decidable

/-- The standard basis for the changemaker `σ` has the form with a **tight vector at the end**: `vₙ`
is tight, `v₁, …, v_{n-1}` are built from the empty basis by expansions, and one of them has a norm
other than `2`.

See more: greene-lens-space-realization p.36
Convention: `σ` may be any integer vector, in the source it is a changemaker. -/
def IsTightLastForm (σ : Fin (n + 1) → ℤ) : Prop :=
  n ≠ 0 ∧ IsTight σ (Fin.last n) ∧ (∀ j ≠ 0, j < Fin.last n → IsExpansionAt σ j) ∧
    ∃ j ≠ 0, j < Fin.last n ∧ standardVector σ j ⬝ᵥ standardVector σ j ≠ 2
deriving Decidable

/-- The standard basis for the changemaker `σ` has a form with a tight vector `v_t` that is **built
by expansions**.  The norms `|vᵢ|` are `2` for `i < t`, and one of the following holds.
1. `t = 1`, and there is an `s > 1` with `|vᵢ| = 2` for `1 < i < s` and
   `v_s = -e_s + e_{s-1} + ⋯ + e_0`, after which the basis is built by expansions.
2. The same with `v_s = -e_s + e_{s-1} + ⋯ + e_1`.
3. The basis is built from `v₁, …, v_t` by expansions.

See more: greene-lens-space-realization p.37
Convention: `σ` may be any integer vector, in the source it is a changemaker; there `t > 1` in the last case; for `t = 1` this case adds the basis that consists of the tight vector `v₁`. -/
def IsTightExpandedForm (σ : Fin (n + 1) → ℤ) : Prop :=
  ∃ t ≠ 0, IsTight σ t ∧ (∀ i ≠ 0, i < t → standardVector σ i ⬝ᵥ standardVector σ i = 2) ∧
    ((t = 1 ∧ ∃ s > 1, (∀ i > 1, i < s → standardVector σ i ⬝ᵥ standardVector σ i = 2) ∧
        (standardVector σ s = runVector 0 s ∨ standardVector σ s = runVector 1 s) ∧
          ∀ m > s, IsExpansionAt σ m) ∨
      ∀ m > t, IsExpansionAt σ m)
deriving Decidable

/-- The standard basis for the changemaker `σ` has a form with a tight vector `v₁` and the vectors
`v₂ = -e₂ + e₁ + e₀` and `v₃ = -e₃ + e₂ + e₀`.  It is one of the following, up to truncation, and
all other vectors are `vⱼ = -eⱼ + eⱼ₋₁`.
1. `v_m = -e_m + e_{m-1} + ⋯ + e_2` for some `m ≥ 4`.
2. `v₄ = -e₄ + e₃ + e₀`, and `v_m = -e_m + e_{m-1} + ⋯ + e_2` for some `m ≥ 5`.

See more: greene-lens-space-realization p.39
Convention: `σ` may be any integer vector, in the source it is a changemaker; up to truncation means that `m > n` is allowed, and then there is no vector `v_m`. -/
def IsTightBreakableForm₁ (σ : Fin (n + 1) → ℤ) : Prop :=
  3 ≤ n ∧ ∃ m, (4 ≤ m ∧ HasChangeSets σ 1 fun
      | 2 => {0, 1}
      | 3 => {0, 2}
      | j => if j = m then Finset.Ico 2 m else {j - 1}) ∨
    (5 ≤ m ∧ HasChangeSets σ 1 fun
      | 2 => {0, 1}
      | 3 => {0, 2}
      | 4 => {0, 3}
      | j => if j = m then Finset.Ico 2 m else {j - 1})

/-- The standard basis for the changemaker `σ` has a form with a tight vector `v₁` and, for some
`s ≥ 2`, the vectors `v_s = -e_s + e_{s-1} + ⋯ + e_1` and `v_{s+1} = -e_{s+1} + e_s + e_0`.  It is
one of the following, up to truncation, and all other vectors are `vⱼ = -eⱼ + eⱼ₋₁`.
1. `s = 2`, `v₄ = -e₄ + e₃ + e₀`, and `v_m = -e_m + e_{m-1} + ⋯ + e_2` for some `m ≥ 5`.
2. `v_m = -e_m + e_{m-1} + ⋯ + e_s` for some `m > s + 1`.
3. `v_m = -e_m + e_{m-1} + ⋯ + e_{s-1}` for some `m > s + 1`.

See more: greene-lens-space-realization p.40
Convention: `σ` may be any integer vector, in the source it is a changemaker; up to truncation means that `m > n` is allowed, and then there is no vector `v_m`; in the last two cases the source has `m ≥ s + 1`, where `v_{s+1}` is given already. -/
def IsTightBreakableForm₂ (σ : Fin (n + 1) → ℤ) : Prop :=
  ∃ s, 2 ≤ s ∧ s + 1 ≤ n ∧ ∃ m, (s = 2 ∧ 5 ≤ m ∧ HasChangeSets σ 1 fun
      | 2 => {1}
      | 3 => {0, 2}
      | 4 => {0, 3}
      | j => if j = m then Finset.Ico 2 m else {j - 1}) ∨
    (s + 1 < m ∧ ∃ k ∈ ({s, s - 1} : Finset ℕ), HasChangeSets σ 1 fun j =>
      if j = s then Finset.Ico 1 s
      else if j = s + 1 then {0, s}
      else if j = m then Finset.Ico k m
      else {j - 1})

/-- The standard basis for the changemaker `σ` has a form with a tight vector `v_t`, `t ≥ 2`, the
vector `v_{t+1}` equal to `-e_{t+1} + e_t` or `-e_{t+1} + e_t + e_{t-1}`, and
`v_{t+2} = -e_{t+2} + e_{t+1} + e_{t-1} + ⋯ + e_0`.  It is one of the following, up to truncation,
and all other vectors are `vⱼ = -eⱼ + eⱼ₋₁`.
1. `v_{t+3} = -e_{t+3} + e_{t+2} + e_{t-1}`, and `v_m = -e_m + e_{m-1} + ⋯ + e_{t+1}` for some
   `m ≥ t + 4`.
2. `v_m = -e_m + e_{m-1} + ⋯ + e_{t+1}` for some `m ≥ t + 3`.

See more: greene-lens-space-realization p.42
Convention: `σ` may be any integer vector, in the source it is a changemaker; up to truncation means that `m > n` is allowed, and then there is no vector `v_m`; the two vectors `v_{t+1}` make four cases in the source. -/
def IsTightBreakableForm₃ (σ : Fin (n + 1) → ℤ) : Prop :=
  ∃ t, 2 ≤ t ∧ t + 2 ≤ n ∧ ∃ k ∈ ({t, t - 1} : Finset ℕ), ∃ m,
    (t + 4 ≤ m ∧ HasChangeSets σ t fun j =>
      if j = t + 1 then Finset.Ico k (t + 1)
      else if j = t + 2 then insert (t + 1) (Finset.range t)
      else if j = t + 3 then {t - 1, t + 2}
      else if j = m then Finset.Ico (t + 1) m
      else {j - 1}) ∨
    (t + 3 ≤ m ∧ HasChangeSets σ t fun j =>
      if j = t + 1 then Finset.Ico k (t + 1)
      else if j = t + 2 then insert (t + 1) (Finset.range t)
      else if j = m then Finset.Ico (t + 1) m
      else {j - 1})

/-- The standard basis for the changemaker `σ` has one of the **forms with a tight vector** in the
classification of the changemakers whose orthogonal lattice is a linear lattice.

See more: greene-lens-space-realization p.36
See more: greene-lens-space-realization p.37
See more: greene-lens-space-realization p.39
See more: greene-lens-space-realization p.40
See more: greene-lens-space-realization p.42
Convention: `σ` may be any integer vector, in the source it is a changemaker. -/
def IsTightForm (σ : Fin (n + 1) → ℤ) : Prop :=
  IsTightLastForm σ ∨ IsTightExpandedForm σ ∨ IsTightBreakableForm₁ σ ∨ IsTightBreakableForm₂ σ ∨
    IsTightBreakableForm₃ σ

end Published3.Changemaker
