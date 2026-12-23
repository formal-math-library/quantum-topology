import Canon.Published3.Changemaker.Expansion
import Canon.Published3.Changemaker.ReportedNorms

/-!
# Standard bases with a gappy vector

If the lattice orthogonal to a changemaker is linear, and if its standard basis has a gappy vector
but no tight one, then the source finds a few families for the standard basis. In all of them there
is one gappy vector `v_g = -e_g + e_{g-1} + ⋯ + e_j + e_k`, and the other vectors are reported by
their norms.

## Main definitions

* `Published3.Changemaker.IsGappyForm σ g`: the standard basis belongs to one of these families.
-/

namespace Published3.Changemaker

variable {n : ℕ}

/-- The standard basis `v₁, …, vₙ` of the changemaker `σ` has one of the **forms with a gappy vector
`v_g`** and no tight vector. In these forms `s ≥ 2` is the first index with `|v_s| ≥ 3`, a norm that
is not mentioned is `2`, and a condition on a vector `vᵢ` with `i > n` is void.

See more: greene-lens-space-realization p.35
See more: greene-lens-space-realization p.33
See more: greene-lens-space-realization p.34
Convention: these are the forms of the Proposition as it is printed. Two more families of changemakers have a linear lattice and a gappy, but no tight vector: `k = s - 1`, `j = s + 1`, `g = s + 2` and `|v_s| = s + 1`, `|v_{g+1}| = 4`; and `k = 1`, `g = j + 1` and `|v₂| = 3`, `|v_j| = j`, `|v_{g+1}| = 4`. -/
inductive IsGappyForm (σ : Fin (n + 1) → ℤ) (g : Fin (n + 1)) : Prop
  /-- `n = g` and `j = k + 2`, the vectors before `v_g` are built by expansions from the empty
  basis, and `|vᵢ| = 2` for `k + 1 < i < g`. -/
  | expansions (k : ℕ) (hn : (g : ℕ) = n) (h : IsGappyWith σ g k (k + 2))
    (he : ∀ i < g, i ≠ 0 → IsExpansionAt σ i)
    (hl : ∀ i < g, k + 1 < i → standardVector σ i ⬝ᵥ standardVector σ i = 2)
  /-- `k = s - 1`, `j = s + 1` and `|v_s| = s + 1`, `|v_{s+2}| = 4`, `|v_{g+1}| = 3`. -/
  | empty₁ (s : ℕ) (hs : 2 ≤ s) (hg : s + 2 < g) (h : IsGappyWith σ g (s - 1) (s + 1))
    (hl : IsReportedBy σ {g} [(s, s + 1), (s + 2, 4), (g + 1, 3)])
  /-- `k = s`, `j = s + 2` and `|v_s| = s + 1`, `|v_{s+1}| = |v_{s+2}| = |v_{g+1}| = 3`. -/
  | empty₃ (s : ℕ) (hs : 2 ≤ s) (h : IsGappyWith σ g s (s + 2))
    (hl : IsReportedBy σ {g} [(s, s + 1), (s + 1, 3), (s + 2, 3), (g + 1, 3)])
  /-- `k = 1`, `s = 2` and `|v₂| = 3`, `|v_j| = j`, `|v_{j+1}| = |v_{g+1}| = 3`. -/
  | empty₄ (j : ℕ) (hg : j + 1 < g) (h : IsGappyWith σ g 1 j)
    (hl : IsReportedBy σ {g} [(2, 3), (j, j), (j + 1, 3), (g + 1, 3)])
  /-- `k = 1`, `s = 2` and `|v₂| = 3`, `|v_j| = j`, `|v_{g+1}| = 3`. -/
  | empty₅ (j : ℕ) (h : IsGappyWith σ g 1 j)
    (hl : IsReportedBy σ {g} [(2, 3), (j, j), (g + 1, 3)])
  /-- `k = s`, `j = s + 2` and `|v_s| = s + 1`, `|v_{s+1}| = |v_{g+1}| = 3`, `|v_{s+2}| = 4`. -/
  | base₁ (s : ℕ) (hs : 2 ≤ s) (h : IsGappyWith σ g s (s + 2))
    (hl : IsReportedBy σ {g} [(s, s + 1), (s + 1, 3), (s + 2, 4), (g + 1, 3)])
  /-- `k = 1`, `j = 3`, `s = 2` and `|v₂| = 3`, `|v₃| = 4`, `|v_{g+1}| = 3`. -/
  | base₂ (h : IsGappyWith σ g 1 3) (hl : IsReportedBy σ {g} [(2, 3), (3, 4), (g + 1, 3)])
  /-- `k = s - 1`, `j = s + 1` and `|v_s| = s + 1`, `|v_{s+2}| = |v_{g+1}| = 3`. -/
  | base₃ (s : ℕ) (hs : 2 ≤ s) (hg : s + 2 < g) (h : IsGappyWith σ g (s - 1) (s + 1))
    (hl : IsReportedBy σ {g} [(s, s + 1), (s + 2, 3), (g + 1, 3)])
  /-- `g = s + 2`, `k = s - 1`, `j = s + 1` and `|v_s| = s + 1`, `|v_{s+3}| = 5`. -/
  | triangle (s : ℕ) (hs : 2 ≤ s) (hg : (g : ℕ) = s + 2) (h : IsGappyWith σ g (s - 1) (s + 1))
    (hl : IsReportedBy σ {g} [(s, s + 1), (s + 3, 5)])

end Published3.Changemaker
