import Canon.Skein.Hecke.MarkovTrace.Sanity

open Finset YoungDiagram
namespace YoungDiagram

/-- Under the source's standing hypotheses `N ≥ 2`, `K ≥ 1`, `admissible N K` is the source's
`Γ_{N,K} = {(λ_1, …, λ_p) | λ_1 ≤ K, p < N}`: `μ.rowLens` is the partition `(λ_1 ≥ ⋯ ≥ λ_p ≥ 1)`
of `μ`, its length is `p`, and every part is at most `K` exactly when `λ_1` is. The proof does
not use `N ≥ 2`, `K ≥ 1`: for other `N`, `K`, where the source defines no `Γ_{N,K}`, the Lean
set is still the set of diagrams with fewer than `N` rows, each of length at most `K`.
See more: Andersen–Ueno, Construction of the RT TQFT from CFT, §3.5, unnumbered.
Catalogue: qt-def-admissible-set-of-young-diagrams-n-k. -/
theorem mem_admissible_iff (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (μ : YoungDiagram) :
    μ ∈ admissible N K ↔ (μ.rowLens.length < N ∧ ∀ r ∈ μ.rowLens, r ≤ K) := by
  rw [length_rowLens]
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨hcol, fun r hr => ?_⟩
    rw [rowLens, List.mem_map] at hr
    obtain ⟨i, -, rfl⟩ := hr
    exact (μ.rowLen_anti 0 i (Nat.zero_le i)).trans hrow
  · rintro ⟨hcol, hrow⟩
    refine ⟨?_, hcol⟩
    rcases Nat.eq_zero_or_pos (μ.colLen 0) with h0 | h0
    · have h00 : μ.rowLen 0 = 0 := Nat.eq_zero_of_not_pos fun h => by
        have := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h); omega
      omega
    · exact hrow _ (List.mem_map.2 ⟨0, List.mem_range.2 h0, rfl⟩)

end YoungDiagram
