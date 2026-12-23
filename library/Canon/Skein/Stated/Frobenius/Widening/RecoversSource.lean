import Canon.Skein.Stated.Frobenius.Sanity

noncomputable section
open Set unitInterval
open scoped Manifold
local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
namespace ArcMarkedSurface
variable (S : ArcMarkedSurface 𝓝 F)

/-- Where the printed exponent `3g - 3 + n + |A|` is `≥ 0`, `D_Σ` of a connected non-small
surface is the printed `N^{3g-3+n+|A|}`, the exponent read in `ℤ`: the truncation does not act.
The hypothesis `0 ≤ 3g - 3 + n + |A|` is not made in the source: the statement agrees with the
source there; where it fails (as at the unmarked annulus, exponent `-1`) the Lean says `1` and the
source `N^{-1}` (`piDegreeFormula_of_unmarkedAnnulus`; no other non-small case is negative, which
is not proved here).
See more: karuo-korinman-semi-weight, Definition 2.25, pdf p. 12.
Catalogue: qt-def-small-marked-surface-combinatorial-pi-degree-formula-d. -/
theorem piDegreeFormula_eq_zpow_of_connected [ConnectedSpace F] (c : ConnectedComponents F)
    (hc : ¬ S.IsSmallComponent c) (N g n a : ℕ) (hg : 𝓝.componentGenus c = g)
    (hn : 𝓝.componentBoundaryCount c = n) (ha : S.componentEdgeCount c = a)
    (he : 0 ≤ 3 * (g : ℤ) - 3 + n + a) :
    (S.piDegreeFormula N : ℚ) = (N : ℚ) ^ (3 * (g : ℤ) - 3 + n + a) := by
  rw [S.piDegreeFormula_of_connected c hc N g n a hg hn ha,
    show 3 * (g : ℤ) - 3 + n + a = ((3 * g + n + a - 3 : ℕ) : ℤ) by omega, zpow_natCast,
    Nat.cast_pow]

/-- The truncation of the exponent acts exactly where the printed exponent is negative: for
`N ≥ 2`, `D_Σ` of a connected non-small surface is the printed `N^{3g-3+n+|A|}` (exponent in
`ℤ`) iff `3g - 3 + n + |A| ≥ 0`. The one connected non-small surface with a negative printed
exponent is the unmarked annulus (`g = 0`, `n = 2`, `|A| = 0`). The hypothesis `2 ≤ N` holds
under Convention 2.16 (`N ≥ 3` odd). Where it fails (`N ≤ 1`),
the Lean value and the printed power agree, except for the annulus at `N = 0` (Lean `1`, and
`0⁻¹ = 0` in `ℚ`), a case the source does not reach.
See more: karuo-korinman-semi-weight, Definition 2.25, pdf p. 12.
Catalogue: qt-def-small-marked-surface-combinatorial-pi-degree-formula-d. -/
theorem piDegreeFormula_eq_zpow_iff_of_connected [ConnectedSpace F] (c : ConnectedComponents F)
    (hc : ¬ S.IsSmallComponent c) (N g n a : ℕ) (hg : 𝓝.componentGenus c = g)
    (hn : 𝓝.componentBoundaryCount c = n) (ha : S.componentEdgeCount c = a) (hN : 2 ≤ N) :
    (S.piDegreeFormula N : ℚ) = (N : ℚ) ^ (3 * (g : ℤ) - 3 + n + a) ↔
      0 ≤ 3 * (g : ℤ) - 3 + n + a := by
  refine ⟨fun h => ?_, S.piDegreeFormula_eq_zpow_of_connected c hc N g n a hg hn ha⟩
  by_contra he
  rw [S.piDegreeFormula_of_connected c hc N g n a hg hn ha,
    show 3 * g + n + a - 3 = 0 by omega, pow_zero, Nat.cast_one] at h
  have h1 : (1 : ℚ) < N := by exact_mod_cast hN
  exact (zpow_lt_one_of_neg₀ h1 (by omega)).ne h.symm

/-- The unmarked annulus (connected, genus `0`, `2` boundary circles, no edge) has `D_Σ = 1`,
whether or not it is counted small; the printed `N^{3·0-3+2+0} = N^{-1}` differs from it for
every `N ≥ 2`. Among connected surfaces this is the one case where this definition departs from
the printed formula (the source makes `D_Σ` the PI degree, a positive integer).
See more: karuo-korinman-semi-weight, Definition 2.25, pdf p. 12.
Catalogue: qt-def-small-marked-surface-combinatorial-pi-degree-formula-d. -/
theorem piDegreeFormula_of_unmarkedAnnulus [ConnectedSpace F] (c : ConnectedComponents F)
    (N : ℕ) (hg : 𝓝.componentGenus c = 0) (hn : 𝓝.componentBoundaryCount c = 2)
    (ha : S.componentEdgeCount c = 0) :
    S.piDegreeFormula N = 1 ∧ (2 ≤ N → (S.piDegreeFormula N : ℚ) ≠ (N : ℚ) ^ (-1 : ℤ)) := by
  have h1 : S.piDegreeFormula N = 1 := by
    by_cases hc : S.IsSmallComponent c
    · have : Unique (ConnectedComponents F) := uniqueOfSubsingleton c
      rw [piDegreeFormula, finprod_unique, Subsingleton.elim (default : ConnectedComponents F) c]
      simp [hc]
    · rw [S.piDegreeFormula_of_connected c hc N 0 2 0 hg hn ha]
      simp
  refine ⟨h1, fun hN => ?_⟩
  have h2 : (1 : ℚ) < N := by exact_mod_cast hN
  rw [h1, Nat.cast_one, zpow_neg_one]
  exact ne_of_gt (inv_lt_one_of_one_lt₀ h2)

/-- At `N = 3`, the least order that Convention 2.16 allows, a
connected non-small surface of genus `1` with one boundary circle carrying one edge has
`D_Σ = 3^{3-3+1+1} = 9`.
See more: karuo-korinman-semi-weight, Definition 2.25, pdf p. 12.
Catalogue: qt-def-small-marked-surface-combinatorial-pi-degree-formula-d. -/
theorem piDegreeFormula_three_of_genus_one [ConnectedSpace F] (c : ConnectedComponents F)
    (hc : ¬ S.IsSmallComponent c) (hg : 𝓝.componentGenus c = 1)
    (hn : 𝓝.componentBoundaryCount c = 1) (ha : S.componentEdgeCount c = 1) :
    S.piDegreeFormula 3 = 9 := by
  rw [S.piDegreeFormula_of_connected c hc 3 1 1 1 hg hn ha]
  norm_num

/-- Under the source's own `N` (Convention 2.16: `N = ord ω` odd and `≥ 3`), `D_Σ` of a connected
non-small surface is the printed `N^{3g-3+n+|A|}` exactly
where that exponent is `≥ 0`.
See more: karuo-korinman-semi-weight, Definition 2.25 and Convention 2.16, pdf p. 12, 11.
Catalogue: qt-def-small-marked-surface-combinatorial-pi-degree-formula-d. -/
theorem piDegreeFormula_orderOf_eq_zpow_iff [ConnectedSpace F] (c : ConnectedComponents F)
    (hc : ¬ S.IsSmallComponent c) (ω : ℂˣ) (hω : Odd (orderOf ω) ∧ 3 ≤ orderOf ω) (g n a : ℕ)
    (hg : 𝓝.componentGenus c = g) (hn : 𝓝.componentBoundaryCount c = n)
    (ha : S.componentEdgeCount c = a) :
    (S.piDegreeFormula (orderOf ω) : ℚ) = (orderOf ω : ℚ) ^ (3 * (g : ℤ) - 3 + n + a) ↔
      0 ≤ 3 * (g : ℤ) - 3 + n + a :=
  S.piDegreeFormula_eq_zpow_iff_of_connected c hc _ g n a hg hn ha (by omega)

/-- A case outside Convention 2.16: at `N = 0` (`ω` not a root of unity) a connected non-small
surface with a positive exponent gets `D_Σ = 0`; the source defines no `D_Σ` there.
See more: karuo-korinman-semi-weight, Definition 2.25 and Convention 2.16, pdf p. 12, 11.
Catalogue: qt-def-small-marked-surface-combinatorial-pi-degree-formula-d. -/
theorem piDegreeFormula_zero_of_connected [ConnectedSpace F] (c : ConnectedComponents F)
    (hc : ¬ S.IsSmallComponent c) (g n a : ℕ) (hg : 𝓝.componentGenus c = g)
    (hn : 𝓝.componentBoundaryCount c = n) (ha : S.componentEdgeCount c = a)
    (he : 3 < 3 * g + n + a) : S.piDegreeFormula 0 = 0 := by
  rw [S.piDegreeFormula_of_connected c hc 0 g n a hg hn ha, zero_pow (by omega)]

end ArcMarkedSurface
end
