import Canon.Topology.Knot.Khovanov.ResolutionConfiguration.Sanity

open Set

namespace Khovanov.ResolutionConfiguration.SanityExclusions

open Khovanov.ResolutionConfiguration.Sanity

/-- The endpoint count with the index read as the number of circles fails: `T4` has two endpoints
and two circles. -/
theorem not_ncard_endpoints_eq_two_mul_ncard_circles :
    ¬ ∀ D : ResolutionConfiguration,
      ((⋃ i, D.arcs i) ∩ ⋃₀ D.circles).ncard = 2 * D.circles.ncard := by
  intro h
  have h1 := h T4
  rw [ncard_endpoints_eq_two_mul_index, ncard_range_arcs.2.2.1] at h1
  have h2 : (2 : ℕ) * 1 = 2 * 2 := h1
  omega

/-- The endpoint count with the index read as the number of arcs plus one fails: `T3` has one arc
and two endpoints. -/
theorem not_ncard_endpoints_eq_two_mul_index_succ :
    ¬ ∀ D : ResolutionConfiguration,
      ((⋃ i, D.arcs i) ∩ ⋃₀ D.circles).ncard = 2 * (D.index + 1) := by
  intro h
  have h1 := h T3
  rw [ncard_endpoints_eq_two_mul_index] at h1
  have h2 : (2 : ℕ) * 1 = 2 * (1 + 1) := h1
  omega

/-- The row on maximal surgeries with the maximal surgery read as the surgery along no arcs fails:
`LB` is a surgery of itself along no arcs, and no arcs is not all of its two arcs. -/
theorem not_eq_univ_of_isSurgery_empty :
    ¬ ∀ (D E : ResolutionConfiguration) (A' : Finset (Fin D.index)),
      D.IsSurgery ∅ E → D.IsSurgery A' E → A' = Finset.univ := by
  intro h
  have h1 := h LB LB ∅ LB_isSurgery_empty LB_isSurgery_empty
  have h2 := congrArg Finset.card h1
  rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (0 : ℕ) = 2 := h2
  omega

end Khovanov.ResolutionConfiguration.SanityExclusions
