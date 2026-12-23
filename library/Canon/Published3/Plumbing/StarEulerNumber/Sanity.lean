import Canon.Lemmas.Checks.Plumbing.StarShaped
import Canon.Published3.Plumbing.StarEulerNumber
import Canon.Published3.Seifert.EulerNumber

/-!
# Tests of the orbifold Euler number of a star-shaped plumbing

* For arms with `kᵢ ≥ 2` the star is negative definite exactly if the number is negative, and the
  order of the first homology of the plumbed manifold is its absolute value times the product of the
  orders of the exceptional fibres.
* It is the Euler number of the Seifert invariants of the plumbed manifold.
* The number does not change under a blow-up of an edge at the centre.
* Values: `-1 / (p q r)` for the Brieskorn spheres `Σ(2, 3, 5)`, `Σ(2, 3, 7)` and `Σ(2, 5, 7)`; zero
  for the flat manifold with four exceptional fibres of order two.
-/

namespace Published3.StarEulerNumberTests

open Plumbing Checks.StarShaped

/-- A star is negative definite exactly if its Euler number is negative. -/
theorem isNegativeDefinite_iff {s : ℕ} {Γ : Graph s} {v : Fin s} {b : ℤ} {L : List (List ℤ)}
    (h : IsStar b Γ v L) (hL : ∀ l ∈ L, ∀ k ∈ l, 2 ≤ k) :
    Γ.IsNegativeDefinite ↔ starEulerNumber b L < 0 :=
  Checks.StarShaped.isNegativeDefinite_iff h hL

/-- The order of the first homology of the plumbed manifold. -/
theorem natAbs_det_linkingMatrix {s : ℕ} {Γ : Graph s} {v : Fin s} {b : ℤ} {L : List (List ℤ)}
    (h : IsStar b Γ v L) (hL : ∀ l ∈ L, ∀ k ∈ l, 2 ≤ k) :
    (Γ.linkingMatrix.det.natAbs : ℚ) =
      |(L.map fun l => ((chainPair l).1 : ℚ)).prod * starEulerNumber b L| :=
  Checks.StarShaped.natAbs_det_linkingMatrix h hL

/-- The plumbed manifold has the Seifert invariants `-b` and `(bᵢ, -aᵢ)`, over the sphere, and their
Euler number is that of the star. -/
theorem starEulerNumber_eq_symbolEulerNumber (b : ℤ) (L : List (List ℤ))
    (hL : ∀ l ∈ L, 0 < (chainPair l).1) :
    starEulerNumber b L = Seifert.symbolEulerNumber
      ⟨-b, true, 0, (L.map fun l => ((chainPair l).1.toNat, -(chainPair l).2) : List (ℕ × ℤ))⟩ := by
  have h : L.map (fun l => (chainFraction l)⁻¹) =
      L.map fun l => -(((-(chainPair l).2 : ℤ) : ℚ) / ((chainPair l).1.toNat : ℚ)) :=
    List.map_congr_left fun l hl => by
      have h₁ : ((chainPair l).1.toNat : ℚ) = (chainPair l).1 := by
        exact_mod_cast congrArg (Int.cast (R := ℚ)) (Int.toNat_of_nonneg (hL l hl).le)
      rw [chainFraction, inv_div, h₁]
      push_cast
      ring
  rw [starEulerNumber, h, Seifert.symbolEulerNumber, ← Multiset.sum_coe, ← Multiset.map_coe,
    Multiset.sum_map_neg, Multiset.map_coe, Multiset.map_coe, List.map_map]
  push_cast
  rw [neg_add, neg_neg]
  rfl

/-- Blow-up of the edge between the centre and the arm `k₁, k₂, …`: a new vertex of weight `-1` on
the edge, and the weights of its two neighbours go down by one. -/
theorem starEulerNumber_blowUp (b k : ℤ) (l : List ℤ) (L : List (List ℤ))
    (h : (chainPair (k :: l)).1 ≠ 0) :
    starEulerNumber (b - 1) ((1 :: (k + 1) :: l) :: L) = starEulerNumber b ((k :: l) :: L) := by
  rcases hl : chainPair l with ⟨p, q⟩
  rw [chainPair, hl] at h
  have h' : (k * p - q : ℚ) ≠ 0 := by exact_mod_cast h
  simp only [starEulerNumber, chainFraction, chainPair, hl, List.map_cons, List.sum_cons]
  push_cast
  rw [show (1 * ((k + 1) * p - q) - p : ℚ) = k * p - q by ring, inv_div, inv_div,
    show ((k + 1) * p - q : ℚ) = (k * p - q) + p by ring, add_div, div_self h']
  ring

/-- The Brieskorn spheres `Σ(2, 3, 5)`, `Σ(2, 3, 7)` and `Σ(2, 5, 7)`. -/
theorem starEulerNumber_brieskorn :
    starEulerNumber (-2) [[2], [2, 2], [2, 2, 2, 2]] = -1 / (2 * 3 * 5) ∧
      starEulerNumber (-1) [[2], [3], [7]] = -1 / (2 * 3 * 7) ∧
      starEulerNumber (-1) [[2], [5], [4, 2]] = -1 / (2 * 5 * 7) := by
  norm_num [starEulerNumber, chainFraction, chainPair]

/-- The flat manifold over the sphere with four cone points of order two. -/
theorem starEulerNumber_flat : starEulerNumber (-2) [[2], [2], [2], [2]] = 0 := by
  norm_num [starEulerNumber, chainFraction, chainPair]

end Published3.StarEulerNumberTests
