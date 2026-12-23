import Canon.Topology.Knot.FiniteType.TwoLineScheme

open MvPolynomial

namespace TwoLineScheme.Sanity

/-- The scheme of order `2` joining the lower points (the source's subset `{1}`): genuine data,
one of the source's two schemes of order `2` (CDM §14.5.4, Example after the Definition, p. 433).
-/
def lower2 : TwoLineScheme 2 := ⟨{⟨0, by decide⟩}⟩

/-- The scheme of order `2` joining the upper points (the source's subset `∅`). -/
def upper2 : TwoLineScheme 2 := ⟨∅⟩

/-- The scheme of order `3` with subset `{2}`: upper arc between pairs `0, 1`, lower between
`1, 2`. -/
def mixed3 : TwoLineScheme 3 := ⟨{⟨1, by decide⟩}⟩

/-- There are `2^(k-1)` two-line schemes of order `k`. -/
theorem card_twoLineScheme (k : ℕ) : Fintype.card (TwoLineScheme k) = 2 ^ (k - 1) := by
  rw [Fintype.card_congr (⟨TwoLineScheme.lowerArcs, TwoLineScheme.mk, fun _ => rfl, fun _ => rfl⟩ :
    TwoLineScheme k ≃ Finset (Fin (k - 1))), Fintype.card_finset, Fintype.card_fin]

/-- The scheme of order `3` with subset `{2}` has `3 + 1 = 4` connected components. -/
theorem card_connectedComponent_mixed3 : Fintype.card mixed3.graph.ConnectedComponent = 4 := by
  decide +kernel

/-- Degenerate case: there is exactly one scheme of order `0`, and it has no points and so no
connected components. -/
theorem order_zero :
    Fintype.card (TwoLineScheme 0) = 1 ∧
      ∀ σ : TwoLineScheme 0, Fintype.card σ.graph.ConnectedComponent = 0 := by
  decide +kernel

/-- The monomial is the product of `X` over the multiset of component weights. -/
theorem monomial_eq_prod {k : ℕ} (σ : TwoLineScheme k) (i j : Fin k → ℕ) (s : Multiset ℕ)
    (h : Finset.univ.val.map (σ.componentWeight i j) = s) : σ.monomial ℤ i j = (s.map X).prod := by
  rw [← h, Multiset.map_map]; rfl

/-- Source example: the lower scheme of order `2` gives `x_{i₁+i₂} x_{j₁} x_{j₂}`
(here `i = (1, 2)`, `j = (4, 8)`). -/
theorem monomial_lower2 : lower2.monomial ℤ ![1, 2] ![4, 8] = X 3 * X 4 * X 8 := by
  rw [monomial_eq_prod _ _ _ {3, 4, 8} (by decide +kernel)]
  simp [mul_assoc]

/-- Source example: the upper scheme of order `2` gives `x_{i₁} x_{i₂} x_{j₁+j₂}`
(here `i = (1, 2)`, `j = (4, 8)`). -/
theorem monomial_upper2 : upper2.monomial ℤ ![1, 2] ![4, 8] = X 1 * X 2 * X 12 := by
  rw [monomial_eq_prod _ _ _ {1, 2, 12} (by decide +kernel)]
  simp [mul_assoc]

/-- The scheme of order `3` with subset `{2}` and `i = (1, 2, 4)`, `j = (8, 16, 32)` gives
`x_{i₁} x_{j₁+j₂} x_{i₂+i₃} x_{j₃}`. -/
theorem monomial_mixed3 :
    mixed3.monomial ℤ ![1, 2, 4] ![8, 16, 32] = X 1 * X 24 * X 6 * X 32 := by
  rw [monomial_eq_prod _ _ _ {1, 24, 6, 32} (by decide +kernel)]
  simp [mul_assoc]

/-- Degenerate case: the monomial of a scheme of order `0` is the empty product `1`. -/
theorem monomial_order_zero (σ : TwoLineScheme 0) (i j : Fin 0 → ℕ) : σ.monomial ℤ i j = 1 := by
  rw [TwoLineScheme.monomial, Finset.univ_eq_empty_iff.2
    (Fintype.card_eq_zero_iff.1 (order_zero.2 σ)), Finset.prod_empty]

end TwoLineScheme.Sanity

namespace JacobiDiagram.TwoLineSchemeSanity

/-- `B_2` is the wheel `w₂` (CDM: the value `P(B_2)` agrees with that of `w₂` in Chapter 6). -/
theorem baguette_one_two : baguette 1 ![2] = wheel 2 := by
  have hE : (baguette 1 ![2]).ends = (wheel 2).ends := by decide +kernel
  have hP : ∀ e ∈ (baguette 1 ![2]).ends, (baguette 1 ![2]).pair e = (wheel 2).pair e := by
    decide +kernel
  refine JacobiDiagram.ext hE (funext fun e => ?_)
  by_cases he : e ∈ (baguette 1 ![2]).ends
  · exact hP e he
  · rw [((baguette 1 ![2]).pair_eq_self e).2 he, ((wheel 2).pair_eq_self e).2 (hE ▸ he)]

/-- `B_{1,2,3}` has `2(1 + 2 + 3 + 3 - 1) = 16` vertices (degree `8`), of which `6` are legs. -/
theorem baguette_degree_legs :
    (baguette 3 ![1, 2, 3]).degree = 8 ∧ (baguette 3 ![1, 2, 3]).legs.card = 6 := by
  decide +kernel

/-- In `B_{1,1}` (bar vertices: leg `0`, wall bottom `1`, leg `2`, wall top `3`) the wall joins
slot `0` of `1` and `3`, and at both wall vertices slot `1` leads back to the previous vertex:
the counterclockwise order at a wall vertex is wall, previous, next, as in the planar picture. -/
theorem baguette_one_one_walls :
    (baguette 2 ![1, 1]).pair (.inner 1 0) = .inner 3 0 ∧
      (baguette 2 ![1, 1]).pair (.inner 1 1) = .inner 0 1 ∧
      (baguette 2 ![1, 1]).pair (.inner 3 1) = .inner 2 1 := by
  decide +kernel

/-- Degenerate cases: `k = 0` and `B_0` (one part, no legs) are the empty diagram `w₀`. -/
theorem baguette_degenerate : baguette 0 ![] = wheel 0 ∧ baguette 1 ![0] = wheel 0 := by
  have key : ∀ D : JacobiDiagram (.twist 0) Unit, D.ends = (wheel 0).ends →
      (∀ e ∈ D.ends, D.pair e = (wheel 0).pair e) → D = wheel 0 := fun D hE hP => by
    refine JacobiDiagram.ext hE (funext fun e => ?_)
    by_cases he : e ∈ D.ends
    · exact hP e he
    · rw [(D.pair_eq_self e).2 he, ((wheel 0).pair_eq_self e).2 (hE ▸ he)]
  exact ⟨key _ (by decide +kernel) (by decide +kernel),
    key _ (by decide +kernel) (by decide +kernel)⟩

/-- The trivalent vertices of the bar with walls are indexed by Mathlib's `Finset.range m`, i.e.
`0, …, m - 1`, and its legs by the fixed points of `τ` in `Finset.range m`.
Catalogue: qt-def-baguette-diagram. -/
theorem barWithWalls_ends_range (m : ℕ) (τ : ℕ → ℕ) (hτ : ∀ v < m, τ v < m ∧ τ (τ v) = v)
    (v : ℕ) :
    (∀ j : Fin 3, HalfEdge.inner v j ∈ (barWithWalls m τ hτ).ends ↔ v ∈ Finset.range m) ∧
      (HalfEdge.leg () v ∈ (barWithWalls m τ hτ).ends ↔ v ∈ Finset.range m ∧ τ v = v) := by
  refine ⟨fun j => ?_, ?_⟩ <;> simp [barWithWalls]

end JacobiDiagram.TwoLineSchemeSanity

