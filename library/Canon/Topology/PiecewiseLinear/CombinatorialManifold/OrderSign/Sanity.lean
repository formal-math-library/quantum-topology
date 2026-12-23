import Canon.Topology.PiecewiseLinear.CombinatorialManifold.OrderSign
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Sanity
import Canon.Lemmas.SimplicialComplex.OrderedSimplexFace
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientation

/-!
# Tests for the signs that compare an orientation with an order of the vertices

General complexes: the sign `ε_o(μ)` of a simplex is `1` or `-1`; the orientation on any list of
the vertices of `μ` is `ε_o(μ)` times the sign of the permutation that sorts the list, so that
`ε_o(μ) = 1` exactly when the orientation of `μ` is the one of the increasing list; reversing the
orientation changes both signs. The sign `μ_o(κ)` of the face of `μ` opposite to its `i`-th
vertex is `(-1) ^ i * ε_o(μ)`; it is `1` or `-1` on the simplices contained in `μ` and `0` on the
others; it is the orientation on the list that starts with the vertex of `μ` missing from `κ`
and goes on with the vertices of `κ` in increasing order; for any list `w₀, …, wₙ₊₁` of the
vertices of `μ` that represents the orientation of `μ`, it compares
`(-1) ^ i ⟨w₀, …, wᵢ₋₁, wᵢ₊₁, …, wₙ₊₁⟩` with the increasing list of these vertices; and the two
simplices on the two sides of `κ` give `κ` opposite signs.

The example is the boundary `∂Δⁿ⁺¹` of the standard simplex with its vertices ordered by their
indices and the boundary orientation, for `n = 4` a combinatorial `4`-manifold: the simplex
opposite to the vertex `k` has `ε_o = (-1) ^ k`, and its face opposite to its `i`-th vertex has
`μ_o = (-1) ^ (i + k)`.
-/

namespace Geometry.SimplicialComplex.OrderSignSanity

universe u

open Geometry Geometry.SimplicialComplex

section General

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] {n : ℕ}

/-- The sign `ε_o(μ)` is `1` or `-1`. -/
theorem orderSign_eq_one_or (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1)) :
    ω.orderSigns.1 μ = 1 ∨ ω.orderSigns.1 μ = -1 :=
  ω.toFun_eq_one_or _ μ.isOrderedFace_orderEmbOfFin

/-- The orientation on a list of the vertices of `μ`, obtained from the increasing list by a
permutation `τ`, is the sign of `τ` times `ε_o(μ)`. -/
theorem toFun_orderEmbOfFin_perm (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1))
    (τ : Equiv.Perm (Fin (n + 2))) :
    ω.toFun (fun i => (μ.1.orderEmbOfFin μ.2.2 (τ i) : E)) =
      (Equiv.Perm.sign τ : ℤ) * ω.orderSigns.1 μ :=
  ω.toFun_comp_perm (fun i => (μ.1.orderEmbOfFin μ.2.2 i : E)) τ

/-- The sign `ε_o(μ)` is `1` exactly when the orientation of `μ` is the one of the increasing
list of its vertices: the lists of the vertices of `μ` that the orientation makes positive are
the even permutations of the increasing list. -/
theorem orderSign_eq_one_iff (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1)) :
    ω.orderSigns.1 μ = 1 ↔ ∀ τ : Equiv.Perm (Fin (n + 2)),
      ω.toFun (fun i => (μ.1.orderEmbOfFin μ.2.2 (τ i) : E)) = (Equiv.Perm.sign τ : ℤ) := by
  constructor
  · intro h τ
    rw [toFun_orderEmbOfFin_perm, h, mul_one]
  · intro h
    have h1 := h 1
    rwa [Equiv.Perm.sign_one, Units.val_one] at h1

/-- The sign `ε_o(μ)` is `-1` exactly when the orientation of `μ` is the opposite of the one of
the increasing list of its vertices: the lists that the orientation makes positive are the odd
permutations of the increasing list. -/
theorem orderSign_eq_neg_one_iff (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1)) :
    ω.orderSigns.1 μ = -1 ↔ ∀ τ : Equiv.Perm (Fin (n + 2)),
      ω.toFun (fun i => (μ.1.orderEmbOfFin μ.2.2 (τ i) : E)) = -(Equiv.Perm.sign τ : ℤ) := by
  constructor
  · intro h τ
    rw [toFun_orderEmbOfFin_perm, h, mul_neg, mul_one]
  · intro h
    have h1 := h 1
    rwa [Equiv.Perm.sign_one, Units.val_one] at h1

/-- Reversing the orientation changes the sign `ε_o(μ)`. -/
theorem orderSign_reverse (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1)) :
    ω.reverse.orderSigns.1 μ = -ω.orderSigns.1 μ :=
  rfl

/-- The sign `μ_o(κ)` of the face `κ` of `μ` opposite to its `i`-th vertex is
`(-1) ^ i * ε_o(μ)`. -/
theorem faceOrderSign_orderedFace (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1))
    (i : Fin (n + 2)) :
    ω.orderSigns.2 μ (K.orderedFace (Fin.succAboveOrderEmb i) μ) =
      (-1) ^ (i : ℕ) * ω.orderSigns.1 μ :=
  sum_ite_orderedFace_succAbove μ i fun j => (-1) ^ (j : ℕ) * ω.orderSigns.1 μ

/-- The sign `μ_o(κ)` is `0` when `κ` is not contained in `μ`. -/
theorem faceOrderSign_eq_zero (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1))
    (κ : K.Simplices n) (h : ¬ κ.1 ⊆ μ.1) : ω.orderSigns.2 μ κ = 0 := by
  show Orientation.orderSigns.mu ω μ κ = 0
  exact Finset.sum_eq_zero fun _ _ => if_neg fun hi => h hi.1

/-- The sign `μ_o(κ)` is `1` or `-1` when `κ` is contained in `μ`. -/
theorem faceOrderSign_eq_one_or (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1))
    (κ : K.Simplices n) (h : κ.1 ⊆ μ.1) :
    ω.orderSigns.2 μ κ = 1 ∨ ω.orderSigns.2 μ κ = -1 := by
  obtain ⟨i, rfl⟩ := exists_eq_orderedFace_succAbove h
  rw [faceOrderSign_orderedFace]
  rcases orderSign_eq_one_or ω μ with h1 | h1 <;>
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h2 | h2 <;> simp [h1, h2]

/-- The sign `μ_o(κ)` is the orientation on the list that starts with the vertex of `μ` missing
from `κ` and goes on with the vertices of `κ` in increasing order. -/
theorem faceOrderSign_eq_toFun_cons (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1))
    (κ : K.Simplices n) (h : κ.1 ⊆ μ.1) (v : K.vertices) (hv : v ∈ μ.1) (hvκ : v ∉ κ.1) :
    ω.orderSigns.2 μ κ =
      ω.toFun (Fin.cons (v : E) fun l => (κ.1.orderEmbOfFin κ.2.2 l : E) : Fin (n + 2) → E) := by
  obtain ⟨i, rfl⟩ := exists_eq_orderedFace_succAbove h
  obtain rfl := eq_orderEmbOfFin_of_notMem_orderedFace_succAbove hv hvκ
  rw [faceOrderSign_orderedFace]
  simp only [orderEmbOfFin_orderedFace]
  exact (ω.toFun_cons_succAbove (fun j => (μ.1.orderEmbOfFin μ.2.2 j : E)) i).symm

/-- The orientation on the list that starts with the `i`-th vertex of `μ` and goes on with its
other vertices in increasing order is the sign `μ_o` of the face opposite to the `i`-th
vertex. -/
theorem toFun_cons_succAbove_eq_faceOrderSign (ω : K.Orientation (n + 1))
    (μ : K.Simplices (n + 1)) (i : Fin (n + 2)) :
    ω.toFun (Fin.cons (μ.1.orderEmbOfFin μ.2.2 i : E)
      fun l => (μ.1.orderEmbOfFin μ.2.2 (i.succAbove l) : E) : Fin (n + 2) → E) =
        ω.orderSigns.2 μ (K.orderedFace (Fin.succAboveOrderEmb i) μ) := by
  rw [faceOrderSign_orderedFace]
  exact ω.toFun_cons_succAbove (fun j => (μ.1.orderEmbOfFin μ.2.2 j : E)) i

/-- The rule for the induced orientation, for any list of the vertices. Let `w₀, …, wₙ₊₁` be a
list of the vertices of `μ`, obtained from the increasing list by a permutation `ρ`, and let `κ`
be the face of `μ` opposite to `wᵢ`. If the permutation `τ` sorts the list
`w₀, …, wᵢ₋₁, wᵢ₊₁, …, wₙ₊₁` of the vertices of `κ`, then the orientation on `w₀, …, wₙ₊₁` is
`(-1) ^ i * sign τ * μ_o(κ)`. So when `⟨w₀, …, wₙ₊₁⟩` is the orientation of `μ`, the sign
`μ_o(κ)` compares `(-1) ^ i ⟨w₀, …, wᵢ₋₁, wᵢ₊₁, …, wₙ₊₁⟩` with the increasing list. -/
theorem toFun_eq_mul_faceOrderSign (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1))
    (ρ : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ l, μ.1.orderEmbOfFin μ.2.2 (ρ (i.succAbove l)) =
      (K.orderedFace (Fin.succAboveOrderEmb (ρ i)) μ).1.orderEmbOfFin
        (K.orderedFace (Fin.succAboveOrderEmb (ρ i)) μ).2.2 (τ l)) :
    ω.toFun (fun j => (μ.1.orderEmbOfFin μ.2.2 (ρ j) : E)) =
      (-1) ^ (i : ℕ) * (Equiv.Perm.sign τ : ℤ) *
        ω.orderSigns.2 μ (K.orderedFace (Fin.succAboveOrderEmb (ρ i)) μ) := by
  have h' : ∀ l, ρ (i.succAbove l) = (ρ i).succAbove (τ l) := fun l =>
    (μ.1.orderEmbOfFin μ.2.2).injective ((h l).trans (orderEmbOfFin_orderedFace _ μ (τ l)))
  rw [faceOrderSign_orderedFace, toFun_orderEmbOfFin_perm, Equiv.Perm.sign_eq_of_succAbove ρ i τ h']
  ring

/-- Reversing the orientation changes the sign `μ_o(κ)`. -/
theorem faceOrderSign_reverse (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1))
    (κ : K.Simplices n) : ω.reverse.orderSigns.2 μ κ = -ω.orderSigns.2 μ κ := by
  show Orientation.orderSigns.mu ω.reverse μ κ = -Orientation.orderSigns.mu ω μ κ
  unfold Orientation.orderSigns.mu
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact mul_neg _ _
  · rw [neg_zero]

/-- Two different `(n + 1)`-simplices that contain the `n`-simplex `κ` induce opposite
orientations on it: their signs `μ_o(κ)` add up to `0`. -/
theorem faceOrderSign_add_faceOrderSign (ω : K.Orientation (n + 1)) {μ μ' : K.Simplices (n + 1)}
    (hμ : μ ≠ μ') (κ : K.Simplices n) (h : κ.1 ⊆ μ.1) (h' : κ.1 ⊆ μ'.1) :
    ω.orderSigns.2 μ κ + ω.orderSigns.2 μ' κ = 0 := by
  obtain ⟨i, hi⟩ := exists_eq_orderedFace_succAbove h
  obtain ⟨i', hi'⟩ := exists_eq_orderedFace_succAbove h'
  have hvκ : μ.1.orderEmbOfFin μ.2.2 i ∉ κ.1 := fun hmem =>
    (orderEmbOfFin_mem_orderedFace_succAbove μ i i).1 (hi ▸ hmem) rfl
  have hvκ' : μ'.1.orderEmbOfFin μ'.2.2 i' ∉ κ.1 := fun hmem =>
    (orderEmbOfFin_mem_orderedFace_succAbove μ' i' i').1 (hi' ▸ hmem) rfl
  have hcons : ∀ (ν : K.Simplices (n + 1)) (j : Fin (n + 2)),
      κ = K.orderedFace (Fin.succAboveOrderEmb j) ν →
        (Fin.cons (ν.1.orderEmbOfFin ν.2.2 j : E) fun l => (κ.1.orderEmbOfFin κ.2.2 l : E) :
          Fin (n + 2) → E) = Fin.cons (ν.1.orderEmbOfFin ν.2.2 j : E)
            fun l => (ν.1.orderEmbOfFin ν.2.2 (j.succAbove l) : E) := by
    rintro ν j rfl
    simp only [orderEmbOfFin_orderedFace]
    rfl
  have hne : (μ.1.orderEmbOfFin μ.2.2 i : E) ≠ (μ'.1.orderEmbOfFin μ'.2.2 i' : E) := by
    intro heq
    refine hμ (Subtype.ext (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_))
    · have hw' : w ∈ Set.range (μ.1.orderEmbOfFin μ.2.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact hw
      obtain ⟨j, rfl⟩ := hw'
      by_cases hji : j = i
      · rw [hji, Subtype.ext heq]
        exact Finset.orderEmbOfFin_mem _ _ _
      · exact h' (hi ▸ (orderEmbOfFin_mem_orderedFace_succAbove μ i j).2 hji)
    · rw [μ.2.2, μ'.2.2]
  rw [faceOrderSign_eq_toFun_cons ω μ κ h _ (Finset.orderEmbOfFin_mem _ _ _) hvκ,
    faceOrderSign_eq_toFun_cons ω μ' κ h' _ (Finset.orderEmbOfFin_mem _ _ _) hvκ',
    ω.opposite _ _ _ hne κ.isOrderedFace_orderEmbOfFin.2
      (hcons μ i hi ▸ μ.isOrderedFace_cons_succAbove i)
      (hcons μ' i' hi' ▸ μ'.isOrderedFace_cons_succAbove i'), neg_add_cancel]

end General

section Boundary

open stdSimplexBoundary

attribute [local instance] stdSimplexBoundary.vertexOrder

/-- In `∂Δⁿ⁺²`, with the vertices ordered by their indices and the boundary orientation, the
simplex opposite to the vertex `k` has the sign `ε_o = (-1) ^ k`. -/
theorem orderSign_facet (n : ℕ) (k : Fin (n + 3)) :
    (orientation (n + 1)).orderSigns.1 (facet k) = (-1) ^ (k : ℕ) :=
  orientation_toFun_orderEmbOfFin_facet k

/-- In `∂Δⁿ⁺²`, with the vertices ordered by their indices and the boundary orientation, the
face opposite to the `i`-th vertex of the simplex opposite to the vertex `k` has the sign
`μ_o = (-1) ^ (i + k)`. -/
theorem faceOrderSign_facet (n : ℕ) (k : Fin (n + 3)) (i : Fin (n + 2)) :
    (orientation (n + 1)).orderSigns.2 (facet k)
      ((stdSimplexBoundary (n + 2)).orderedFace (Fin.succAboveOrderEmb i) (facet k)) =
        (-1) ^ ((i : ℕ) + k) := by
  rw [faceOrderSign_orderedFace, orderSign_facet, pow_add]

/-- The boundary `∂Δ⁵` of the standard `5`-simplex is a combinatorial `4`-manifold; with its
vertices ordered by their indices and the boundary orientation, its six `4`-simplices have the
signs `ε_o = 1, -1, 1, -1, 1, -1`, and with the reversed orientation the opposite signs: so the
simplex with the vertices `1, …, 5` has `ε_o = -1` in the orientation opposite to the one of the
boundary. -/
theorem orderSign_boundary_five :
    (stdSimplexBoundary 5).IsCombinatorialManifold 4 ∧
      (∀ k : Fin 6, (orientation 4).orderSigns.1 (facet k) = (-1) ^ (k : ℕ)) ∧
        (orientation 4).orderSigns.1 (facet 0) = 1 ∧ (orientation 4).orderSigns.1 (facet 1) = -1 ∧
          (orientation 4).reverse.orderSigns.1 (facet 0) = -1 := by
  refine ⟨BasicSanity.isCombinatorialManifold_stdSimplexBoundary 4, orderSign_facet 3, ?_, ?_, ?_⟩
  · rw [orderSign_facet]
    rfl
  · rw [orderSign_facet]
    rfl
  · rw [orderSign_reverse, orderSign_facet]
    rfl

/-- In `∂Δ⁵` the `4`-simplex with the vertices `1, …, 5` has `ε_o = 1`, and its five
`3`-simplices, opposite to the vertices `1, …, 5`, have the signs `μ_o = 1, -1, 1, -1, 1`. -/
theorem faceOrderSign_boundary_five (i : Fin 5) :
    (orientation 4).orderSigns.2 (facet 0)
      ((stdSimplexBoundary 5).orderedFace (Fin.succAboveOrderEmb i) (facet 0)) =
        (-1) ^ (i : ℕ) := by
  rw [faceOrderSign_facet]
  rfl

end Boundary

end Geometry.SimplicialComplex.OrderSignSanity
