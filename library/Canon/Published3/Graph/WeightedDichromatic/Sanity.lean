/-
Tests for the dichromatic sum of a weighted multigraph.
-/
import Canon.Lemmas.Graph.FortuinKasteleyn
import Canon.Lemmas.Graph.RankDeletionContraction
import Canon.Lemmas.Graph.TutteSum
import Canon.Published3.Graph.WeightedDichromatic
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `Published3.weightedDichromatic`

* Graphs without edges.
* With all weights equal to `1` a connected graph gives its Tutte polynomial.
* **The Potts model**: for `q` colours the sum gives the partition function.
* One edge between two vertices, one loop.
-/

namespace Published3

open Finset Graph

variable {α β R : Type*}

/-- The number of components through the rank. -/
theorem numComponentsB_restrict_eq {G : Graph α β} (hV : V(G).Finite) (A : Set β) :
    (G.restrict A).numComponentsB = V(G).ncard - G.rank A := by
  rw [rank_eq_sub_numComponents, Nat.sub_sub_self (G.numComponents_restrict_le_ncard hV A)]

/-- A graph without edges: only the number of vertices counts. -/
theorem weightedDichromatic_noEdge [Finite β] [CommSemiring R] {V : Set α} (hV : V.Finite)
    (x y : β → R) (c d : R) : weightedDichromatic (noEdge V β) x y c d = c ^ (V.ncard - 1) := by
  have hE : (Set.toFinite E(noEdge V β)).toFinset = ∅ := by simp
  have h1 := (noEdge V β).rank_empty_eq_zero
  have h2 := (noEdge V β).numComponents_restrict_le_ncard hV ∅
  rw [rank_eq_sub_numComponents, vertexSet_noEdge] at h1
  rw [vertexSet_noEdge] at h2
  simp only [weightedDichromatic, hE, powerset_empty, sum_singleton, prod_empty, empty_sdiff,
    coe_empty, nullity_empty_eq_zero, le_antisymm h2 (Nat.le_of_sub_eq_zero h1), one_mul, pow_zero,
    mul_one]

variable [Fintype β]

open Classical in
/-- The sum for a graph of which all the elements of `β` are edges. -/
theorem weightedDichromatic_eq [CommSemiring R] {G : Graph α β} (hE : E(G) = Set.univ) (x y : β → R)
    (c d : R) :
    weightedDichromatic G x y c d = ∑ A : Finset β, (∏ e ∈ A, x e) * (∏ e ∈ Aᶜ, y e) *
      c ^ ((G.restrict A).numComponentsB - 1) * d ^ G.nullity A := by
  have h : (Set.toFinite E(G)).toFinset = univ := by
    ext e
    simp [hE]
  simp only [weightedDichromatic, h, powerset_univ, compl_eq_univ_sdiff]

/-- **The Tutte polynomial**: for a connected graph with all weights equal to `1`, the sum is the
value of the Tutte polynomial at `(c + 1, d + 1)`. -/
theorem weightedDichromatic_one [CommRing R] {G : Graph α β} (hV : V(G).Finite)
    (hE : E(G) = Set.univ) (hG : G.numComponentsB = 1) (c d : R) :
    weightedDichromatic G 1 1 c d = MvPolynomial.aeval ![c + 1, d + 1] G.tuttePolynomialB := by
  have h1 := G.rank_edgeSet
  rw [hG, hE] at h1
  rw [weightedDichromatic_eq hE, tuttePolynomial_eq_sum_univ G hV hE, map_sum]
  refine sum_congr rfl fun A _ => ?_
  have h2 := G.numComponents_restrict_le_ncard hV (A : Set β)
  have h3 : G.rank Set.univ - G.rank (A : Set β) = (G.restrict (A : Set β)).numComponentsB - 1 := by
    rw [h1, rank_eq_sub_numComponents]
    omega
  simp [h3]

open Classical in
/-- **The Potts model**: the partition function with `q` colours, in which an edge has the weight
`x e + y e` when its ends have the same colour and `y e` otherwise, is the sum with `c = q` and
`d = 1`, multiplied by `q` for the component that is not counted. -/
theorem card_mul_weightedDichromatic [CommRing R] {C : Type*} [Fintype C] {G : Graph α β}
    [Fintype V(G)] [Nonempty V(G)] (hE : E(G) = Set.univ) (x y : β → R) :
    Fintype.card C * weightedDichromatic G x y (Fintype.card C : R) 1 =
      ∑ σ : V(G) → C, ∏ e, (y e + if ∀ a b : V(G), G.IsLink e a b → σ a = σ b then x e else 0) := by
  rw [FortuinKasteleyn.sum_prod_add_eq_sum_finset (fun e (a b : V(G)) => G.IsLink e a b),
    weightedDichromatic_eq hE, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  have hk : (G.restrict (A : Set β)).numComponentsB = Nat.card (Quotient
      (Relation.EqvGen.setoid fun a b : V(G) => ∃ e ∈ A, G.IsLink e a b)) := rfl
  have : Nonempty (Quotient
      (Relation.EqvGen.setoid fun a b : V(G) => ∃ e ∈ A, G.IsLink e a b)) :=
    ‹Nonempty V(G)›.map (Quotient.mk _)
  have hk0 : (G.restrict (A : Set β)).numComponentsB ≠ 0 := by
    rw [hk]
    exact Nat.card_pos.ne'
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  rw [← hk, hk', pow_succ', Nat.succ_sub_one, one_pow, mul_one]
  ring

/-- **One edge between two vertices** with the weights `x` and `y`: the sum is `x + y c`, as the
edge joins two components. -/
theorem weightedDichromatic_banana (x y c d : ℤ) :
    weightedDichromatic (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))) (fun _ => x) (fun _ => y)
      c d = x + y * c := by
  classical
  have h : (univ : Finset (Finset (Fin 1))) = {{0}, ∅} := by decide
  rw [weightedDichromatic_eq rfl, h, sum_pair (by decide)]
  simp [numComponentsB_restrict_eq, rank_banana_eq_one, nullity_banana_eq_ncard_sub_one,
    rank_empty_eq_zero, nullity_empty_eq_zero, card_compl]

/-- **One loop** with the weights `x` and `y`: the sum is `x d + y`. -/
theorem weightedDichromatic_bouquet (x y c d : ℤ) :
    weightedDichromatic (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))) (fun _ => x) (fun _ => y)
      c d = x * d + y := by
  classical
  have h : (univ : Finset (Finset (Fin 1))) = {{0}, ∅} := by decide
  rw [weightedDichromatic_eq rfl, h, sum_pair (by decide)]
  simp [numComponentsB_restrict_eq, rank_bouquet_eq_zero, nullity_bouquet_eq_ncard, card_compl]

end Published3
