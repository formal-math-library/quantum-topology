import Canon.PlanarAlgebra.GraphPlanarAlgebra

/-!
# Essential paths

The paths of a graph with weights on its vertices form a representation of the Temperley–Lieb
algebras. The essential paths are the linear combinations of paths that all contractions of a step
with the next one send to zero. For a Dynkin diagram `G` they describe the morphisms
`V_k ⊗ M_a → M_b` of the module category of `G` over the representations of quantum `SU(2)`.

## Main definition

* `Published2.Paragroup.essentialPaths G μ k a b`: the essential paths of length `k` from `a` to
  `b`.
-/

namespace Published2.Paragroup

open BipartiteMultigraph

variable {V : Type} [Fintype V]

/-- The space of **essential paths** of length `k` from `a` to `b` in a graph `G` with the weights
`μ`. Its elements are the linear combinations `ξ` of the edge paths of length `k` from `a` to `b`
which vanish when two steps are contracted: for any beginning `l`, any end `l'` and any vertex `v`
between them, the coefficients of the paths that go in between from `v` along an edge to a vertex
`w` and straight back, each multiplied by `√(μ w / μ v)`, add up to zero.

For a Dynkin diagram with its Perron–Frobenius eigenvector `μ` they describe the morphisms
`V_k ⊗ M_a → M_b` of its module category in terms of paths.

Original citation: Ocneanu, Paths on Coxeter diagrams.
See more: standard notion (Trinchero, Paths on graphs and associated quantum groupoids, arXiv:1004.5104,
Definition 8 (after Ocneanu, 2000))
See more: ostrik-module-categories-weak p.25
Convention: the graph and its weights are arbitrary, and morphisms are combinations of paths. -/
def essentialPaths (G : BipartiteMultigraph V) (μ : V → ℝ) (k : ℕ) (a b : V) :
    Submodule ℂ (List G.Dart → ℂ) where
  carrier := {ξ | (∀ l, ξ l ≠ 0 → l.length = k ∧ IsPath a l b) ∧
    ∀ (l l' : List G.Dart) (v : V), ∑ w, ∑ i : Fin (G.adj v w),
      (√(μ w / μ v) : ℂ) * ξ (l ++ ⟨v, w, i⟩ :: Dart.rev ⟨v, w, i⟩ :: l') = 0}
  zero_mem' := ⟨fun l h => absurd rfl h, fun l l' v => by simp⟩
  add_mem' := by
    rintro ξ η ⟨hξ, hξ'⟩ ⟨hη, hη'⟩
    refine ⟨fun l h => ?_, fun l l' v => ?_⟩
    · by_cases h0 : ξ l = 0
      · exact hη l fun h1 => h (by rw [Pi.add_apply, h0, h1, add_zero])
      · exact hξ l h0
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hξ', hη', add_zero]
  smul_mem' := by
    rintro c ξ ⟨hξ, hξ'⟩
    refine ⟨fun l h => hξ l (right_ne_zero_of_mul h), fun l l' v => ?_⟩
    rw [← mul_zero c, ← hξ' l l' v]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ c]

end Published2.Paragroup
