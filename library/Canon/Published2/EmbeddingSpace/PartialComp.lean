import Canon.Published2.EmbeddingSpace

/-!
# Partial composition of embedded discs

Among disjoint copies of a manifold `N` in a manifold `M`, one copy can be replaced by copies of `N`
inside it. On little discs, embedded by translations and dilations, this is the partial composition
of their operad.

## Main definition

* `Published2.EmbeddingSpace.partialComp k`: the partial composition at the copy `k`.
-/

open Topology
open Manifold (Orientation)

namespace Published2.EmbeddingSpace

variable {n : ℕ} {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂}
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
  [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold I₂ 1 M]
  {oN : Orientation I₁ N} {oM : Orientation I₂ M}
  {K J : Type*} [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace J] [DiscreteTopology J]

/-- The copies numbered by `K` without the copy `k`, together with the copies that `c` puts in the
copy `k`. -/
private def replace (k : K) (c : C(J × N, N)) : C(({i : K // i ≠ k} ⊕ J) × N, K × N) where
  toFun x := x.1.elim (fun i => (i.1, x.2)) fun j => (k, c (j, x.2))
  continuous_toFun := continuous_prod_of_discrete_left.2 fun
    | .inl i => .prodMk_right i.1
    | .inr j => continuous_const.prodMk (c.continuous.comp (.prodMk_right j))

private theorem isOpenEmbedding_replace (k : K) {c : C(J × N, N)} (hc : IsOpenEmbedding c) :
    IsOpenEmbedding (replace k c) := by
  refine .of_continuous_injective_isOpenMap (replace k c).continuous ?_ ?_
  · rintro ⟨i | j, x⟩ ⟨i' | j', x'⟩ h
    · exact Prod.ext (congrArg Sum.inl (Subtype.ext (Prod.ext_iff.1 h).1)) (Prod.ext_iff.1 h).2
    · exact absurd (Prod.ext_iff.1 h).1 i.2
    · exact absurd (Prod.ext_iff.1 h).1.symm i'.2
    · obtain ⟨hj, hx⟩ := Prod.ext_iff.1 (hc.injective (Prod.ext_iff.1 h).2)
      exact Prod.ext (congrArg Sum.inr hj) hx
  · exact isOpenMap_prod_of_discrete_left.2 fun
      | .inl i => isOpenMap_prod_of_discrete_left.1 .id i.1
      | .inr j => (isOpenMap_prod_of_discrete_left.1 .id k).comp
        (isOpenMap_prod_of_discrete_left.1 hc.isOpenMap j)

/-- The *partial composition* at `k` of embedded discs. It takes an embedding `e` in `M` of copies
of `N`, numbered by `K`, and an embedding `c` in `N` of copies of `N`, numbered by `J`. It replaces
the copy `k` of `e` by the copies that `c` embeds in it. The result is an embedding in `M` of copies
numbered by the disjoint union of `K ∖ {k}` and `J`, which depends continuously on `e` and `c`.
Little discs, embedded by translations and dilations, are closed under it, and on them it is the
partial composition of their operad.

See more: loday-vallette-algebraic-operads p.133 ; loday-vallette-algebraic-operads p.136
Convention: the source takes the little discs alone, numbered by integers; here they are copies of any oriented manifold `N`, with all orientation-preserving open embeddings, and when `M` is `N`, this is an operad. -/
def partialComp (k : K) : C(EmbeddingSpace K oN oM × EmbeddingSpace J oN oN,
    EmbeddingSpace ({i : K // i ≠ k} ⊕ J) oN oM) where
  toFun x := ⟨x.1.1.comp (replace k x.2.1), x.1.2.1.comp (isOpenEmbedding_replace k x.2.2.1), fun
    | .inl i => x.1.2.2 i.1
    | .inr j => fun f y hf hs => x.1.2.2 k _ y
      ((x.2.1.continuous.comp (.prodMk_right j)).continuousAt.comp hf) (x.2.2.2 j f y hf hs)⟩
  continuous_toFun := by
    have := Manifold.locallyCompact_of_finiteDimensional (M := N) I₁
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    have h : Continuous fun q : ({i : K // i ≠ k} ⊕ J) ×
        ((EmbeddingSpace K oN oM × EmbeddingSpace J oN oN) × N) =>
          q.2.1.1.1 (replace k q.2.1.2.1 (q.1, q.2.2)) := by
      refine continuous_prod_of_discrete_left.2 fun a => ?_
      refine continuous_eval.comp ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).prodMk ?_)
      obtain i | j := a
      · exact continuous_const.prodMk continuous_snd
      · exact continuous_const.prodMk (continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_const.prodMk continuous_snd)))
    exact h.comp (f := fun x : (EmbeddingSpace K oN oM × EmbeddingSpace J oN oN) ×
      (({i : K // i ≠ k} ⊕ J) × N) => (x.2.1, (x.1, x.2.2))) (by fun_prop)

end Published2.EmbeddingSpace
