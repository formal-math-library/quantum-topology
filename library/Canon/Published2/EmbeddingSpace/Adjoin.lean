import Canon.Published2.EmbeddingSpace

/-!
# Adding a disc

## Main definition

* `Published2.EmbeddingSpace.adjoin g d h`: the stabilisation map between spaces of embeddings of
  discs, which pushes the discs aside by `g` and adds the discs `d`.
-/

open Topology
open Manifold (Orientation)

namespace Published2.EmbeddingSpace

variable {n : ℕ} {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  [TopologicalSpace H₃] {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂}
  {I₃ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₃}
  {N M M' : Type*} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
  [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold I₂ 1 M]
  [TopologicalSpace M'] [ChartedSpace H₃ M'] [IsManifold I₃ 1 M']
  {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
  {oN : Orientation I₁ N} {oM : Orientation I₂ M} {oM' : Orientation I₃ M'}

private theorem isOrientedEmbedding_adjoin (g : EmbeddingSpace Unit oM oM')
    (d : EmbeddingSpace L oN oM') (h : Disjoint (Set.range g.1) (Set.range d.1))
    (e : EmbeddingSpace K oN oM) : IsOrientedEmbedding oN oM'
      (Sum.elim (pushforward g e).1 d.1 ∘ Homeomorph.sumProdDistrib) := by
  refine ⟨(((pushforward g e).2.1.sumElim d.2.1 ?_).comp Homeomorph.sumProdDistrib.isOpenEmbedding),
    Sum.rec (pushforward g e).2.2 d.2.2⟩
  exact (pushforward g e).2.1.injective.sumElim d.2.1.injective fun x y hxy =>
    h.le_bot ⟨⟨((), e.1 x), rfl⟩, y, hxy.symm⟩

/-- The **stabilisation map** of spaces of embeddings.  Let `g` be an orientation-preserving
embedding of `M` in `M'`, for instance of `M` in itself, and let `d` be an embedding of copies of
`N` in `M'` whose image does not meet that of `g`.  The map sends an embedding of copies of `N` in
`M` to the embedding in `M'` that follows it by `g` and adds the copies of `d`.  When `N` is a
disc, the discs are pushed aside by `g` to make room for new ones.

See more: standard textbooks
Convention: the classical map adds one disc, the case `L = Unit`; for points it is the stabilisation of configuration spaces of McDuff and Segal. -/
def adjoin [DiscreteTopology K] (g : EmbeddingSpace Unit oM oM') (d : EmbeddingSpace L oN oM')
    (h : Disjoint (Set.range g.1) (Set.range d.1)) :
    C(EmbeddingSpace K oN oM, EmbeddingSpace (K ⊕ L) oN oM') where
  toFun e := ⟨⟨Sum.elim (pushforward g e).1 d.1 ∘ Homeomorph.sumProdDistrib,
    (isOrientedEmbedding_adjoin g d h e).1.continuous⟩, isOrientedEmbedding_adjoin g d h e⟩
  continuous_toFun := by
    have := Manifold.locallyCompact_of_finiteDimensional (M := N) I₁
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    have h1 : Continuous fun x : EmbeddingSpace K oN oM × (K × N) => (pushforward g x.1).1 x.2 :=
      continuous_eval.comp ((continuous_subtype_val.comp
        ((pushforward g).continuous.comp continuous_fst)).prodMk continuous_snd)
    have h2 : Continuous fun x : EmbeddingSpace K oN oM × (L × N) => d.1 x.2 := by fun_prop
    convert! (h1.sumElim h2).comp (Homeomorph.prodSumDistrib.continuous.comp
      (continuous_id.prodMap Homeomorph.sumProdDistrib.continuous)) using 1
    ext ⟨e, k | l, x⟩ <;> rfl

end Published2.EmbeddingSpace
