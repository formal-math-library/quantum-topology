import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.LocalSign
import Mathlib.Topology.CompactOpen

/-!
# Spaces of embeddings

The space of orientation-preserving embeddings of disjoint copies of one oriented manifold, for
instance of finitely many discs, in another.

## Main definitions

* `Published2.IsOrientedEmbedding oN oM e`: the map `e` is an orientation-preserving open embedding
  of copies of the manifold `N` in the manifold `M`.
* `Published2.EmbeddingSpace K oN oM`: the space of these embeddings.
* `Published2.EmbeddingSpace.select`: the restriction to some of the copies.
* `Published2.EmbeddingSpace.substitute`: the composite with embeddings in the copies.
* `Published2.EmbeddingSpace.pushforward`: the composite with an embedding of the target.
-/

open Topology
open scoped Manifold
open Manifold (Orientation)

namespace Published2

variable {n : ℕ} {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  [TopologicalSpace H₃] {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂}
  {I₃ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₃}
  {P N M : Type*} [TopologicalSpace P] [ChartedSpace H₁ P] [IsManifold I₁ 1 P]
  [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold I₂ 1 N]
  [TopologicalSpace M] [ChartedSpace H₃ M] [IsManifold I₃ 1 M]
  {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]

/-- Let `N` and `M` be oriented manifolds of dimension `n` and `K` a discrete space, so that `K × N`
is a disjoint union of copies of `N`.  The map `e : K × N → M` is an *orientation-preserving
embedding*: it is a homeomorphism onto an open subset of `M`, and on each copy it preserves
orientation.  The latter is read from local degrees, as `e` need not be differentiable: a map from
`ℝⁿ` to `N` of local sign one at a point keeps this sign when `e` follows it.

See more: lurie-ha p.923 ; bzbj-integrating-quantum-groups p.16
Convention: the embeddings are continuous, as on the first page, and preserve orientation, as on the second, where they are smooth; here the differentiable structures serve only to orient the manifolds. -/
def IsOrientedEmbedding (oN : Orientation I₂ N) (oM : Orientation I₃ M) (e : K × N → M) : Prop :=
  IsOpenEmbedding e ∧ ∀ (k : K) (f : EuclideanSpace ℝ (Fin n) → N) (y : EuclideanSpace ℝ (Fin n)),
    ContinuousAt f y → oN.HasLocalSign f y 1 → oM.HasLocalSign (fun z => e (k, f z)) y 1

variable (K) in
/-- The space of the orientation-preserving embeddings in the oriented manifold `M` of the disjoint
union `K × N` of copies of the oriented manifold `N`, with the compact-open topology.  When `N` is
`ℝⁿ` or an open ball these are the embeddings of disjoint discs, one for each element of `K`.

See more: lurie-ha p.923 ; bzbj-integrating-quantum-groups p.16
Convention: the embeddings are continuous, as on the first page, and preserve orientation, as on the second, where they are smooth; here the differentiable structures serve only to orient the manifolds. -/
def EmbeddingSpace (oN : Orientation I₂ N) (oM : Orientation I₃ M) : Type _ :=
  {e : C(K × N, M) // IsOrientedEmbedding oN oM e}

namespace EmbeddingSpace

variable {oP : Orientation I₁ P} {oN : Orientation I₂ N} {oM : Orientation I₃ M}

/-- An embedding of copies of `N` is a map on their disjoint union. -/
instance : FunLike (EmbeddingSpace K oN oM) (K × N) M where
  coe e := e.1
  coe_injective := DFunLike.coe_injective.comp Subtype.val_injective

/-- The compact-open topology on the space of embeddings. -/
instance : TopologicalSpace (EmbeddingSpace K oN oM) :=
  instTopologicalSpaceSubtype

section select

variable [DiscreteTopology K] [DiscreteTopology L]

/-- The injection `ι` of discrete spaces, as an embedding of one disjoint union of copies of `N` in
another. -/
private def relabel (ι : L ↪ K) : C(L × N, K × N) :=
  .prodMap ⟨ι, continuous_of_discreteTopology⟩ (.id N)

private theorem isOrientedEmbedding_relabel (ι : L ↪ K) (e : EmbeddingSpace K oN oM) :
    IsOrientedEmbedding oN oM (e.1.comp (relabel ι)) :=
  ⟨e.2.1.comp ((IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
    ι.injective fun _ _ => isOpen_discrete _).prodMap .id), fun l => e.2.2 (ι l)⟩

private theorem continuous_select (ι : L ↪ K) :
    Continuous (Y := EmbeddingSpace L oN oM) fun e : EmbeddingSpace K oN oM =>
      ⟨e.1.comp (relabel ι), isOrientedEmbedding_relabel ι e⟩ :=
  ((relabel ι).continuous_precomp.comp continuous_subtype_val).subtype_mk _

/-- The map that restricts an embedding of the copies of `N` numbered by `K` to those which the
injection `ι` picks out, and numbers them by `L`.

See more: standard textbooks -/
def select (ι : L ↪ K) : C(EmbeddingSpace K oN oM, EmbeddingSpace L oN oM) where
  toFun e := ⟨e.1.comp (relabel ι), isOrientedEmbedding_relabel ι e⟩
  continuous_toFun := continuous_select ι

end select

section substitute

variable [DiscreteTopology K] {J : K → Type*} [∀ k, TopologicalSpace (J k)]
  [∀ k, DiscreteTopology (J k)]

/-- The disjoint union of maps `c k` into the copies of `N`. -/
private def union (c : ∀ k, C(J k × P, N)) : C((Σ k, J k) × P, K × N) where
  toFun x := (x.1.1, c x.1.1 (x.1.2, x.2))
  continuous_toFun := continuous_prod_of_discrete_left.2 fun ⟨k, j⟩ =>
    (continuous_const (y := k)).prodMk ((c k).continuous.comp (.prodMk_right j))

private theorem isOpenEmbedding_union {c : ∀ k, C(J k × P, N)} (hc : ∀ k, IsOpenEmbedding (c k)) :
    IsOpenEmbedding (union c) := by
  refine .of_continuous_injective_isOpenMap (union c).continuous ?_ ?_
  · rintro ⟨⟨k, j⟩, p⟩ ⟨⟨k', j'⟩, p'⟩ h
    obtain ⟨hk, h⟩ := Prod.ext_iff.1 h
    obtain rfl : k = k' := hk
    obtain ⟨hj, hp⟩ := Prod.ext_iff.1 ((hc k).injective h)
    obtain rfl : j = j' := hj
    obtain rfl : p = p' := hp
    rfl
  · refine isOpenMap_prod_of_discrete_left.2 fun ⟨k, j⟩ U hU => ?_
    have h : (fun p => union c (⟨k, j⟩, p)) '' U = {k} ×ˢ (c k '' ({j} ×ˢ U)) := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨p, hp, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨rfl, (j, p), ⟨rfl, hp⟩, rfl⟩
      · rintro ⟨ha, ⟨i, p⟩, ⟨hi, hp⟩, hb⟩
        obtain rfl : a = k := ha
        obtain rfl : i = j := hi
        exact ⟨p, hp, Prod.ext rfl hb⟩
    rw [h]
    exact (isOpen_discrete _).prod ((hc k).isOpenMap _ ((isOpen_discrete _).prod hU))

private theorem isOrientedEmbedding_union
    (x : EmbeddingSpace K oN oM × (∀ k, EmbeddingSpace (J k) oP oN)) :
    IsOrientedEmbedding oP oM (x.1.1.comp (union fun k => (x.2 k).1)) :=
  ⟨x.1.2.1.comp (isOpenEmbedding_union fun k => (x.2 k).2.1), fun ⟨k, j⟩ f y hf hs =>
    x.1.2.2 k _ y (((x.2 k).1.continuous.comp (.prodMk_right j)).continuousAt.comp hf)
      ((x.2 k).2.2 j f y hf hs)⟩

private theorem continuous_substitute :
    Continuous (Y := EmbeddingSpace (Σ k, J k) oP oM)
      fun x : EmbeddingSpace K oN oM × (∀ k, EmbeddingSpace (J k) oP oN) =>
        ⟨x.1.1.comp (union fun k => (x.2 k).1), isOrientedEmbedding_union x⟩ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := P) I₁
  have := Manifold.locallyCompact_of_finiteDimensional (M := N) I₂
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  have h : Continuous fun q : (Σ k, J k) ×
      ((EmbeddingSpace K oN oM × (∀ k, EmbeddingSpace (J k) oP oN)) × P) =>
        q.2.1.1.1 (q.1.1, (q.2.1.2 q.1.1).1 (q.1.2, q.2.2)) := by
    refine continuous_prod_of_discrete_left.2 fun ⟨k, j⟩ => ?_
    have h1 : Continuous fun q :
        (EmbeddingSpace K oN oM × (∀ k, EmbeddingSpace (J k) oP oN)) × P =>
          (q.1.2 k).1 (j, q.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp
        ((continuous_apply k).comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_const.prodMk continuous_snd))
    exact continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_const.prodMk h1))
  exact h.comp (f := fun x : (EmbeddingSpace K oN oM × (∀ k, EmbeddingSpace (J k) oP oN)) ×
    ((Σ k, J k) × P) => (x.2.1, (x.1, x.2.2))) (by fun_prop)

/-- The composition that puts into each copy of `N`, numbered `k`, an embedding of copies of `P`
numbered by `J k`: together with an embedding in `M` of the copies of `N` they give an embedding in
`M` of copies of `P`, numbered by the pairs of an element `k` of `K` and one of `J k`.

See more: standard textbooks -/
def substitute : C(EmbeddingSpace K oN oM × (∀ k, EmbeddingSpace (J k) oP oN),
    EmbeddingSpace (Σ k, J k) oP oM) where
  toFun x := ⟨x.1.1.comp (union fun k => (x.2 k).1), isOrientedEmbedding_union x⟩
  continuous_toFun := continuous_substitute

end substitute

section pushforward

/-- An embedding of one copy of `N`, as a map on `N`. -/
private def single (g : EmbeddingSpace Unit oN oM) : C(N, M) :=
  g.1.comp (.prodMk (.const N ()) (.id N))

private theorem isOrientedEmbedding_comp (g : EmbeddingSpace Unit oN oM)
    (e : EmbeddingSpace K oP oN) : IsOrientedEmbedding oP oM ((single g).comp e.1) :=
  ⟨(g.2.1.comp (Homeomorph.punitProd N).symm.isOpenEmbedding).comp e.2.1, fun k f y hf hs =>
    g.2.2 () _ y ((e.1.continuous.comp (.prodMk_right k)).continuousAt.comp hf) (e.2.2 k f y hf hs)⟩

private theorem continuous_pushforward (g : EmbeddingSpace Unit oN oM) :
    Continuous (Y := EmbeddingSpace K oP oM) fun e : EmbeddingSpace K oP oN =>
      ⟨(single g).comp e.1, isOrientedEmbedding_comp g e⟩ :=
  ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _

/-- The map of spaces of embeddings that an orientation-preserving embedding `g` of `N` in `M`
induces: it sends an embedding of copies of `P` in `N` to its composite with `g`.

See more: lurie-ha p.925 -/
def pushforward (g : EmbeddingSpace Unit oN oM) :
    C(EmbeddingSpace K oP oN, EmbeddingSpace K oP oM) where
  toFun e := ⟨(single g).comp e.1, isOrientedEmbedding_comp g e⟩
  continuous_toFun := continuous_pushforward g

end pushforward

end EmbeddingSpace

end Published2
