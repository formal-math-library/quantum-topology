import Canon.Published2.EmbeddingCategory.Hom
import Canon.Published2.OperadicNerve.Inert

/-!
# The category of embeddings of discs

The open embeddings of disjoint copies of a space, for instance of a disc, in one copy are the
operations of a topological operad. Its category of operators has the pointed finite sets as
objects.

## Main definitions

* `Published2.EmbeddingCategory.comp`: the composition.
* `Published2.EmbeddingCategory.inert`: the inert morphisms made of identity maps.
-/

universe u

open CategoryTheory InfinityCat Topology

noncomputable section

namespace Published2.EmbeddingCategory

variable {N : Type*} [TopologicalSpace N] {l m n : FinPtd.{u}}

section comp

variable {α : l ⟶ m} {β : m ⟶ n} {k : Fin n.card}

/-- An element sent to `k` by a composite of maps of pointed sets, as one sent to some `j` together
with this `j`, which is sent to `k`. -/
private def factor (i : {i : Fin l.card // (α ≫ β) i = some k}) :
    Σ j : {j : Fin m.card // β j = some k}, {i : Fin l.card // α i = some j.1} :=
  have h := Option.bind_eq_some_iff.1 i.2
  ⟨⟨h.choose, h.choose_spec.2⟩, i, h.choose_spec.1⟩

/-- The copies of `N` that a composite sends to `k`, mapped to those that the second map sends to
`k`. -/
private def union (f : ∀ j, C({i : Fin l.card // α i = some j} × N, N)) :
    C({i : Fin l.card // (α ≫ β) i = some k} × N, {j : Fin m.card // β j = some k} × N) where
  toFun x := ((factor x.1).1, f (factor x.1).1 ((factor x.1).2, x.2))
  continuous_toFun := continuous_prod_of_discrete_left.2 fun i =>
    .prodMk (continuous_const (y := (factor i).1))
      ((f (factor i).1).continuous.comp (.prodMk_right (factor i).2))

private theorem isOpenEmbedding_union {f : ∀ j, C({i : Fin l.card // α i = some j} × N, N)}
    (hf : ∀ j, IsOpenEmbedding (f j)) : IsOpenEmbedding (union (β := β) (k := k) f) := by
  refine .of_continuous_injective_isOpenMap (union f).continuous ?_ ?_
  · have h (p q : Σ j : {j : Fin m.card // β j = some k}, {i : Fin l.card // α i = some j.1})
        (x y : N) (h : (p.1, f p.1 (p.2, x)) = (q.1, f q.1 (q.2, y))) :
        (p.2.1, x) = (q.2.1, y) := by
      obtain ⟨j, i⟩ := p
      obtain ⟨j', i'⟩ := q
      obtain ⟨rfl, h⟩ := Prod.mk.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hf j).injective h)
      rfl
    intro x y hxy
    obtain ⟨hi, hx⟩ := Prod.mk.inj (h (factor x.1) (factor y.1) x.2 y.2 hxy)
    exact Prod.ext (Subtype.ext hi) hx
  · have h {K : Type} [TopologicalSpace K] [DiscreteTopology K] (a : K) :
        IsOpenMap fun x : N => (a, x) := isOpenMap_prod_of_discrete_left.1 .id a
    exact isOpenMap_prod_of_discrete_left.2 fun i => (h (factor i).1).comp
      ((hf (factor i).1).isOpenMap.comp (h (factor i).2))

private theorem continuous_comp_union [LocallyCompactSpace N] :
    Continuous fun x : (∀ j, C({i : Fin l.card // α i = some j} × N, N)) ×
      C({j : Fin m.card // β j = some k} × N, N) => x.2.comp (union x.1) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun q : {i : Fin l.card // (α ≫ β) i = some k} ×
      (((∀ j, C({i : Fin l.card // α i = some j} × N, N)) ×
        C({j : Fin m.card // β j = some k} × N, N)) × N) =>
      q.2.1.2 (union q.2.1.1 (q.1, q.2.2)) :=
    continuous_prod_of_discrete_left.2 fun i => continuous_fst.snd.eval <|
      (continuous_const (y := (factor i).1)).prodMk <|
        ((continuous_apply (factor i).1.1).comp continuous_fst.fst).eval <|
          (continuous_const (y := (factor i).2)).prodMk continuous_snd
  exact h.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))

end comp

/-- The composition of morphisms: the maps of pointed sets are composed and the embeddings are
substituted in each other.

See more: lurie-ha p.929 -/
def comp [LocallyCompactSpace N] : C(Hom N l m × Hom N m n, Hom N l n) where
  toFun f := ⟨f.1.1 ≫ f.2.1, fun k => ⟨(f.2.2 k).1.comp (union fun j => (f.1.2 j).1),
    (f.2.2 k).2.comp (isOpenEmbedding_union fun j => (f.1.2 j).2)⟩⟩
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun ⟨⟨α, f⟩, β, g⟩ => ?_
    have hα : IsOpenEmbedding (Sigma.mk α : _ → Hom N l m) := .sigmaMk
    have hβ : IsOpenEmbedding (Sigma.mk β : _ → Hom N m n) := .sigmaMk
    have h : Continuous (Sigma.mk (α ≫ β) : _ → Hom N l n) := continuous_sigmaMk
    refine ((hα.prodMap hβ).continuousAt_iff (x := (f, g))).1 ?_
    refine (h.comp (continuous_pi fun k => Continuous.subtype_mk
      (continuous_comp_union.comp (.prodMk (continuous_pi fun j => ?_) ?_)) _)).continuousAt
    · exact ((continuous_apply j).comp continuous_fst).subtype_val
    · exact ((continuous_apply k).comp continuous_snd).subtype_val

/-- The canonical morphism over an inert map `α` of pointed sets: all its embeddings are identity
maps of `N`.

See more: lurie-ha p.177 -/
def inert (α : m ⟶ n) (hα : OperadicNerve.IsInert α) : Hom N m n :=
  ⟨α, fun j => ⟨.snd, by
    obtain ⟨_⟩ := (unique_subtype_iff_existsUnique _).2 (hα j)
    exact (Homeomorph.uniqueProd _ N).isOpenEmbedding⟩⟩

end Published2.EmbeddingCategory

end
