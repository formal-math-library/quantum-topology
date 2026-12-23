import Canon.Lemmas.InfinityCat.OperadicNerveMember
import Canon.Published2.ManifoldOperad
import Canon.TopManifold.Basic

/-!
# Tests of the category of operators of manifolds

* A manifold may have infinitely many components, second countable manifolds are manifolds, and
  those of dimension zero are discrete.
* The spaces of morphisms are the disjoint unions, over the maps `α` of index sets, of the products
  of the spaces of open embeddings of the disjoint unions of the members that `α` sends to one
  index. Composition composes the maps of index sets and the embeddings.
* There is one morphism from a family to the empty family, and there are three from two points to
  one point.
-/

noncomputable section

namespace Published2.ManifoldOperad.Test

universe u

open CategoryTheory InfinityCat Topology
open InfinityCat.OperadicNerve.Fam (Component Hom.index)

variable {n : ℕ}

/-- A manifold may have infinitely many components. -/
theorem isMan_nat_prod (n : ℕ) : IsMan n (ℕ × EuclideanSpace ℝ (Fin n)) := by
  have h (k : ℕ) : IsOpenEmbedding fun v : EuclideanSpace ℝ (Fin n) => (k, v) :=
    ⟨isEmbedding_prodMkRight k, by
      convert (isOpen_discrete {k}).preimage (continuous_fst (Y := EuclideanSpace ℝ (Fin n)))
      ext p
      simp [Prod.ext_iff, eq_comm]⟩
  exact ⟨inferInstance, inferInstance, ⟨{
    atlas := Set.univ
    chartAt p := ((h p.1).toOpenPartialHomeomorph _).symm
    mem_chart_source p := ⟨p.2, trivial, rfl⟩
    chart_mem_atlas _ := trivial }⟩⟩

/-- A second countable Hausdorff space with charts in `ℝⁿ` is a manifold. -/
theorem isMan_of_secondCountableTopology (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : IsMan n M := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  exact ⟨inferInstance, inferInstance, ⟨inferInstance⟩⟩

/-- A second countable manifold is a manifold in the sense of topological manifolds with
boundary. -/
theorem isTopologicalManifold {M : Type u} [TopologicalSpace M] [SecondCountableTopology M]
    (h : IsMan n M) : TopManifold.IsTopologicalManifold n M := by
  obtain ⟨_, _, ⟨_⟩⟩ := h
  exact ⟨inferInstance, inferInstance, fun x => .inl ⟨chartAt _ x, mem_chart_source _ x⟩⟩

/-- The manifolds of dimension zero are discrete. -/
theorem discreteTopology {M : Type u} [TopologicalSpace M] (h : IsMan 0 M) :
    DiscreteTopology M := by
  obtain ⟨_⟩ := h.2.2
  exact ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M

theorem locallyCompactSpace (M : Man.{u} n) : LocallyCompactSpace M := by
  obtain ⟨_⟩ := M.2.2.2
  exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M

/-- The finite family of the manifolds `M i`. -/
abbrev family {k : ℕ} (M : Fin k → Man.{u} n) :
    OperadicNerve.Fam (Man.points.{u} n) Man.continuous_comp :=
  ⟨k, M⟩

/-- The finite family of the manifolds `M i`, as an object of the category of operators. -/
abbrev object {k : ℕ} (M : Fin k → Man.{u} n) : Operators.{u} n :=
  family M

variable {k l m : ℕ} {M : Fin k → Man.{u} n} {N : Fin l → Man.{u} n} {P : Fin m → Man.{u} n}
  {α : Fin k → Option (Fin l)} {i : Fin k} {j : Fin l}

/-- The space of open embeddings of `X` in `Y`. -/
abbrev OpenEmb (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] : Type u :=
  {e : C(X, Y) // IsOpenEmbedding e}

variable (M N α) in
/-- For each `j`, an open embedding in `N j` of the disjoint union of the `M i` with `α i = j`. -/
abbrev Embeddings : Type u :=
  ∀ j, OpenEmb (Σ i : {i // α i = some j}, M i) (N j)

/-- The embedding of the member with index `i` in a morphism that keeps it. -/
def member (F : family M ⟶ family N) (h : Hom.index F i = some j) : M i ⟶ N j :=
  (F.exists_of_index_eq_some h).choose

theorem apply_eq_member (F : family M ⟶ family N) (h : Hom.index F i = some j) :
    F.1 i = Sum.inr ⟨j, member F h⟩ :=
  (F.exists_of_index_eq_some h).choose_spec

theorem member_eq (F : family M ⟶ family N) {h : Hom.index F i = some j} {g : M i ⟶ N j}
    (hg : F.1 i = Sum.inr ⟨j, g⟩) : member F h = g :=
  eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((apply_eq_member F h).symm.trans hg))).2

/-- The members that are sent to `N j`, as one map on their disjoint union. -/
def union (F : {F : family M ⟶ family N // Hom.index F = α}) (j : Fin l) :
    C(Σ i : {i // α i = some j}, M i, N j) where
  toFun p := (member F.1 ((congrFun F.2 p.1).trans p.1.2)).1 p.2
  continuous_toFun := continuous_sigma fun i =>
    (member F.1 ((congrFun F.2 i).trans i.2)).1.continuous

theorem isOpenEmbedding_union (F : {F : family M ⟶ family N // Hom.index F = α}) (j : Fin l) :
    IsOpenEmbedding (union F j) := by
  refine .of_continuous_injective_isOpenMap (union F j).continuous ?_ (isOpenMap_sigma.2 fun i =>
    (member F.1 ((congrFun F.2 i).trans i.2)).2.isOpenMap)
  rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨i', hi'⟩, x'⟩ hx
  have hF := (congrFun F.2 i).trans hi
  by_cases hii : i = i'
  · subst hii
    exact Sigma.ext rfl (heq_of_eq ((member F.1 hF).2.injective hx))
  · exact absurd hx ((F.1.2.2 i i' j _ _ hii (apply_eq_member F.1 hF) (apply_eq_member F.1
      ((congrFun F.2 i').trans hi'))).ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩)

theorem continuous_member (h : α i = some j) :
    Continuous fun F : {F : family M ⟶ family N // Hom.index F = α} =>
      member F.1 ((congrFun F.2 i).trans h) := by
  have e : IsEmbedding fun g : M i ⟶ N j =>
    (Sum.inr ⟨j, g⟩ : Component (family M) (family N) i) := IsEmbedding.inr.comp .sigmaMk
  have hv : Continuous fun F : family M ⟶ family N => F.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  exact e.isInducing.continuous_iff.2 ((hv.comp continuous_subtype_val).congr fun F =>
    apply_eq_member F.1 _)

theorem continuous_union (α : Fin k → Option (Fin l)) (j : Fin l) :
    Continuous fun F : {F : family M ⟶ family N // Hom.index F = α} => union F j :=
  have := fun i => locallyCompactSpace (M i)
  ContinuousMap.continuous_of_continuous_uncurry _ (ProdSumDom.continuous_prod_sigma fun i =>
    continuous_eval.comp ((continuous_subtype_val.comp
      ((continuous_member i.2).comp continuous_fst)).prodMk continuous_snd))

variable (M) in
/-- A member in the disjoint union of those that are sent to `N j`. -/
def incl (h : α i = some j) : C(M i, Σ i : {i // α i = some j}, M i) :=
  ⟨fun x => ⟨⟨i, h⟩, x⟩,
    continuous_sigmaMk (σ := fun i : {i // α i = some j} => M i) (i := ⟨i, h⟩)⟩

theorem isOpenEmbedding_incl (h : α i = some j) : IsOpenEmbedding (incl M h) :=
  .sigmaMk (σ := fun i : {i // α i = some j} => M i) (i := ⟨i, h⟩)

/-- The component of index `i` given by open embeddings of disjoint unions. -/
def slot (e : Embeddings M N α) (i : Fin k) : ∀ o, α i = o → Component (family M) (family N) i
  | none, _ => Sum.inl PUnit.unit
  | some j, h => Sum.inr ⟨j, (e j).1.comp (incl M h), (e j).2.comp (isOpenEmbedding_incl h)⟩

theorem continuous_slot (o) (h : α i = o) :
    Continuous fun e : Embeddings M N α => slot e i o h := by
  rcases o with _ | j
  · exact continuous_const
  · exact continuous_inr.comp (continuous_sigmaMk.comp
      (((ContinuousMap.continuous_precomp (incl M h)).comp
        (continuous_subtype_val.comp (continuous_apply j))).subtype_mk _))

theorem slot_eq_inr {e : Embeddings M N α} {g : M i ⟶ N j} {o} {h : α i = o}
    (hg : slot e i o h = Sum.inr ⟨j, g⟩) :
    ∃ h : α i = some j, ∀ x, g.1 x = (e j).1 ⟨⟨i, h⟩, x⟩ := by
  rcases o with _ | j'
  · exact absurd hg nofun
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj hg)
    exact ⟨h, fun x => by rw [← eq_of_heq hg]; rfl⟩

/-- The morphism given by open embeddings of disjoint unions. -/
def ofUnion (e : Embeddings M N α) : family M ⟶ family N :=
  ⟨fun i => slot e i (α i) rfl, fun i j g hg x y hxy => by
    obtain ⟨h, hg⟩ := slot_eq_inr hg
    exact eq_of_heq (Sigma.mk.inj ((e j).2.injective ((hg x).symm.trans (hxy.trans (hg y))))).2,
  fun i i' j g g' hii hg hg' => by
    obtain ⟨h, hg⟩ := slot_eq_inr hg
    obtain ⟨h', hg'⟩ := slot_eq_inr hg'
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hxy⟩
    have := (e j).2.injective ((hg' y).symm.trans (hxy.trans (hg x)))
    exact hii (congrArg (fun p => p.1.1) this).symm⟩

theorem index_ofUnion (e : Embeddings M N α) : Hom.index (ofUnion e) = α := by
  have h i o (h : α i = o) : Sum.elim (fun _ => none) (fun p => some p.1) (slot e i o h) = o := by
    rcases o with _ | j <;> rfl
  exact funext fun i => h i _ rfl

theorem slot_union (F : family M ⟶ family N) :
    ∀ o (h : Hom.index F i = o),
      slot (fun j => ⟨union ⟨F, rfl⟩ j, isOpenEmbedding_union _ j⟩) i o h = F.1 i
  | none, h => (F.eq_inl_of_index_eq_none h).symm
  | some _, h => (apply_eq_member F h).symm

theorem union_ofUnion (e : Embeddings M N α) (j : Fin l) :
    union ⟨ofUnion e, index_ofUnion e⟩ j = (e j).1 := by
  have h i o (h : α i = some j) (h' : α i = o) : slot e i o h' = slot e i (some j) h := by
    obtain rfl := h'.symm.trans h
    rfl
  ext ⟨⟨i, hi⟩, x⟩
  exact congrArg (fun g : M i ⟶ N j => g.1 x) (member_eq (F := ofUnion e) (h i _ hi rfl))

/-- The open embeddings of disjoint unions that form a morphism. -/
def embeddings (F : family M ⟶ family N) : Σ α, Embeddings M N α :=
  ⟨Hom.index F, fun j => ⟨union ⟨F, rfl⟩ j, isOpenEmbedding_union _ j⟩⟩

theorem embeddings_ofUnion (p : Σ α, Embeddings M N α) : embeddings (ofUnion p.2) = p := by
  have h {β} (h : Hom.index (ofUnion p.2) = β) (e : Embeddings M N β)
      (he : ∀ j, union ⟨ofUnion p.2, h⟩ j = (e j).1) : embeddings (ofUnion p.2) = ⟨β, e⟩ := by
    subst h
    exact Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext (he j)))
  exact h (index_ofUnion p.2) p.2 (union_ofUnion p.2)

theorem continuous_embeddings : Continuous (embeddings (M := M) (N := N)) := by
  refine continuous_iff_continuousAt.2 fun F => ContinuousOn.continuousAt
    (s := {G | Hom.index G = Hom.index F}) (continuousOn_iff_continuous_domRestrict.2 ?_)
    (((OperadicNerve.Fam.isLocallyConstant_hom_index _ _).isOpen_fiber _).mem_nhds rfl)
  generalize Hom.index F = α
  let f (G : {G : family M ⟶ family N // Hom.index G = α}) : Embeddings M N α :=
    fun j => ⟨union G j, isOpenEmbedding_union G j⟩
  have hf : Continuous f := continuous_pi fun j => (continuous_union α j).subtype_mk _
  exact (continuous_sigmaMk.comp hf).congr fun ⟨_, h⟩ => by
    subst h
    rfl

/-- **The morphisms of the category of operators** from a family `M` to a family `N` are the maps of
index sets that need not be defined everywhere, together with an open embedding in `N j`, for each
`j`, of the disjoint union of the members that are sent there. -/
def homHomeomorph (M : Fin k → Man.{u} n) (N : Fin l → Man.{u} n) :
    (object M ⟶[TopCat.{u}] object N) ≃ₜ Σ α, Embeddings M N α where
  toFun := embeddings
  invFun p := ofUnion p.2
  left_inv F := Subtype.ext (funext fun _ => slot_union F _ rfl)
  right_inv := embeddings_ofUnion
  continuous_toFun := continuous_embeddings
  continuous_invFun := continuous_sigma fun α =>
    (continuous_pi fun i => continuous_slot (α i) rfl).subtype_mk _

/-- The spaces of morphisms are homeomorphic to the disjoint unions of products of the source. -/
theorem nonempty_homeomorph (M : Fin k → Man.{u} n) (N : Fin l → Man.{u} n) :
    Nonempty ((object M ⟶[TopCat.{u}] object N) ≃ₜ Σ α, Embeddings M N α) :=
  ⟨homHomeomorph M N⟩

theorem member_comp (F : family M ⟶ family N) (G : family N ⟶ family P) {r : Fin m}
    (hF : Hom.index F i = some j) (hG : Hom.index G j = some r)
    (h : Hom.index (F ≫ G) i = some r) : member (F ≫ G) h = member F hF ≫ member G hG := by
  refine member_eq (F := F ≫ G) ?_
  rw [OperadicNerve.Fam.comp_apply, apply_eq_member F hF]
  exact OperadicNerve.Fam.compComponent_inr_of_eq_inr _ (apply_eq_member G hG)

/-- Composition composes the maps of index sets and the embeddings. -/
theorem homHomeomorph_comp (F : object M ⟶[TopCat.{u}] object N)
    (G : object N ⟶[TopCat.{u}] object P) :
    let p := homHomeomorph M N F
    let q := homHomeomorph N P G
    let r := homHomeomorph M P (eComp TopCat.{u} (object M) (object N) (object P) (F, G))
    (∀ i, r.1 i = (p.1 i).bind q.1) ∧
      ∀ i j m (h : p.1 i = some j) (h' : q.1 j = some m) (h'' : r.1 i = some m) (x : M i),
        (r.2 m).1 ⟨⟨i, h''⟩, x⟩ = (q.2 m).1 ⟨⟨j, h'⟩, (p.2 j).1 ⟨⟨i, h⟩, x⟩⟩ :=
  ⟨OperadicNerve.Fam.Hom.index_comp F G, fun i _ m h h' h'' x =>
    congrArg (fun g : M i ⟶ P m => g.1 x) (member_comp F G h h' h'')⟩

/-- There is one morphism from a family to the empty family. -/
theorem existsUnique_hom (M : Fin k → Man.{u} n) (N : Fin 0 → Man.{u} n) :
    ∃! _ : object M ⟶[TopCat.{u}] object N, True :=
  ⟨⟨fun _ => Sum.inl PUnit.unit, nofun, nofun⟩, trivial, fun F _ =>
    Subtype.ext (funext fun _ => F.eq_inl_of_index_eq_none (Subsingleton.elim _ _))⟩

/-- There are three morphisms from two points to one: at least one of the two has to go. -/
theorem card_hom (P : Man.{0} 0) [Unique P] :
    Nat.card (object (fun _ : Fin 2 => P) ⟶[TopCat.{0}] object fun _ : Fin 1 => P) = 3 := by
  have := discreteTopology P.2
  let E (α : Fin 2 → Option (Fin 1)) := Embeddings (fun _ => P) (fun _ => P) α
  have h (α) : Nonempty (E α) ↔ ¬ ∀ i, α i = some 0 := by
    refine ⟨fun ⟨e⟩ h => ?_, fun h => ⟨fun j => ⟨⟨fun p => p.2, continuous_of_discreteTopology⟩,
      .of_continuous_injective_isOpenMap continuous_of_discreteTopology ?_
        fun _ _ => isOpen_discrete _⟩⟩⟩
    · have h' : (0 : Fin 2) = 1 := congrArg (fun p => p.1.1) ((e 0).2.injective
        (a₁ := ⟨⟨0, h 0⟩, default⟩) (a₂ := ⟨⟨1, h 1⟩, default⟩) (Subsingleton.elim _ _))
      exact absurd h' (by decide)
    · rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨i', hi'⟩, y⟩ -
      obtain rfl : i = i' := by
        by_contra hii
        refine h fun r => ?_
        obtain rfl | rfl : r = i ∨ r = i' := by omega
        exacts [hi.trans (congrArg some (Subsingleton.elim _ _)),
          hi'.trans (congrArg some (Subsingleton.elim _ _))]
      exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  let e : (Σ α, E α) ≃ {α : Fin 2 → Option (Fin 1) // ¬ ∀ i, α i = some 0} :=
    .ofBijective (fun p => ⟨p.1, (h p.1).1 ⟨p.2⟩⟩) ⟨fun ⟨α, e⟩ ⟨β, e'⟩ h => by
      obtain rfl : α = β := congrArg Subtype.val h
      exact congrArg (Sigma.mk α) (funext fun j => Subtype.ext (ContinuousMap.ext fun _ =>
        Subsingleton.elim _ _)), fun α => ⟨⟨α, ((h α).2 α.2).some⟩, rfl⟩⟩
  refine (Nat.card_congr ((homHomeomorph _ _).toEquiv.trans e)).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide

end Published2.ManifoldOperad.Test

end
