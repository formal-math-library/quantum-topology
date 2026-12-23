import Canon.Published2.EmbeddingCategory.Sanity
import Canon.Published2.EmbeddingCategory.Value

/-!
# Tests for algebras over the operad of embeddings of discs

* The component `j` of the functor of a morphism is the operation of its embedding in `j`, applied
  to the objects that are sent to `j`; a path of morphisms over one map of pointed sets acts in each
  component by the path of embeddings there.
* When the operations are compatible with the substitution of embeddings and with the numbering of
  the discs, the composite of two morphisms gives the composite of their functors.
* When an embedding by the identity gives the identity, an inert morphism gives a projection to some
  of the factors.
* The finite coproducts of sets, on which all paths act trivially, are an example.
-/

namespace Published2.EmbeddingCategory.Sanity

noncomputable section

universe u

open CategoryTheory InfinityCat Topology

variable {N : Type*} [TopologicalSpace N] {A E : Type*} [Category* A] [Category* E]

section

variable (F : ∀ (S : Type) [Finite S] [TopologicalSpace S] [DiscreteTopology S],
    FundamentalGroupoid {e : C(S × N, N) // IsOpenEmbedding e} ⥤ (S → A) ⥤ E) {m n : FinPtd.{u}}

/-- The component `j` of the value of a morphism on the objects `X i` is the operation of the
embedding in `j` on the objects `X i` for which `i` is sent to `j`. -/
theorem value_obj (f : Hom N m n) (X : Fin m.card → A) (j : Fin n.card) :
    ((value F m n).obj ⟨f⟩).obj X j =
      ((F {i : Fin m.card // f.1 i = some j}).obj ⟨f.2 j⟩).obj fun i => X i :=
  rfl

/-- A path of embeddings over one map of pointed sets acts in the component `j` by its path of
embeddings in `j`. -/
theorem value_map (α : m ⟶ n) {e e' : FundamentalGroupoid (∀ j : Fin n.card,
      {e : C({i : Fin m.card // α i = some j} × N, N) // IsOpenEmbedding e})} (γ : e ⟶ e')
    (X : Fin m.card → A) (j : Fin n.card) :
    ((value F m n).map (X := ⟨(⟨α, e.as⟩ : Hom N m n)⟩) (Y := ⟨(⟨α, e'.as⟩ : Hom N m n)⟩)
      ((FundamentalGroupoid.map ⟨Sigma.mk α, continuous_sigmaMk⟩).map γ)).app X j =
      ((F {i : Fin m.card // α i = some j}).map
        ((FundamentalGroupoid.map ⟨fun e => e j, continuous_apply j⟩).map γ)).app fun i => X i :=
  congrArg (fun φ : (value F m n).obj ⟨⟨α, e.as⟩⟩ ⟶ (value F m n).obj ⟨⟨α, e'.as⟩⟩ => φ.app X j)
    (FundamentalGroupoid.toSigma_comp_desc_map (X := fun α : m ⟶ n => ∀ j : Fin n.card,
      {e : C({i : Fin m.card // α i = some j} × N, N) // IsOpenEmbedding e}) (i := α) _ γ)

end

section comp

variable {F : ∀ (S : Type) [Finite S] [TopologicalSpace S] [DiscreteTopology S],
    FundamentalGroupoid {e : C(S × N, N) // IsOpenEmbedding e} ⥤ (S → A) ⥤ A} {l m n : FinPtd.{u}}

/-- The elements that a composite sends to `k`, as elements that are sent to some `j` which is sent
to `k`. -/
private def fibreEquiv (α : l ⟶ m) (β : m ⟶ n) (k : Fin n.card) :
    {i : Fin l.card // (α ≫ β) i = some k} ≃
      Σ j : {j : Fin m.card // β j = some k}, {i : Fin l.card // α i = some j.1} where
  toFun i :=
    have h := Option.bind_eq_some_iff.1 i.2
    ⟨⟨h.choose, h.choose_spec.2⟩, i, h.choose_spec.1⟩
  invFun x := ⟨x.2, Option.bind_eq_some_iff.2 ⟨x.1, x.2.2, x.1.2⟩⟩
  left_inv _ := rfl
  right_inv x := by
    have h : ∀ y : Σ j : {j : Fin m.card // β j = some k}, {i : Fin l.card // α i = some j.1},
        (y.2 : Fin l.card) = x.2 → y = x := by
      obtain ⟨⟨j, hj⟩, i, hi⟩ := x
      rintro ⟨⟨j', hj'⟩, i', hi'⟩ (rfl : i' = i)
      obtain rfl : j' = j := Option.some_injective _ (hi'.symm.trans hi)
      rfl
    exact h _ rfl

/-- **Composition.** If the operations are compatible with the numbering of the discs and with the
substitution of embeddings, then the functor of a composite is the composite of the functors. -/
theorem nonempty_iso_comp [LocallyCompactSpace N]
    (hF : ∀ {K L : Type} [Finite K] [TopologicalSpace K] [DiscreteTopology K] [Finite L]
      [TopologicalSpace L] [DiscreteTopology L] (σ : L ≃ K)
      (e : {e : C(K × N, N) // IsOpenEmbedding e}) (e' : {e : C(L × N, N) // IsOpenEmbedding e}),
      (∀ l x, e'.1 (l, x) = e.1 (σ l, x)) →
        Nonempty ((F L).obj ⟨e'⟩ ≅ Pi.comap (fun _ => A) σ.symm ⋙ (F K).obj ⟨e⟩))
    (hF' : ∀ {K : Type} [Finite K] [TopologicalSpace K] [DiscreteTopology K] {J : K → Type}
      [∀ k, Finite (J k)] [∀ k, TopologicalSpace (J k)] [∀ k, DiscreteTopology (J k)]
      (e : {e : C(K × N, N) // IsOpenEmbedding e})
      (c : ∀ k, {e : C(J k × N, N) // IsOpenEmbedding e})
      (e' : {e : C((Σ k, J k) × N, N) // IsOpenEmbedding e}),
      (∀ k j x, e'.1 (⟨k, j⟩, x) = e.1 (k, (c k).1 (j, x))) →
        Nonempty ((F (Σ k, J k)).obj ⟨e'⟩ ≅
          Functor.pi' (fun k => Pi.comap (fun _ => A) (Sigma.mk k) ⋙ (F (J k)).obj ⟨c k⟩) ⋙
            (F K).obj ⟨e⟩))
    (f : Hom N l m) (g : Hom N m n) :
    Nonempty ((value F l n).obj ⟨comp (f, g)⟩ ≅
      (value F l m).obj ⟨f⟩ ⋙ (value F m n).obj ⟨g⟩) := by
  have h : ∀ k, Nonempty ((value F l n).obj ⟨comp (f, g)⟩ ⋙ Pi.eval _ k ≅
      ((value F l m).obj ⟨f⟩ ⋙ (value F m n).obj ⟨g⟩) ⋙ Pi.eval _ k) := fun k => by
    let σ : {i : Fin l.card // (comp (f, g)).1 i = some k} ≃
      Σ j : {j : Fin m.card // g.1 j = some k}, {i : Fin l.card // f.1 i = some j.1} :=
        fibreEquiv f.1 g.1 k
    let τ := σ.symm.toHomeomorphOfDiscrete.prodCongr (.refl N)
    have hτ : IsOpenEmbedding (((comp (f, g)).2 k).1.comp ⟨τ, τ.continuous⟩) :=
      ((comp (f, g)).2 k).2.comp τ.isOpenEmbedding
    obtain ⟨e⟩ := hF σ ⟨_, hτ⟩ ((comp (f, g)).2 k) fun i x =>
      congrArg (fun i => ((comp (f, g)).2 k).1 (i, x)) (σ.symm_apply_apply i).symm
    obtain ⟨e'⟩ := hF' (g.2 k) (fun j => f.2 j.1) ⟨_, hτ⟩ fun j i x =>
      EmbeddingCategorySanity.comp_apply f g i.2 j.2 _ x
    exact ⟨Functor.isoWhiskerLeft (Pi.comap (fun _ => A) Subtype.val)
      (e ≪≫ Functor.isoWhiskerLeft (Pi.comap (fun _ => A) σ.symm) e')⟩
  exact ⟨NatIso.pi' fun k => (h k).some⟩

/-- **Inert morphisms.** If an embedding of one copy by the identity gives the identity, then an
inert morphism gives the projection to the factors that it picks out. -/
theorem nonempty_iso_inert
    (hF : ∀ {S : Type} [Finite S] [TopologicalSpace S] [DiscreteTopology S] (s : S)
      (e : {e : C(S × N, N) // IsOpenEmbedding e}), (∀ x, e.1 x = x.2) →
        Nonempty ((F S).obj ⟨e⟩ ≅ Pi.eval _ s))
    (α : m ⟶ n) (hα : Published2.OperadicNerve.IsInert α) {i : Fin m.card} {j : Fin n.card}
    (hi : α i = some j) :
    Nonempty ((value F m n).obj ⟨inert α hα⟩ ⋙ Pi.eval _ j ≅ Pi.eval _ i) := by
  obtain ⟨e⟩ := hF ⟨i, hi⟩ ((inert α hα).2 j) fun _ => rfl
  exact ⟨Functor.isoWhiskerLeft (Pi.comap (fun _ => A) Subtype.val) e⟩

end comp

section coproduct

variable {l m n : FinPtd.{u}}

/-- The coproduct of a family of sets. -/
private def coproduct (S : Type) : (S → Type) ⥤ Type where
  obj X := Σ s, X s
  map f := ↾(Sigma.map id fun s => f s)

variable (N) in
/-- Sets form an algebra with the coproducts as operations. -/
private def sets (S : Type) [Finite S] [TopologicalSpace S] [DiscreteTopology S] :
    FundamentalGroupoid ({e : C(S × N, N) // IsOpenEmbedding e}) ⥤ (S → Type) ⥤ Type :=
  (Functor.const _).obj (coproduct S)

/-- **Coproducts of sets.** The functor of a morphism sends the sets `X i` to the coproducts of
those which are sent to the same `j`. -/
theorem value_sets (f : Hom N m n) (X : Fin m.card → Type) (j : Fin n.card) :
    ((value (sets N) m n).obj ⟨f⟩).obj X j = (Σ i : {i : Fin m.card // f.1 i = some j}, X i) :=
  rfl

/-- For the coproducts of sets the functor of a composite is the composite of the functors. -/
theorem nonempty_iso_comp_sets [LocallyCompactSpace N] (f : Hom N l m) (g : Hom N m n) :
    Nonempty ((value (sets N) l n).obj ⟨comp (f, g)⟩ ≅
      (value (sets N) l m).obj ⟨f⟩ ⋙ (value (sets N) m n).obj ⟨g⟩) :=
  nonempty_iso_comp (F := sets N)
    (fun σ _ _ _ => ⟨(NatIso.ofComponents (F := Pi.comap (fun _ => Type) σ.symm ⋙ coproduct _)
      (G := coproduct _) (fun X => (Equiv.sigmaCongrLeft (β := X) σ.symm).toIso)
      fun _ => rfl).symm⟩)
    (fun {K} _ _ _ {J} _ _ _ _ _ _ _ => ⟨NatIso.ofComponents (F := coproduct (Σ k, J k))
      (G := Functor.pi' (fun k => Pi.comap (fun _ => Type) (Sigma.mk k) ⋙ coproduct (J k)) ⋙
        coproduct K) (fun X => (Equiv.sigmaAssoc fun k j => X ⟨k, j⟩).toIso) fun _ => rfl⟩) f g

end coproduct

end

end Published2.EmbeddingCategory.Sanity
