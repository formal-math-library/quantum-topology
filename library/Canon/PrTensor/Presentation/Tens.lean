/-
Presentations of a symmetric monoidal 3-fold Segal space as the Morita 3-category of tensor
categories.
-/
import Canon.PrTensor.InducedDiagram
import Canon.PrTensor.Presentation.MoritaPr
import Canon.PrTensor.SubBrTens
import Canon.TensorCat.TC.Presentation

/-!
# Presentations of the Morita 3-category of tensor categories

The symmetric monoidal Morita 3-category `Tens` of Brochier, Jordan and Snyder is described by its
cells and by operations on them: tensor categories, bimodule categories, bimodule functors and
bimodule transformations. This file says when a functor `A` from Segal's category `Γ` to 3-uple
simplicial spaces, the model of a symmetric monoidal 3-category used in `Canon.HigherCat`, is that
3-category with these cells.

* `PrTensor.TensPresentation.MatchesComposition`: labelled cells compose as in `Tens`.
* `PrTensor.TensPresentation k A`: the functor `A` is the Morita 3-category of algebras in the
  2-category of locally presentable linear categories, and its cells are labelled by those of
  `Tens`. Cells, identities and composites are read with the auxiliary relations
  `PrTensor.TensPresentation.MatchesCells`, `PrTensor.TensPresentation.LabelsIdentities` and
  `PrTensor.TensPresentation.MatchesComposition`, and the symmetric monoidal product is the
  Deligne–Kelly product in each dimension, naturally, with the exchange of factors as symmetry.

Compositions along a cell two dimensions lower are matched naturally: induced functors are
determined up to isomorphism only, and so they are matched for diagrams of functors and
transformations (`PrTensor.BimodCatB.IsInducedDiagram`). The associativity, unit and interchange
constraints of a presented space are those of the Morita 3-category. The monoidal product of
morphisms is read in the spaces of all morphisms of a given dimension:
`TensorCat.TCPresentation.arrowsFunctor` passes from a multisimplicial space to its space of arrows,
and `PrTensor.BrTensPresentation.arrowsOver` forgets the source and the target of an arrow between
arrows.

The relations `PrTensor.BrTensPresentation.IsNaturalSpan` and `PrTensor.BrTensPresentation.IsFlip`
and the map `PrTensor.BrTensPresentation.arrowsOver` serve the 4-category of braided tensor
categories too, in `Canon.PrTensor.Presentation`.
-/

namespace PrTensor

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat

open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare)

universe v u

variable {k : Type u} [Field k]

/-- The arrows underlying the arrows between two objects `y` and `y'` of an (n+1)-uple
simplicial space `Y` over `Z`: the composite of the projection of the space of arrows from
`y` to `y'` to the n-uple simplicial space `Y_{1, •}` of all arrows of `Y`, which forgets
the paths to `y` and `y'`, with the map `Y_{1, •} ⟶ Z_{1, •}` given by `φ : Y ⟶ Z`. Applied
to the projection of a space of arrows of `X` to `X_{1, •}`, it sends an arrow between two
arrows of `X` to the 2-morphism of `X` underlying it, a point of `X_{1, 1, •}`, and so
on. -/
noncomputable def BrTensPresentation.arrowsOver {n : ℕ}
    {Y Z : NUpleSimplicialSpace.{v} (n + 1)} (φ : Y ⟶ Z) (y y' : Y.Obj) :
    Y.homSpace y y' ⟶ Z.curry _⦋1⦌ :=
  homSpaceArrow Y y y' ≫ (curryMap φ).app (op ⦋1⦌)

open BrTensPresentation (arrowsOver)

/-- Arrows of multisimplicial spaces that correspond through a span, naturally in families.
Let `α`, `β` and `γ` be maps from `P` to `A`, `B` and `C`; in the cases of use `P` is a
space of composition witnesses, and `α`, `β` and `γ` give the two factors and the composite.
For an index type `T` let `F τ` be a triple of objects of `A`, `B` and `C`, and for indices
`τ`, `τ'` and each `s` in `S τ τ'` let `Fm s` be a triple of arrows, from the objects of
`F τ` to those of `F τ'`. The relation says that there are, for every `τ`, an object `t τ`
of `P` and invertible arrows `a τ`, `b τ` and `c τ` from its images under `α`, `β` and `γ`
to the three objects of `F τ`, and for every `s` in `S τ τ'` an arrow `u` of `P` from `t τ`
to `t τ'`, such that the images of `u` are carried to the three arrows of `Fm s`: the three
squares formed with `a`, `b` and `c` commute. So the third object of `F τ` is a composite
of the first two, the third arrow of `Fm s` is the composite of the first two, and the
identifications `c τ` of the composites do not depend on `s`. -/
def BrTensPresentation.IsNaturalSpan {m : ℕ} {P A B C : NUpleSimplicialSpace.{v} (m + 1)}
    (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C) {T : Type*} {S : T → T → Type*}
    (F : T → A.Obj × B.Obj × C.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj) : Prop :=
  ∃ (t : T → P.Obj) (a : ∀ τ, (A.homSpace (objMap α (t τ)) (F τ).1).Obj)
    (b : ∀ τ, (B.homSpace (objMap β (t τ)) (F τ).2.1).Obj)
    (c : ∀ τ, (C.homSpace (objMap γ (t τ)) (F τ).2.2).Obj),
    (∀ τ, IsInvertibleArrow A (a τ) ∧ IsInvertibleArrow B (b τ) ∧ IsInvertibleArrow C (c τ)) ∧
      ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (P.homSpace (t τ) (t τ')).Obj,
        IsCommutingSquare A (objMap (homSpaceMap α (t τ) (t τ')) u) (a τ') (a τ) (Fm s).1 ∧
          IsCommutingSquare B (objMap (homSpaceMap β (t τ) (t τ')) u) (b τ') (b τ)
            (Fm s).2.1 ∧
            IsCommutingSquare C (objMap (homSpaceMap γ (t τ) (t τ')) u) (c τ') (c τ)
              (Fm s).2.2

open BrTensPresentation (IsNaturalSpan)

open MonoidalCategory Functor.LaxMonoidal in
/-- The functors `F : C × D ⥤ E` and `G : D × C ⥤ E` differ by the exchange of the factors:
a monoidal natural isomorphism `F (c, d) ≅ G (d, c)` joins them. For presentations of `E` as
`C ⊠ D` and as `D ⊠ C` this says that they differ by the symmetry of the Deligne–Kelly
product. -/
def BrTensPresentation.IsFlip {C D E : Type*} [Category C] [Category D] [Category E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] (F : C × D ⥤ E)
    (G : D × C ⥤ E) [F.Monoidal] [G.Monoidal] : Prop :=
  ∃ φ : ∀ p : C × D, F.obj p ≅ G.obj (p.2, p.1),
    (∀ {p q : C × D} (f : p ⟶ q),
        F.map f ≫ (φ q).hom = (φ p).hom ≫ G.map (Prod.mkHom f.2 f.1)) ∧
    (∀ p q : C × D, μ F p q ≫ (φ (p ⊗ q)).hom =
        ((φ p).hom ⊗ₘ (φ q).hom) ≫ μ G (p.2, p.1) (q.2, q.1)) ∧
    ε F ≫ (φ (𝟙_ (C × D))).hom = ε G

open BrTensPresentation (IsFlip)

/-- A family of arrows through a span, with given witnesses: the objects `t τ` and the arrows
`u s` of `P` are carried by `α`, `β` and `γ` to the objects of `F τ` and to the arrows of
`Fm s`, up to invertible arrows `a τ`, `b τ` and `c τ` that serve all `s`. It is
`PrTensor.BrTensPresentation.IsNaturalSpan` with the witnesses given. -/
def TensPresentation.IsSpanFamily {m : ℕ} {P A B C : NUpleSimplicialSpace.{v} (m + 1)}
    (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C) {T : Type*} {S : T → T → Type*}
    (F : T → A.Obj × B.Obj × C.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj)
    (t : T → P.Obj) (u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj) : Prop :=
  ∃ (a : ∀ τ, (A.homSpace (objMap α (t τ)) (F τ).1).Obj)
    (b : ∀ τ, (B.homSpace (objMap β (t τ)) (F τ).2.1).Obj)
    (c : ∀ τ, (C.homSpace (objMap γ (t τ)) (F τ).2.2).Obj),
    (∀ τ, IsInvertibleArrow A (a τ) ∧ IsInvertibleArrow B (b τ) ∧ IsInvertibleArrow C (c τ)) ∧
      ∀ {τ τ' : T} (s : S τ τ'),
        IsCommutingSquare A (objMap (homSpaceMap α (t τ) (t τ')) (u s)) (a τ') (a τ) (Fm s).1 ∧
          IsCommutingSquare B (objMap (homSpaceMap β (t τ) (t τ')) (u s)) (b τ') (b τ)
            (Fm s).2.1 ∧
            IsCommutingSquare C (objMap (homSpaceMap γ (t τ) (t τ')) (u s)) (c τ') (c τ)
              (Fm s).2.2

/-- A family of arrows through a span with given witnesses shows that the arrows correspond
through the span, naturally. -/
theorem TensPresentation.IsSpanFamily.isNaturalSpan {m : ℕ}
    {P A B C : NUpleSimplicialSpace.{v} (m + 1)} {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ C}
    {T : Type*} {S : T → T → Type*} {F : T → A.Obj × B.Obj × C.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}
    {t : T → P.Obj} {u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj}
    (h : TensPresentation.IsSpanFamily α β γ F Fm t u) : IsNaturalSpan α β γ F Fm := by
  obtain ⟨a, b, c, hinv, hnat⟩ := h
  exact ⟨t, a, b, c, hinv, fun s => ⟨u s, hnat s⟩⟩

/-- A family of arrows through a span that passes a map `θ` into `P` shows, along any change of
indices, that the arrows correspond through the span out of `P`, naturally. -/
theorem TensPresentation.IsSpanFamily.isNaturalSpan_comp {m : ℕ}
    {P' P A B C : NUpleSimplicialSpace.{v} (m + 1)} {θ : P' ⟶ P} {α : P ⟶ A} {β : P ⟶ B}
    {γ : P ⟶ C} {T : Type*} {S : T → T → Type*} {F : T → A.Obj × B.Obj × C.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}
    {t : T → P'.Obj} {u : ∀ {τ τ' : T}, S τ τ' → (P'.homSpace (t τ) (t τ')).Obj}
    (h : TensPresentation.IsSpanFamily (θ ≫ α) (θ ≫ β) (θ ≫ γ) F Fm t u) {T' : Type*}
    {S' : T' → T' → Type*} (φ : T' → T) (ψ : ∀ {i j : T'}, S' i j → S (φ i) (φ j)) :
    IsNaturalSpan α β γ (S := S') (fun i => F (φ i)) (fun s => Fm (ψ s)) := by
  obtain ⟨a, b, c, hinv, hnat⟩ := h
  refine ⟨fun i => objMap θ (t (φ i)), fun i => a (φ i), fun i => b (φ i), fun i => c (φ i),
    fun i => hinv (φ i), fun {i j} s => ?_⟩
  have h := hnat (ψ s)
  simp only [homSpaceMap_comp] at h
  exact ⟨objMap (homSpaceMap θ (t (φ i)) (t (φ j))) (u (ψ s)), h⟩

/-- A presentation of a bimodule category as the relative Deligne–Kelly tensor product of two
others: the triples `(M, N, Q)` with a composite `M ⊠ N ≅ Q`, along a tensor category `D`. -/
abbrev TensPresentation.PresentedComposite (C D E : TensCat k) : Type _ :=
  Σ p : BimodCatB C D × BimodCatB D E × BimodCatB C E, BimodCatB.Composite p.1 p.2.1 p.2.2

/-- Three bimodule functors between the categories of two presented relative products `τ` and
`τ'` form an induced triple if the third is induced by the other two
(`PrTensor.BimodCatB.IsInducedFunctor`). -/
abbrev TensPresentation.IsInducedTriple {C D E : TensCat k}
    (τ τ' : TensPresentation.PresentedComposite C D E)
    (s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) × (τ.1.2.2 ⟶ τ'.1.2.2)) : Prop :=
  BimodCatB.IsInducedFunctor τ.2 τ'.2 s.1 s.2.1 s.2.2

/-- An arrow between two presented relative products `τ` and `τ'`: a bimodule functor between
the first factors, one between the second and one between the products, the last induced by
the other two (`PrTensor.BimodCatB.IsInducedFunctor`). -/
abbrev TensPresentation.InducedTriple {C D E : TensCat k}
    (τ τ' : TensPresentation.PresentedComposite C D E) : Type _ :=
  {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) × (τ.1.2.2 ⟶ τ'.1.2.2) //
    TensPresentation.IsInducedTriple τ τ' s}

section TensClauses

variable {W : NUpleSimplicialSpace.{v} 3} (obj : TensCat k → W.Obj)
  (one : ∀ {C D : TensCat k}, BimodCatB C D → (W.homSpace (obj C) (obj D)).Obj)
  (two : ∀ {C D : TensCat k} {M N : BimodCatB C D},
    (M ⟶ N) → ((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj)
  (three : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
    (f ⟶ g) → (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
      (two f) (two g)).Obj)

/-- The labels match the cells of `W`: every object, 1-morphism, 2-morphism and 3-morphism is
equivalent to a labelled one, the spaces of 3-morphisms are homotopy discrete, and distinct bimodule
transformations label 3-morphisms in distinct path components. -/
def TensPresentation.MatchesCells : Prop :=
  (∀ x : W.Obj, ∃ C, IsEquivalentObj W (obj C) x) ∧
  (∀ {C D : TensCat k} (x : (W.homSpace (obj C) (obj D)).Obj),
    ∃ M : BimodCatB C D, IsEquivalentObj (W.homSpace (obj C) (obj D)) (one M) x) ∧
  (∀ {C D : TensCat k} {M N : BimodCatB C D}
    (x : ((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj),
    ∃ f : M ⟶ N, IsEquivalentObj ((W.homSpace (obj C) (obj D)).homSpace (one M) (one N))
      (two f) x) ∧
  (∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N}
    (x : (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace (two f) (two g)).Obj),
    ∃ η : f ⟶ g, IsEquivalentObj
      (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace (two f) (two g))
        (three η) x) ∧
  (∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η θ : f ⟶ g),
    IsEquivalentObj
        (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace (two f) (two g))
          (three η) (three θ) →
      η = θ) ∧
  ∀ {C D : TensCat k} {M N : BimodCatB C D} (f g : M ⟶ N), IsHomotopyDiscrete
    (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace (two f) (two g)).core

/-- Identities are labelled by identities: the arrows of the identity bimodule category of a
tensor category, of the identity functor of a bimodule category and of the identity
transformation of a bimodule functor are equivalent to the identity arrows of the cells that
these label. -/
def TensPresentation.LabelsIdentities : Prop :=
  (∀ C : TensCat k,
    IsEquivalentObj (W.homSpace (obj C) (obj C)) (one (BimodCatB.regular C))
      (W.idHom (obj C))) ∧
  (∀ {C D : TensCat k} (M : BimodCatB C D),
    IsEquivalentObj ((W.homSpace (obj C) (obj D)).homSpace (one M) (one M))
      (two (𝟙 M)) ((W.homSpace (obj C) (obj D)).idHom (one M))) ∧
  ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N),
    IsEquivalentObj
      (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
        (two f) (two f))
      (three (𝟙 f)) (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).idHom
        (two f))

/-- The composition laws of the Morita 3-category of tensor categories, as a condition on
labels in a complete 3-fold Segal space `W`: composition is given by functors, the relative
Deligne–Kelly tensor product along an object and the composition of functors and of
transformations above it.
1. Along an object there is, for three tensor categories, one family of composition witnesses in
   all three dimensions: for every presentation of `Q` as the relative Deligne–Kelly tensor
   product of `M` and `N` a witness `t` that makes `one Q` a composite of `one M` and `one N`;
   for every triple of bimodule functors `F`, `G` and `H`, where `F` and `G` induce `H` on two
   such products, an arrow `u` between their witnesses that makes `two H` the composite of
   `two F` and `two G`; and, for every diagram of functors and transformations that two others
   induce (`PrTensor.BimodCatB.IsInducedDiagram`), of any shape and so in particular for all
   pairs of functors and of transformations at once, arrows `w` between these same `u` that
   make the 3-morphisms of the induced transformations composites of those of the other two.
   The family is functorial: the `u` of a composite of triples is a composite of their `u`, that
   of identities an identity, and `w` respects composition and identities of the diagram.
2. Along a 1-morphism there is such a family for bimodule functors and transformations: it makes
   `two (f ≫ g)` a composite of `two f` and `two g`, and `three` of a horizontal composite of
   transformations the composite of theirs, and it respects composition and identities of pairs
   of transformations.
3. Along a 2-morphism, `three` carries composites of transformations to composites of arrows.

Labels that carry identities to identities satisfy these laws exactly when composition in `W`, as a
functor of two variables on homotopy categories, is that of `Tens`: along an object it carries the
labels of `M` and `N` to that of every relative Deligne–Kelly tensor product `Q` of `M` and `N`, and
the labels of two functors or transformations to those that they induce on the products; above it
the labels of two functors or transformations go to that of their composite
(`PrTensor.TensPresentation.matchesComposition_iff`).

Convention: the predicate of the sentences on composition alone, on labels in a complete 3-fold Segal space `W`; cells, identities, product: the other clauses of `TensPresentation`. Composites up to invertible cells, natural, one functorial family; transformations along all induced diagrams; coherence: `W`'s.

See more: brochier-jordan-snyder-dualizability p.4
See more: brochier-jordan-snyder-dualizability p.26 -/
def TensPresentation.MatchesComposition : Prop :=
  IsCompleteNFoldSegal W ∧
  (∀ C D E : TensCat k,
    ∃ (t : TensPresentation.PresentedComposite C D E →
        (W.compSpace (obj C) (obj D) (obj E)).Obj)
      (u : ∀ {τ τ'}, TensPresentation.InducedTriple τ τ' →
        ((W.compSpace (obj C) (obj D) (obj E)).homSpace (t τ) (t τ')).Obj),
      TensPresentation.IsSpanFamily (W.compFirst (obj C) (obj D) (obj E))
        (W.compSecond (obj C) (obj D) (obj E)) (W.compComposite (obj C) (obj D) (obj E))
        (fun τ => (one τ.1.1, one τ.1.2.1, one τ.1.2.2))
        (fun s => (two s.1.1, two s.1.2.1, two s.1.2.2)) t u ∧
      (∀ {τ τ' τ''} (s : TensPresentation.InducedTriple τ τ')
        (s' : TensPresentation.InducedTriple τ' τ'') (s'' : TensPresentation.InducedTriple τ τ''),
        s''.1 = (s.1.1 ≫ s'.1.1, s.1.2.1 ≫ s'.1.2.1, s.1.2.2 ≫ s'.1.2.2) →
          IsCompositeArrow (W.compSpace (obj C) (obj D) (obj E)) (u s) (u s') (u s'')) ∧
      (∀ {τ} (s : TensPresentation.InducedTriple τ τ),
        s.1 = (𝟙 _, 𝟙 _, 𝟙 _) →
        IsEquivalentObj _ (u s) ((W.compSpace (obj C) (obj D) (obj E)).idHom (t τ))) ∧
      ∀ τ τ' : TensPresentation.PresentedComposite C D E, ∀ {J : Type (u + 1)}
        [Category.{u + 1} J] {Φ₁ : J ⥤ (τ.1.1 ⟶ τ'.1.1)} {Φ₂ : J ⥤ (τ.1.2.1 ⟶ τ'.1.2.1)}
        {Φ₃ : J ⥤ (τ.1.2.2 ⟶ τ'.1.2.2)}
        (h : BimodCatB.IsInducedDiagram τ.2 τ'.2 Φ₁ Φ₂ Φ₃),
        let v : J → ((W.compSpace (obj C) (obj D) (obj E)).homSpace (t τ) (t τ')).Obj := fun i =>
          u ⟨(Φ₁.obj i, Φ₂.obj i, Φ₃.obj i), h.elim fun e he => ⟨e i, he.1 i⟩⟩
        ∃ w : ∀ {i j : J}, (i ⟶ j) →
            (((W.compSpace (obj C) (obj D) (obj E)).homSpace (t τ) (t τ')).homSpace
              (v i) (v j)).Obj,
        TensPresentation.IsSpanFamily
          (homSpaceArrow _ (t τ) (t τ') ≫
            (curryMap (W.compFirst (obj C) (obj D) (obj E))).app (op ⦋1⦌))
          (homSpaceArrow _ (t τ) (t τ') ≫
            (curryMap (W.compSecond (obj C) (obj D) (obj E))).app (op ⦋1⦌))
          (homSpaceArrow _ (t τ) (t τ') ≫
            (curryMap (W.compComposite (obj C) (obj D) (obj E))).app (op ⦋1⦌))
          (T := J) (S := fun i j => i ⟶ j)
          (fun i => (objMap (homSpaceArrow _ (one τ.1.1) (one τ'.1.1)) (two (Φ₁.obj i)),
            objMap (homSpaceArrow _ (one τ.1.2.1) (one τ'.1.2.1)) (two (Φ₂.obj i)),
            objMap (homSpaceArrow _ (one τ.1.2.2) (one τ'.1.2.2)) (two (Φ₃.obj i))))
          (fun s =>
            (objMap (homSpaceMap (homSpaceArrow _ (one τ.1.1) (one τ'.1.1)) _ _)
                (three (Φ₁.map s)),
              objMap (homSpaceMap (homSpaceArrow _ (one τ.1.2.1) (one τ'.1.2.1)) _ _)
                (three (Φ₂.map s)),
              objMap (homSpaceMap (homSpaceArrow _ (one τ.1.2.2) (one τ'.1.2.2)) _ _)
                (three (Φ₃.map s))))
          v w ∧
        (∀ {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
          IsCompositeArrow ((W.compSpace (obj C) (obj D) (obj E)).homSpace (t τ) (t τ'))
            (w s) (w s') (w (s ≫ s'))) ∧
        ∀ i : J, IsEquivalentObj _ (w (𝟙 i))
          (((W.compSpace (obj C) (obj D) (obj E)).homSpace (t τ) (t τ')).idHom (v i))) ∧
  (∀ {C D : TensCat k} (M N Q : BimodCatB C D),
    ∃ (t : (M ⟶ N) × (N ⟶ Q) →
        ((W.homSpace (obj C) (obj D)).compSpace (one M) (one N) (one Q)).Obj)
      (u : ∀ {p q : (M ⟶ N) × (N ⟶ Q)}, (p ⟶ q) →
        (((W.homSpace (obj C) (obj D)).compSpace (one M) (one N) (one Q)).homSpace
          (t p) (t q)).Obj),
      TensPresentation.IsSpanFamily ((W.homSpace (obj C) (obj D)).compFirst (one M) (one N) (one Q))
        ((W.homSpace (obj C) (obj D)).compSecond (one M) (one N) (one Q))
        ((W.homSpace (obj C) (obj D)).compComposite (one M) (one N) (one Q))
        (fun p => (two p.1, two p.2, two (p.1 ≫ p.2)))
        (fun {p q} s => (three s.1, three s.2, three ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2)))) t u ∧
      (∀ {p q r : (M ⟶ N) × (N ⟶ Q)} (s : p ⟶ q) (s' : q ⟶ r),
        IsCompositeArrow ((W.homSpace (obj C) (obj D)).compSpace (one M) (one N) (one Q))
          (u s) (u s') (u (s ≫ s'))) ∧
      ∀ p, IsEquivalentObj _ (u (𝟙 p))
        (((W.homSpace (obj C) (obj D)).compSpace (one M) (one N) (one Q)).idHom (t p))) ∧
  (∀ {C D : TensCat k} {M N : BimodCatB C D} {f g h : M ⟶ N} (η : f ⟶ g)
    (θ : g ⟶ h),
    IsCompositeArrow ((W.homSpace (obj C) (obj D)).homSpace (one M) (one N))
      (three η) (three θ) (three (η ≫ θ)))

end TensClauses

section TensProduct

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3) (obj : TensCat k → (A.obj (1 : ℕ)).Obj)
  (one : ∀ {C D : TensCat k}, BimodCatB C D → ((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).Obj)
  (two : ∀ {C D : TensCat k} {M N : BimodCatB C D},
    (M ⟶ N) → (((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj)
  (three : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
    (f ⟶ g) → ((((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
      (two f) (two g)).Obj)

/-- The monoidal product that `A` gives to labelled cells is the Deligne–Kelly product: one
family of identifications makes products of objects and of bimodule categories those of their
labels, with the exchange of factors as symmetry; in the spaces of all 1- and 2-morphisms one
family each does the same for bimodule functors and for bimodule transformations. -/
def TensPresentation.MatchesProduct : Prop :=
  (IsSymmetricTensorFamily A
    (T := Σ p : TensCat k × TensCat k × TensCat k, TensCat.Product p.1 p.2.1 p.2.2)
    (S := fun τ τ' => Σ s : BimodCatB τ.1.1 τ'.1.1 × BimodCatB τ.1.2.1 τ'.1.2.1 ×
      BimodCatB τ.1.2.2 τ'.1.2.2, BimodCatB.ExternalProduct s.1 s.2.1 τ.2 τ'.2 s.2.2)
    (B := Σ (p : TensCat k × TensCat k × TensCat k) (P : TensCat.Product p.1 p.2.1 p.2.2)
      (P' : TensCat.Product p.2.1 p.1 p.2.2), PLift (IsFlip P.functor P'.functor))
    (fun β => ⟨β.1, β.2.1⟩) (fun β => ⟨(β.1.2.1, β.1.1, β.1.2.2), β.2.2.1⟩)
    (fun τ => obj τ.1.1) (fun τ => obj τ.1.2.1) (fun τ => obj τ.1.2.2)
    (fun s => one s.1.1) (fun s => one s.1.2.1) (fun s => one s.1.2.2)
    (fun β => (A.obj (1 : ℕ)).idHom (obj β.1.2.1)) (fun β => (A.obj (1 : ℕ)).idHom (obj β.1.1))
    (fun β => (A.obj (1 : ℕ)).idHom (obj β.1.2.2))) ∧
  (∀ {C₁ C₂ C D₁ D₂ D : TensCat k} (TC : TensCat.Product C₁ C₂ C)
    (TD : TensCat.Product D₁ D₂ D),
    IsSymmetricTensorFamily (A ⋙ arrowsFunctor 2)
      (T := Σ p : BimodCatB C₁ D₁ × BimodCatB C₂ D₂ × BimodCatB C D,
        BimodCatB.ExternalProduct p.1 p.2.1 TC TD p.2.2)
      (S := fun τ τ' => {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) ×
        (τ.1.2.2 ⟶ τ'.1.2.2) // BimodCatB.IsProductFunctor τ.2 τ'.2 s.1 s.2.1 s.2.2})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (one τ.1.1))
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (one τ.1.2.1))
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (one τ.1.2.2))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two s.1.1))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two s.1.2.1))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two s.1.2.2))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)) ∧
  (∀ {C₁ C₂ C D₁ D₂ D : TensCat k} {M M' : BimodCatB C₁ D₁}
    {N N' : BimodCatB C₂ D₂} {TC : TensCat.Product C₁ C₂ C} {TD : TensCat.Product D₁ D₂ D}
    {Q Q' : BimodCatB C D} (E : BimodCatB.ExternalProduct M N TC TD Q)
    (E' : BimodCatB.ExternalProduct M' N' TC TD Q'),
    IsSymmetricTensorFamily (A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (T := Σ p : (M ⟶ M') × (N ⟶ N') × (Q ⟶ Q'),
        {e : BimodCatB.ProductComparison E E' p.1 p.2.1 p.2.2 //
          BimodCatB.IsProductVia E E' p.1 p.2.1 p.2.2 e})
      (S := fun τ τ' => {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) ×
        (τ.1.2.2 ⟶ τ'.1.2.2) //
          BimodCatB.IsProductTransformation E E' τ.2.1 τ'.2.1 s.1 s.2.1 s.2.2})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two τ.1.1))
      (fun τ => objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two τ.1.2.1))
      (fun τ => objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two τ.1.2.2))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (three s.1.1))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (three s.1.2.1))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (three s.1.2.2))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim))

end TensProduct

set_option genInjectivity false in
/-- A presentation of a functor `A` from Segal's category `Γ` to 3-uple simplicial spaces as
the symmetric monoidal Morita 3-category `Tens` of tensor categories over `k` in the
presentable setting.

The functor `A` is the Morita 3-category of algebras in the symmetric monoidal 2-category `Pr` of
locally presentable `k`-linear categories (`PrTensor.IsMoritaPr`). Its objects are labelled by the
tensor categories, its 1-morphisms by bimodule categories, its 2-morphisms by bimodule functors and
its 3-morphisms by bimodule transformations. The labels exhaust the cells of every dimension up to
equivalence (`PrTensor.TensPresentation.MatchesCells`), identities label identities
(`PrTensor.TensPresentation.LabelsIdentities`), and compositions are the relative Deligne–Kelly
product along an object and composition of functors and of transformations above it, naturally
(`PrTensor.TensPresentation.MatchesComposition`). The category of vector spaces labels a unit
object, and the monoidal product of objects and of 1-, 2- and 3-morphisms is their Deligne–Kelly
product, through one family of identifications in each dimension, under which the symmetry of `A`
exchanges the two factors of a product of objects (`PrTensor.TensPresentation.MatchesProduct`).

The Morita 3-category of these algebras exists and is so labelled
(`PrTensor.exists_tensPresentation`, `PrTensor.IsMoritaPr.nonempty_tensPresentation`), and any two
functors presented as `Tens` are equivalent (`PrTensor.TensPresentation.isLevelwiseEquivalent`). The
spaces of `A` have their own universe.

Convention: a presentation, not a chosen model: any functor equivalent to the source's Morita 3-category, with labels for its cells, composed and multiplied as in the source, naturally up to equivalence; that one exists is the source's theorem, not the notion's.

See more: standard textbooks
See more: brochier-jordan-snyder-dualizability p.4 -/
structure TensPresentation (k : Type u) [Field k]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3) where
  /-- The object labelled by a tensor category. -/
  obj : TensCat k → (A.obj (1 : ℕ)).Obj
  /-- The 1-morphism labelled by a bimodule category. -/
  one {C D : TensCat k} : BimodCatB C D → ((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).Obj
  /-- The 2-morphism labelled by a cocontinuous bimodule functor. -/
  two {C D : TensCat k} {M N : BimodCatB C D} :
    (M ⟶ N) → (((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj
  /-- The 3-morphism labelled by a bimodule transformation. -/
  three {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} :
    (f ⟶ g) →
      ((((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
        (two f) (two g)).Obj
  /-- The labels exhaust the cells, and distinct transformations label distinct 3-morphisms. -/
  cells : TensPresentation.MatchesCells obj @one @two @three
  /-- Identities are those of the Morita 3-category. -/
  labelsIdentities : TensPresentation.LabelsIdentities obj @one @two @three
  /-- Compositions are those of the Morita 3-category. -/
  matchesComposition : TensPresentation.MatchesComposition obj @one @two @three
  /-- The functor `A` is a symmetric monoidal complete 3-fold Segal space. -/
  monoidal : IsSymmetricMonoidalComplete A
  /-- The unit object is the category of vector spaces. -/
  obj_vect : IsUnitObj A (obj (BrTensCat.vect k).toTensCat)
  /-- The monoidal product is the Deligne–Kelly product in every dimension. -/
  matchesProduct : TensPresentation.MatchesProduct A obj @one @two @three
  /-- The functor `A` is the Morita 3-category of algebras in `Pr`. -/
  isMoritaPr : IsMoritaPr k 1 A

namespace TensPresentation

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}

/-- The functor of a presentation is a symmetric monoidal 3-fold Segal space. -/
theorem symmetricMonoidal (P : TensPresentation k A) : IsSymmetricMonoidal A :=
  P.monoidal.1

/-- Every value of the functor of a presentation is a complete 3-fold Segal space. -/
theorem complete_values (P : TensPresentation k A) (m : SegalGamma) :
    IsCompleteNFoldSegal (A.obj m) :=
  P.monoidal.2 m

/-- The value at `⟨1⟩` of a presentation is a complete 3-fold Segal space. -/
theorem complete (P : TensPresentation k A) : IsCompleteNFoldSegal (A.obj (1 : ℕ)) :=
  P.monoidal.2 _

/-- Every object is equivalent to the object of a tensor category. -/
theorem obj_essSurj (P : TensPresentation k A) :
    ∀ x : (A.obj (1 : ℕ)).Obj, ∃ C, IsEquivalentObj (A.obj (1 : ℕ)) (P.obj C) x :=
  P.cells.1

/-- Every 1-morphism is equivalent to that of a bimodule category. -/
theorem one_essSurj (P : TensPresentation k A) :
    ∀ {C D : TensCat k} (x : ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).Obj),
    ∃ M : BimodCatB C D,
      IsEquivalentObj ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)) (P.one M) x :=
  P.cells.2.1

/-- Every 2-morphism is equivalent to that of a cocontinuous bimodule functor. -/
theorem two_essSurj (P : TensPresentation k A) :
    ∀ {C D : TensCat k} {M N : BimodCatB C D}
    (x : (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N)).Obj),
    ∃ f : M ⟶ N,
      IsEquivalentObj (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace
        (P.one M) (P.one N)) (P.two f) x :=
  P.cells.2.2.1

/-- Every 3-morphism lies in the path component of that of a bimodule transformation. -/
theorem three_surjective (P : TensPresentation k A) :
    ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N}
    (x : ((((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N)).homSpace
      (P.two f) (P.two g)).Obj),
    ∃ η : f ⟶ g,
      IsEquivalentObj
        ((((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N)).homSpace
          (P.two f) (P.two g)) (P.three η) x :=
  P.cells.2.2.2.1

/-- Distinct bimodule transformations give 3-morphisms in distinct path components. -/
theorem three_injective (P : TensPresentation k A) :
    ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η θ : f ⟶ g),
    IsEquivalentObj
        ((((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N)).homSpace
          (P.two f) (P.two g)) (P.three η) (P.three θ) →
      η = θ :=
  P.cells.2.2.2.2.1

/-- The spaces of 3-morphisms are homotopy discrete. -/
theorem three_discrete (P : TensPresentation k A) :
    ∀ {C D : TensCat k} {M N : BimodCatB C D} (f g : M ⟶ N),
    IsHomotopyDiscrete
      ((((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N)).homSpace
        (P.two f) (P.two g)).core :=
  P.cells.2.2.2.2.2

/-- The identity 1-morphism is the identity bimodule category. -/
theorem one_regular (P : TensPresentation k A) :
    ∀ C : TensCat k,
    IsEquivalentObj ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj C)) (P.one (BimodCatB.regular C))
      ((A.obj (1 : ℕ)).idHom (P.obj C)) :=
  P.labelsIdentities.1

/-- The identity 2-morphism is the identity bimodule functor. -/
theorem two_id (P : TensPresentation k A) :
    ∀ {C D : TensCat k} (M : BimodCatB C D),
    IsEquivalentObj (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one M))
      (P.two (𝟙 M)) (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).idHom (P.one M)) :=
  P.labelsIdentities.2.1

/-- The identity 3-morphism is the identity bimodule transformation. -/
theorem three_id (P : TensPresentation k A) :
    ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N),
    IsEquivalentObj
      ((((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N)).homSpace
        (P.two f) (P.two f))
      (P.three (𝟙 f))
      ((((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N)).idHom
        (P.two f)) :=
  P.labelsIdentities.2.2

/-- Composition along an object is the relative Deligne–Kelly tensor product, of
bimodule categories and of the functors induced by bimodule functors, naturally. -/
theorem one_hcomp (P : TensPresentation k A) :
    ∀ (C D E : TensCat k),
    IsNaturalSpan ((A.obj (1 : ℕ)).compFirst (P.obj C) (P.obj D) (P.obj E))
      ((A.obj (1 : ℕ)).compSecond (P.obj C) (P.obj D) (P.obj E))
      ((A.obj (1 : ℕ)).compComposite (P.obj C) (P.obj D) (P.obj E))
      (T := Σ p : BimodCatB C D × BimodCatB D E × BimodCatB C E,
        BimodCatB.Composite p.1 p.2.1 p.2.2)
      (S := fun τ τ' => {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) × (τ.1.2.2 ⟶ τ'.1.2.2) //
        BimodCatB.IsInducedFunctor τ.2 τ'.2 s.1 s.2.1 s.2.2})
      (fun τ => (P.one τ.1.1, P.one τ.1.2.1, P.one τ.1.2.2))
      (fun s => (P.two s.1.1, P.two s.1.2.1, P.two s.1.2.2)) := by
  intro C D E
  obtain ⟨t, u, ⟨a, b, c, hinv, hnat⟩, -⟩ := P.matchesComposition.2.1 C D E
  exact ⟨t, a, b, c, hinv, fun {τ τ'} s =>
    ⟨u s, hnat s⟩⟩

/-- Composition of 3-morphisms along an object is the bimodule transformation induced on
relative Deligne–Kelly tensor products: the 2-morphisms and the 3-morphisms of a diagram
induced on composites are the composites along the object of those of the two diagrams
that induce it, naturally, in the spaces of all 2-morphisms between two objects. -/
theorem three_composite (P : TensPresentation k A) :
    ∀ {B C D : TensCat k} {M M' : BimodCatB B C} {N N' : BimodCatB C D}
    {Q Q' : BimodCatB B D} {c : BimodCatB.Composite M N Q} {c' : BimodCatB.Composite M' N' Q'}
    {J : Type (u + 1)} [Category.{u + 1} J] {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
    {Φ₃ : J ⥤ (Q ⟶ Q')},
    BimodCatB.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ →
      IsNaturalSpan
        ((curryMap ((A.obj (1 : ℕ)).compFirst (P.obj B) (P.obj C) (P.obj D))).app (op ⦋1⦌))
        ((curryMap ((A.obj (1 : ℕ)).compSecond (P.obj B) (P.obj C) (P.obj D))).app (op ⦋1⦌))
        ((curryMap ((A.obj (1 : ℕ)).compComposite (P.obj B) (P.obj C) (P.obj D))).app (op ⦋1⦌))
        (T := J) (S := fun i j => i ⟶ j)
        (fun j => (objMap (homSpaceArrow _ (P.one M) (P.one M')) (P.two (Φ₁.obj j)),
          objMap (homSpaceArrow _ (P.one N) (P.one N')) (P.two (Φ₂.obj j)),
          objMap (homSpaceArrow _ (P.one Q) (P.one Q')) (P.two (Φ₃.obj j))))
        (fun s =>
          (objMap (homSpaceMap (homSpaceArrow _ (P.one M) (P.one M')) _ _) (P.three (Φ₁.map s)),
            objMap (homSpaceMap (homSpaceArrow _ (P.one N) (P.one N')) _ _) (P.three (Φ₂.map s)),
            objMap (homSpaceMap (homSpaceArrow _ (P.one Q) (P.one Q')) _ _) (P.three (Φ₃.map s))))
    := by
  intro B C D M M' N N' Q Q' c c' J _ Φ₁ Φ₂ Φ₃ h
  obtain ⟨t, u, -, -, -, hw⟩ := P.matchesComposition.2.1 B C D
  obtain ⟨w, hspan, -⟩ := hw ⟨(M, N, Q), c⟩ ⟨(M', N', Q'), c'⟩ h
  exact hspan.isNaturalSpan_comp id fun s => s

/-- Composition along a 1-morphism is composition of bimodule functors, and with it
horizontal composition of bimodule transformations, naturally. -/
theorem two_hcomp (P : TensPresentation k A) :
    ∀ {C D : TensCat k} (M N Q : BimodCatB C D),
    IsNaturalSpan
      (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).compFirst (P.one M) (P.one N) (P.one Q))
      (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).compSecond (P.one M) (P.one N) (P.one Q))
      (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).compComposite (P.one M) (P.one N) (P.one Q))
      (T := (M ⟶ N) × (N ⟶ Q)) (S := fun p q => (p.1 ⟶ q.1) × (p.2 ⟶ q.2))
      (fun p => (P.two p.1, P.two p.2, P.two (p.1 ≫ p.2)))
      (fun {p q} s => (P.three s.1, P.three s.2, P.three ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2)))) := by
  intro C D M N Q
  obtain ⟨t, u, h, -⟩ := P.matchesComposition.2.2.1 M N Q
  exact h.isNaturalSpan

/-- Composition of 3-morphisms is composition of bimodule transformations. -/
theorem three_comp (P : TensPresentation k A) :
    ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g h : M ⟶ N} (η : f ⟶ g)
    (θ : g ⟶ h),
    IsCompositeArrow (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N))
      (P.three η) (P.three θ) (P.three (η ≫ θ)) :=
  P.matchesComposition.2.2.2

end TensPresentation

end PrTensor
