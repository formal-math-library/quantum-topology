/-
Tests for sub-3-categories of the 3-category of finite tensor categories, for full
dualizability of a sub-3-category and for the sub-3-category of separable tensor categories.
-/
import Canon.Lemmas.DrinfeldCenter.CharZeroSeparable
import Canon.Lemmas.TensorCat.DeligneFlip
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Canon.Lemmas.TensorCat.Dual.ExternalProduct
import Canon.Lemmas.TensorCat.Dual.ProductAssociative
import Canon.Lemmas.TensorCat.Dual.ProductExistence
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.FiniteModules.Inseparable
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.Lemmas.TensorCat.LineatorGenerators
import Canon.Lemmas.TensorCat.TCSep.SeparableSubThreeCat
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.Lemmas.TensorCat.ZeroTransformation
import Canon.TensorCat.Separable.Sanity
import Canon.TensorCat.TC.Dualizable.Sanity
import Canon.TensorCat.TC.Subcategory
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Tests for sub-3-categories of finite tensor categories

* The relations behind the closure laws. A 3-morphism induced on composites has induced
  2-morphisms as source and target; identities induce identities and composites induce
  composites; the induced 3-morphism is unique, and it is invertible when the two
  3-morphisms that induce it are, so the zero 3-morphism of the identity functor of `Vect`
  is not induced by identities. On the unit composites given by the left actions a
  3-morphism is induced by an identity and itself, through the lineators (the unit law of
  composition along an object). A diagram induced on composites
  (`SubThreeCat.IsInducedDiagram`) has induced 2-morphisms at its objects and induced
  3-morphisms at its arrows; on constant diagrams the relation is the relation on
  2-morphisms, and on diagrams with one arrow it is the relation on 3-morphisms; it
  restricts along functors; one family of isomorphisms serves a whole diagram, so parallel
  arrows that the two inducing diagrams do not distinguish have the same induced
  3-morphism, and an endomorphism that they send to identities is sent to an identity; on
  the unit composites the identity diagram is induced by a constant diagram at an identity
  and itself (the unit law for diagrams); the diagram with one arrow at the zero 3-morphism
  of the identity functor of `Vect`, and the constant diagram at its zero functor, are not
  induced by identities. Composition along an object exists: through given isomorphisms two
  3-morphisms induce exactly one 3-morphism, every two diagrams of one shape induce a
  diagram, unique up to isomorphism of diagrams, and so composition along an object is a
  functor of the pair of 2-morphisms (`SubThreeCat.exists_isInducedDiagram_fst_snd`). A
  product of two 2-morphisms is unique up to isomorphism,
  identities have the identity as a product, and the zero 2-morphism is not a product of
  identities. Through given presentations of the source and of the target as products, two
  3-morphisms have exactly one product: it exists by the universal property of the Deligne
  tensor product, and it is unique because a 3-morphism out of a product is determined by
  its components at the objects `m ⊠ n`; through other presentations the product changes
  by invertible 3-morphisms of the source and of the target, so the presentations do not
  matter for the closure law of a sub-3-category. Products of 3-morphisms preserve
  identities, composites and invertibility, so the zero 3-morphism of the identity functor
  of `Vect` is not a product of identities, through whatever presentations; scalars
  multiply: through one presentation, taken for the source and for the target, `c • 𝟙` is
  the product of `a • 𝟙` and `b • 𝟙` exactly when `c = a * b`, in general and on `Vect`;
  the product of a zero 3-morphism with any 3-morphism is zero.
* Examples of sub-3-categories: the whole 3-category (`SubThreeCat.top`); the one with
  all objects, 1-morphisms and 2-morphisms but only the invertible 3-morphisms
  (`SubThreeCat.invertible`), which is a proper sub-3-category; and, for classes of objects
  and of 1-morphisms with the closure properties that the source checks, the one with
  these objects and 1-morphisms and all 2-morphisms and 3-morphisms between them
  (`SubThreeCat.ofOneMorphisms`).
* What it takes for `TC^sep` to be a sub-3-category (`SubThreeCat.exists_isTCSep_iff`):
  the field is perfect, separable tensor categories are closed under the Deligne tensor
  product, and semisimple bimodule categories between them under composition and under the
  Deligne tensor product.
* The symmetric monoidal structure. Two presentations of products of the same objects,
  possibly with the factors exchanged or bracketed in the other way, or with a unit factor,
  are compared by a product of identity 1-morphisms over the two presentations. Such a
  product exists and lies in every sub-3-category that contains the objects, so every
  sub-3-category contains the symmetry, associativity and unit 1-morphisms.
* `TC^sep` over every perfect field (`SubThreeCat.exists_isTCSep`): composites of its
  1-morphisms and products of its objects exist and stay in it. In characteristic zero its
  objects are all semisimple finite tensor categories, so it is the sub-3-category `TC^ss`
  of semisimple finite tensor categories; in characteristic `p` it misses the semisimple
  category of vector spaces graded by the cyclic group of order `p`.
* Classes of cells that fail the laws: over a field that is not perfect, the semisimple
  bimodule categories from `Vect` to `Vect` are not closed under composition (the modules
  over an inseparable extension `K` compose with themselves to the modules over
  `K ⊗[k] K`), so they are not the 1-morphisms of a sub-3-category; no category is
  separable there, so no sub-3-category is `TC^sep`.
* Inclusion is reflexive, transitive and antisymmetric, so a greatest element of a set of
  sub-3-categories is unique.
* Consequences of the laws: every sub-3-category contains the identity cells of the unit
  object, it is replete, it contains the associativity and unit constraints of its
  2-morphisms, horizontal composites of its 3-morphisms and composites and products of these
  with its 1-morphisms, and it contains the witnesses of the zigzag equation of a duality
  whose evaluation and coevaluation it contains. Its cells of one dimension are the sources,
  and the targets, of its cells of the next.
* Full dualizability: in a fully dualizable sub-3-category every object is a fully
  dualizable finite tensor category, every 1-morphism and every 2-morphism is part of an
  infinite chain of adjunctions, and every 2-morphism is an exact functor. The whole
  3-category is not fully dualizable, because the functor `M ↦ M / ε M` on modules over the
  dual numbers is not exact; neither is the sub-3-category of invertible 3-morphisms. The
  unit object with its identity cells has duals and adjoints.
* `TC^sep`: it is unique; it is full on 2-morphisms and 3-morphisms; the modules over a
  finite-dimensional algebra are one of its 1-morphisms exactly when they are semisimple,
  so the modules over the dual numbers are not; the vector spaces graded by the cyclic
  group of prime order `p` are one of its objects exactly when `p` is not zero in the
  field. The whole 3-category is not `TC^sep`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits Bicategory

universe w v u

namespace SubThreeCat

section Relations

open MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {k : Type w} [Field k]

section Induced

variable {A B C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- The type of the families of isomorphisms `e m n : H (m ⊠ n) ≅ F m ⊠ G n`, for
presentations `c` and `c'` of `P` and `P'` as composites and 2-morphisms `F : M ⟶ M'`,
`G : N ⟶ N'` and `H : P ⟶ P'`. It is the type of the argument `e` of
`FinBimodCat.Composite.IsInducedIso` and of the arguments `e` and `e'` of
`SubThreeCat.IsInducedTransformation`, named here to keep the statements below short. -/
abbrev IsoFamily (c : FinBimodCat.Composite M N P) (c' : FinBimodCat.Composite M' N' P')
    (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P') : Type (max u v) :=
  ∀ (m : M.carrier) (n : N.carrier),
    H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)

variable {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'}
  {F F' F'' : M ⟶ M'} {G G' G'' : N ⟶ N'} {H H' H'' : P ⟶ P'} {e : IsoFamily c c' F G H}
  {e' : IsoFamily c c' F' G' H'} {e'' : IsoFamily c c' F'' G'' H''}

/-- The source and the target of a 3-morphism induced on composites are 2-morphisms induced
by the sources and by the targets of the two 3-morphisms that induce it. -/
theorem IsInducedTransformation.isInduced {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : IsInducedTransformation c c' e e' α β γ) :
    c.IsInduced c' F G H ∧ c.IsInduced c' F' G' H' :=
  ⟨⟨e, h.1⟩, ⟨e', h.2.1⟩⟩

/-- The identity 3-morphism of a 2-morphism induced on composites is induced by the
identity 3-morphisms of the two 2-morphisms that induce it. -/
theorem isInducedTransformation_id (he : c.IsInducedIso c' F G H e) :
    IsInducedTransformation c c' e e (𝟙 F) (𝟙 G) (𝟙 H) :=
  ⟨he, he, fun m n => by simp⟩

/-- The composite of two 3-morphisms induced on composites is induced by the composites of
the 3-morphisms that induce them. -/
theorem IsInducedTransformation.comp {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'} {α' : F' ⟶ F''}
    {β' : G' ⟶ G''} {γ' : H' ⟶ H''} (h : IsInducedTransformation c c' e e' α β γ)
    (h' : IsInducedTransformation c c' e' e'' α' β' γ') :
    IsInducedTransformation c c' e e'' (α ≫ α') (β ≫ β') (γ ≫ γ') := by
  refine ⟨h.1, h'.2.1, fun m n => ?_⟩
  have h1 := h.2.2 m n
  have h2 := h'.2.2 m n
  have h3 := (c'.functor.functor.map (α'.1.app m)).naturality (β.1.app n)
  have hα : (α ≫ α').1.app m = α.1.app m ≫ α'.1.app m := rfl
  have hβ : (β ≫ β').1.app n = β.1.app n ≫ β'.1.app n := rfl
  have hγ : (γ ≫ γ').1.app ((c.functor.functor.obj m).obj n) =
      γ.1.app ((c.functor.functor.obj m).obj n) ≫
        γ'.1.app ((c.functor.functor.obj m).obj n) := rfl
  rw [hα, hβ, hγ]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [h2, reassoc_of% h1, reassoc_of% h3]

/-- A 3-morphism induced on composites by two invertible 3-morphisms is invertible. -/
theorem IsInducedTransformation.isIso {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : IsInducedTransformation c c' e e' α β γ) (hα : IsIso α) (hβ : IsIso β) : IsIso γ := by
  refine BimoduleFunctor.isIso_of_isIso_val γ ?_
  refine IsRelativeDeligneProduct.isIso_of_isIso_app c.isRelativeDeligneProduct
    c'.isRelativeDeligneProduct.abelian H.isRightExactLinear H'.isRightExactLinear γ.1 ?_
  intro m n
  have h1 : IsIso (α.1.app m) := BimoduleFunctor.isIso_val_app α hα m
  have h2 : IsIso (β.1.app n) := BimoduleFunctor.isIso_val_app β hβ n
  have h3 : γ.1.app ((c.functor.functor.obj m).obj n) =
      (e m n).hom ≫ ((c'.functor.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
        (c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)) ≫ (e' m n).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, h.2.2 m n]
  rw [h3]
  infer_instance

/-- The 3-morphism induced on composites by two 3-morphisms, through given isomorphisms, is
unique: a 3-morphism out of a composite is determined by its components at the objects
`m ⊠ n`. -/
theorem IsInducedTransformation.unique {α : F ⟶ F'} {β : G ⟶ G'} {γ γ' : H ⟶ H'}
    (h : IsInducedTransformation c c' e e' α β γ)
    (h' : IsInducedTransformation c c' e e' α β γ') : γ = γ' := by
  refine BimoduleFunctor.hom_ext ?_
  refine IsRelativeDeligneProduct.natTrans_ext c.isRelativeDeligneProduct
    c'.isRelativeDeligneProduct.abelian H.isRightExactLinear H'.isRightExactLinear ?_
  intro m n
  rw [← cancel_mono (e' m n).hom, h.2.2 m n, h'.2.2 m n]

/-- Through identity isomorphisms, the only 3-morphism of the identity 2-morphism of a
composite that is induced by the identity 3-morphisms of the identity 2-morphisms of the
two factors is the identity 3-morphism. -/
theorem isInducedTransformation_refl_iff (c : FinBimodCat.Composite M N P) (γ : 𝟙 P ⟶ 𝟙 P) :
    IsInducedTransformation c c (fun _ _ => Iso.refl _ : IsoFamily c c (𝟙 M) (𝟙 N) (𝟙 P))
        (fun _ _ => Iso.refl _ : IsoFamily c c (𝟙 M) (𝟙 N) (𝟙 P)) (𝟙 (𝟙 M)) (𝟙 (𝟙 N)) γ ↔
      γ = 𝟙 (𝟙 P) :=
  ⟨fun h => h.unique (isInducedTransformation_id c.isInducedIso_id), fun h =>
    h ▸ isInducedTransformation_id c.isInducedIso_id⟩

/-- The unit law of composition along an object, for 3-morphisms: on the unit composites
given by the left actions, a 3-morphism `β : G ⟶ G'` is induced by the identity 3-morphism
of the identity 2-morphism of the identity 1-morphism of `A` and by `β` itself, through the
left lineators `G (a ⊙ₗ m) ≅ a ⊙ₗ G m` of `G` and of `G'`. -/
theorem isInducedTransformation_leftUnit {M M' : FinBimodCat k A B} {G G' : M ⟶ M'}
    (β : G ⟶ G') :
    IsInducedTransformation (FinBimodCat.Composite.leftUnit M)
      (FinBimodCat.Composite.leftUnit M')
      (fun (a : A.carrier) (m : M.carrier) =>
        (Functor.LeftLinear.μₗIso G.toFunctor a m).symm)
      (fun (a : A.carrier) (m : M.carrier) =>
        (Functor.LeftLinear.μₗIso G'.toFunctor a m).symm)
      (𝟙 (𝟙 (FinBimodCat.regular A))) β β := by
  refine ⟨isInducedFunctorIso_ofLeftAction M.leftAction_bilinear M'.leftAction_bilinear G,
    isInducedFunctorIso_ofLeftAction M.leftAction_bilinear M'.leftAction_bilinear G', ?_⟩
  intro (a : A.carrier) (m : M.carrier)
  change β.1.app (a ⊙ₗ m) ≫ δₗ G'.toFunctor a m =
    δₗ G.toFunctor a m ≫ 𝟙 _ ⊵ₗ G.toFunctor.obj m ≫ a ⊴ₗ β.1.app m
  have h1 := β.2.1 a m
  simp only [MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  exact h1.symm

/-- The zero 3-morphism of the identity 2-morphism of a composite `P` of two 1-morphisms is
not induced by the identity 3-morphisms of their identity 2-morphisms, through any
isomorphisms, unless every object of `P` is zero: a 3-morphism induced by identities is
invertible. -/
theorem not_isInducedTransformation_zeroHom (c : FinBimodCat.Composite M N P) {p : P.carrier}
    (hp : ¬ IsZero p) :
    ¬ ∃ e e' : IsoFamily c c (𝟙 M) (𝟙 N) (𝟙 P), IsInducedTransformation c c e e' (𝟙 (𝟙 M))
      (𝟙 (𝟙 N)) (FinBimodCat.zeroHom (𝟙 P) (𝟙 P)) := by
  rintro ⟨e, e', h⟩
  have hγ := h.isIso inferInstance inferInstance
  have h0 : IsIso (0 : p ⟶ p) := BimoduleFunctor.isIso_val_app _ hγ p
  exact hp ((IsZero.iff_id_eq_zero p).2 (by
    rw [← IsIso.hom_inv_id (0 : p ⟶ p), zero_comp]))

section Diagram

variable {J : Type*} [Category J] {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
  {Φ₃ : J ⥤ (P ⟶ P')}

/-- In a diagram induced on composites every 2-morphism is induced by the 2-morphisms of
the two diagrams that induce it. -/
theorem IsInducedDiagram.isInduced (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) (j : J) :
    c.IsInduced c' (Φ₁.obj j) (Φ₂.obj j) (Φ₃.obj j) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e j, (he (𝟙 j)).1⟩

/-- In a diagram induced on composites every 3-morphism is induced by the 3-morphisms of
the two diagrams that induce it, through some isomorphisms: it satisfies the hypothesis of
the closure law of a sub-3-category for composition of 3-morphisms along objects. -/
theorem IsInducedDiagram.exists_isInducedTransformation (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃)
    {i j : J} (s : i ⟶ j) :
    ∃ e e', IsInducedTransformation c c' e e' (Φ₁.map s) (Φ₂.map s) (Φ₃.map s) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e i, e j, he s⟩

/-- In a diagram induced on composites, a 3-morphism induced by two invertible 3-morphisms
is invertible. -/
theorem IsInducedDiagram.isIso_map (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) {i j : J} (s : i ⟶ j)
    (h₁ : IsIso (Φ₁.map s)) (h₂ : IsIso (Φ₂.map s)) : IsIso (Φ₃.map s) := by
  obtain ⟨e, he⟩ := h
  exact (he s).isIso h₁ h₂

/-- One family of isomorphisms serves a whole diagram, so a diagram induced on composites
is determined on morphisms by the two diagrams that induce it: an endomorphism of an object
of `J` that both of them send to an identity 3-morphism is sent to an identity
3-morphism. -/
theorem IsInducedDiagram.map_eq_id (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) {j : J} (s : j ⟶ j)
    (h₁ : Φ₁.map s = 𝟙 (Φ₁.obj j)) (h₂ : Φ₂.map s = 𝟙 (Φ₂.obj j)) :
    Φ₃.map s = 𝟙 (Φ₃.obj j) := by
  obtain ⟨e, he⟩ := h
  have h1 := he s
  rw [h₁, h₂] at h1
  exact h1.unique (isInducedTransformation_id h1.1)

/-- Two parallel morphisms of `J` that the two inducing diagrams do not distinguish are
not distinguished by the induced diagram. -/
theorem IsInducedDiagram.map_eq (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) {i j : J} (s s' : i ⟶ j)
    (h₁ : Φ₁.map s = Φ₁.map s') (h₂ : Φ₂.map s = Φ₂.map s') : Φ₃.map s = Φ₃.map s' := by
  obtain ⟨e, he⟩ := h
  have h1 := he s
  rw [h₁, h₂] at h1
  exact h1.unique (he s')

/-- A diagram induced on composites restricts along a functor to a diagram induced on
composites. -/
theorem IsInducedDiagram.comp (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) {J' : Type*} [Category J']
    (K : J' ⥤ J) : IsInducedDiagram c c' (K ⋙ Φ₁) (K ⋙ Φ₂) (K ⋙ Φ₃) := by
  obtain ⟨e, he⟩ := h
  exact ⟨fun j => e (K.obj j), fun s => he (K.map s)⟩

/-- On constant diagrams the relation is the relation on 2-morphisms: over a nonempty
category `J`, the constant diagram at `H` is induced on composites by the constant diagrams
at `F` and at `G` exactly when the 2-morphism `H` is induced by `F` and `G`. -/
theorem isInducedDiagram_const_iff [Nonempty J] (c : FinBimodCat.Composite M N P)
    (c' : FinBimodCat.Composite M' N' P') (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P') :
    IsInducedDiagram c c' ((Functor.const J).obj F) ((Functor.const J).obj G)
        ((Functor.const J).obj H) ↔
      c.IsInduced c' F G H := by
  constructor
  · intro h
    exact h.isInduced (Classical.arbitrary J)
  · rintro ⟨e, he⟩
    exact ⟨fun _ => e, fun _ => isInducedTransformation_id he⟩

/-- On diagrams with one arrow the relation is the relation on 3-morphisms: the arrow `γ`
is induced on composites by the arrows `α` and `β` exactly when the 3-morphism `γ` is
induced by `α` and `β` through some isomorphisms, which is the hypothesis of the closure
law of a sub-3-category for composition of 3-morphisms along objects. -/
theorem isInducedDiagram_mk₁_iff (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') :
    IsInducedDiagram c c' (ComposableArrows.mk₁ α) (ComposableArrows.mk₁ β)
        (ComposableArrows.mk₁ γ) ↔
      ∃ e e', IsInducedTransformation c c' e e' α β γ := by
  constructor
  · intro h
    exact h.exists_isInducedTransformation (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  · rintro ⟨e, e', h⟩
    refine ⟨fun j => match j with
      | ⟨0, _⟩ => e
      | ⟨1, _⟩ => e', ?_⟩
    intro i j s
    match i, j, s with
    | ⟨0, _⟩, ⟨0, _⟩, s =>
      have hs : s = 𝟙 _ := Subsingleton.elim _ _
      subst hs
      exact isInducedTransformation_id h.1
    | ⟨0, _⟩, ⟨1, _⟩, s => exact h
    | ⟨1, _⟩, ⟨1, _⟩, s =>
      have hs : s = 𝟙 _ := Subsingleton.elim _ _
      subst hs
      exact isInducedTransformation_id h.2.1
    | ⟨1, _⟩, ⟨0, _⟩, s => exact absurd (leOfHom s) (Nat.not_succ_le_zero 0)

/-- The unit law of composition along an object, for diagrams: on the unit composites given
by the left actions, the identity diagram of the 2-morphisms `M ⟶ M'` and of the
3-morphisms between them is induced by the constant diagram at the identity 2-morphism of
the identity 1-morphism of `A` and by itself, through the left lineators. -/
theorem isInducedDiagram_leftUnit (M M' : FinBimodCat k A B) :
    IsInducedDiagram (FinBimodCat.Composite.leftUnit M) (FinBimodCat.Composite.leftUnit M')
      ((Functor.const (M ⟶ M')).obj (𝟙 (FinBimodCat.regular A))) (𝟭 (M ⟶ M')) (𝟭 (M ⟶ M')) :=
  ⟨fun (G : M ⟶ M') (a : A.carrier) (m : M.carrier) =>
      (Functor.LeftLinear.μₗIso G.toFunctor a m).symm,
    fun β => isInducedTransformation_leftUnit β⟩

/-- A diagram that is not induced on composites: a diagram with an endomorphism that is
sent to identity 3-morphisms by the two inducing diagrams and to a 3-morphism that is not
invertible. -/
theorem not_isInducedDiagram_of_not_isIso {j : J} (s : j ⟶ j) (h₁ : Φ₁.map s = 𝟙 (Φ₁.obj j))
    (h₂ : Φ₂.map s = 𝟙 (Φ₂.obj j)) (h₃ : ¬ IsIso (Φ₃.map s)) :
    ¬ IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ := fun h =>
  h₃ (h.map_eq_id s h₁ h₂ ▸ inferInstance)

end Diagram

end Induced

section InducedExistence

variable {A B C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}
  {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'}
  {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'} {e : IsoFamily c c' F G H}
  {e' : IsoFamily c c' F' G' H'}

/-- Composition of 3-morphisms along an object exists and is unique: through isomorphisms
`e` and `e'` that exhibit `H` as induced by `F` and `G` and `H'` as induced by `F'` and
`G'`, every two 3-morphisms `α : F ⟶ F'` and `β : G ⟶ G'` induce exactly one 3-morphism
`H ⟶ H'`. -/
theorem existsUnique_isInducedTransformation (he : c.IsInducedIso c' F G H e)
    (he' : c.IsInducedIso c' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃! γ : H ⟶ H', IsInducedTransformation c c' e e' α β γ := by
  obtain ⟨γ, hγ⟩ := he.exists_hom he' α β
  exact ⟨γ, ⟨he, he', hγ⟩, fun γ' hγ' => hγ'.unique ⟨he, he', hγ⟩⟩

variable {J : Type*} [Category J] {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}

/-- The diagram induced on composites by two diagrams is unique up to isomorphism of
diagrams: two diagrams induced by the same pair are naturally isomorphic, by the 3-morphisms
that the identity 3-morphisms induce through the two families of isomorphisms. -/
theorem IsInducedDiagram.nonempty_iso {Φ₃ Φ₃' : J ⥤ (P ⟶ P')}
    (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) (h' : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃') :
    Nonempty (Φ₃ ≅ Φ₃') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  have hθ : ∀ j : J, ∃ θ : Φ₃.obj j ⟶ Φ₃'.obj j,
      IsInducedTransformation c c' (e j) (e' j) (𝟙 (Φ₁.obj j)) (𝟙 (Φ₂.obj j)) θ := fun j =>
    (existsUnique_isInducedTransformation (he (𝟙 j)).1 (he' (𝟙 j)).1 (𝟙 _) (𝟙 _)).exists
  choose θ hθ using hθ
  have hiso : ∀ j : J, IsIso (θ j) := fun j => (hθ j).isIso inferInstance inferInstance
  refine ⟨NatIso.ofComponents (fun j => asIso (θ j)) fun {i j} s => ?_⟩
  have h1 := (he s).comp (hθ j)
  have h2 := (hθ i).comp (he' s)
  rw [Category.comp_id, Category.comp_id] at h1
  rw [Category.id_comp, Category.id_comp] at h2
  exact h1.unique h2

end InducedExistence

section DiagramExistence

variable {A B C : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- Composition along an object exists for diagrams of 2-morphisms and of 3-morphisms of
any shape: for presentations `c` and `c'` of two composites, every two diagrams
`Φ₁ : J ⥤ (M ⟶ M')` and `Φ₂ : J ⥤ (N ⟶ N')` induce a diagram `J ⥤ (P ⟶ P')`. Its 2-morphisms
are induced 2-morphisms, which exist by the universal property of `c`; its 3-morphisms are
the induced 3-morphisms, and they compose as in `J` because induced 3-morphisms are
unique. -/
theorem exists_isInducedDiagram (c : FinBimodCat.Composite M N P)
    (c' : FinBimodCat.Composite M' N' P') {J : Type*} [Category J] (Φ₁ : J ⥤ (M ⟶ M'))
    (Φ₂ : J ⥤ (N ⟶ N')) : ∃ Φ₃ : J ⥤ (P ⟶ P'), IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ := by
  have hH : ∀ j : J, ∃ H : P ⟶ P', c.IsInduced c' (Φ₁.obj j) (Φ₂.obj j) H := fun j =>
    c.isRelativeDeligneProduct.exists_isInducedFunctor P'.isFiniteAbelian.abelian
      c.isBimoduleBalanced c'.isBimoduleBalanced (fun a => P.leftAction_bilinear.1 a)
      (fun γ => P.rightAction_bilinear.1 γ) (fun a => P'.leftAction_bilinear.1 a)
      (fun γ => P'.rightAction_bilinear.1 γ) (Φ₁.obj j) (Φ₂.obj j)
  choose H hH using hH
  choose e he using hH
  have hγ : ∀ {i j : J} (s : i ⟶ j), ∃ γ : H i ⟶ H j,
      IsInducedTransformation c c' (e i) (e j) (Φ₁.map s) (Φ₂.map s) γ := fun {i j} s =>
    (existsUnique_isInducedTransformation (he i) (he j) (Φ₁.map s) (Φ₂.map s)).exists
  choose γ hγ using @hγ
  exact ⟨
    { obj := H
      map := fun s => γ s
      map_id := fun j => by
        have h1 := hγ (𝟙 j)
        rw [Φ₁.map_id, Φ₂.map_id] at h1
        exact h1.unique (isInducedTransformation_id (he j))
      map_comp := fun {i j l} s t => by
        have h1 := hγ (s ≫ t)
        rw [Φ₁.map_comp, Φ₂.map_comp] at h1
        exact h1.unique ((hγ s).comp (hγ t)) }, e, fun s => hγ s⟩

/-- Composition along an object is a functor of the two 2-morphisms, unique up to
isomorphism: for presentations `c` and `c'` of two composites there is a functor from the
category of pairs of a 2-morphism `M ⟶ M'` and a 2-morphism `N ⟶ N'` to the category of
2-morphisms `P ⟶ P'` that is induced on composites by the two projections, and any two such
functors are naturally isomorphic. -/
theorem exists_isInducedDiagram_fst_snd (c : FinBimodCat.Composite M N P)
    (c' : FinBimodCat.Composite M' N' P') :
    ∃ Φ₃ : (M ⟶ M') × (N ⟶ N') ⥤ (P ⟶ P'),
      IsInducedDiagram c c' (CategoryTheory.Prod.fst (M ⟶ M') (N ⟶ N'))
          (CategoryTheory.Prod.snd (M ⟶ M') (N ⟶ N')) Φ₃ ∧
        ∀ Φ₃' : (M ⟶ M') × (N ⟶ N') ⥤ (P ⟶ P'),
          IsInducedDiagram c c' (CategoryTheory.Prod.fst (M ⟶ M') (N ⟶ N'))
            (CategoryTheory.Prod.snd (M ⟶ M') (N ⟶ N')) Φ₃' → Nonempty (Φ₃ ≅ Φ₃') := by
  obtain ⟨Φ₃, h⟩ := exists_isInducedDiagram c c' (CategoryTheory.Prod.fst (M ⟶ M') (N ⟶ N'))
    (CategoryTheory.Prod.snd (M ⟶ M') (N ⟶ N'))
  exact ⟨Φ₃, h, fun Φ₃' h' => h.nonempty_iso h'⟩

end DiagramExistence

section Product

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A₁ B₁}
  {N N' : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
  {TB : FinTensorCat.Product B₁ B₂ B} {P P' : FinBimodCat k A B}
  {E : FinBimodCat.ExternalProduct M N TA TB P}
  {E' : FinBimodCat.ExternalProduct M' N' TA TB P'}

/-- Identity isomorphisms present the identity 2-morphism of a product of two 1-morphisms
as a product of their identity 2-morphisms. -/
theorem isProductVia_id (E : FinBimodCat.ExternalProduct M N TA TB P) :
    IsProductVia E E (𝟙 M) (𝟙 N) (𝟙 P) (fun _ _ => Iso.refl _) := by
  change IsProductVia E E (BimoduleFunctor.id k A₁.carrier B₁.carrier M.carrier)
    (BimoduleFunctor.id k A₂.carrier B₂.carrier N.carrier)
    (BimoduleFunctor.id k A.carrier B.carrier P.carrier) (fun _ _ => Iso.refl _)
  refine ⟨?_, ?_, ?_⟩
  · intro m m' n n' f g
    simp
  · intro a₁ a₂ m n
    simp
  · intro m n b₁ b₂
    simp

/-- The identity 2-morphism of a product of two 1-morphisms is a product of their identity
2-morphisms. -/
theorem isProductFunctor_id (E : FinBimodCat.ExternalProduct M N TA TB P) :
    IsProductFunctor E E (𝟙 M) (𝟙 N) (𝟙 P) :=
  ⟨_, isProductVia_id E⟩

/-- A product of two 2-morphisms is unique up to isomorphism: two 2-morphisms that are
products of the same pair have isomorphic underlying functors. -/
theorem IsProductFunctor.nonempty_iso_toFunctor {F : M ⟶ M'} {G : N ⟶ N'} {H H' : P ⟶ P'}
    (h : IsProductFunctor E E' F G H) (h' : IsProductFunctor E E' F G H') :
    Nonempty (H.toFunctor ≅ H'.toFunctor) := by
  obtain ⟨e, hnat, -, -⟩ := h
  obtain ⟨e', hnat', -, -⟩ := h'
  refine IsDeligneTensorProduct.nonempty_iso E.isDeligneTensorProduct
    E'.isDeligneTensorProduct.abelian H.isRightExactLinear H'.isRightExactLinear
    (fun m n => e m n ≪≫ (e' m n).symm) ?_
  intro m m' n n' f g
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, hnat f g, Category.assoc, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
  exact (hnat' f g).symm

/-- The zero 2-morphism of a product `P` of two 1-morphisms is not a product of their
identity 2-morphisms, unless every object of `P` is zero. -/
theorem not_isProductFunctor_zero (E : FinBimodCat.ExternalProduct M N TA TB P)
    {p : P.carrier} (hp : ¬ IsZero p) :
    ¬ IsProductFunctor E E (𝟙 M) (𝟙 N) (FinBimodCat.toZero P ≫ FinBimodCat.ofZero P) := by
  intro h
  obtain ⟨i⟩ := h.nonempty_iso_toFunctor (isProductFunctor_id E)
  exact hp ((FinBimodCat.isZero_zeroObject P).of_iso (i.app p).symm)

variable {F F' F'' : M ⟶ M'} {G G' G'' : N ⟶ N'} {H H' H'' : P ⟶ P'}
  {e : ProductComparison E E' F G H} {e' : ProductComparison E E' F' G' H'}
  {e'' : ProductComparison E E' F'' G'' H''}

/-- The isomorphisms through which a 3-morphism is a product present its source and its
target as products of the sources and of the targets. -/
theorem IsProductTransformation.isProductFunctor {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : IsProductTransformation E E' e e' α β γ) :
    IsProductFunctor E E' F G H ∧ IsProductFunctor E E' F' G' H' :=
  ⟨⟨e, h.1⟩, ⟨e', h.2.1⟩⟩

/-- The identity 3-morphism of a 2-morphism `H` is the product of the identity 3-morphisms
of `F` and `G`, through any presentation of `H` as a product of `F` and `G`, taken for the
source and for the target. -/
theorem isProductTransformation_id (he : IsProductVia E E' F G H e) :
    IsProductTransformation E E' e e (𝟙 F) (𝟙 G) (𝟙 H) :=
  ⟨he, he, fun m n => by simp⟩

/-- Products of 3-morphisms compose: the composite of the product of `α` and `β` with the
product of `α'` and `β'` is the product of `α ≫ α'` and `β ≫ β'`, through the presentations
of the first source and of the last target. -/
theorem IsProductTransformation.comp {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'} {α' : F' ⟶ F''}
    {β' : G' ⟶ G''} {γ' : H' ⟶ H''} (h : IsProductTransformation E E' e e' α β γ)
    (h' : IsProductTransformation E E' e' e'' α' β' γ') :
    IsProductTransformation E E' e e'' (α ≫ α') (β ≫ β') (γ ≫ γ') := by
  refine ⟨h.1, h'.2.1, fun m n => ?_⟩
  have hα : (α ≫ α').1.app m = α.1.app m ≫ α'.1.app m := rfl
  have hβ : (β ≫ β').1.app n = β.1.app n ≫ β'.1.app n := rfl
  have hγ : (γ ≫ γ').1.app ((E.functor.obj m).obj n) =
      γ.1.app ((E.functor.obj m).obj n) ≫ γ'.1.app ((E.functor.obj m).obj n) := rfl
  rw [hα, hβ, hγ, Category.assoc, h'.2.2 m n, ← Category.assoc, h.2.2 m n, Category.assoc]
  congr 1
  exact curry_map_comp E'.functor (α.1.app m) (α'.1.app m) (β.1.app n) (β'.1.app n)

/-- A product of two invertible 3-morphisms is invertible. -/
theorem IsProductTransformation.isIso {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : IsProductTransformation E E' e e' α β γ) (hα : IsIso α) (hβ : IsIso β) :
    IsIso γ := by
  obtain ⟨-, -, hγ⟩ := h
  refine BimoduleFunctor.isIso_of_isIso_val γ ?_
  refine IsDeligneTensorProduct.isIso_of_isIso_app E.isDeligneTensorProduct
    E'.isDeligneTensorProduct.abelian H.isRightExactLinear H'.isRightExactLinear γ.1 ?_
  intro m n
  have h1 : IsIso (α.1.app m) := BimoduleFunctor.isIso_val_app α hα m
  have h2 : IsIso (β.1.app n) := BimoduleFunctor.isIso_val_app β hβ n
  have h3 : γ.1.app ((E.functor.obj m).obj n) =
      (e m n).hom ≫ ((E'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
        (E'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)) ≫ (e' m n).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, hγ m n]
  rw [h3]
  infer_instance

/-- The zero 3-morphism of the identity 2-morphism of a product `P` of two 1-morphisms is
not a product of their identity 3-morphisms, through whatever presentations, unless every
object of `P` is zero: a product of identity 3-morphisms is invertible. -/
theorem not_isProductTransformation_zeroHom (E : FinBimodCat.ExternalProduct M N TA TB P)
    {p : P.carrier} (hp : ¬ IsZero p) (e e' : ProductComparison E E (𝟙 M) (𝟙 N) (𝟙 P)) :
    ¬ IsProductTransformation E E e e' (𝟙 (𝟙 M)) (𝟙 (𝟙 N))
      (FinBimodCat.zeroHom (𝟙 P) (𝟙 P)) := by
  intro h
  have hγ := h.isIso inferInstance inferInstance
  have h0 := BimoduleFunctor.isIso_val_app _ hγ p
  rw [FinBimodCat.zeroHom_val_app] at h0
  change IsIso (0 : p ⟶ p) at h0
  exact hp ((IsZero.iff_id_eq_zero p).2 (by
    rw [← IsIso.hom_inv_id (0 : p ⟶ p), zero_comp]))

/-- A 3-morphism between 2-morphisms out of a product of two 1-morphisms is determined by
its components at the objects `m ⊠ n`. -/
theorem hom_ext_of_app_product (E : FinBimodCat.ExternalProduct M N TA TB P) {H H' : P ⟶ P'}
    {γ γ' : H ⟶ H'}
    (h : ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((E.functor.obj m).obj n) = γ'.1.app ((E.functor.obj m).obj n)) : γ = γ' :=
  Subtype.ext (IsDeligneTensorProduct.natTrans_ext E.isDeligneTensorProduct
    P'.isFiniteAbelian.abelian H.isRightExactLinear H'.isRightExactLinear h)

/-- Through given presentations of the source and of the target as products, two
3-morphisms have at most one product. -/
theorem IsProductTransformation.unique {α : F ⟶ F'} {β : G ⟶ G'} {γ γ' : H ⟶ H'}
    (h : IsProductTransformation E E' e e' α β γ)
    (h' : IsProductTransformation E E' e e' α β γ') : γ = γ' :=
  hom_ext_of_app_product E fun m n => by
    rw [← cancel_mono (e' m n).hom, h.2.2 m n, h'.2.2 m n]

/-- Through presentations `e` of `H` as a product of `F` and `G` and `e'` of `H'` as a
product of `F'` and `G'`, every two 3-morphisms `α : F ⟶ F'` and `β : G ⟶ G'` have a product
`H ⟶ H'`. The natural transformation with the components `α m ⊠ β n` at the objects `m ⊠ n`
exists by the universal property of the Deligne tensor product; it commutes with the
lineators of both actions because it does so at the objects `(a₁ ⊠ a₂) ⊙ (m ⊠ n)`, where
`α` and `β` commute with the lineators. -/
theorem IsProductVia.exists_isProductTransformation (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E E' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H ⟶ H', IsProductTransformation E E' e e' α β γ := by
  obtain ⟨hn, hl, hr⟩ := he
  obtain ⟨hn', hl', hr'⟩ := he'
  obtain ⟨γ₀, hγ₀⟩ := E.isDeligneTensorProduct.exists_natTrans_app P'.isFiniteAbelian.abelian
    H.isRightExactLinear H'.isRightExactLinear
    (fun m n => (e m n).hom ≫
      ((E'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
        (E'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)) ≫ (e' m n).inv) (by
      intro m m' n n' f g
      have h₁ := hn f g
      have h₂ : (e' m n).inv ≫ H'.toFunctor.map
            ((E.functor.map f).app n ≫ (E.functor.obj m').map g) =
          ((E'.functor.map (F'.toFunctor.map f)).app (G'.toFunctor.obj n) ≫
            (E'.functor.obj (F'.toFunctor.obj m')).map (G'.toFunctor.map g)) ≫
              (e' m' n').inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hn' f g
      have h₃ := curry_map_square E'.functor (α.1.naturality f) (β.1.naturality g)
      simp only [Category.assoc]
      rw [h₂, reassoc_of% h₁]
      congr 1
      simp only [← Category.assoc]
      congr 1
      simp only [Category.assoc]
      simp only [Category.assoc] at h₃
      exact h₃)
  have hleft := δₗ_comp_actionHomRight_eq_of_generators
    (T := Functor.curry.obj TA.functor) TA.isDeligneTensorProduct E.isDeligneTensorProduct
    P'.isFiniteAbelian.abelian P.leftAction_bilinear P'.leftAction_bilinear
    H.isRightExactLinear H'.isRightExactLinear γ₀ (by
      intro a₁ a₂ m n
      change δₗ H.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) ≫
          (TA.functor.obj (a₁, a₂) ⊴ₗ γ₀.app ((E.functor.obj m).obj n)) =
        γ₀.app (TA.functor.obj (a₁, a₂) ⊙ₗ (E.functor.obj m).obj n) ≫
          δₗ H'.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n)
      have h₁ := hl a₁ a₂ m n
      have h₂ := hl' a₁ a₂ m n
      have hnat := γ₀.naturality (E.leftIso a₁ a₂ m n).hom
      have hsq := curry_map_square E'.functor (α.2.1 a₁ m) (β.2.1 a₂ n)
      have hL : (E'.functor.map (a₁ ⊴ₗ α.1.app m)).app (a₂ ⊙ₗ G.toFunctor.obj n) ≫
          (E'.functor.obj (a₁ ⊙ₗ F'.toFunctor.obj m)).map (a₂ ⊴ₗ β.1.app n) ≫
            (E'.leftIso a₁ a₂ (F'.toFunctor.obj m) (G'.toFunctor.obj n)).hom =
          (E'.leftIso a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n)).hom ≫
            (TA.functor.obj (a₁, a₂) ⊴ₗ
              ((E'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
                (E'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n))) := by
        have h0 := E'.leftIso_naturality (𝟙 a₁) (𝟙 a₂) (α.1.app m) (β.1.app n)
        have h00 : TA.functor.map (Prod.mkHom (𝟙 a₁) (𝟙 a₂)) = 𝟙 (TA.functor.obj (a₁, a₂)) :=
          TA.functor.map_id (a₁, a₂)
        rw [h00, MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHom,
          MonoidalLeftAction.id_actionHom] at h0
        exact h0
      simp only [Category.assoc] at hsq
      rw [← cancel_epi (H.toFunctor.map (E.leftIso a₁ a₂ m n).hom),
        ← Category.assoc _ (γ₀.app _), hnat, hγ₀, hγ₀,
        MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp]
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (_ ⊴ₗ (e m n).hom), h₁]
      rw [← cancel_mono (TA.functor.obj (a₁, a₂) ⊴ₗ (e' m n).hom)]
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id, h₂, Iso.inv_hom_id_assoc]
      rw [← hL, reassoc_of% hsq])
  have hright := δᵣ_comp_actionHomLeft_eq_of_generators
    (T := Functor.curry.obj TB.functor) TB.isDeligneTensorProduct E.isDeligneTensorProduct
    P'.isFiniteAbelian.abelian P.rightAction_bilinear P'.rightAction_bilinear
    H.isRightExactLinear H'.isRightExactLinear γ₀ (by
      intro m n b₁ b₂
      change δᵣ H.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) ≫
          (γ₀.app ((E.functor.obj m).obj n) ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        γ₀.app ((E.functor.obj m).obj n ⊙ᵣ TB.functor.obj (b₁, b₂)) ≫
          δᵣ H'.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂))
      have h₁ := hr m n b₁ b₂
      have h₂ := hr' m n b₁ b₂
      have hnat := γ₀.naturality (E.rightIso m n b₁ b₂).hom
      have hsq := curry_map_square E'.functor (α.2.2 m b₁) (β.2.2 n b₂)
      have hR : (E'.functor.map (α.1.app m ⊵ᵣ b₁)).app (G.toFunctor.obj n ⊙ᵣ b₂) ≫
          (E'.functor.obj (F'.toFunctor.obj m ⊙ᵣ b₁)).map (β.1.app n ⊵ᵣ b₂) ≫
            (E'.rightIso (F'.toFunctor.obj m) (G'.toFunctor.obj n) b₁ b₂).hom =
          (E'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂).hom ≫
            (((E'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
                (E'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)) ⊵ᵣ
              TB.functor.obj (b₁, b₂)) := by
        have h0 := E'.rightIso_naturality (α.1.app m) (β.1.app n) (𝟙 b₁) (𝟙 b₂)
        have h00 : TB.functor.map (Prod.mkHom (𝟙 b₁) (𝟙 b₂)) = 𝟙 (TB.functor.obj (b₁, b₂)) :=
          TB.functor.map_id (b₁, b₂)
        rw [h00, MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id,
          MonoidalRightAction.actionHom_id] at h0
        exact h0
      simp only [Category.assoc] at hsq
      rw [← cancel_epi (H.toFunctor.map (E.rightIso m n b₁ b₂).hom),
        ← Category.assoc _ (γ₀.app _), hnat, hγ₀, hγ₀,
        MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft]
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ ((e m n).hom ⊵ᵣ _), h₁]
      rw [← cancel_mono ((e' m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂))]
      simp only [Category.assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft, Category.comp_id, h₂, Iso.inv_hom_id_assoc]
      rw [← hR, reassoc_of% hsq])
  refine ⟨⟨γ₀, ⟨hleft, hright⟩⟩, ⟨hn, hl, hr⟩, ⟨hn', hl', hr'⟩, fun m n => ?_⟩
  change γ₀.app ((E.functor.obj m).obj n) ≫ (e' m n).hom = _
  rw [hγ₀ m n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Through given presentations of the source and of the target as products, two
3-morphisms have exactly one product. -/
theorem IsProductVia.existsUnique_isProductTransformation (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E E' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃! γ : H ⟶ H', IsProductTransformation E E' e e' α β γ := by
  obtain ⟨γ, hγ⟩ := he.exists_isProductTransformation he' α β
  exact ⟨γ, hγ, fun γ' hγ' => hγ'.unique hγ⟩

/-- Two presentations of 2-morphisms `H` and `H'` as products of the same pair are compared
by an isomorphism of 2-morphisms `H ≅ H'` with the components
`H (m ⊠ n) ≅ F m ⊠ G n ≅ H' (m ⊠ n)` at the objects `m ⊠ n`: the product of the identity
3-morphisms through the two presentations. -/
theorem IsProductVia.exists_iso {H' : P ⟶ P'} {e' : ProductComparison E E' F G H'}
    (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F G H' e') :
    ∃ φ : H ≅ H', ∀ (m : M.carrier) (n : N.carrier),
      φ.hom.1.app ((E.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv := by
  obtain ⟨γ, hγ⟩ := he.exists_isProductTransformation he' (𝟙 F) (𝟙 G)
  have := hγ.isIso inferInstance inferInstance
  refine ⟨asIso γ, fun m n => ?_⟩
  have h := hγ.2.2 m n
  rw [Iso.eq_comp_inv]
  simpa using h

/-- The dependence on the presentations: two products `γ` and `γ'` of the same pair of
3-morphisms, through whatever presentations of their common source and of their common
target, satisfy `γ' = φ ≫ γ ≫ ψ` for invertible 3-morphisms `φ` of the source and `ψ` of
the target. -/
theorem IsProductTransformation.exists_iso_comp {α : F ⟶ F'} {β : G ⟶ G'} {γ γ' : H ⟶ H'}
    {e₁ e₂ : ProductComparison E E' F G H} {e₁' e₂' : ProductComparison E E' F' G' H'}
    (h : IsProductTransformation E E' e₁ e₁' α β γ)
    (h' : IsProductTransformation E E' e₂ e₂' α β γ') :
    ∃ (φ : H ≅ H) (ψ : H' ≅ H'), γ' = φ.hom ≫ γ ≫ ψ.hom := by
  obtain ⟨he₁, he₁', hγ⟩ := h
  obtain ⟨he₂, he₂', hγ'⟩ := h'
  obtain ⟨φ, hφ⟩ := he₂.exists_iso he₁
  obtain ⟨ψ, hψ⟩ := he₁'.exists_iso he₂'
  refine ⟨φ, ψ, hom_ext_of_app_product E fun m n => ?_⟩
  change γ'.1.app _ = φ.hom.1.app _ ≫ γ.1.app _ ≫ ψ.hom.1.app _
  rw [hφ, hψ]
  simp only [Category.assoc]
  rw [← Category.assoc (γ.1.app _), hγ m n, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]
  have h₂ := hγ' m n
  rw [← Iso.eq_comp_inv] at h₂
  rw [h₂]
  simp only [Category.assoc]

/-- Scalars multiply under the product of 3-morphisms: through a presentation of `H` as a
product of `F` and `G`, taken for the source and for the target, the scalar 3-morphism
`(a * b) • 𝟙` of `H` is the product of the scalar 3-morphisms `a • 𝟙` of `F` and `b • 𝟙` of
`G`. -/
theorem IsProductVia.isProductTransformation_smulHom (he : IsProductVia E E' F G H e)
    (a b : k) :
    IsProductTransformation E E' e e (FinBimodCat.smulHom a F) (FinBimodCat.smulHom b G)
      (FinBimodCat.smulHom (a * b) H) := by
  refine ⟨he, he, fun m n => ?_⟩
  have h1 := (E'.isDeligneTensorProduct.isRightExactBilinear.2 (G.toFunctor.obj n)).2.1
  have h2 := (E'.isDeligneTensorProduct.isRightExactBilinear.1 (F.toFunctor.obj m)).2.1
  have e1 : (E'.functor.map (a • 𝟙 (F.toFunctor.obj m))).app (G.toFunctor.obj n) =
      a • 𝟙 ((E'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)) := by
    have := h1.map_smul (𝟙 (F.toFunctor.obj m)) a
    rw [CategoryTheory.Functor.map_id] at this
    exact this
  have e2 : (E'.functor.obj (F.toFunctor.obj m)).map (b • 𝟙 (G.toFunctor.obj n)) =
      b • 𝟙 ((E'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)) := by
    rw [h2.map_smul, CategoryTheory.Functor.map_id]
  rw [FinBimodCat.smulHom_val_app, FinBimodCat.smulHom_val_app, FinBimodCat.smulHom_val_app,
    e1, e2, Linear.smul_comp, Category.id_comp, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Linear.comp_smul, Category.comp_id, mul_smul]

/-- The value of the product on scalars: through a presentation of `H` as a product of `F`
and `G`, taken for the source and for the target, the scalar 3-morphism `c • 𝟙` of `H` is
the product of the scalar 3-morphisms `a • 𝟙` of `F` and `b • 𝟙` of `G` exactly when
`c = a * b`, as soon as `H` has a value that is not zero. -/
theorem IsProductVia.isProductTransformation_smulHom_iff (he : IsProductVia E E' F G H e)
    (a b c : k) {p : P.carrier} (hp : ¬ IsZero (H.toFunctor.obj p)) :
    IsProductTransformation E E' e e (FinBimodCat.smulHom a F) (FinBimodCat.smulHom b G)
        (FinBimodCat.smulHom c H) ↔ c = a * b := by
  constructor
  · intro h
    have h₁ := congrArg (fun t : H ⟶ H => t.1.app p)
      (h.unique (he.isProductTransformation_smulHom a b))
    simp only [FinBimodCat.smulHom_val_app] at h₁
    by_contra hc
    have h₂ : (c - a * b) • 𝟙 (H.toFunctor.obj p) = 0 := by rw [sub_smul, h₁, sub_self]
    have h₃ : 𝟙 (H.toFunctor.obj p) = 0 := by
      have := congrArg (fun t => (c - a * b)⁻¹ • t) h₂
      simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hc)] using this
    exact hp ((IsZero.iff_id_eq_zero _).2 h₃)
  · rintro rfl
    exact he.isProductTransformation_smulHom a b

/-- The product of a zero 3-morphism with any 3-morphism is zero, through whatever
presentations. -/
theorem IsProductTransformation.eq_zeroHom_of_left {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : IsProductTransformation E E' e e' α β γ) (hα : ∀ m : M.carrier, α.1.app m = 0) :
    γ = FinBimodCat.zeroHom H H' := by
  obtain ⟨-, -, hγ⟩ := h
  refine hom_ext_of_app_product E fun m n => ?_
  have h1 := (E'.isDeligneTensorProduct.isRightExactBilinear.2 (G.toFunctor.obj n)).1
  have e1 : (E'.functor.map (0 : F.toFunctor.obj m ⟶ F'.toFunctor.obj m)).app
      (G.toFunctor.obj n) = 0 :=
    (E'.functor.flip.obj (G.toFunctor.obj n)).map_zero _ _
  rw [← cancel_mono (e' m n).hom, hγ m n, hα m, e1, Limits.zero_comp, Limits.comp_zero]
  exact (Limits.zero_comp).symm

end Product

open MonoidalCategory in
/-- The zero 3-morphism of the identity 2-morphism of the identity 1-morphism of the
category of vector spaces is not a product of identity 3-morphisms, however `Vect` is
presented as `Vect ⊠ Vect` and through whatever presentations of the identity 2-morphism as
a product of identity 2-morphisms. -/
theorem not_isProductTransformation_zeroHom_vect
    (T : FinTensorCat.Product (FinTensorCat.vect k) (FinTensorCat.vect k) (FinTensorCat.vect k))
    (E : FinBimodCat.ExternalProduct (FinBimodCat.regular (FinTensorCat.vect k))
      (FinBimodCat.regular (FinTensorCat.vect k)) T T
      (FinBimodCat.regular (FinTensorCat.vect k)))
    (e e' : ProductComparison E E (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
      (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
      (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))) :
    ¬ IsProductTransformation E E e e' (𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
      (𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
      (FinBimodCat.zeroHom (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
        (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))) :=
  not_isProductTransformation_zeroHom E (p := 𝟙_ (FinTensorCat.vect k).carrier)
    (FinBimodCat.not_isZero_tensorUnit_vect k) e e'

open MonoidalCategory in
/-- On the category of vector spaces, presented as `Vect ⊠ Vect` by the tensor product, and
through the identity presentations of the identity 2-morphism as a product of identity
2-morphisms, the scalar 3-morphism `c • 𝟙` is the product of the scalar 3-morphisms `a • 𝟙`
and `b • 𝟙` exactly when `c = a * b`; in particular the identity 3-morphism is the product
of identity 3-morphisms, and no other scalar is. -/
theorem isProductTransformation_smulHom_vect_iff (a b c : k) :
    IsProductTransformation
        (FinBimodCat.ExternalProduct.regular (FinTensorCat.vectProduct k))
        (FinBimodCat.ExternalProduct.regular (FinTensorCat.vectProduct k))
        (fun _ _ => Iso.refl _) (fun _ _ => Iso.refl _)
        (FinBimodCat.smulHom a (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
        (FinBimodCat.smulHom b (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
        (FinBimodCat.smulHom c (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))) ↔
      c = a * b :=
  (isProductVia_id _).isProductTransformation_smulHom_iff a b c
    (p := 𝟙_ (FinTensorCat.vect k).carrier) (FinBimodCat.not_isZero_tensorUnit_vect k)

open MonoidalCategory in
/-- The zero 3-morphism of the identity 2-morphism of the identity 1-morphism of the
category of vector spaces is not induced by identity 3-morphisms, with respect to the unit
composite of that 1-morphism with itself, through any isomorphisms. -/
theorem not_isInducedTransformation_zeroHom_vect :
    ¬ ∃ e e' : IsoFamily
        (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect k)))
        (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect k)))
        (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
        (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
        (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))),
      IsInducedTransformation
        (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect k)))
        (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect k))) e e'
        (𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
        (𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
        (FinBimodCat.zeroHom (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
          (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))) :=
  not_isInducedTransformation_zeroHom _ (p := 𝟙_ (FinTensorCat.vect k).carrier)
    (FinBimodCat.not_isZero_tensorUnit_vect k)

/-- A diagram that is not induced on composites: with respect to the unit composite of the
identity 1-morphism of the category of vector spaces with itself, the diagram with one
arrow, the zero 3-morphism of the identity 2-morphism, is not induced by the diagrams with
one arrow, the identity 3-morphism of the identity 2-morphism. -/
theorem not_isInducedDiagram_mk₁_zeroHom_vect :
    ¬ IsInducedDiagram
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect k)))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect k)))
      (ComposableArrows.mk₁ (𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))))
      (ComposableArrows.mk₁ (𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))))
      (ComposableArrows.mk₁ (FinBimodCat.zeroHom (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
        (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))) := fun h =>
  not_isInducedTransformation_zeroHom_vect ((isInducedDiagram_mk₁_iff _ _ _).1 h)

/-- A diagram that is not induced on composites: with respect to the unit composite of the
identity 1-morphism of the category of vector spaces with itself, the constant diagram at
the zero 2-morphism, of whatever nonempty shape, is not induced by the constant diagrams at
the identity 2-morphism. -/
theorem not_isInducedDiagram_const_zero_vect (J : Type*) [Category J] [Nonempty J] :
    ¬ IsInducedDiagram
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect k)))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.vect k)))
      ((Functor.const J).obj (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
      ((Functor.const J).obj (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
      ((Functor.const J).obj (FinBimodCat.toZero (FinBimodCat.regular (FinTensorCat.vect k)) ≫
        FinBimodCat.ofZero (FinBimodCat.regular (FinTensorCat.vect k)))) := fun h =>
  FinBimodCat.Composite.not_isInduced_zero k ((isInducedDiagram_const_iff _ _ _ _ _).1 h)

end Relations

section Examples

variable (k : Type w) [Field k]

/-- The whole 3-category of finite tensor categories, as a sub-3-category of itself: every
object, 1-morphism, 2-morphism and 3-morphism is kept. -/
def top : SubThreeCat k where
  obj _ := True
  one _ := True
  two _ := True
  three _ := True
  obj_source _ := trivial
  obj_target _ := trivial
  one_source _ := trivial
  one_target _ := trivial
  two_source _ := trivial
  two_target _ := trivial
  one_regular _ := trivial
  two_id _ := trivial
  three_id _ := trivial
  one_composite _ _ _ := trivial
  two_comp _ _ := trivial
  two_induced _ _ _ _ _ _ _ _ := trivial
  three_comp _ _ := trivial
  three_whiskerLeft _ _ := trivial
  three_whiskerRight _ _ := trivial
  three_induced _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  obj_vect := trivial
  obj_product _ _ _ := trivial
  one_externalProduct _ _ _ := trivial
  two_externalProduct _ _ _ _ _ _ _ _ := trivial
  three_externalProduct _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  two_equivalence _ _ := ⟨trivial, trivial⟩
  three_iso _ _ := ⟨trivial, trivial⟩

/-- The sub-3-category of the 3-category of finite tensor categories with all objects, all
1-morphisms and all 2-morphisms, in which only the invertible 3-morphisms are kept. -/
def invertible : SubThreeCat k where
  obj _ := True
  one _ := True
  two _ := True
  three η := IsIso η
  obj_source _ := trivial
  obj_target _ := trivial
  one_source _ := trivial
  one_target _ := trivial
  two_source _ := trivial
  two_target _ := trivial
  one_regular _ := trivial
  two_id _ := trivial
  three_id _ := inferInstance
  one_composite _ _ _ := trivial
  two_comp _ _ := trivial
  two_induced _ _ _ _ _ _ _ _ := trivial
  three_comp hη hθ := by
    have := hη
    have := hθ
    infer_instance
  three_whiskerLeft _ hη := by
    have := hη
    infer_instance
  three_whiskerRight hη _ := by
    have := hη
    infer_instance
  three_induced c c' _ _ _ _ _ _ _ _ _ h hα hβ := by
    obtain ⟨e, e', h⟩ := h
    exact h.isIso hα hβ
  obj_vect := trivial
  obj_product _ _ _ := trivial
  one_externalProduct _ _ _ := trivial
  two_externalProduct _ _ _ _ _ _ _ _ := trivial
  three_externalProduct _ _ _ _ _ _ _ _ _ _ _ h hα hβ := by
    obtain ⟨i, i', h⟩ := h
    exact h.isIso hα hβ
  two_equivalence _ _ := ⟨trivial, trivial⟩
  three_iso _ _ := ⟨inferInstance, inferInstance⟩

/-- There is a sub-3-category with every object, 1-morphism and 2-morphism whose 3-morphisms
are exactly the invertible ones. -/
theorem exists_forall_three_iff_isIso :
    ∃ S : SubThreeCat k, (∀ C, S.obj C) ∧ (∀ (C D) (M : FinBimodCat k C D), S.one M) ∧
      (∀ (C D) (M N : FinBimodCat k C D) (f : M ⟶ N), S.two f) ∧
        ∀ (C D) (M N : FinBimodCat k C D) (f g : M ⟶ N) (η : f ⟶ g), S.three η ↔ IsIso η :=
  ⟨invertible k, fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ => Iff.rfl⟩

/-- The sub-3-category with given objects and 1-morphisms and with every 2-morphism and
every 3-morphism between them. For this the class of objects has to contain the unit object
and be closed under the Deligne tensor product, and the class of 1-morphisms, which go
between the given objects, has to contain the identity 1-morphisms and be closed under
composition, under the Deligne tensor product and under equivalence; nothing is asked of
the 2-morphisms and the 3-morphisms. The sub-3-categories of semisimple and of separable
tensor categories of the source are given in this way. -/
def ofOneMorphisms (obj : FinTensorCat.{w, w, w + 1} k → Prop)
    (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → Prop)
    (source : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}, one M → obj C)
    (target : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}, one M → obj D)
    (regular : ∀ {C : FinTensorCat.{w, w, w + 1} k}, obj C → one (FinBimodCat.regular C))
    (composite : ∀ {A B C : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A B}
      {N : FinBimodCat k B C} {P : FinBimodCat k A C},
      FinBimodCat.Composite M N P → one M → one N → one P)
    (vect : obj (FinTensorCat.vect k))
    (product : ∀ {C D E : FinTensorCat.{w, w, w + 1} k},
      FinTensorCat.Product C D E → obj C → obj D → obj E)
    (externalProduct : ∀ {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
      {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
      {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B},
      FinBimodCat.ExternalProduct M N TA TB P → one M → one N → one P)
    (equivalence : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
      Bicategory.Equivalence M N → one M → one N) : SubThreeCat k where
  obj := obj
  one := one
  two {_ _ M N} _ := one M ∧ one N
  three {_ _ M N _ _} _ := one M ∧ one N
  obj_source := source
  obj_target := target
  one_source h := h.1
  one_target h := h.2
  two_source h := h
  two_target h := h
  one_regular := regular
  two_id h := ⟨h, h⟩
  three_id h := h
  one_composite := composite
  two_comp hf hg := ⟨hf.1, hg.2⟩
  two_induced c c' _ _ _ _ hF hG := ⟨composite c hF.1 hG.1, composite c' hF.2 hG.2⟩
  three_comp hη _ := hη
  three_whiskerLeft hf hη := ⟨hf.1, hη.2⟩
  three_whiskerRight hη hh := ⟨hη.1, hh.2⟩
  three_induced c c' _ _ _ _ _ _ _ _ _ _ hα hβ :=
    ⟨composite c hα.1 hβ.1, composite c' hα.2 hβ.2⟩
  obj_vect := vect
  obj_product := product
  one_externalProduct := externalProduct
  two_externalProduct e e' _ _ _ _ hF hG :=
    ⟨externalProduct e hF.1 hG.1, externalProduct e' hF.2 hG.2⟩
  three_externalProduct e e' _ _ _ _ _ _ _ _ _ _ hα hβ :=
    ⟨externalProduct e hα.1 hβ.1, externalProduct e' hα.2 hβ.2⟩
  two_equivalence e hM := ⟨⟨hM, equivalence e hM⟩, ⟨equivalence e hM, hM⟩⟩
  three_iso _ hf := ⟨hf, hf⟩

end Examples

section Order

variable {k : Type w} [Field k]

/-- Inclusion of sub-3-categories is reflexive. -/
theorem le_refl (S : SubThreeCat k) : S ≤ S :=
  ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩

/-- Inclusion of sub-3-categories is transitive. -/
theorem le_trans {S T U : SubThreeCat k} (h : S ≤ T) (h' : T ≤ U) : S ≤ U :=
  ⟨fun C hC => h'.1 C (h.1 C hC), fun C D M hM => h'.2.1 C D M (h.2.1 C D M hM),
    fun C D M N f hf => h'.2.2.1 C D M N f (h.2.2.1 C D M N f hf),
    fun C D M N f g η hη => h'.2.2.2 C D M N f g η (h.2.2.2 C D M N f g η hη)⟩

/-- Two sub-3-categories with the same objects, 1-morphisms, 2-morphisms and 3-morphisms
are equal: inclusion is antisymmetric. -/
theorem le_antisymm {S T : SubThreeCat k} (h : S ≤ T) (h' : T ≤ S) : S = T := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  cases S
  cases T
  simp only [mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext C
    exact propext ⟨h1 C, h1' C⟩
  · funext C D M
    exact propext ⟨h2 C D M, h2' C D M⟩
  · funext C D M N f
    exact propext ⟨h3 C D M N f, h3' C D M N f⟩
  · funext C D M N f g η
    exact propext ⟨h4 C D M N f g η, h4' C D M N f g η⟩

/-- Every sub-3-category is contained in the whole 3-category. -/
theorem le_top (S : SubThreeCat k) : S ≤ top k :=
  ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ => trivial⟩

end Order

section Laws

variable {k : Type w} [Field k] (S : SubThreeCat k)

/-- Every sub-3-category contains the identity 1-morphism of the unit object. -/
theorem one_regular_vect : S.one (FinBimodCat.regular (FinTensorCat.vect k)) :=
  S.one_regular S.obj_vect

/-- Every sub-3-category contains the identity 2-morphism of the identity 1-morphism of the
unit object, and its identity 3-morphism. -/
theorem three_id_regular_vect :
    S.three (𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))) :=
  S.three_id (S.two_id (S.one_regular S.obj_vect))

/-- A sub-3-category is replete in its 1-morphisms: a 1-morphism equivalent to one of its
1-morphisms belongs to it. -/
theorem one_of_equivalence {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}
    (e : Bicategory.Equivalence M N) (hM : S.one M) : S.one N :=
  S.one_target (S.two_equivalence e hM).1

/-- A sub-3-category is replete in its 2-morphisms: a 2-morphism isomorphic to one of its
2-morphisms belongs to it. -/
theorem two_of_iso {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}
    {f g : M ⟶ N} (e : f ≅ g) (hf : S.two f) : S.two g :=
  S.two_target (S.three_iso e hf).1

/-- A sub-3-category contains the associativity constraints of composition of its
2-morphisms. -/
theorem three_associator {C D : FinTensorCat.{w, w, w + 1} k} {M N P Q : FinBimodCat k C D}
    {f : M ⟶ N} {g : N ⟶ P} {h : P ⟶ Q} (hf : S.two f) (hg : S.two g) (hh : S.two h) :
    S.three (α_ f g h).hom ∧ S.three (α_ f g h).inv :=
  S.three_iso (α_ f g h) (S.two_comp (S.two_comp hf hg) hh)

/-- A sub-3-category contains the unit constraints of composition of its 2-morphisms. -/
theorem three_leftUnitor {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}
    {f : M ⟶ N} (hf : S.two f) : S.three (λ_ f).hom ∧ S.three (λ_ f).inv :=
  S.three_iso (λ_ f) (S.two_comp (S.two_id (S.one_source hf)) hf)

/-- The 3-morphisms of a sub-3-category are closed under horizontal composition along
1-morphisms. -/
theorem three_hcomp {C D : FinTensorCat.{w, w, w + 1} k} {M N P : FinBimodCat k C D}
    {f f' : M ⟶ N} {g g' : N ⟶ P} {η : f ⟶ f'} {θ : g ⟶ g'} (hη : S.three η)
    (hθ : S.three θ) : S.three (η ▷ g ≫ f' ◁ θ) :=
  S.three_comp (S.three_whiskerRight hη (S.two_source hθ))
    (S.three_whiskerLeft (S.two_target hη) hθ)

/-- In a sub-3-category that contains the evaluation and the coevaluation of a duality of
one of its objects, every witness of the first zigzag equation of the duality lies in the
sub-3-category: the triple product, the two products of 1-morphisms, their composite and
the equivalence of the composite with the identity 1-morphism. -/
theorem zigzag_mem {C D : FinTensorCat.{w, w, w + 1} k} (d : FinTensorCat.Duality C D)
    (hC : S.obj C) (hev : S.one d.ev) (hcoev : S.one d.coev)
    {W : FinTensorCat.{w, w, w + 1} k} {T : FinTensorCat.Product C d.prod' W}
    {T' : FinTensorCat.Product d.prod C W}
    {U : FinTensorCat.Product C (FinTensorCat.vect k) C}
    {U' : FinTensorCat.Product (FinTensorCat.vect k) C C} {I : FinBimodCat k C W}
    {J : FinBimodCat k W C} {Z : FinBimodCat k C C}
    (hI : FinBimodCat.ExternalProduct (FinBimodCat.regular C) d.coev U T I)
    (hJ : FinBimodCat.ExternalProduct d.ev (FinBimodCat.regular C) T' U' J)
    (hZ : FinBimodCat.Composite I J Z)
    (e : Bicategory.Equivalence Z (FinBimodCat.regular C)) :
    S.obj W ∧ S.one I ∧ S.one J ∧ S.one Z ∧ S.two e.hom ∧ S.two e.inv := by
  have hI' : S.one I := S.one_externalProduct hI (S.one_regular hC) hcoev
  have hJ' : S.one J := S.one_externalProduct hJ hev (S.one_regular hC)
  have hZ' : S.one Z := S.one_composite hZ hI' hJ'
  exact ⟨S.obj_product T hC (S.obj_target hcoev), hI', hJ', hZ', S.two_equivalence e hZ'⟩

/-- A sub-3-category contains the two composites of an adjunction between two of its
1-morphisms. -/
theorem adjunction_composites_mem {A B : FinTensorCat.{w, w, w + 1} k} {F : FinBimodCat k A B}
    {G : FinBimodCat k B A} (a : FinBimodCat.Adjunction F G) (hF : S.one F) (hG : S.one G) :
    S.one a.GF ∧ S.one a.FG :=
  ⟨S.one_composite a.compGF hF hG, S.one_composite a.compFG hG hF⟩

/-- A sub-3-category contains the bimodule categories on which the two zigzag composites
of an adjunction between two of its 1-morphisms are computed, and, when it contains the
unit and the counit, the functors that they induce on these composites. -/
theorem adjunction_zigzag_mem {A B : FinTensorCat.{w, w, w + 1} k} {F : FinBimodCat k A B}
    {G : FinBimodCat k B A} (a : FinBimodCat.Adjunction F G) (hF : S.one F) (hG : S.one G)
    (hunit : S.two a.unit) (hcounit : S.two a.counit) {X Y : FinBimodCat k A B}
    (cX : FinBimodCat.Composite a.GF F X) (cY : FinBimodCat.Composite F a.FG Y)
    {h₁ : F ⟶ X} {h₂ : Y ⟶ F}
    (H₁ : (FinBimodCat.Composite.leftUnit F).IsInduced cX a.unit (𝟙 F) h₁)
    (H₂ : cY.IsInduced (FinBimodCat.Composite.rightUnit F) (𝟙 F) a.counit h₂) :
    S.one X ∧ S.one Y ∧ S.two h₁ ∧ S.two h₂ :=
  ⟨S.one_composite cX (S.one_composite a.compGF hF hG) hF,
    S.one_composite cY hF (S.one_composite a.compFG hG hF),
    S.two_induced (FinBimodCat.Composite.leftUnit F) cX H₁ hunit (S.two_id hF),
    S.two_induced cY (FinBimodCat.Composite.rightUnit F) H₂ (S.two_id hF) hcounit⟩

/-- The presentations in the closure law of a sub-3-category under products of 3-morphisms
do not matter: a sub-3-category that contains one product of two 3-morphisms contains their
product through any other presentations of the same source and of the same target. -/
theorem three_of_isProductTransformation {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
    {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
    {P P' : FinBimodCat k A B} {E : FinBimodCat.ExternalProduct M N TA TB P}
    {E' : FinBimodCat.ExternalProduct M' N' TA TB P'} {F F' : M ⟶ M'} {G G' : N ⟶ N'}
    {H H' : P ⟶ P'} {α : F ⟶ F'} {β : G ⟶ G'} {γ γ' : H ⟶ H'}
    {e₁ e₂ : ProductComparison E E' F G H} {e₁' e₂' : ProductComparison E E' F' G' H'}
    (h : IsProductTransformation E E' e₁ e₁' α β γ)
    (h' : IsProductTransformation E E' e₂ e₂' α β γ') (hγ : S.three γ) : S.three γ' := by
  obtain ⟨φ, ψ, rfl⟩ := h.exists_iso_comp h'
  exact S.three_comp (S.three_iso φ (S.two_source hγ)).1
    (S.three_comp hγ (S.three_iso ψ (S.two_target hγ)).1)

/-- In a sub-3-category a 3-morphism can be composed along an object with a 1-morphism: some
3-morphism of the sub-3-category is induced on the composites by it and by the identity. -/
theorem exists_three_composite {A B C : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k A B}
    {N : FinBimodCat k B C} {P P' : FinBimodCat k A C} (c : FinBimodCat.Composite M N P)
    (c' : FinBimodCat.Composite M' N P') {F F' : M ⟶ M'} {α : F ⟶ F'} (hα : S.three α)
    (hN : S.one N) :
    ∃ (H H' : P ⟶ P') (γ : H ⟶ H'),
      (∃ e e', IsInducedTransformation c c' e e' α (𝟙 (𝟙 N)) γ) ∧ S.three γ := by
  obtain ⟨Φ, h, -⟩ := exists_isInducedDiagram_fst_snd c c'
  let s : (F, 𝟙 N) ⟶ (F', 𝟙 N) := (α, 𝟙 (𝟙 N))
  have h' := h.exists_isInducedTransformation s
  exact ⟨_, _, Φ.map s, h', S.three_induced c c' h' hα (S.three_id (S.two_id hN))⟩

/-- In a sub-3-category a 3-morphism of the identity of a 1-morphism has a product with every
other 1-morphism: some 3-morphism of the sub-3-category is the product of it and the identity. -/
theorem exists_three_product {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
    {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}
    (E : FinBimodCat.ExternalProduct M N TA TB P) {α : 𝟙 M ⟶ 𝟙 M} (hα : S.three α)
    (hN : S.one N) :
    ∃ γ : 𝟙 P ⟶ 𝟙 P,
      (∃ i i', IsProductTransformation E E i i' α (𝟙 (𝟙 N)) γ) ∧ S.three γ := by
  obtain ⟨γ, h⟩ := (isProductVia_id E).exists_isProductTransformation (isProductVia_id E) α
    (𝟙 (𝟙 N))
  exact ⟨γ, ⟨_, _, h⟩, S.three_externalProduct E E ⟨_, _, h⟩ hα (S.three_id (S.two_id hN))⟩

/-- A sub-3-category that keeps every 1-morphism keeps every object: the source of a
1-morphism of a sub-3-category is one of its objects. -/
theorem obj_of_forall_one (h : ∀ (C D : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k C D),
    S.one M) (C : FinTensorCat.{w, w, w + 1} k) : S.obj C :=
  S.obj_source (h C C (FinBimodCat.regular C))

/-- The objects of a sub-3-category are the sources of its 1-morphisms, and they are the targets
of its 1-morphisms too. -/
theorem obj_iff_exists_one (C : FinTensorCat.{w, w, w + 1} k) :
    (S.obj C ↔ ∃ (D : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k C D), S.one M) ∧
      (S.obj C ↔ ∃ (D : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k D C), S.one M) :=
  ⟨⟨fun h => ⟨C, _, S.one_regular h⟩, fun ⟨_, _, h⟩ => S.obj_source h⟩,
    fun h => ⟨C, _, S.one_regular h⟩, fun ⟨_, _, h⟩ => S.obj_target h⟩

/-- The 1-morphisms of a sub-3-category are the sources of its 2-morphisms, and they are the
targets of its 2-morphisms too. -/
theorem one_iff_exists_two {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D) :
    (S.one M ↔ ∃ (N : FinBimodCat k C D) (f : M ⟶ N), S.two f) ∧
      (S.one M ↔ ∃ (N : FinBimodCat k C D) (f : N ⟶ M), S.two f) :=
  ⟨⟨fun h => ⟨M, _, S.two_id h⟩, fun ⟨_, _, h⟩ => S.one_source h⟩,
    fun h => ⟨M, _, S.two_id h⟩, fun ⟨_, _, h⟩ => S.one_target h⟩

/-- The 2-morphisms of a sub-3-category are the sources of its 3-morphisms, and they are the
targets of its 3-morphisms too. -/
theorem two_iff_exists_three {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}
    (f : M ⟶ N) :
    (S.two f ↔ ∃ (g : M ⟶ N) (η : f ⟶ g), S.three η) ∧
      (S.two f ↔ ∃ (g : M ⟶ N) (η : g ⟶ f), S.three η) :=
  ⟨⟨fun h => ⟨f, _, S.three_id h⟩, fun ⟨_, _, h⟩ => S.two_source h⟩,
    fun h => ⟨f, _, S.three_id h⟩, fun ⟨_, _, h⟩ => S.two_target h⟩

end Laws

section Chains

/-- A chain indexed by the integers, built from choices of partners on both sides: if
every `x` has a partner `y` on its right and one on its left, and likewise every `y`, then
through every `x₀` there is a doubly infinite alternating chain. -/
theorem exists_int_chain {X Y : Type*} (r : X → Y → Prop) (r' : Y → X → Prop)
    (hr : ∀ x, ∃ y, r x y) (hl : ∀ x, ∃ y, r' y x) (hr' : ∀ y, ∃ x, r' y x)
    (hl' : ∀ y, ∃ x, r x y) (x₀ : X) :
    ∃ (F : ℤ → X) (G : ℤ → Y),
      F 0 = x₀ ∧ ∀ n : ℤ, r (F n) (G n) ∧ r' (G n) (F (n + 1)) := by
  choose R hR using hr
  choose L hL using hl
  choose R' hR' using hr'
  choose L' hL' using hl'
  refine ⟨fun n => match n with
      | Int.ofNat n => (R' ∘ R)^[n] x₀
      | Int.negSucc n => (L' ∘ L)^[n + 1] x₀,
    fun n => match n with
      | Int.ofNat n => R ((R' ∘ R)^[n] x₀)
      | Int.negSucc n => L ((L' ∘ L)^[n] x₀), rfl, ?_⟩
  rintro (n | n)
  · refine ⟨hR _, ?_⟩
    show r' (R ((R' ∘ R)^[n] x₀)) ((R' ∘ R)^[n + 1] x₀)
    rw [Function.iterate_succ_apply']
    exact hR' _
  · constructor
    · show r ((L' ∘ L)^[n + 1] x₀) (L ((L' ∘ L)^[n] x₀))
      rw [Function.iterate_succ_apply']
      exact hL' _
    · cases n with
      | zero => exact hL x₀
      | succ m => exact hL _

end Chains

section FullyDualizable

variable {k : Type w} [Field k]

section Cells

variable {obj : FinTensorCat.{w, w, w + 1} k → Prop}
  {one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → Prop}
  {two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) → Prop}
  {three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
    (f ⟶ g) → Prop}

/-- In classes of cells that have duals and adjoints, every 2-morphism is part of an
infinite chain of adjunctions: right adjoints and left adjoints can be taken again and
again inside the class. -/
theorem IsFullyDualizable.Cells.hasAdjointChain
    (h : IsFullyDualizable.Cells obj one two three) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} {f : M ⟶ N} (hf : two f) : FinBimodCat.HasAdjointChain f := by
  obtain ⟨F, G, h0, hFG⟩ := exists_int_chain
    (X := {f : M ⟶ N // two f}) (Y := {g : N ⟶ M // two g})
    (fun x y => Nonempty (Bicategory.Adjunction x.1 y.1))
    (fun y x => Nonempty (Bicategory.Adjunction y.1 x.1))
    (fun x => by
      obtain ⟨g, a, hg, -, -⟩ := (h.2.2 C D M N x.1 x.2).1
      exact ⟨⟨g, hg⟩, ⟨a⟩⟩)
    (fun x => by
      obtain ⟨g, a, hg, -, -⟩ := (h.2.2 C D M N x.1 x.2).2
      exact ⟨⟨g, hg⟩, ⟨a⟩⟩)
    (fun y => by
      obtain ⟨g, a, hg, -, -⟩ := (h.2.2 C D N M y.1 y.2).1
      exact ⟨⟨g, hg⟩, ⟨a⟩⟩)
    (fun y => by
      obtain ⟨g, a, hg, -, -⟩ := (h.2.2 C D N M y.1 y.2).2
      exact ⟨⟨g, hg⟩, ⟨a⟩⟩)
    ⟨f, hf⟩
  exact ⟨fun n => (F n).1, fun n => (G n).1, congrArg Subtype.val h0, hFG⟩

/-- In classes of cells that have duals and adjoints, every 2-morphism is an exact functor:
it is right exact, and it preserves finite limits because it has a left adjoint. -/
theorem IsFullyDualizable.Cells.preservesFiniteLimits
    (h : IsFullyDualizable.Cells obj one two three) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} {f : M ⟶ N} (hf : two f) : PreservesFiniteLimits f.toFunctor :=
  (h.hasAdjointChain hf).preservesFiniteLimits

/-- In classes of cells that have duals and adjoints, every 1-morphism is part of an
infinite chain of adjunctions of 1-morphisms whose units and counits are part of infinite
chains of adjunctions of 2-morphisms. -/
theorem IsFullyDualizable.Cells.exists_adjunctionChain
    (h : IsFullyDualizable.Cells obj one two three) {A B : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A B} (hM : one M) :
    ∃ c : FinBimodCat.AdjunctionChain M, c.HasAdjointChains := by
  obtain ⟨F, G, h0, hFG⟩ := exists_int_chain
    (X := {M : FinBimodCat k A B // one M}) (Y := {N : FinBimodCat k B A // one N})
    (fun x y => ∃ a : FinBimodCat.Adjunction x.1 y.1, two a.unit ∧ two a.counit)
    (fun y x => ∃ a : FinBimodCat.Adjunction y.1 x.1, two a.unit ∧ two a.counit)
    (fun x => by
      obtain ⟨N, a, hN, hu, hc⟩ := (h.2.1 A B x.1 x.2).1
      exact ⟨⟨N, hN⟩, a, hu, hc⟩)
    (fun x => by
      obtain ⟨N, a, hN, hu, hc⟩ := (h.2.1 A B x.1 x.2).2
      exact ⟨⟨N, hN⟩, a, hu, hc⟩)
    (fun y => by
      obtain ⟨N, a, hN, hu, hc⟩ := (h.2.1 B A y.1 y.2).1
      exact ⟨⟨N, hN⟩, a, hu, hc⟩)
    (fun y => by
      obtain ⟨N, a, hN, hu, hc⟩ := (h.2.1 B A y.1 y.2).2
      exact ⟨⟨N, hN⟩, a, hu, hc⟩)
    ⟨M, hM⟩
  exact ⟨{ forward := fun n => (F n).1
           backward := fun n => (G n).1
           forward_zero := congrArg Subtype.val h0
           adjunction := fun n => (hFG n).1.choose
           adjunction' := fun n => (hFG n).2.choose },
    fun n => ⟨h.hasAdjointChain (hFG n).1.choose_spec.1,
      h.hasAdjointChain (hFG n).1.choose_spec.2, h.hasAdjointChain (hFG n).2.choose_spec.1,
      h.hasAdjointChain (hFG n).2.choose_spec.2⟩⟩

/-- In classes of cells that have duals and adjoints, every object is a fully dualizable
finite tensor category: it has a dual whose evaluation and coevaluation are part of
infinite chains of adjunctions, with units and counits that are part of infinite chains of
adjunctions. -/
theorem IsFullyDualizable.Cells.nonempty_fullDualizability
    (h : IsFullyDualizable.Cells obj one two three) {C : FinTensorCat.{w, w, w + 1} k}
    (hC : obj C) : Nonempty C.FullDualizability := by
  obtain ⟨D, d, -, hev, hcoev⟩ := h.1 C hC
  obtain ⟨e, he⟩ := h.exists_adjunctionChain hev
  obtain ⟨c, hc⟩ := h.exists_adjunctionChain hcoev
  exact ⟨⟨D, d, ⟨e, fun n => ⟨⟨(he n).1, (he n).2.1⟩, (he n).2.2⟩⟩,
    ⟨c, fun n => ⟨⟨(hc n).1, (hc n).2.1⟩, (hc n).2.2⟩⟩⟩⟩

end Cells

variable {S : SubThreeCat k}

/-- The objects of a fully dualizable sub-3-category are fully dualizable finite tensor
categories. -/
theorem IsFullyDualizable.nonempty_fullDualizability_of_obj (h : S.IsFullyDualizable)
    {C : FinTensorCat.{w, w, w + 1} k} (hC : S.obj C) : Nonempty C.FullDualizability :=
  IsFullyDualizable.Cells.nonempty_fullDualizability h hC

/-- Every 1-morphism of a fully dualizable sub-3-category is part of an infinite chain of
adjunctions whose units and counits are part of infinite chains of adjunctions. -/
theorem IsFullyDualizable.exists_adjunctionChain (h : S.IsFullyDualizable)
    {A B : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A B} (hM : S.one M) :
    ∃ c : FinBimodCat.AdjunctionChain M, c.HasAdjointChains :=
  IsFullyDualizable.Cells.exists_adjunctionChain h hM

/-- Every 2-morphism of a fully dualizable sub-3-category is part of an infinite chain of
adjunctions. -/
theorem IsFullyDualizable.hasAdjointChain (h : S.IsFullyDualizable)
    {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f : M ⟶ N}
    (hf : S.two f) : FinBimodCat.HasAdjointChain f :=
  IsFullyDualizable.Cells.hasAdjointChain h hf

/-- Every 2-morphism of a fully dualizable sub-3-category is an exact functor. -/
theorem IsFullyDualizable.preservesFiniteLimits (h : S.IsFullyDualizable)
    {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f : M ⟶ N}
    (hf : S.two f) : PreservesFiniteLimits f.toFunctor :=
  IsFullyDualizable.Cells.preservesFiniteLimits h hf

variable (k)

/-- The whole 3-category of finite tensor categories is not fully dualizable: the functor
`M ↦ M / ε M` on the modules over the dual numbers is a 2-morphism without a left
adjoint. -/
theorem not_isFullyDualizable_top : ¬ (top k).IsFullyDualizable := fun h => by
  obtain ⟨M, N, f, hf⟩ := FinBimodCat.exists_not_hasAdjointChain k
  exact hf (h.hasAdjointChain (S := top k) trivial)

open MonoidalCategory in
/-- The sub-3-category with only the invertible 3-morphisms is not fully dualizable: the
functor from the identity 1-morphism of the unit object to the zero 1-morphism has no right
adjoint with an invertible unit. -/
theorem not_isFullyDualizable_invertible : ¬ (invertible k).IsFullyDualizable := fun h => by
  obtain ⟨g, a, -, hunit, -⟩ :=
    (h.2.2 _ _ _ _ (FinBimodCat.toZero (FinBimodCat.regular (FinTensorCat.vect k))) trivial).1
  have hiso : IsIso a.unit := hunit
  have h1 : a.unit.1.app (𝟙_ (FinTensorCat.vect k).carrier) ≫
      (inv a.unit).1.app (𝟙_ (FinTensorCat.vect k).carrier) =
        𝟙 (𝟙_ (FinTensorCat.vect k).carrier) :=
    congrArg (fun t => t.1.app (𝟙_ (FinTensorCat.vect k).carrier)) (IsIso.hom_inv_id a.unit)
  have hz : IsZero (g.toFunctor.obj
      ((FinBimodCat.toZero (FinBimodCat.regular (FinTensorCat.vect k))).toFunctor.obj
        (𝟙_ (FinTensorCat.vect k).carrier))) := by
    have := g.isRightExactLinear.1
    exact g.toFunctor.map_isZero (FinBimodCat.zero_isZero _)
  have h0 : a.unit.1.app (𝟙_ (FinTensorCat.vect k).carrier) = 0 := hz.eq_of_tgt _ _
  apply FinBimodCat.not_isZero_tensorUnit_vect k
  rw [IsZero.iff_id_eq_zero]
  rw [h0, zero_comp] at h1
  exact h1.symm

end FullyDualizable

section UnitExample

variable (k : Type w) [Field k]

/-- The classes made of the unit object, of its identity 1-morphism, of the identity
2-morphism of the latter and of all 3-morphisms have duals and adjoints: the unit object is
its own dual, and identities are adjoint to themselves. -/
theorem IsFullyDualizable.Cells.vect :
    IsFullyDualizable.Cells (k := k) (fun C => C = FinTensorCat.vect k)
      (fun {C D} M =>
        (⟨C, D, M⟩ : Σ C D : FinTensorCat.{w, w, w + 1} k, FinBimodCat k C D) =
          ⟨FinTensorCat.vect k, FinTensorCat.vect k,
            FinBimodCat.regular (FinTensorCat.vect k)⟩)
      (fun {C D M N} f =>
        (⟨C, D, M, N, f⟩ :
            Σ (C D : FinTensorCat.{w, w, w + 1} k) (M N : FinBimodCat k C D), (M ⟶ N)) =
          ⟨FinTensorCat.vect k, FinTensorCat.vect k, FinBimodCat.regular (FinTensorCat.vect k),
            FinBimodCat.regular (FinTensorCat.vect k),
            𝟙 (FinBimodCat.regular (FinTensorCat.vect k))⟩)
      (fun _ => True) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro C rfl
    exact ⟨FinTensorCat.vect k, FinTensorCat.vectDuality k, rfl, rfl, rfl⟩
  · rintro A B M h
    cases h
    exact ⟨⟨_, FinBimodCat.Adjunction.refl _, rfl, rfl, rfl⟩,
      ⟨_, FinBimodCat.Adjunction.refl _, rfl, rfl, rfl⟩⟩
  · rintro A B M N f h
    cases h
    exact ⟨⟨𝟙 _, Bicategory.Adjunction.id _, rfl, trivial, trivial⟩,
      ⟨𝟙 _, Bicategory.Adjunction.id _, rfl, trivial, trivial⟩⟩

/-- The units and counits have to lie in the classes: with no 3-morphism the class of the
identity 2-morphism of the unit object has no adjoints, and with no 2-morphism the class of
the zero 1-morphism has none, although both cells are adjoint to themselves. -/
theorem IsFullyDualizable.Cells.not_adjoints_without_units :
    (¬ IsFullyDualizable.Cells (k := k) (fun _ => False) (fun _ => False)
      (fun {C D M N} f =>
        (⟨C, D, M, N, f⟩ :
            Σ (C D : FinTensorCat.{w, w, w + 1} k) (M N : FinBimodCat k C D), (M ⟶ N)) =
          ⟨FinTensorCat.vect k, FinTensorCat.vect k, FinBimodCat.regular (FinTensorCat.vect k),
            FinBimodCat.regular (FinTensorCat.vect k),
            𝟙 (FinBimodCat.regular (FinTensorCat.vect k))⟩)
      (fun _ => False)) ∧
    ¬ IsFullyDualizable.Cells (k := k) (fun _ => False)
      (fun {C D} M =>
        (⟨C, D, M⟩ : Σ C D : FinTensorCat.{w, w, w + 1} k, FinBimodCat k C D) =
          ⟨FinTensorCat.vect k, FinTensorCat.vect k,
            FinBimodCat.zero (FinTensorCat.vect k) (FinTensorCat.vect k)⟩)
      (fun _ => False) (fun _ => True) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, _, hu, _⟩ :=
      (h.2.2 _ _ _ _ (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) rfl).1
    exact hu
  · obtain ⟨_, _, _, hu, _⟩ :=
      (h.2.1 _ _ (FinBimodCat.zero (FinTensorCat.vect k) (FinTensorCat.vect k)) rfl).1
    exact hu

variable {k} in
/-- The adjoints of a 1-morphism have to lie in the classes: the zero 1-morphism between two
different finite tensor categories has none in the class of this 1-morphism alone, although the
zero 1-morphism the other way is an adjoint of it on both sides. -/
theorem IsFullyDualizable.Cells.not_adjoints_outside {A B : FinTensorCat.{w, w, w + 1} k}
    (h : A ≠ B) :
    ¬ IsFullyDualizable.Cells (k := k) (fun _ => False)
      (fun {C D} M =>
        (⟨C, D, M⟩ : Σ C D : FinTensorCat.{w, w, w + 1} k, FinBimodCat k C D) =
          ⟨A, B, FinBimodCat.zero A B⟩)
      (fun f => ∀ m, IsZero (f.toFunctor.obj m)) (fun _ => True) := fun hc => by
  obtain ⟨_, _, hN, -⟩ := (hc.2.1 A B (FinBimodCat.zero A B) rfl).1
  exact h (congrArg Sigma.fst hN).symm

/-- Zero functors are adjoint to each other, with zero as unit and as counit. -/
def zeroAdjunction {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} {f : M ⟶ N} {g : N ⟶ M} (hf : ∀ m, IsZero (f.toFunctor.obj m))
    (hg : ∀ n, IsZero (g.toFunctor.obj n)) : Bicategory.Adjunction f g where
  unit := FinBimodCat.zeroHom _ _
  counit := FinBimodCat.zeroHom _ _
  left_triangle := by
    apply BimoduleFunctor.hom_ext
    ext m
    exact (hf m).eq_of_src _ _
  right_triangle := by
    apply BimoduleFunctor.hom_ext
    ext n
    exact (hg n).eq_of_src _ _

open MonoidalCategory in
/-- The zero functors have zero functors as adjoints. Both the units `𝟙 ⟶ 0` and the counits
`0 ⟶ 𝟙` have to lie in the class of 3-morphisms: the epimorphisms do not suffice, for the
counits are none, nor do the monomorphisms, for the units are none. -/
theorem IsFullyDualizable.Cells.zeroFunctors :
    IsFullyDualizable.Cells (k := k) (fun _ => False) (fun _ => False)
        (fun f => ∀ m, IsZero (f.toFunctor.obj m)) (fun _ => True) ∧
      (¬ IsFullyDualizable.Cells (k := k) (fun _ => False) (fun _ => False)
        (fun f => ∀ m, IsZero (f.toFunctor.obj m)) fun η => ∀ m, Epi (η.1.app m)) ∧
      ¬ IsFullyDualizable.Cells (k := k) (fun _ => False) (fun _ => False)
        (fun f => ∀ m, IsZero (f.toFunctor.obj m)) fun η => ∀ m, Mono (η.1.app m) := by
  have hz {C D : FinTensorCat.{w, w, w + 1} k} (M N : FinBimodCat k C D) (m : M.carrier) :
      IsZero ((FinBimodCat.toZero M ≫ FinBimodCat.ofZero N).toFunctor.obj m) :=
    FinBimodCat.isZero_zeroObject N
  obtain ⟨M, m, hm⟩ : ∃ (M : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k))
      (m : M.carrier), ¬ IsZero m :=
    ⟨.regular (FinTensorCat.vect k), 𝟙_ (FinTensorCat.vect k).carrier,
      FinBimodCat.not_isZero_tensorUnit_vect k⟩
  refine ⟨⟨fun _ h => h.elim, fun _ _ _ h => h.elim, fun A B M N f hf =>
    ⟨⟨_, zeroAdjunction hf (hz N M), hz N M, trivial, trivial⟩,
      ⟨_, zeroAdjunction (hz N M) hf, hz N M, trivial, trivial⟩⟩⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨g, a, -, -, he⟩ := (h.2.2 _ _ M M _ (hz M M)).1
    have := he m
    have hm' := IsZero.of_epi (a.counit.1.app m) (hz M M (g.toFunctor.obj m))
    exact hm hm'
  · obtain ⟨g, a, hg, hu, -⟩ := (h.2.2 _ _ M M _ (hz M M)).1
    have := hu m
    have hm' := IsZero.of_mono (a.unit.1.app m) (hg _)
    exact hm hm'

end UnitExample

section Proper

variable (k : Type w) [Field k]

open MonoidalCategory in
/-- The sub-3-category with only the invertible 3-morphisms is a proper sub-3-category: the
transformation from the zero functor to the identity functor of the identity 1-morphism of
the unit object is a 3-morphism that is not invertible. -/
theorem not_top_le_invertible : ¬ top k ≤ invertible k := fun h => by
  let M := FinBimodCat.regular (FinTensorCat.vect k)
  have hz := FinBimodCat.isZero_zeroObject M
  let η : (FinBimodCat.toZero M ≫ FinBimodCat.ofZero M) ⟶ 𝟙 M :=
    ⟨{ app := fun m => hz.to_ m
       naturality := fun _ _ _ => hz.eq_of_src _ _ },
      fun _ _ => hz.eq_of_src _ _, fun _ _ => hz.eq_of_src _ _⟩
  have hiso : IsIso η := h.2.2.2 _ _ _ _ _ _ η trivial
  have h1 : (inv η).1.app (𝟙_ (FinTensorCat.vect k).carrier) ≫
      η.1.app (𝟙_ (FinTensorCat.vect k).carrier) = 𝟙 (𝟙_ (FinTensorCat.vect k).carrier) :=
    congrArg (fun t => t.1.app (𝟙_ (FinTensorCat.vect k).carrier)) (IsIso.inv_hom_id η)
  have h0 : (inv η).1.app (𝟙_ (FinTensorCat.vect k).carrier) = 0 := hz.eq_of_tgt _ _
  apply FinBimodCat.not_isZero_tensorUnit_vect k
  rw [IsZero.iff_id_eq_zero]
  rw [h0, zero_comp] at h1
  exact h1.symm

end Proper

section TCSep

variable {k : Type w} [Field k] {S T : SubThreeCat k}

/-- Two sub-3-categories that are both `TC^sep` have the same cells. -/
theorem IsTCSep.le (h : S.IsTCSep) (h' : T.IsTCSep) : S ≤ T := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  have e1 : ∀ C, S.obj C → T.obj C := fun C hC => (h1' C).2 ((h1 C).1 hC)
  have e2 : ∀ (C D) (M : FinBimodCat k C D), S.one M → T.one M := fun C D M hM =>
    (h2' C D M).2 ((h2 C D M).1 hM)
  have e3 : ∀ (C D) (M N : FinBimodCat k C D) (f : M ⟶ N), S.two f → T.two f :=
    fun C D M N f hf => (h3' C D M N f).2
      ⟨e2 C D M ((h3 C D M N f).1 hf).1, e2 C D N ((h3 C D M N f).1 hf).2⟩
  exact ⟨e1, e2, e3, fun C D M N f g η hη => (h4' C D M N f g η).2
    ⟨e3 C D M N f ((h4 C D M N f g η).1 hη).1, e3 C D M N g ((h4 C D M N f g η).1 hη).2⟩⟩

/-- There is at most one sub-3-category `TC^sep`. -/
theorem IsTCSep.eq (h : S.IsTCSep) (h' : T.IsTCSep) : S = T :=
  le_antisymm (h.le h') (h'.le h)

/-- A greatest element of a set of sub-3-categories is unique. -/
theorem eq_of_isGreatest {s : Set (SubThreeCat k)} (hS : IsGreatest s S) (hT : IsGreatest s T) :
    S = T :=
  le_antisymm (hT.2 hS.1) (hS.2 hT.1)

/-- The objects of `TC^sep` are semisimple categories. -/
theorem IsTCSep.isSemisimple_of_obj (h : S.IsTCSep) {C : FinTensorCat.{w, w, w + 1} k}
    (hC : S.obj C) : IsSemisimple C.carrier :=
  ((h.1 C).1 hC).isSemisimple

/-- `TC^sep` is full on 2-morphisms: it contains every 2-morphism between two of its
1-morphisms. -/
theorem IsTCSep.two_of_one (h : S.IsTCSep) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} (hM : S.one M) (hN : S.one N) (f : M ⟶ N) : S.two f :=
  (h.2.2.1 C D M N f).2 ⟨hM, hN⟩

/-- `TC^sep` is full on 3-morphisms: it contains every 3-morphism between two of its
2-morphisms. -/
theorem IsTCSep.three_of_two (h : S.IsTCSep) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} {f g : M ⟶ N} (hf : S.two f) (hg : S.two g) (η : f ⟶ g) :
    S.three η :=
  (h.2.2.2 C D M N f g η).2 ⟨hf, hg⟩

/-- The modules over a finite-dimensional algebra `A`, as a bimodule category over vector
spaces, are a 1-morphism of `TC^sep` exactly when they form a semisimple category. -/
theorem IsTCSep.one_fgModuleCat_iff (h : S.IsTCSep) (A : Type w) [Ring A] [Algebra k A]
    [Module.Finite k A] :
    S.one (FinBimodCat.fgModuleCat k A) ↔ IsSemisimple (FGModuleCat.{w} A) :=
  haveI : PerfectField k := ((h.1 _).1 S.obj_vect).perfectField
  ⟨fun hA => ((h.2.1 _ _ _).1 hA).2.2, fun hA =>
    (h.2.1 _ _ _).2 ⟨isSeparable_fgModuleCat k, isSeparable_fgModuleCat k, hA⟩⟩

/-- Classes of cells that are those of `TC^sep` do not contain the modules over the dual
numbers among the 1-morphisms: these form a bimodule category between separable tensor
categories that is not semisimple. -/
theorem IsTCSep.Cells.not_one_fgModuleCat_dualNumber
    {obj : FinTensorCat.{w, w, w + 1} k → Prop}
    {one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → Prop}
    {two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) → Prop}
    {three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → Prop}
    (h : IsTCSep.Cells obj one two three) :
    haveI := FiniteModules.finite_dualNumber k
    ¬ one (FinBimodCat.fgModuleCat k (DualNumber k)) := by
  have := FiniteModules.finite_dualNumber k
  exact fun hM => FiniteModules.not_isSemisimple_dualNumber k ((h.2.1 _ _ _).1 hM).2.2

/-- The modules over the dual numbers are not a 1-morphism of `TC^sep`: they are not
semisimple. -/
theorem IsTCSep.not_one_fgModuleCat_dualNumber (h : S.IsTCSep) :
    haveI := FiniteModules.finite_dualNumber k
    ¬ S.one (FinBimodCat.fgModuleCat k (DualNumber k)) :=
  IsTCSep.Cells.not_one_fgModuleCat_dualNumber h

variable (k)

/-- The whole 3-category of finite tensor categories is not `TC^sep`: the modules over the
dual numbers are a 1-morphism that is not semisimple. -/
theorem not_isTCSep_top : ¬ (top k).IsTCSep := fun h => by
  have := FiniteModules.finite_dualNumber k
  exact h.not_one_fgModuleCat_dualNumber trivial

/-- The sub-3-category with only the invertible 3-morphisms is not `TC^sep`. -/
theorem not_isTCSep_invertible : ¬ (invertible k).IsTCSep := fun h => by
  have := FiniteModules.finite_dualNumber k
  exact h.not_one_fgModuleCat_dualNumber trivial

end TCSep

section Existence

variable {k : Type w} [Field k]

/-- An equivalence between two 1-morphisms of the 3-category of finite tensor categories is
an equivalence between the underlying categories. -/
noncomputable def equivalenceCarrier {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}
    (e : Bicategory.Equivalence M N) : M.carrier ≌ N.carrier :=
  CategoryTheory.Equivalence.mk e.hom.toFunctor e.inv.toFunctor
    { hom := e.unit.hom.1
      inv := e.unit.inv.1
      hom_inv_id := congrArg (fun t => t.1) e.unit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.1) e.unit.inv_hom_id }
    { hom := e.counit.hom.1
      inv := e.counit.inv.1
      hom_inv_id := congrArg (fun t => t.1) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.1) e.counit.inv_hom_id }

/-- A bimodule category equivalent to a semisimple one is semisimple. -/
theorem isSemisimple_of_equivalence {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}
    (e : Bicategory.Equivalence M N) (hM : IsSemisimple M.carrier) : IsSemisimple N.carrier :=
  IsSemisimple.of_isEquivalence (equivalenceCarrier e).functor

/-- What it takes for `TC^sep` to be a sub-3-category: there is a sub-3-category that is
`TC^sep` exactly when
* the field is perfect, so that the unit object is separable,
* a Deligne tensor product of two separable tensor categories is separable,
* a composite of two semisimple bimodule categories between separable tensor categories is
  semisimple, and
* a Deligne tensor product of two semisimple bimodule categories between separable tensor
  categories is semisimple.

The laws of a sub-3-category on identities, on 2-morphisms, on 3-morphisms and on
equivalences hold for these classes of cells without further conditions. -/
theorem exists_isTCSep_iff :
    (∃ S : SubThreeCat k, S.IsTCSep) ↔
      PerfectField k ∧
      (∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
        IsSeparable k C.carrier → IsSeparable k D.carrier → IsSeparable k E.carrier) ∧
      (∀ {A B C : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A B}
        {N : FinBimodCat k B C} {P : FinBimodCat k A C}, FinBimodCat.Composite M N P →
        IsSeparable k A.carrier → IsSeparable k B.carrier → IsSeparable k C.carrier →
        IsSemisimple M.carrier → IsSemisimple N.carrier → IsSemisimple P.carrier) ∧
      ∀ {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A₁ B₁}
        {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
        {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B},
        FinBimodCat.ExternalProduct M N TA TB P →
        IsSeparable k A₁.carrier → IsSeparable k B₁.carrier → IsSeparable k A₂.carrier →
        IsSeparable k B₂.carrier → IsSemisimple M.carrier → IsSemisimple N.carrier →
        IsSemisimple P.carrier := by
  constructor
  · rintro ⟨S, h⟩
    refine ⟨((h.1 _).1 S.obj_vect).perfectField,
      fun T hC hD => (h.1 _).1 (S.obj_product T ((h.1 _).2 hC) ((h.1 _).2 hD)),
      fun c hA hB hC hM hN =>
        ((h.2.1 _ _ _).1 (S.one_composite c ((h.2.1 _ _ _).2 ⟨hA, hB, hM⟩)
          ((h.2.1 _ _ _).2 ⟨hB, hC, hN⟩))).2.2,
      fun E hA₁ hB₁ hA₂ hB₂ hM hN =>
        ((h.2.1 _ _ _).1 (S.one_externalProduct E ((h.2.1 _ _ _).2 ⟨hA₁, hB₁, hM⟩)
          ((h.2.1 _ _ _).2 ⟨hA₂, hB₂, hN⟩))).2.2⟩
  · rintro ⟨hk, h1, h2, h3⟩
    have := hk
    refine ⟨ofOneMorphisms k (fun C => IsSeparable k C.carrier)
      (fun {C D} M => IsSeparable k C.carrier ∧ IsSeparable k D.carrier ∧ IsSemisimple M.carrier)
      (fun h => h.1) (fun h => h.2.1) (fun h => ⟨h, h, h.isSemisimple⟩)
      (fun c hM hN => ⟨hM.1, hN.2.1, h2 c hM.1 hM.2.1 hN.2.1 hM.2.2 hN.2.2⟩)
      (isSeparable_fgModuleCat k) (fun T hC hD => h1 T hC hD)
      (fun {_ _ _ _ _ _ _ _ TA TB _} E hM hN => ⟨h1 TA hM.1 hN.1, h1 TB hM.2.1 hN.2.1,
        h3 E hM.1 hM.2.1 hN.1 hN.2.1 hM.2.2 hN.2.2⟩)
      (fun e hM => ⟨hM.1, hM.2.1, isSemisimple_of_equivalence e hM.2.2⟩), ?_⟩
    exact ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl,
      fun _ _ _ _ _ _ _ => ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩

end Existence

section Imperfect

variable {k : Type w} [Field k]

/-- A class of 1-morphisms that is not closed under composition. Over a field `k` that is
not perfect, the semisimple finite bimodule categories from `Vect` to `Vect` are not the
1-morphisms from the unit object to itself of any sub-3-category: for a finite inseparable
extension `K` of `k`, the modules over `K` form such a bimodule category, and its composite
with itself, the modules over `K ⊗[k] K`, is not semisimple. -/
theorem not_forall_one_iff_isSemisimple (hk : ¬ PerfectField k) (S : SubThreeCat k) :
    ¬ ∀ M : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k),
      S.one M ↔ IsSemisimple M.carrier := by
  intro h
  obtain ⟨K, hK, hA, hfin, hss, hns⟩ :=
    FiniteModules.exists_isSemisimple_not_isSemisimple_tensorProduct k hk
  have h1 : S.one (FinBimodCat.fgModuleCat k K) := (h (FinBimodCat.fgModuleCat k K)).2 hss
  exact hns ((h (FinBimodCat.fgModuleCat k (TensorProduct k K K))).1
    (S.one_composite (FinBimodCat.Composite.fgModuleCat k K K) h1 h1))

/-- Over a field that is not perfect, classes of cells that are those of `TC^sep` have no
object at all, since no category is separable there; in particular they do not contain the
unit object. -/
theorem IsTCSep.Cells.not_obj_of_not_perfectField (hk : ¬ PerfectField k)
    {obj : FinTensorCat.{w, w, w + 1} k → Prop}
    {one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → Prop}
    {two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) → Prop}
    {three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → Prop}
    (h : IsTCSep.Cells obj one two three) (C : FinTensorCat.{w, w, w + 1} k) : ¬ obj C :=
  fun hC => hk ((h.1 C).1 hC).perfectField

/-- Over a field that is not perfect, no sub-3-category of the 3-category of finite tensor
categories is `TC^sep`: a sub-3-category contains the unit object, and no category is
separable there. The hypothesis that the field is perfect cannot be dropped from the
statement that `TC^sep` is a sub-3-category. -/
theorem not_isTCSep_of_not_perfectField (hk : ¬ PerfectField k) (S : SubThreeCat k) :
    ¬ S.IsTCSep := fun h =>
  IsTCSep.Cells.not_obj_of_not_perfectField hk h _ S.obj_vect

end Imperfect

section Graded

variable {k : Type} [Field k] (p : ℕ) [NeZero p]

/-- Over a field of characteristic `p`, classes of cells that are those of `TC^sep` do not
contain the vector spaces graded by the cyclic group of order `p` (with trivial associator,
the 3-cocycle `ω = 1`): this fusion category is not separable. -/
theorem IsTCSep.Cells.not_obj_vecG_zmod [CharP k p]
    {obj : FinTensorCat.{0, 0, 1} k → Prop}
    {one : ∀ {C D : FinTensorCat.{0, 0, 1} k}, FinBimodCat k C D → Prop}
    {two : ∀ {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) → Prop}
    {three : ∀ {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → Prop}
    (h : IsTCSep.Cells obj one two three)
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod p)) kˣ) (hω : ω = 1) :
    ¬ obj (FinTensorCat.vecG k ω) := fun hobj =>
  not_isSeparable_vecG_zmod k p ω hω ((h.1 _).1 hobj)

/-- Over a field of characteristic `p`, the vector spaces graded by the cyclic group of
order `p` (with trivial associator, the 3-cocycle `ω = 1`) are not an object of `TC^sep`. -/
theorem IsTCSep.not_obj_vecG_zmod [CharP k p] {S : SubThreeCat k} (h : S.IsTCSep)
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod p)) kˣ) (hω : ω = 1) :
    ¬ S.obj (FinTensorCat.vecG k ω) :=
  IsTCSep.Cells.not_obj_vecG_zmod p h ω hω

/-- For a prime `p`, the vector spaces graded by the cyclic group of order `p` (with trivial
associator, the 3-cocycle `ω = 1`) are an object of `TC^sep` exactly when `p` is not zero in
the field. -/
theorem IsTCSep.obj_vecG_zmod_iff (hp : p.Prime) {S : SubThreeCat k} (h : S.IsTCSep)
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod p)) kˣ) (hω : ω = 1) :
    S.obj (FinTensorCat.vecG k ω) ↔ (p : k) ≠ 0 := by
  have := Fact.mk hp
  have : PerfectField k := ((h.1 _).1 S.obj_vect).perfectField
  exact (h.1 _).trans (isSeparable_vecG_zmod_iff k p ω hω)

end Graded

section Symmetric

variable {k : Type w} [Field k] (S : SubThreeCat k) {C D E E' : FinTensorCat.{w, w, w + 1} k}

/-- The monoidal structure of `(c, d) ↦ d ⊠ c`, for a presentation `T` of `E'` as `D ⊠ C`. -/
def exchangedCoreMonoidal (T : FinTensorCat.Product D C E') :
    (CategoryTheory.Prod.swap C.carrier D.carrier ⋙ T.functor).CoreMonoidal where
  εIso := Functor.Monoidal.εIso T.functor
  μIso X Y := Functor.Monoidal.μIso T.functor (X.2, X.1) (Y.2, Y.1)
  μIso_hom_natural_left f X' :=
    Functor.LaxMonoidal.μ_natural_left T.functor
      ((CategoryTheory.Prod.swap C.carrier D.carrier).map f) (X'.2, X'.1)
  μIso_hom_natural_right X' f :=
    Functor.LaxMonoidal.μ_natural_right T.functor (X'.2, X'.1)
      ((CategoryTheory.Prod.swap C.carrier D.carrier).map f)
  associativity X Y Z :=
    Functor.LaxMonoidal.associativity T.functor (X.2, X.1) (Y.2, Y.1) (Z.2, Z.1)
  left_unitality X := Functor.LaxMonoidal.left_unitality T.functor (X.2, X.1)
  right_unitality X := Functor.LaxMonoidal.right_unitality T.functor (X.2, X.1)

/-- A presentation of `E'` as `D ⊠ C`, read as a presentation as `C ⊠ D` by
`(c, d) ↦ d ⊠ c`. -/
def exchanged (T : FinTensorCat.Product D C E') : FinTensorCat.Product C D E' :=
  letI := (exchangedCoreMonoidal T).toMonoidal
  { functor := CategoryTheory.Prod.swap C.carrier D.carrier ⋙ T.functor
    isDeligneTensorProduct := T.isDeligneTensorProduct.flip }

/-- The exchanged presentation takes `(c, d)` to the object `d ⊠ c`. -/
theorem exchanged_obj (T : FinTensorCat.Product D C E') (c : C.carrier) (d : D.carrier) :
    (exchanged T).functor.obj (c, d) = T.functor.obj (d, c) :=
  rfl

/-- The symmetry 1-morphism `C ⊠ D ⟶ D ⊠ C`, the product of the identity 1-morphisms of `C`
and `D` with the factors of the target exchanged, exists and lies in every sub-3-category
that contains `C` and `D`, whatever the presentations of the two products. -/
theorem exists_symmetry_mem (T : FinTensorCat.Product C D E)
    (T' : FinTensorCat.Product D C E') (hC : S.obj C) (hD : S.obj D) :
    ∃ B : FinBimodCat k E E', Nonempty (FinBimodCat.ExternalProduct (FinBimodCat.regular C)
        (FinBimodCat.regular D) T (exchanged T') B) ∧ S.one B := by
  obtain ⟨B, ⟨e⟩⟩ := FinBimodCat.exists_externalProduct (FinBimodCat.regular C)
    (FinBimodCat.regular D) T (exchanged T')
  exact ⟨B, ⟨e⟩, S.one_externalProduct e (S.one_regular hC) (S.one_regular hD)⟩

/-- The associativity 1-morphism `C₁ ⊠ (C₂ ⊠ C₃) ⟶ (C₁ ⊠ C₂) ⊠ C₃`: if `W` is presented as
`C₁ ⊠ E₂₃` and `W'` as `C₁ ⊠ E₂₃` too, then `W'` has a presentation as `E₁₂ ⊠ C₃` identified
with the latter by the associativity constraint, and the product of identity 1-morphisms
from `W` to `W'` exists and lies in every sub-3-category that contains the three objects. -/
theorem exists_associator_mem {C₁ C₂ C₃ E₁₂ E₂₃ W W' : FinTensorCat.{w, w, w + 1} k}
    (T₁₂ : FinTensorCat.Product C₁ C₂ E₁₂) (T₂₃ : FinTensorCat.Product C₂ C₃ E₂₃)
    (T : FinTensorCat.Product C₁ E₂₃ W) (T'' : FinTensorCat.Product C₁ E₂₃ W')
    (h₁ : S.obj C₁) (h₂ : S.obj C₂) (h₃ : S.obj C₃) :
    ∃ (T' : FinTensorCat.Product E₁₂ C₃ W') (B : FinBimodCat k W W'),
      FinTensorCat.Product.IsAssociative T₁₂ T₂₃ T'' T' ∧
        Nonempty (FinBimodCat.ExternalProduct (FinBimodCat.regular C₁)
          (FinBimodCat.regular E₂₃) T T'' B) ∧ S.one B := by
  obtain ⟨T', hT'⟩ := FinTensorCat.Product.exists_isAssociative T₁₂ T₂₃ T''
  obtain ⟨B, ⟨e⟩⟩ := FinBimodCat.exists_externalProduct (FinBimodCat.regular C₁)
    (FinBimodCat.regular E₂₃) T T''
  exact ⟨T', B, hT', ⟨e⟩, S.one_externalProduct e (S.one_regular h₁)
    (S.one_regular (S.obj_product T₂₃ h₂ h₃))⟩

/-- The right unit 1-morphism `C ⊠ Vect ⟶ C`, for every presentation of a product `C ⊠ Vect`
and the unit presentation of `C`, exists and lies in every sub-3-category that contains
`C`. -/
theorem exists_rightUnitor_mem (T : FinTensorCat.Product C (FinTensorCat.vect k) E)
    (hC : S.obj C) :
    ∃ (U : FinTensorCat.Product C (FinTensorCat.vect k) C) (B : FinBimodCat k E C),
      U.IsRightUnit ∧ Nonempty (FinBimodCat.ExternalProduct (FinBimodCat.regular C)
        (FinBimodCat.regular (FinTensorCat.vect k)) T U B) ∧ S.one B := by
  obtain ⟨U, hU⟩ := C.exists_product_isRightUnit
  obtain ⟨B, ⟨e⟩⟩ := FinBimodCat.exists_externalProduct (FinBimodCat.regular C)
    (FinBimodCat.regular (FinTensorCat.vect k)) T U
  exact ⟨U, B, hU, ⟨e⟩, S.one_externalProduct e (S.one_regular hC) (S.one_regular S.obj_vect)⟩

/-- The left unit 1-morphism `Vect ⊠ C ⟶ C` exists and lies in every sub-3-category that
contains `C`. -/
theorem exists_leftUnitor_mem (T : FinTensorCat.Product (FinTensorCat.vect k) C E)
    (hC : S.obj C) :
    ∃ (U : FinTensorCat.Product (FinTensorCat.vect k) C C) (B : FinBimodCat k E C),
      U.IsLeftUnit ∧ Nonempty (FinBimodCat.ExternalProduct
        (FinBimodCat.regular (FinTensorCat.vect k)) (FinBimodCat.regular C) T U B) ∧
          S.one B := by
  obtain ⟨U, hU⟩ := C.exists_product_isLeftUnit
  obtain ⟨B, ⟨e⟩⟩ := FinBimodCat.exists_externalProduct
    (FinBimodCat.regular (FinTensorCat.vect k)) (FinBimodCat.regular C) T U
  exact ⟨U, B, hU, ⟨e⟩, S.one_externalProduct e (S.one_regular S.obj_vect) (S.one_regular hC)⟩

end Symmetric

section SeparableExample

variable (k : Type w) [Field k]

/-- Over a perfect field `TC^sep` is a sub-3-category. -/
theorem exists_isTCSep [PerfectField k] : ∃ S : SubThreeCat k, S.IsTCSep :=
  ⟨tcSep k, tcSep_isTCSep⟩

variable {k}

/-- In `TC^sep` two objects have a product that is again an object, so the law for products
of objects is not empty. -/
theorem IsTCSep.exists_product_obj {S : SubThreeCat k} (h : S.IsTCSep)
    {C D : FinTensorCat.{w, w, w + 1} k} (hC : S.obj C) (hD : S.obj D) :
    ∃ E, Nonempty (FinTensorCat.Product C D E) ∧ S.obj E := by
  have : PerfectField k := ((h.1 C).1 hC).perfectField
  have := h.isSemisimple_of_obj hC
  have := h.isSemisimple_of_obj hD
  obtain ⟨E, ⟨T⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C D
  exact ⟨E, ⟨T⟩, S.obj_product T hC hD⟩

/-- Two composable 1-morphisms of a sub-3-category have a composite in it, so the law for
composites is not empty. -/
theorem exists_composite_one (S : SubThreeCat k) {A B C : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A B} {N : FinBimodCat k B C} (hM : S.one M) (hN : S.one N) :
    ∃ P, Nonempty (FinBimodCat.Composite M N P) ∧ S.one P := by
  obtain ⟨P, ⟨c⟩⟩ := FinBimodCat.exists_composite M N
  exact ⟨P, ⟨c⟩, S.one_composite c hM hN⟩

/-- In characteristic zero `TC^ss`, with all semisimple finite tensor categories as objects,
the semisimple bimodule categories between them as 1-morphisms and all higher cells between
these, is a sub-3-category: it is `TC^sep`. -/
theorem exists_tcSS_of_charZero (k : Type w) [Field k] [CharZero k] :
    ∃ S : SubThreeCat k, S.IsTCSep ∧ (∀ C, S.obj C ↔ IsSemisimple C.carrier) ∧
      ∀ (C D) (M : FinBimodCat k C D), S.one M ↔
        IsSemisimple C.carrier ∧ IsSemisimple D.carrier ∧ IsSemisimple M.carrier := by
  obtain ⟨S, h⟩ := exists_isTCSep k
  have hobj : ∀ C : FinTensorCat.{w, w, w + 1} k,
      IsSeparable k C.carrier ↔ IsSemisimple C.carrier := fun C =>
    ⟨fun hC => hC.isSemisimple, fun hC => by
      have : IsMultifusion k C.carrier :=
        { C.isFiniteAbelian, hC with
          rigid := C.rigid
          monoidalPreadditiveB := inferInstance
          monoidalLinear := inferInstance }
      exact IsMultifusion.isSeparable_of_charZero k C.carrier⟩
  refine ⟨S, h, fun C => (h.1 C).trans (hobj C), fun C D M => ?_⟩
  exact (h.2.1 C D M).trans (and_congr (hobj C) (and_congr (hobj D) Iff.rfl))

end SeparableExample

section SeparableGraded

/-- In characteristic `p` the objects of `TC^sep` are not all semisimple finite tensor
categories: the vector spaces graded by the cyclic group of order `p` are semisimple and are
not an object of it. -/
theorem exists_isTCSep_not_obj_semisimple (k : Type) [Field k] [PerfectField k] (p : ℕ)
    [NeZero p] [CharP k p] :
    ∃ S : SubThreeCat k, S.IsTCSep ∧
      ∃ C : FinTensorCat.{0, 0, 1} k, IsSemisimple C.carrier ∧ ¬ S.obj C :=
  ⟨tcSep k, tcSep_isTCSep, FinTensorCat.vecG k
    (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod p)) kˣ),
    (VecG.isFusion (k := k)
      (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod p)) kˣ))).toIsSemisimple,
    tcSep_isTCSep.not_obj_vecG_zmod p _ rfl⟩

end SeparableGraded

end SubThreeCat

end TensorCat
