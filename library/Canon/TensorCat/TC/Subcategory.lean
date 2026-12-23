/-
Sub-3-categories of the 3-category of finite tensor categories, full dualizability of a
sub-3-category, and the sub-3-category of separable tensor categories.
-/
import Canon.TensorCat.Separable
import Canon.TensorCat.TC.Dualizable
import Mathlib.Order.Basic

/-!
# Sub-3-categories of the 3-category of finite tensor categories

The 3-category of finite tensor categories over a field `k` is described in this library by
its cells, with the operations on them: finite tensor categories are its objects, finite
bimodule categories its 1-morphisms, right exact bimodule functors its 2-morphisms, and
transformations of bimodule functors its 3-morphisms. A sub-3-category is therefore
described by the cells that it keeps.

* `TensorCat.SubThreeCat k`: a symmetric monoidal sub-3-category, given by its classes of
  objects, of 1-morphisms, of 2-morphisms and of 3-morphisms; sub-3-categories are ordered
  by inclusion.
* `TensorCat.SubThreeCat.IsFullyDualizable`: every object has a dual in the
  sub-3-category, and every 1-morphism and every 2-morphism has a left and a right adjoint
  in it.
* `TensorCat.SubThreeCat.IsTCSep`: the objects are the separable tensor categories, the
  1-morphisms are the semisimple bimodule categories between them, and every 2-morphism
  and every 3-morphism between these is kept.

The conditions on the four classes that the last two notions impose are stated for
arbitrary classes of cells in `TensorCat.SubThreeCat.IsFullyDualizable.Cells` and
`TensorCat.SubThreeCat.IsTCSep.Cells`.

Composition along objects and the monoidal product are given in this library by relations
rather than by chosen constructions. For 2-morphisms composed along an object the relation
is `TensorCat.FinBimodCat.Composite.IsInduced`. The other relations are defined here:

* `TensorCat.SubThreeCat.IsInducedTransformation c c' e e' α β γ`: the 3-morphism `γ` is
  the composite along an object of the 3-morphisms `α` and `β`, through isomorphisms `e`
  and `e'` that exhibit its source and its target as composites along that object;
* `TensorCat.SubThreeCat.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃`: the diagram `Φ₃` of 2-morphisms
  and of 3-morphisms between them is the composite along an object of the diagrams `Φ₁`
  and `Φ₂`, through one family of isomorphisms for the whole diagram;
* `TensorCat.SubThreeCat.IsProductFunctor E E' F G H`: the 2-morphism `H` is a Deligne
  tensor product of the 2-morphisms `F` and `G`;
* `TensorCat.SubThreeCat.IsProductTransformation E E' e e' α β γ`: the 3-morphism `γ` is
  the Deligne tensor product of the 3-morphisms `α` and `β`, through isomorphisms `e` and
  `e'` that present its source and its target as products.

The last two are stated through families of isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n`
(`TensorCat.SubThreeCat.ProductComparison`) that present a 2-morphism as a product:
`TensorCat.SubThreeCat.IsProductVia`.
-/

namespace TensorCat

open CategoryTheory Bicategory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace SubThreeCat

section Induced

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- The 3-morphism `γ : H ⟶ H'` is induced on composites by the 3-morphisms `α : F ⟶ F'`
and `β : G ⟶ G'`, where `c` presents `P` as the composite of `M` and `N` and `c'` presents
`P'` as the composite of `M'` and `N'`, through isomorphisms `e m n : H (m ⊠ n) ≅ F m ⊠ G n`
and `e' m n : H' (m ⊠ n) ≅ F' m ⊠ G' n`: the isomorphisms `e` exhibit `H` as induced by `F`
and `G`, the isomorphisms `e'` exhibit `H'` as induced by `F'` and `G'`, and they carry the
component of `γ` at `m ⊠ n` to the morphism `α m ⊠ β n : F m ⊠ G n ⟶ F' m ⊠ G' n`. This is
the composite along an object of the 3-morphisms `α` and `β` of the 3-category of finite
tensor categories, as a relation: by the universal property of `c`, the isomorphisms and
the pair `α`, `β` determine `γ`. -/
def IsInducedTransformation (c : FinBimodCat.Composite M N P)
    (c' : FinBimodCat.Composite M' N' P') {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))
    (e' : ∀ (m : M.carrier) (n : N.carrier),
      H'.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F'.toFunctor.obj m)).obj (G'.toFunctor.obj n))
    (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') : Prop :=
  c.IsInducedIso c' F G H e ∧ c.IsInducedIso c' F' G' H' e' ∧
    ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom =
        (e m n).hom ≫ (c'.functor.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
          (c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)

/-- The diagram `Φ₃` of 2-morphisms `P ⟶ P'` and of 3-morphisms between them is induced on
composites by the diagrams `Φ₁`, of 2-morphisms `M ⟶ M'`, and `Φ₂`, of 2-morphisms
`N ⟶ N'`, the three of them functors from one category `J`, where `c` presents `P` as the
composite of `M` and `N` and `c'` presents `P'` as the composite of `M'` and `N'`: there
are isomorphisms `e j m n : Φ₃ j (m ⊠ n) ≅ Φ₁ j m ⊠ Φ₂ j n`, for the objects `j` of `J`,
through which, for every morphism `s : i ⟶ j` of `J`, the 3-morphism `Φ₃ s` is induced by
the 3-morphisms `Φ₁ s` and `Φ₂ s` (`SubThreeCat.IsInducedTransformation`): the isomorphisms
`e j` exhibit the 2-morphism `Φ₃ j` as induced by `Φ₁ j` and `Φ₂ j`, and they carry the
component of `Φ₃ s` at `m ⊠ n` to the morphism `Φ₁ s m ⊠ Φ₂ s n`. This is the functoriality
of the relative Deligne tensor product in its two factors, on bimodule functors and on
bimodule transformations together: composition along an object of 2-morphisms and of
3-morphisms of the 3-category of finite tensor categories, as a relation between diagrams.
When `J` is the category of pairs of a 2-morphism `M ⟶ M'` and a 2-morphism `N ⟶ N'`, with
its two projections for `Φ₁` and `Φ₂`, the relation says that `Φ₃` is composition along an
object, as a functor of the two 2-morphisms.

Convention: the source composes along objects by the relative Deligne tensor product, functorial in its factors by its universal property, and leaves its value on 2- and 3-morphisms unwritten: it is the induced one, stated for diagrams of any shape `J`, one family of isomorphisms serving a whole diagram.

See more: dsps-dualizable-tensor-categories p.42
See more: dsps-dualizable-tensor-categories p.41 -/
def IsInducedDiagram (c : FinBimodCat.Composite M N P) (c' : FinBimodCat.Composite M' N' P')
    {J : Type*} [Category J] (Φ₁ : J ⥤ (M ⟶ M')) (Φ₂ : J ⥤ (N ⟶ N')) (Φ₃ : J ⥤ (P ⟶ P')) :
    Prop :=
  ∃ e : ∀ (j : J) (m : M.carrier) (n : N.carrier),
      (Φ₃.obj j).toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj ((Φ₁.obj j).toFunctor.obj m)).obj
          ((Φ₂.obj j).toFunctor.obj n),
    ∀ {i j : J} (s : i ⟶ j),
      IsInducedTransformation c c' (e i) (e j) (Φ₁.map s) (Φ₂.map s) (Φ₃.map s)

end Induced

section Product

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P P' : FinBimodCat k A B}

/-- The type of the families of isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n`, one for each object
`m` of `M` and each object `n` of `N`, that compare the 2-morphism `H : P ⟶ P'` at the
objects `m ⊠ n` with the 2-morphisms `F : M ⟶ M'` and `G : N ⟶ N'`, where `E` presents `P`
as the product of `M` and `N` and `E'` presents `P'` as the product of `M'` and `N'`. -/
abbrev ProductComparison (E : FinBimodCat.ExternalProduct M N TA TB P)
    (E' : FinBimodCat.ExternalProduct M' N' TA TB P') (F : M ⟶ M') (G : N ⟶ N')
    (H : P ⟶ P') : Type (max u v) :=
  ∀ (m : M.carrier) (n : N.carrier),
    H.toFunctor.obj ((E.functor.obj m).obj n) ≅
      (E'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)

/-- The isomorphisms `e m n : H (m ⊠ n) ≅ F m ⊠ G n` present the 2-morphism `H : P ⟶ P'` as
a Deligne tensor product of the 2-morphisms `F : M ⟶ M'` and `G : N ⟶ N'`, where `E`
presents `P` as the product of `M` and `N` and `E'` presents `P'` as the product of `M'`
and `N'`, over the same presentations `TA` and `TB` of the acting tensor categories:
* `e` is natural in `m` and `n`;
* `e` takes the lineator of `H` for the left action of `a₁ ⊠ a₂` to the lineators of `F`
  for `a₁` and of `G` for `a₂`, through the isomorphisms
  `(a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n) ≅ (a₁ ⊠ a₂) ⊙ₗ (m ⊠ n)` of `E` and `E'`;
* `e` takes the lineator of `H` for the right action of `b₁ ⊠ b₂` to the lineators of `F`
  for `b₁` and of `G` for `b₂`, through the isomorphisms
  `(m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂) ≅ (m ⊠ n) ⊙ᵣ (b₁ ⊠ b₂)` of `E` and `E'`. -/
def IsProductVia (E : FinBimodCat.ExternalProduct M N TA TB P)
    (E' : FinBimodCat.ExternalProduct M' N' TA TB P') (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P')
    (e : ProductComparison E E' F G H) : Prop :=
  (∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      H.toFunctor.map ((E.functor.map f).app n ≫ (E.functor.obj m').map g) ≫ (e m' n').hom =
        (e m n).hom ≫ (E'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫
          (E'.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g)) ∧
    (∀ (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier),
      H.toFunctor.map (E.leftIso a₁ a₂ m n).hom ≫
          δₗ H.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) ≫
            (TA.functor.obj (a₁, a₂) ⊴ₗ (e m n).hom) =
        (e (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)).hom ≫
          (E'.functor.map (δₗ F.toFunctor a₁ m)).app (G.toFunctor.obj (a₂ ⊙ₗ n)) ≫
            (E'.functor.obj (a₁ ⊙ₗ F.toFunctor.obj m)).map (δₗ G.toFunctor a₂ n) ≫
              (E'.leftIso a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n)).hom) ∧
    ∀ (m : M.carrier) (n : N.carrier) (b₁ : B₁.carrier) (b₂ : B₂.carrier),
      H.toFunctor.map (E.rightIso m n b₁ b₂).hom ≫
          δᵣ H.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) ≫
            ((e m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        (e (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom ≫
          (E'.functor.map (δᵣ F.toFunctor m b₁)).app (G.toFunctor.obj (n ⊙ᵣ b₂)) ≫
            (E'.functor.obj (F.toFunctor.obj m ⊙ᵣ b₁)).map (δᵣ G.toFunctor n b₂) ≫
              (E'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂).hom

/-- The 2-morphism `H : P ⟶ P'` is a Deligne tensor product of the 2-morphisms `F : M ⟶ M'`
and `G : N ⟶ N'`, with respect to presentations `E` of `P` as the product of `M` and `N`
and `E'` of `P'` as the product of `M'` and `N'`: some isomorphisms
`H (m ⊠ n) ≅ F m ⊠ G n` present it as such. This is the monoidal product of 2-morphisms of
the 3-category of finite tensor categories. -/
def IsProductFunctor (E : FinBimodCat.ExternalProduct M N TA TB P)
    (E' : FinBimodCat.ExternalProduct M' N' TA TB P') (F : M ⟶ M') (G : N ⟶ N')
    (H : P ⟶ P') : Prop :=
  ∃ e : ProductComparison E E' F G H, IsProductVia E E' F G H e

/-- The 3-morphism `γ : H ⟶ H'` is the Deligne tensor product of the 3-morphisms
`α : F ⟶ F'` and `β : G ⟶ G'`, through isomorphisms `e` that present `H` as a product of
`F` and `G` and isomorphisms `e'` that present `H'` as a product of `F'` and `G'`: they
carry the component of `γ` at `m ⊠ n` to the morphism
`α m ⊠ β n : F m ⊠ G n ⟶ F' m ⊠ G' n`. This is the monoidal product of 3-morphisms of the
3-category of finite tensor categories, as a relation: when `e` and `e'` present `H` and
`H'` as products, exactly one `γ` is the product of `α` and `β` through them, by the
universal property of `E`.

Convention: the source gives the monoidal structure of the 3-category by the Deligne tensor product and leaves its value on 3-morphisms unstated; it is the induced one: γ has the components α m ⊠ β n through the given isomorphisms e and e' presenting its source and its target as products.

See more: dsps-dualizable-tensor-categories p.42 -/
def IsProductTransformation (E : FinBimodCat.ExternalProduct M N TA TB P)
    (E' : FinBimodCat.ExternalProduct M' N' TA TB P') {F F' : M ⟶ M'} {G G' : N ⟶ N'}
    {H H' : P ⟶ P'} (e : ProductComparison E E' F G H)
    (e' : ProductComparison E E' F' G' H') (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') : Prop :=
  IsProductVia E E' F G H e ∧ IsProductVia E E' F' G' H' e' ∧
    ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((E.functor.obj m).obj n) ≫ (e' m n).hom =
        (e m n).hom ≫ (E'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
          (E'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)

end Product

end SubThreeCat

/-- A symmetric monoidal sub-3-category of the 3-category of finite tensor categories over
`k`: classes of objects (finite tensor categories), of 1-morphisms (finite bimodule
categories), of 2-morphisms (right exact bimodule functors) and of 3-morphisms
(transformations of bimodule functors) such that
* the sources, the targets and the identities of its cells are in it;
* its 1-morphisms are closed under composition (relative Deligne tensor products);
* its 2-morphisms are closed under composition of functors and under composition along
  objects (functors induced on composites);
* its 3-morphisms are closed under composition, under whiskering by its 2-morphisms and
  under composition along objects (transformations induced on composites);
* it contains the unit object, the category of finite-dimensional vector spaces, and the
  Deligne tensor products of its objects and of its 1-, 2- and 3-morphisms;
* it is replete: it contains every equivalence between 1-morphisms and every isomorphism
  between 2-morphisms whose source is in it.

Convention: a sub-3-category is taken symmetric monoidal and replete in its 1- and 2-morphisms: it has the unit object, the products of its objects and of its 1-, 2- and 3-morphisms, every equivalence out of one of its 1-morphisms and every isomorphism out of one of its 2-morphisms.

See more: dsps-dualizable-tensor-categories p.56
See more: dsps-dualizable-tensor-categories p.57 -/
structure SubThreeCat (k : Type w) [Field k] where
  /-- The objects of the sub-3-category. -/
  obj (C : FinTensorCat.{w, w, w + 1} k) : Prop
  /-- The 1-morphisms of the sub-3-category. -/
  one {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D) : Prop
  /-- The 2-morphisms of the sub-3-category. -/
  two {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} (f : M ⟶ N) : Prop
  /-- The 3-morphisms of the sub-3-category. -/
  three {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N}
    (η : f ⟶ g) : Prop
  /-- The source of a 1-morphism is an object. -/
  obj_source {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D} (hM : one M) : obj C
  /-- The target of a 1-morphism is an object. -/
  obj_target {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D} (hM : one M) : obj D
  /-- The source of a 2-morphism is a 1-morphism. -/
  one_source {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f : M ⟶ N}
    (hf : two f) : one M
  /-- The target of a 2-morphism is a 1-morphism. -/
  one_target {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f : M ⟶ N}
    (hf : two f) : one N
  /-- The source of a 3-morphism is a 2-morphism. -/
  two_source {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N}
    {η : f ⟶ g} (hη : three η) : two f
  /-- The target of a 3-morphism is a 2-morphism. -/
  two_target {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N}
    {η : f ⟶ g} (hη : three η) : two g
  /-- The identity bimodule category of an object is a 1-morphism. -/
  one_regular {C : FinTensorCat.{w, w, w + 1} k} (hC : obj C) : one (FinBimodCat.regular C)
  /-- The identity functor of a 1-morphism is a 2-morphism. -/
  two_id {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D} (hM : one M) :
    two (𝟙 M)
  /-- The identity transformation of a 2-morphism is a 3-morphism. -/
  three_id {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f : M ⟶ N}
    (hf : two f) : three (𝟙 f)
  /-- A composite of two 1-morphisms is a 1-morphism. -/
  one_composite {A B C : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A B}
    {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : FinBimodCat.Composite M N P)
    (hM : one M) (hN : one N) : one P
  /-- The composite of two 2-morphisms is a 2-morphism. -/
  two_comp {C D : FinTensorCat.{w, w, w + 1} k} {M N P : FinBimodCat k C D} {f : M ⟶ N}
    {g : N ⟶ P} (hf : two f) (hg : two g) : two (f ≫ g)
  /-- A functor induced on composites by two 2-morphisms is a 2-morphism. -/
  two_induced {A B C : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k A B}
    {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C} (c : FinBimodCat.Composite M N P)
    (c' : FinBimodCat.Composite M' N' P') {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
    (h : c.IsInduced c' F G H) (hF : two F) (hG : two G) : two H
  /-- The composite of two 3-morphisms is a 3-morphism. -/
  three_comp {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g h : M ⟶ N}
    {η : f ⟶ g} {θ : g ⟶ h} (hη : three η) (hθ : three θ) : three (η ≫ θ)
  /-- A 3-morphism whiskered on the left by a 2-morphism is a 3-morphism. -/
  three_whiskerLeft {C D : FinTensorCat.{w, w, w + 1} k} {M N P : FinBimodCat k C D}
    {f : M ⟶ N} {g h : N ⟶ P} {η : g ⟶ h} (hf : two f) (hη : three η) : three (f ◁ η)
  /-- A 3-morphism whiskered on the right by a 2-morphism is a 3-morphism. -/
  three_whiskerRight {C D : FinTensorCat.{w, w, w + 1} k} {M N P : FinBimodCat k C D}
    {f g : M ⟶ N} {η : f ⟶ g} {h : N ⟶ P} (hη : three η) (hh : two h) : three (η ▷ h)
  /-- A transformation induced on composites by two 3-morphisms is a 3-morphism. -/
  three_induced {A B C : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k A B}
    {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C} (c : FinBimodCat.Composite M N P)
    (c' : FinBimodCat.Composite M' N' P') {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}
    {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : ∃ e e', SubThreeCat.IsInducedTransformation c c' e e' α β γ) (hα : three α)
    (hβ : three β) : three γ
  /-- The unit object, the category of finite-dimensional vector spaces, is an object. -/
  obj_vect : obj (FinTensorCat.vect k)
  /-- A Deligne tensor product of two objects is an object. -/
  obj_product {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E)
    (hC : obj C) (hD : obj D) : obj E
  /-- A Deligne tensor product of two 1-morphisms is a 1-morphism. -/
  one_externalProduct {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
    {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}
    (e : FinBimodCat.ExternalProduct M N TA TB P) (hM : one M) (hN : one N) : one P
  /-- A Deligne tensor product of two 2-morphisms is a 2-morphism. -/
  two_externalProduct {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
    {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
    {P P' : FinBimodCat k A B} (e : FinBimodCat.ExternalProduct M N TA TB P)
    (e' : FinBimodCat.ExternalProduct M' N' TA TB P') {F : M ⟶ M'} {G : N ⟶ N'}
    {H : P ⟶ P'} (h : SubThreeCat.IsProductFunctor e e' F G H) (hF : two F) (hG : two G) :
    two H
  /-- A Deligne tensor product of two 3-morphisms, through whatever presentations of its
  source and of its target as products, is a 3-morphism. -/
  three_externalProduct {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
    {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
    {P P' : FinBimodCat k A B} (e : FinBimodCat.ExternalProduct M N TA TB P)
    (e' : FinBimodCat.ExternalProduct M' N' TA TB P') {F F' : M ⟶ M'} {G G' : N ⟶ N'}
    {H H' : P ⟶ P'} {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : ∃ i i', SubThreeCat.IsProductTransformation e e' i i' α β γ) (hα : three α)
    (hβ : three β) : three γ
  /-- An equivalence out of a 1-morphism, and its inverse, are 2-morphisms. -/
  two_equivalence {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}
    (e : Bicategory.Equivalence M N) (hM : one M) : two e.hom ∧ two e.inv
  /-- An isomorphism out of a 2-morphism, and its inverse, are 3-morphisms. -/
  three_iso {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N}
    (e : f ≅ g) (hf : two f) : three e.hom ∧ three e.inv

variable {k : Type w} [Field k]

/-- Sub-3-categories are ordered by inclusion: one is below another when each of its
objects, 1-morphisms, 2-morphisms and 3-morphisms belongs to the other. -/
instance SubThreeCat.instLE : LE (SubThreeCat k) where
  le S T := (∀ C, S.obj C → T.obj C) ∧
    (∀ (C D) (M : FinBimodCat k C D), S.one M → T.one M) ∧
    (∀ (C D) (M N : FinBimodCat k C D) (f : M ⟶ N), S.two f → T.two f) ∧
    ∀ (C D) (M N : FinBimodCat k C D) (f g : M ⟶ N) (η : f ⟶ g), S.three η → T.three η

/-- Classes `obj`, `one`, `two` and `three` of objects, 1-morphisms, 2-morphisms and
3-morphisms of the 3-category of finite tensor categories have duals and adjoints when
* every object `C` in `obj` has a dual in the classes: an object `D` in `obj` and a duality
  between `C` and `D` whose evaluation and coevaluation are in `one`;
* every 1-morphism `M` in `one` has a right adjoint and a left adjoint in the classes: a
  1-morphism `N` in `one` with an adjunction `M ⊣ N`, and one with an adjunction `N ⊣ M`,
  whose units and counits are in `two`;
* every 2-morphism `f` in `two` has a right adjoint and a left adjoint in the classes: a
  2-morphism `g` in `two` with an adjunction `f ⊣ g`, and one with an adjunction `g ⊣ f`,
  whose units and counits are in `three`. -/
def SubThreeCat.IsFullyDualizable.Cells (obj : FinTensorCat.{w, w, w + 1} k → Prop)
    (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → Prop)
    (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) → Prop)
    (three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → Prop) : Prop :=
  (∀ C, obj C → ∃ (D : _) (d : FinTensorCat.Duality C D), obj D ∧ one d.ev ∧ one d.coev) ∧
    (∀ (A B) (M : FinBimodCat k A B), one M →
      (∃ (N : FinBimodCat k B A) (a : FinBimodCat.Adjunction M N),
          one N ∧ two a.unit ∧ two a.counit) ∧
        ∃ (N : FinBimodCat k B A) (a : FinBimodCat.Adjunction N M),
          one N ∧ two a.unit ∧ two a.counit) ∧
      ∀ (A B) (M N : FinBimodCat k A B) (f : M ⟶ N), two f →
        (∃ (g : N ⟶ M) (a : Bicategory.Adjunction f g),
            two g ∧ three a.unit ∧ three a.counit) ∧
          ∃ (g : N ⟶ M) (a : Bicategory.Adjunction g f),
            two g ∧ three a.unit ∧ three a.counit

/-- A sub-3-category of the 3-category of finite tensor categories is fully dualizable when
it has duals for objects and adjoints for 1-morphisms and for 2-morphisms: every object has
a dual that is an object of it, with evaluation and coevaluation among its 1-morphisms;
every 1-morphism has a right and a left adjoint among its 1-morphisms, with units and
counits among its 2-morphisms; every 2-morphism has a right and a left adjoint among its
2-morphisms, with units and counits among its 3-morphisms.

Convention: only the duals, the adjoints, the evaluations, the coevaluations, the units and the counits are asked to lie in the sub-3-category; the products, composites and equivalences that witness the zigzag equations of a dual then lie in it by its closure laws (`SubThreeCat.zigzag_mem`).

See more: dsps-dualizable-tensor-categories p.90
See more: dsps-dualizable-tensor-categories p.13 -/
def SubThreeCat.IsFullyDualizable (S : SubThreeCat k) : Prop :=
  SubThreeCat.IsFullyDualizable.Cells S.obj S.one S.two S.three

/-- Classes `obj`, `one`, `two` and `three` of objects, 1-morphisms, 2-morphisms and
3-morphisms of the 3-category of finite tensor categories are those of `TC^sep` when
* `obj` consists of the separable tensor categories;
* `one` consists of the bimodule categories between two separable tensor categories that
  are semisimple;
* `two` consists of all 2-morphisms between 1-morphisms in `one`;
* `three` consists of all 3-morphisms between 2-morphisms in `two`. -/
def SubThreeCat.IsTCSep.Cells (obj : FinTensorCat.{w, w, w + 1} k → Prop)
    (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → Prop)
    (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) → Prop)
    (three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → Prop) : Prop :=
  (∀ C, obj C ↔ IsSeparable k C.carrier) ∧
    (∀ (C D) (M : FinBimodCat k C D),
      one M ↔ IsSeparable k C.carrier ∧ IsSeparable k D.carrier ∧ IsSemisimple M.carrier) ∧
      (∀ (C D) (M N : FinBimodCat k C D) (f : M ⟶ N), two f ↔ one M ∧ one N) ∧
        ∀ (C D) (M N : FinBimodCat k C D) (f g : M ⟶ N) (η : f ⟶ g), three η ↔ two f ∧ two g

/-- A sub-3-category of the 3-category of finite tensor categories is the 3-category
`TC^sep` when its objects are the separable tensor categories, its 1-morphisms are the
bimodule categories between separable tensor categories that are semisimple (and finite,
as all 1-morphisms are), its 2-morphisms are all the 2-morphisms between these, and its
3-morphisms are all the 3-morphisms between those.

See more: dsps-dualizable-tensor-categories p.57
See more: dsps-dualizable-tensor-categories p.13 -/
def SubThreeCat.IsTCSep (S : SubThreeCat k) : Prop :=
  SubThreeCat.IsTCSep.Cells S.obj S.one S.two S.three

end TensorCat
