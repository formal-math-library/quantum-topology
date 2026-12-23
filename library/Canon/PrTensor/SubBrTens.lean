/-
Sub-4-categories of the Morita 4-category of braided tensor categories, and braided fusion
categories among them.
-/
import Canon.PrTensor.CentralProduct
import Canon.PrTensor.Fusion
import Canon.PrTensor.HComposite
import Canon.PrTensor.IndCompletion
import Canon.PrTensor.InducedFunctor
import Canon.PrTensor.RegularAlgebra

/-!
# Sub-4-categories of the Morita 4-category of braided tensor categories

* `PrTensor.SubBrTens k`: a symmetric monoidal sub-4-category of `BrTens`, given by its
  classes of objects, 1-morphisms, 2-morphisms and 3-morphisms, which contain the unit
  object and the identities and are closed under the monoidal product and under
  composition at each level. The largest one, `⊤`, has all cells: it is `BrTens`.
* `PrTensor.SubBrTens.IsBrFus S`: the sub-4-category `S` is `BrFus`.
-/

namespace PrTensor

open CategoryTheory Bicategory TensorCat

universe u

/-- A sub-4-category of the Morita 4-category `BrTens` of braided tensor categories over `k`
that is closed under the monoidal product and under composition at each level, given by
its cells: a class of objects (braided tensor categories), of 1-morphisms (central algebras),
of 2-morphisms (centered bimodule categories) and of 3-morphisms (centered bimodule
functors), together with every 4-morphism (bimodule transformation) between its
3-morphisms, such that
* the sources and the targets of its cells are in it;
* it contains the unit object, the category of vector spaces, and every Deligne–Kelly
  product of two of its objects;
* it contains the identity 1-morphism of each of its objects, every composite of two of
  its 1-morphisms and every Deligne–Kelly product of two of its 1-morphisms;
* it contains the identity 2-morphism of each of its 1-morphisms, every composite of two
  of its 2-morphisms, along a 1-morphism or along an object, and every Deligne–Kelly
  product of two of its 2-morphisms;
* it contains the identity functor of each of its 2-morphisms, the composite of any two of
  its 3-morphisms, every functor that two of its 3-morphisms induce between composites of
  2-morphisms, along a 1-morphism or along an object, and every Deligne–Kelly product of
  two of its 3-morphisms.

Convention: composites and products are taken through their presentations; the inclusion is full on 4-morphisms, so closure is asked of objects and of 1-, 2- and 3-morphisms.

See more: brochier-jordan-snyder-dualizability p.8
See more: brochier-jordan-snyder-dualizability p.48 -/
structure SubBrTens (k : Type u) [Field k] where
  /-- The objects of the sub-4-category. -/
  obj : BrTensCat k → Prop
  /-- The 1-morphisms of the sub-4-category. -/
  one : ∀ {A B : BrTensCat k}, CentralAlg A B → Prop
  /-- The 2-morphisms of the sub-4-category. -/
  two : ∀ {A B : BrTensCat k} {C D : CentralAlg A B}, CenteredBimod C D → Prop
  /-- The 3-morphisms of the sub-4-category. -/
  three : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D},
    (M ⟶ N) → Prop
  /-- The source of a 1-morphism is an object. -/
  obj_source {A B : BrTensCat k} {C : CentralAlg A B} (hC : one C) : obj A
  /-- The target of a 1-morphism is an object. -/
  obj_target {A B : BrTensCat k} {C : CentralAlg A B} (hC : one C) : obj B
  /-- The source of a 2-morphism is a 1-morphism. -/
  one_source {A B : BrTensCat k} {C D : CentralAlg A B} {M : CenteredBimod C D}
    (hM : two M) : one C
  /-- The target of a 2-morphism is a 1-morphism. -/
  one_target {A B : BrTensCat k} {C D : CentralAlg A B} {M : CenteredBimod C D}
    (hM : two M) : one D
  /-- The source of a 3-morphism is a 2-morphism. -/
  two_source {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
    {f : M ⟶ N} (hf : three f) : two M
  /-- The target of a 3-morphism is a 2-morphism. -/
  two_target {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
    {f : M ⟶ N} (hf : three f) : two N
  /-- The category of vector spaces is an object. -/
  obj_vect : obj (BrTensCat.vect k)
  /-- A Deligne–Kelly product of two objects is an object. -/
  obj_product {X Y P : BrTensCat k} (T : BrTensCat.Product X Y P) (hX : obj X)
    (hY : obj Y) : obj P
  /-- The identity 1-morphism of an object is a 1-morphism. -/
  one_regular {X : BrTensCat k} (hX : obj X) : one (CentralAlg.regular X)
  /-- A composite of two 1-morphisms is a 1-morphism. -/
  one_composite {X Y Z : BrTensCat k} {C : CentralAlg X Y} {D : CentralAlg Y Z}
    {E : CentralAlg X Z} (c : CentralAlg.Composite C D E) (hC : one C) (hD : one D) : one E
  /-- A Deligne–Kelly product of two 1-morphisms is a 1-morphism. -/
  one_product {X Y X' Y' XX YY : BrTensCat k} {C : CentralAlg X Y} {C' : CentralAlg X' Y'}
    {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY} {E : CentralAlg XX YY}
    (P : CentralAlg.Product C C' PX PY E) (hC : one C) (hC' : one C') : one E
  /-- The identity 2-morphism of a 1-morphism is a 2-morphism. -/
  two_regular {X Y : BrTensCat k} {C : CentralAlg X Y} (hC : one C) :
    two (CenteredBimod.regular C)
  /-- A composite of two 2-morphisms along a 1-morphism is a 2-morphism. -/
  two_composite {X Y : BrTensCat k} {C D E : CentralAlg X Y} {M : CenteredBimod C D}
    {N : CenteredBimod D E} {Q : CenteredBimod C E} (c : CenteredBimod.Composite M N Q)
    (hM : two M) (hN : two N) : two Q
  /-- A composite of two 2-morphisms along an object is a 2-morphism. -/
  two_hcomposite {X Y Z : BrTensCat k} {C₁ D₁ : CentralAlg X Y} {C₂ D₂ : CentralAlg Y Z}
    {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂} {CC DD : CentralAlg X Z}
    {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
    {Q : CenteredBimod CC DD} (c : CenteredBimod.HComposite M N cC cD Q) (hM : two M)
    (hN : two N) : two Q
  /-- A Deligne–Kelly product of two 2-morphisms is a 2-morphism. -/
  two_product {X Y X' Y' XX YY : BrTensCat k} {C D : CentralAlg X Y} {C' D' : CentralAlg X' Y'}
    {M : CenteredBimod C D} {M' : CenteredBimod C' D'} {PX : BrTensCat.Product X X' XX}
    {PY : BrTensCat.Product Y Y' YY} {CC DD : CentralAlg XX YY}
    {PC : CentralAlg.Product C C' PX PY CC} {PD : CentralAlg.Product D D' PX PY DD}
    {Q : CenteredBimod CC DD} (P : CenteredBimod.Product M M' PC PD Q) (hM : two M)
    (hM' : two M') : two Q
  /-- The identity functor of a 2-morphism is a 3-morphism. -/
  three_id {X Y : BrTensCat k} {C D : CentralAlg X Y} {M : CenteredBimod C D} (hM : two M) :
    three (𝟙 M)
  /-- The composite of two 3-morphisms is a 3-morphism. -/
  three_comp {X Y : BrTensCat k} {C D : CentralAlg X Y} {M N P : CenteredBimod C D}
    {f : M ⟶ N} {g : N ⟶ P} (hf : three f) (hg : three g) : three (f ≫ g)
  /-- A functor induced between composites of 2-morphisms along a 1-morphism by two
  3-morphisms is a 3-morphism. -/
  three_induced {X Y : BrTensCat k} {C D E : CentralAlg X Y} {M M' : CenteredBimod C D}
    {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E} (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q') {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
    (hh : CenteredBimod.IsInducedFunctor c c' f g h) (hf : three f) (hg : three g) : three h
  /-- A functor induced between composites of 2-morphisms along an object by two
  3-morphisms is a 3-morphism. -/
  three_hinduced {X Y Z : BrTensCat k} {C₁ D₁ : CentralAlg X Y} {C₂ D₂ : CentralAlg Y Z}
    {M M' : CenteredBimod C₁ D₁} {N N' : CenteredBimod C₂ D₂} {CC DD : CentralAlg X Z}
    {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
    {Q Q' : CenteredBimod CC DD} (c : CenteredBimod.HComposite M N cC cD Q)
    (c' : CenteredBimod.HComposite M' N' cC cD Q') {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
    (hh : CenteredBimod.IsHInducedFunctor c c' f g h) (hf : three f) (hg : three g) : three h
  /-- A Deligne–Kelly product of two 3-morphisms is a 3-morphism. -/
  three_product {X Y X' Y' XX YY : BrTensCat k} {C D : CentralAlg X Y}
    {C' D' : CentralAlg X' Y'} {M N : CenteredBimod C D} {M' N' : CenteredBimod C' D'}
    {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY}
    {CC DD : CentralAlg XX YY} {PC : CentralAlg.Product C C' PX PY CC}
    {PD : CentralAlg.Product D D' PX PY DD} {Q R : CenteredBimod CC DD}
    (E : CenteredBimod.Product M M' PC PD Q) (E' : CenteredBimod.Product N N' PC PD R)
    {f : M ⟶ N} {f' : M' ⟶ N'} {h : Q ⟶ R}
    (hh : BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct f.toHom f'.toHom
      h.toHom)
    (hf : three f) (hf' : three f') : three h

namespace SubBrTens

variable {k : Type u} [Field k]

/-- The objects of a sub-4-category. -/
abbrev Obj (S : SubBrTens k) : Type (u + 2) :=
  {X : BrTensCat k // S.obj X}

/-- The 1-morphisms of a sub-4-category between two of its objects. -/
abbrev One (S : SubBrTens k) (X Y : S.Obj) : Type (u + 2) :=
  {C : CentralAlg X.1 Y.1 // S.one C}

/-- The 2-morphisms of a sub-4-category between two of its 1-morphisms. -/
abbrev Two (S : SubBrTens k) {X Y : S.Obj} (C D : S.One X Y) : Type (u + 2) :=
  {M : CenteredBimod C.1 D.1 // S.two M}

/-- The 3-morphisms of a sub-4-category between two of its 2-morphisms. -/
abbrev Three (S : SubBrTens k) {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D) :
    Type (u + 1) :=
  {f : M.1 ⟶ N.1 // S.three f}

/-- The Morita 4-category `BrTens` itself, as the largest of its sub-4-categories: every
braided tensor category, central algebra, centered bimodule category and centered bimodule
functor belongs to it. -/
instance : Top (SubBrTens k) where
  top := by
    refine' { obj := fun _ => True, one := fun _ => True, two := fun _ => True,
              three := fun _ => True, .. } <;> intros <;> trivial

open MonoidalCategory in
/-- The objects of `BrFus`: the braided fusion categories in which the endomorphisms of the
unit object are the scalars, that is the map `k → End (𝟙_ X)`, `a ↦ a • 𝟙`, is a bijection. -/
def IsBrFus.IsObj (X : BrTensCat k) : Prop :=
  IsPrFusion k X.carrier ∧ Function.Bijective (algebraMap k (End (𝟙_ X.carrier)))

/-- The 1-morphisms of `BrFus`: the central algebras whose tensor category is multifusion. -/
def IsBrFus.IsOne {A B : BrTensCat k} (C : CentralAlg A B) : Prop :=
  IsPrMultifusion k C.carrier

/-- The 2-morphisms of `BrFus`: the centered bimodule categories that are finite
semisimple. -/
def IsBrFus.IsTwo {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D) : Prop :=
  IsFiniteSemisimple k M.carrier

/-- The 3-morphisms of `BrFus`: the centered bimodule functors that preserve compact
objects. -/
def IsBrFus.IsThree {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
    (f : M ⟶ N) : Prop :=
  PreservesCompactObjects f.toHom.toBimoduleFunctor.toFunctor

/-- The sub-4-category `S` of `BrTens` is the Morita 4-category `BrFus` of braided fusion
categories over a field of characteristic zero: the field `k` has characteristic zero, and
* the objects of `S` are exactly the braided fusion categories in which the endomorphisms of
  the unit object are the scalars;
* its 1-morphisms between two of its objects are exactly the central algebras whose tensor
  category is multifusion;
* its 2-morphisms between two of its 1-morphisms are exactly the centered bimodule
  categories that are finite semisimple;
* its 3-morphisms between two of its 2-morphisms are exactly the centered bimodule functors
  that preserve compact objects.

Its 4-morphisms are all the bimodule transformations between its 3-morphisms, as for every
sub-4-category given by its cells. Over a field of positive characteristic no sub-4-category
is `BrFus`.

Convention: objects have `End(𝟙) = k`, as the fusion categories over `k` of the literature (Etingof et al., Definition 4.1.1), a hypothesis without which they are not closed under the product; for 1-morphisms `fusion` is read as multifusion, as in Schommer-Pries's survey of dualizability, Definition 22.1

See more: brochier-jordan-snyder-dualizability p.49
See more: brochier-jordan-snyder-dualizability p.7
See more: brochier-jordan-snyder-dualizability p.49
See more: brochier-jordan-snyder-dualizability p.7 -/
def IsBrFus (S : SubBrTens k) : Prop :=
  CharZero k ∧ (∀ X : BrTensCat k, S.obj X ↔ IsBrFus.IsObj X) ∧
    (∀ {X Y : S.Obj} (C : CentralAlg X.1 Y.1), S.one C ↔ IsBrFus.IsOne C) ∧
      (∀ {X Y : S.Obj} {C D : S.One X Y} (M : CenteredBimod C.1 D.1),
        S.two M ↔ IsBrFus.IsTwo M) ∧
        ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : M.1 ⟶ N.1),
          S.three f ↔ IsBrFus.IsThree f

end SubBrTens

end PrTensor
