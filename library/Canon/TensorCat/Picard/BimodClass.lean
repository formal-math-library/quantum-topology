/-
Categorical 2-subgroups of the Brauer–Picard 2-group: their categorical group and their
classifying simplicial set.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.TensorCat.BimoduleAssociator
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.TC.Adjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Categorical 2-subgroups of the Brauer–Picard 2-group

The Brauer–Picard and Picard 2-groups of a finite tensor category `C` are 2-subgroups of the
3-category of finite bimodule categories over `C`, differing in which invertible bimodule
categories, equivalences and products belong to them. A `TensorCat.BimodClass k C` is such a
2-subgroup, given inside bimodule categories. For it:

* `TensorCat.BimodClass.GroupPresentation S P`: the monoidal category `P` is the categorical
  group of `S`, with the classes of equivalences up to isomorphism as morphisms.
* `TensorCat.BimodClass.sSet S`: the nerve of `S` under the product, the classifying simplicial
  set of the 2-group. A simplex of dimension `n` has a bimodule category on each pair `i ≤ j` of
  vertices, a composite on each triple, an associativity isomorphism on each quadruple, and the
  pentagon holds on each quintuple. A degenerate pair carries `C` up to equivalence.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u t

set_option linter.checkUnivs false in
/-- A categorical 2-subgroup of the Brauer–Picard 2-group of `C`, not required to be full, with
objects named by a family that may repeat (so, strictly, a 2-group mapped to `BrPic(C)`): a
collection of bimodule categories over `C` with a unit equivalent to `C`, closed under products
and inverses, hence of invertible ones; a replete subgroupoid of the bimodule equivalences
between them, with all isomorphisms of these as 3-cells; and, as products are given by universal
properties, the composites `M, N → P` that exhibit `P` as the product inside the 2-subgroup.
These composites are stable under the equivalences of the 2-subgroup, every object is its own
product with the unit on either side, and the equivalences that the composites induce and their
associativity equivalences belong to it.

See more: gjs-cyclic-extensions-fusion p.6
See more: egno-tensor-categories p.282
See more: gjs-cyclic-extensions-fusion p.4
Convention: generalises BrPic(C), the case of all invertible bimodules, equivalences and products, to any categorical 2-group (p.4) of such cells: need not be full, as Pic(C) is not, given by membership of these three; objects are a family, which may name one category twice unjoined; inverses are two products. -/
structure BimodClass (k : Type w) [Field k] (C : FinTensorCat.{w, v, u} k) where
  /-- The objects. -/
  Obj : Type t
  /-- The bimodule category of an object. -/
  toBimod : Obj → FinBimodCat k C C
  /-- The unit object. -/
  unit : Obj
  /-- The unit is `C` as a bimodule category over itself, up to equivalence. -/
  unit_isEquivalent : (toBimod unit).IsEquivalent (FinBimodCat.regular C)
  /-- The bimodule functors in the 2-subgroup. -/
  IsHom {M N : Obj} : (toBimod M ⟶ toBimod N) → Prop
  /-- They are equivalences. -/
  isEquivalence_of_isHom {M N : Obj} {F : toBimod M ⟶ toBimod N} :
    IsHom F → F.toFunctor.IsEquivalence
  /-- Identities belong to it. -/
  isHom_id (M : Obj) : IsHom (𝟙 (toBimod M))
  /-- It is closed under composition. -/
  isHom_comp {M N P : Obj} {F : toBimod M ⟶ toBimod N} {F' : toBimod N ⟶ toBimod P} :
    IsHom F → IsHom F' → IsHom (F ≫ F')
  /-- It is closed under isomorphisms. -/
  isHom_of_iso {M N : Obj} {F F' : toBimod M ⟶ toBimod N} : (F ≅ F') → IsHom F → IsHom F'
  /-- It is closed under inverses. -/
  isHom_inverse {M N : Obj} {F : toBimod M ⟶ toBimod N} {J : toBimod N ⟶ toBimod M} :
    IsHom F → (F ≫ J ≅ 𝟙 _) → (J ≫ F ≅ 𝟙 _) → IsHom J
  /-- The composites that are products in the 2-subgroup. -/
  IsComposite {M N P : Obj} :
    FinBimodCat.Composite (toBimod M) (toBimod N) (toBimod P) → Prop
  /-- Two objects have a product. -/
  exists_isComposite (M N : Obj) :
    ∃ (P : Obj) (c : FinBimodCat.Composite (toBimod M) (toBimod N) (toBimod P)), IsComposite c
  /-- Every object has an inverse, with both products the unit. -/
  exists_inverse_obj (M : Obj) :
    ∃ (N : Obj) (c : FinBimodCat.Composite (toBimod M) (toBimod N) (toBimod unit))
      (c' : FinBimodCat.Composite (toBimod N) (toBimod M) (toBimod unit)),
      IsComposite c ∧ IsComposite c'
  /-- The left unit law. -/
  exists_leftUnit (M : Obj) :
    ∃ c : FinBimodCat.Composite (toBimod unit) (toBimod M) (toBimod M), IsComposite c
  /-- The right unit law. -/
  exists_rightUnit (M : Obj) :
    ∃ c : FinBimodCat.Composite (toBimod M) (toBimod unit) (toBimod M), IsComposite c
  /-- A product followed by an equivalence of the 2-subgroup is a product. -/
  isComposite_postcomp {M N L L' : Obj}
    {c : FinBimodCat.Composite (toBimod M) (toBimod N) (toBimod L)}
    {K : toBimod L ⟶ toBimod L'} (hK : IsHom K) :
    IsComposite c → IsComposite (c.postcomp K (isEquivalence_of_isHom hK))
  /-- The functors induced between products by members belong to the 2-subgroup. -/
  isHom_of_isInduced {M N L M' N' L' : Obj}
    {c : FinBimodCat.Composite (toBimod M) (toBimod N) (toBimod L)}
    {c' : FinBimodCat.Composite (toBimod M') (toBimod N') (toBimod L')}
    {F : toBimod M ⟶ toBimod M'} {G : toBimod N ⟶ toBimod N'} {H : toBimod L ⟶ toBimod L'} :
    IsComposite c → IsComposite c' → IsHom F → IsHom G → c.IsInduced c' F G H → IsHom H
  /-- The associativity equivalences of products belong to the 2-subgroup. -/
  isHom_of_isAssociator {M N K P Q X Y : Obj}
    {cP : FinBimodCat.Composite (toBimod M) (toBimod N) (toBimod P)}
    {cX : FinBimodCat.Composite (toBimod P) (toBimod K) (toBimod X)}
    {cQ : FinBimodCat.Composite (toBimod N) (toBimod K) (toBimod Q)}
    {cY : FinBimodCat.Composite (toBimod M) (toBimod Q) (toBimod Y)}
    {a : toBimod X ⟶ toBimod Y} :
    IsComposite cP → IsComposite cX → IsComposite cQ → IsComposite cY →
      FinBimodCat.Composite.IsAssociator cP cX cQ cY a → IsHom a

namespace BimodClass

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} (S : BimodClass.{w, v, u, t} k C)

/-- An equivalence of the 2-subgroup. -/
def IsEquiv {M N : S.Obj} (F : S.toBimod M ⟶ S.toBimod N) : Prop :=
  S.IsHom F ∧ F.toFunctor.IsEquivalence

set_option linter.checkUnivs false in
/-- The monoidal category `P` presented as the categorical group of the 2-subgroup `S`, its
truncation: the Brauer–Picard categorical group of invertible bimodule categories for all of
`BrPic(C)`, the Picard categorical group for `Pic(C)`. It is a groupoid whose objects are invertible
for the tensor product and name the objects of `S`, every one up to equivalence; whose morphisms are
in bijection with the isomorphism classes of the equivalences of `S`, respecting identities and
composition; with a tensor product that is the product of `S`, also on morphisms, with the
associativity equivalences as associator, and with a unit that is `C` by an equivalence, unique up
to isomorphism, under which the unitor at the unit is the multiplication `C ⊠ C ≃ C`.

See more: gjs-cyclic-extensions-fusion p.5
See more: egno-tensor-categories p.282
See more: bbcw-symmetry-fractionalization-defects p.164
Convention: stated for any 2-subgroup S (all of BrPic(C) gives the truncation of BrPic(C), Pic(C) that of Pic(C)); given up to monoidal equivalence, products by universal properties; identities and composites up to unspecified isomorphism, morphisms being classes; the unit constraint is by equation. -/
structure GroupPresentation (P : Type*) [Category P] [MonoidalCategory P] where
  /-- Morphisms are invertible, and so is every object for the tensor product. -/
  isCategoricalGroup : IsCategoricalGroup P
  /-- The object named by an object of `P`. -/
  obj : P → S.Obj
  /-- A representative of the class of equivalences named by a morphism. -/
  map {X Y : P} (f : X ⟶ Y) : S.toBimod (obj X) ⟶ S.toBimod (obj Y)
  /-- It is an allowed equivalence. -/
  map_isEquiv {X Y : P} (f : X ⟶ Y) : S.IsEquiv (map f)
  /-- Identities name identities. -/
  map_id (X : P) : Nonempty (map (𝟙 X) ≅ 𝟙 (S.toBimod (obj X)))
  /-- Composites name composites. -/
  map_comp {X Y Z : P} (f : X ⟶ Y) (g : Y ⟶ Z) : Nonempty (map (f ≫ g) ≅ map f ≫ map g)
  /-- Morphisms that name isomorphic equivalences are equal. -/
  map_injective {X Y : P} {f g : X ⟶ Y} : Nonempty (map f ≅ map g) → f = g
  /-- Every class of allowed equivalences is named. -/
  map_surjective {X Y : P} (F : S.toBimod (obj X) ⟶ S.toBimod (obj Y)) :
    S.IsEquiv F → ∃ f : X ⟶ Y, Nonempty (map f ≅ F)
  /-- Every object of `S` is named up to equivalence. -/
  exists_obj (M : S.Obj) : ∃ (X : P) (F : S.toBimod (obj X) ⟶ S.toBimod M), S.IsEquiv F
  /-- The unit object names the unit. -/
  exists_unit : ∃ F : S.toBimod (obj (𝟙_ P)) ⟶ S.toBimod S.unit, S.IsEquiv F
  /-- The tensor product is the composite. -/
  tensor (X Y : P) :
    FinBimodCat.Composite (S.toBimod (obj X)) (S.toBimod (obj Y)) (S.toBimod (obj (X ⊗ Y)))
  /-- The composites are allowed ones. -/
  tensor_isComposite (X Y : P) : S.IsComposite (tensor X Y)
  /-- The tensor product of morphisms is the induced functor. -/
  map_tensor {X X' Y Y' : P} (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensor X Y).IsInduced (tensor X' Y') (map f) (map g) (map (f ⊗ₘ g))
  /-- The associator is the associativity equivalence of the composites. -/
  map_associator (X Y Z : P) :
    FinBimodCat.Composite.IsAssociator (tensor X Y) (tensor (X ⊗ Y) Z) (tensor Y Z)
      (tensor X (Y ⊗ Z)) (map (α_ X Y Z).hom)
  /-- The unit object is `C`, by an equivalence that carries the unitor to the multiplication. -/
  exists_unitor :
    ∃ U : S.toBimod (obj (𝟙_ P)) ⟶ FinBimodCat.regular C, U.toFunctor.IsEquivalence ∧
      (tensor (𝟙_ P) (𝟙_ P)).IsInduced
        (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) U U (map (λ_ (𝟙_ P)).hom ≫ U)

variable {S}

/-- An associativity isomorphism between two double composites with the same target: a family
`(m ⊠ n) ⊠ x ≅ m ⊠ (n ⊠ x)`, natural, compatible with the two balancings and with the two outer
actions.

See more: dsps-dualizable-tensor-categories p.42
Convention: a 3-morphism filling the associativity square of chosen presentations, with the target composite the same on both sides. -/
structure AssocIso {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
    (cP : FinBimodCat.Composite M₁ M₂ M₁₂) (cX : FinBimodCat.Composite M₁₂ M₃ X)
    (cQ : FinBimodCat.Composite M₂ M₃ M₂₃) (cY : FinBimodCat.Composite M₁ M₂₃ X) where
  /-- The isomorphisms. -/
  iso (m : M₁.carrier) (n : M₂.carrier) (x : M₃.carrier) :
    (cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x ≅
      (cY.functor.functor.obj m).obj ((cQ.functor.functor.obj n).obj x)
  /-- They are natural. -/
  iso_naturality {m m' : M₁.carrier} {n n' : M₂.carrier} {x x' : M₃.carrier}
      (f : m ⟶ m') (g : n ⟶ n') (h : x ⟶ x') :
    (cX.functor.functor.map ((cP.functor.functor.map f).app n ≫
          (cP.functor.functor.obj m').map g)).app x ≫
        (cX.functor.functor.obj ((cP.functor.functor.obj m').obj n')).map h ≫
          (iso m' n' x').hom =
      (iso m n x).hom ≫ (cY.functor.functor.map f).app ((cQ.functor.functor.obj n).obj x) ≫
        (cY.functor.functor.obj m').map
          ((cQ.functor.functor.map g).app x ≫ (cQ.functor.functor.obj n').map h)
  /-- They carry the balancing of the first middle category over. -/
  iso_balancing_left (m : M₁.carrier) (β : C.carrier) (n : M₂.carrier) (x : M₃.carrier) :
    (cX.functor.functor.map (cP.functor.balancing m β n).hom).app x ≫
        (iso m (β ⊙ₗ n) x).hom ≫
          (cY.functor.functor.obj m).map (δₗ (cQ.functor.functor.flip.obj x) β n) =
      (iso (m ⊙ᵣ β) n x).hom ≫
        (cY.functor.balancing m β ((cQ.functor.functor.obj n).obj x)).hom
  /-- They carry the balancing of the second middle category over. -/
  iso_balancing_right (m : M₁.carrier) (n : M₂.carrier) (γ : C.carrier) (x : M₃.carrier) :
    (cX.functor.functor.map (δᵣ (cP.functor.functor.obj m) n γ)).app x ≫
        (cX.functor.balancing ((cP.functor.functor.obj m).obj n) γ x).hom ≫
          (iso m n (γ ⊙ₗ x)).hom =
      (iso m (n ⊙ᵣ γ) x).hom ≫
        (cY.functor.functor.obj m).map (cQ.functor.balancing n γ x).hom
  /-- They commute with the left action. -/
  iso_left (α : C.carrier) (m : M₁.carrier) (n : M₂.carrier) (x : M₃.carrier) :
    (cX.functor.functor.map (δₗ (cP.functor.functor.flip.obj n) α m)).app x ≫
        δₗ (cX.functor.functor.flip.obj x) α ((cP.functor.functor.obj m).obj n) ≫
          α ⊴ₗ (iso m n x).hom =
      (iso (α ⊙ₗ m) n x).hom ≫
        δₗ (cY.functor.functor.flip.obj ((cQ.functor.functor.obj n).obj x)) α m
  /-- They commute with the right action. -/
  iso_right (m : M₁.carrier) (n : M₂.carrier) (x : M₃.carrier) (d : C.carrier) :
    δᵣ (cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)) x d ≫
        ((iso m n x).hom ⊵ᵣ d) =
      (iso m n (x ⊙ᵣ d)).hom ≫
        (cY.functor.functor.obj m).map (δᵣ (cQ.functor.functor.obj n) x d) ≫
          δᵣ (cY.functor.functor.obj m) ((cQ.functor.functor.obj n).obj x) d

variable (S)

set_option linter.checkUnivs false in
/-- A simplex of the nerve of the 2-group `S` with vertices `ι`: a pseudofunctor from the order
`ι` to `S` seen as a 3-groupoid with one object. It has an object of `S` on each edge, a product of
`S` on each triangle, which is an equivalence from the tensor product of two edges to the third,
and an associativity isomorphism on each tetrahedron, with the pentagon on each 4-simplex. Its
edge from a vertex to itself is the unit, by an equivalence, unique up to isomorphism, that
carries the degenerate triangle to the multiplication `C ⊠ C ≃ C`.

See more: egno-tensor-categories p.282
Convention: unnormalised simplices, as pseudofunctors need not be strictly unital: the unit constraint is an equivalence with `C`, asked to exist and kept as a property, being fixed by its equation. -/
structure Simplex (ι : Type) [Preorder ι] where
  /-- The object on an edge. -/
  edge (i j : ι) (h : i ≤ j) : S.Obj
  /-- The composite on a triangle. -/
  triangle {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    FinBimodCat.Composite (S.toBimod (edge i j p)) (S.toBimod (edge j l q))
      (S.toBimod (edge i l (p.trans q)))
  /-- The composites are allowed ones. -/
  triangle_isComposite {i j l : ι} (p : i ≤ j) (q : j ≤ l) : S.IsComposite (triangle p q)
  /-- The isomorphism on a tetrahedron. -/
  tetrahedron {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    AssocIso (triangle p q) (triangle (p.trans q) r) (triangle q r) (triangle p (q.trans r))
  /-- An edge from a vertex to itself is `C`, compatibly with the multiplication. -/
  exists_unit (i : ι) :
    ∃ U : S.toBimod (edge i i le_rfl) ⟶ FinBimodCat.regular C, U.toFunctor.IsEquivalence ∧
      (triangle (le_refl i) (le_refl i)).IsInduced
        (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) U U U
  /-- The pentagon on five vertices. -/
  pentagon {i j l m n : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n)
      (a : (S.toBimod (edge i j p)).carrier) (b : (S.toBimod (edge j l q)).carrier)
      (c : (S.toBimod (edge l m r)).carrier) (d : (S.toBimod (edge m n s)).carrier) :
    ((tetrahedron (p.trans q) r s).iso (((triangle p q).functor.functor.obj a).obj b) c d).hom ≫
        ((tetrahedron p q (r.trans s)).iso a b (((triangle r s).functor.functor.obj c).obj d)).hom =
      ((triangle ((p.trans q).trans r) s).functor.functor.map
          ((tetrahedron p q r).iso a b c).hom).app d ≫
        ((tetrahedron p (q.trans r) s).iso a (((triangle q r).functor.functor.obj b).obj c) d).hom ≫
          ((triangle p ((q.trans r).trans s)).functor.functor.obj a).map
            ((tetrahedron q r s).iso b c d).hom

/-- A simplex pulled back along a monotone map of vertices. -/
def Simplex.pullback {ι κ : Type} [Preorder ι] [Preorder κ] (x : S.Simplex κ) (f : ι →o κ) :
    S.Simplex ι where
  edge i j p := x.edge (f i) (f j) (f.monotone p)
  triangle p q := x.triangle (f.monotone p) (f.monotone q)
  triangle_isComposite p q := x.triangle_isComposite (f.monotone p) (f.monotone q)
  exists_unit i := x.exists_unit (f i)
  tetrahedron p q r := x.tetrahedron (f.monotone p) (f.monotone q) (f.monotone r)
  pentagon p q r s := x.pentagon (f.monotone p) (f.monotone q) (f.monotone r) (f.monotone s)

set_option linter.checkUnivs false in
/-- The nerve of the 2-group `S` under the product, whose realisation is the classifying space
of that 2-group.

See more: egno-tensor-categories p.282
Convention: the classifying space is the realisation of this simplicial set, defined up to homotopy equivalence. -/
def sSet : SSet where
  obj n := S.Simplex (Fin (n.unop.len + 1))
  map f := ↾fun x => x.pullback S f.unop.toOrderHom

end BimodClass

end TensorCat
