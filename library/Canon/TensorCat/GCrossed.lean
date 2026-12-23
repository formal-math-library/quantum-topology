/-
Braided G-crossed categories and their equivalences.
-/
import Canon.TensorCat.Graded
import Canon.TensorCat.GroupAction

/-!
# Braided G-crossed categories

A braided `G`-crossed category is a linear monoidal category with a grading by the group `G`,
an action of `G`, and a braiding that is twisted by the action: for `X` homogeneous of degree
`g` it exchanges `X ⊗ Y` with `T_g(Y) ⊗ X`.

* `TensorCat.BraidedGCrossed k G C`: a braided `G`-crossed structure on the `k`-linear
  monoidal category `C`.
* `TensorCat.BraidedGCrossed.IsEquivalent S S'`: the two braided `G`-crossed categories are
  equivalent.

The category is not asked to be a fusion category; statements about braided `G`-crossed fusion
categories add `TensorCat.IsFusion k C`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open Functor.OplaxMonoidal

universe w w' v v' u u'

/-- A braided `G`-crossed structure on a `k`-linear monoidal category `C`, for a group `G`:

* a grading of `C` by `G`, with components `C_g`;
* an action of `G` on `C` by `k`-linear monoidal autoequivalences `T_g`, with `T_g` sending
  `C_h` into `C_{g h g⁻¹}`;
* for every `g`, every `X` in `C_g` and every object `Y`, an isomorphism
  `c_{X,Y} : X ⊗ Y ≅ T_g(Y) ⊗ X`, natural in `X` and in `Y`,

such that three diagrams commute. Writing `γ_{g,h} : T_g T_h ≅ T_{gh}` for the isomorphisms of
the action and `δ` for the inverse of the tensor structure `T_g(Y) ⊗ T_g(Z) ≅ T_g(Y ⊗ Z)`:

* for `X` in `C_g`: `c_{X, Y ⊗ Z}` followed by `δ ⊗ X` is `c_{X,Y}` on the first two factors
  followed by `c_{X,Z}` on the last two (with associators in between);
* for `X` in `C_g` and `Y` in `C_h`: `c_{X ⊗ Y, Z}` followed by the inverse of `γ_{g,h}` at
  `Z` is `c_{Y,Z}` on the last two factors followed by `c_{X, T_h(Z)}` on the first two;
* for `X` in `C_h`: applying `T_g` to `c_{X,Y}` agrees with `c_{T_g(X), T_g(Y)}`, once
  `T_g T_h(Y)` and `T_{g h g⁻¹} T_g(Y)` are both sent to `T_{gh}(Y)` by the isomorphisms `γ`.

Convention: `C` is any `k`-linear monoidal category, fusion categories being the source's case; the braiding takes the proof that `X` has degree `g` as an argument, and for a zero object, which has every degree, each of its values is an isomorphism between zero objects.

See more: egno-tensor-categories p.270
See more: egno-tensor-categories p.271
See more: dgno-braided-fusion-i p.48 -/
structure BraidedGCrossed (k : Type w) [Field k] (G : Type w') [Group G] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] where
  /-- The grading of the category by the group. -/
  grading : Grading G C
  /-- The action of the group on the category. -/
  action : GroupAction G C
  /-- The crossed braiding `c_{X,Y}`, for `X` homogeneous of degree `g`. -/
  braiding (g : G) (X : C) (hX : grading.component g X) (Y : C) :
    X ⊗ Y ≅ (action.F g).obj Y ⊗ X
  /-- The functors of the action are additive. -/
  map_add (g : G) {X Y : C} (f f' : X ⟶ Y) :
    (action.F g).map (f + f') = (action.F g).map f + (action.F g).map f'
  /-- The functors of the action are linear over `k`. -/
  map_smul (g : G) (a : k) {X Y : C} (f : X ⟶ Y) :
    (action.F g).map (a • f) = a • (action.F g).map f
  /-- The functor of `g` sends objects of degree `h` to objects of degree `g * h * g⁻¹`. -/
  map_component (g h : G) (X : C) (hX : grading.component h X) :
    grading.component (g * h * g⁻¹) ((action.F g).obj X)
  /-- The crossed braiding is natural in its first argument. -/
  braiding_naturality_left (g : G) {X X' : C} (hX : grading.component g X)
    (hX' : grading.component g X') (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (braiding g X' hX' Y).hom = (braiding g X hX Y).hom ≫ (action.F g).obj Y ◁ f
  /-- The crossed braiding is natural in its second argument. -/
  braiding_naturality_right (g : G) (X : C) (hX : grading.component g X) {Y Y' : C}
    (f : Y ⟶ Y') :
    X ◁ f ≫ (braiding g X hX Y').hom = (braiding g X hX Y).hom ≫ (action.F g).map f ▷ X
  /-- The crossed braiding with a tensor product in the second argument. -/
  hexagon_forward (g : G) (X : C) (hX : grading.component g X) (Y Z : C) :
    (α_ X Y Z).hom ≫ (braiding g X hX (Y ⊗ Z)).hom ≫ δ (action.F g) Y Z ▷ X ≫
        (α_ ((action.F g).obj Y) ((action.F g).obj Z) X).hom =
      (braiding g X hX Y).hom ▷ Z ≫ (α_ ((action.F g).obj Y) X Z).hom ≫
        (action.F g).obj Y ◁ (braiding g X hX Z).hom
  /-- The crossed braiding with a tensor product in the first argument. -/
  hexagon_reverse (g h : G) (X Y : C) (hX : grading.component g X)
    (hY : grading.component h Y) (Z : C) :
    (α_ X Y Z).inv ≫ (braiding (g * h) (X ⊗ Y) (grading.tensor_mem hX hY) Z).hom ≫
        (action.γ g h).inv.app Z ▷ (X ⊗ Y) ≫
        (α_ ((action.F g).obj ((action.F h).obj Z)) X Y).inv =
      X ◁ (braiding h Y hY Z).hom ≫ (α_ X ((action.F h).obj Z) Y).inv ≫
        (braiding g X hX ((action.F h).obj Z)).hom ▷ Y
  /-- The crossed braiding is compatible with the action. -/
  braiding_action (g h : G) (X : C) (hX : grading.component h X) (Y : C) :
    (action.F g).map (braiding h X hX Y).hom ≫ δ (action.F g) ((action.F h).obj Y) X ≫
        (action.γ g h).hom.app Y ▷ (action.F g).obj X =
      δ (action.F g) X Y ≫
        (braiding (g * h * g⁻¹) ((action.F g).obj X) (map_component g h X hX)
          ((action.F g).obj Y)).hom ≫
        ((action.γ (g * h * g⁻¹) g).hom.app Y ≫
          eqToHom (congrArg (fun m => (action.F m).obj Y) (inv_mul_cancel_right (g * h) g))) ▷
            (action.F g).obj X

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Two braided `G`-crossed categories are equivalent when there is a tensor functor `F`
between them which is an equivalence of categories and respects the three structures:

* `F` sends objects of degree `g` to objects of degree `g`;
* there are monoidal isomorphisms `η_g : F T_g ≅ T'_g F`, compatible with the isomorphisms
  `γ_{g,h}` of the two actions;
* `F` carries the crossed braiding `c_{X,Y}` to `c'_{F X, F Y}`, the objects `F (T_g Y)` and
  `T'_g (F Y)` being identified by `η_g`.

See more: standard textbooks -/
def IsEquivalent (S : BraidedGCrossed k G C) (S' : BraidedGCrossed k G D) : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Monoidal)
    (hF : ∀ (g : G) (X : C), S.grading.component g X → S'.grading.component g (F.obj X))
    (η : ∀ g : G, S.action.F g ⋙ F ≅ F ⋙ S'.action.F g),
    IsTensorFunctor k F ∧ F.IsEquivalence ∧
    (∀ g : G, NatTrans.IsMonoidal (η g).hom) ∧
    (∀ (g h : G) (X : C),
      (η g).hom.app ((S.action.F h).obj X) ≫ (S'.action.F g).map ((η h).hom.app X) ≫
          (S'.action.γ g h).hom.app (F.obj X) =
        F.map ((S.action.γ g h).hom.app X) ≫ (η (g * h)).hom.app X) ∧
    ∀ (g : G) (X : C) (hX : S.grading.component g X) (Y : C),
      F.map (S.braiding g X hX Y).hom ≫ δ F ((S.action.F g).obj Y) X ≫
          (η g).hom.app Y ▷ F.obj X =
        δ F X Y ≫ (S'.braiding g (F.obj X) (hF g X hX) (F.obj Y)).hom

end BraidedGCrossed

end TensorCat
