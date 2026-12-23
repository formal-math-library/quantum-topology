/-
The category glued from the bimodule categories of an extension, with its tensor product.
-/
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Published2.TwoGroupHom
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The category glued from invertible bimodule categories

A homomorphism from a finite group `G` to the Brauer–Picard 2-group of a tensor category `C`
consists of bimodule categories `M_g` with products `M_g ⊠ M_h ≃ M_{gh}` and associativity
isomorphisms. These data are glued to an extension of `C` by `G`: the category is the direct sum of
the `M_g`, and two objects of degrees `g` and `h` are multiplied by the product `M_g ⊠ M_h ≃
M_{gh}`.

## Main definitions

* `Published2.TwoGroupHom.Glued F`: the direct sum of the categories `M_g`.
* `Published2.TwoGroupHom.Glued.tensor F`: its tensor product.
-/

noncomputable section

namespace Published2.TwoGroupHom

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u t s

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {S : BimodClass.{w, v, u, t} k C}
  {G : Type s} [Group G] (F : TwoGroupHom S G)

/-- The **glued category** `⨁ M_g` of a homomorphism from a group `G` to the Brauer–Picard 2-group,
which sends `g` to the bimodule category `M_g`: an object is a family of objects `X_g` of `M_g`, and
a morphism is a family of morphisms.

See more: bbcw-symmetry-fractionalization-defects p.165 ; gjs-cyclic-extensions-fusion p.5
Convention: the direct sum of finitely many categories is their product; for an infinite group the families with infinitely many components that are not zero are not excluded. -/
@[implicit_reducible]
def Glued : Type (max s u) :=
  ∀ g : G, (S.toBimod (F.obj g)).carrier

namespace Glued

instance : Category F.Glued :=
  inferInstanceAs (Category (∀ g : G, (S.toBimod (F.obj g)).carrier))

instance hasFiniteBiproducts (g : G) : HasFiniteBiproducts (S.toBimod (F.obj g)).carrier :=
  IsLocallyFinite.hasFiniteBiproducts k _

variable {F}

/-- The product `(x, y) ↦ x ⊠ y` of the components of degrees `g` and `h`, where `g h = m`. -/
abbrev box {g h m : G} (p : g * h = m) :
    (S.toBimod (F.obj g)).carrier ⥤ (S.toBimod (F.obj h)).carrier ⥤ (S.toBimod (F.obj m)).carrier :=
  (F.product p).functor.functor

variable (F) in
/-- The **tensor product** of the glued category: the component of degree `m` of `X ⊗ Y` is the
direct sum of the products `X_g ⊠ Y_h` with `g h = m`.

See more: bbcw-symmetry-fractionalization-defects p.164 ; bbcw-symmetry-fractionalization-defects p.165 -/
def tensor [Finite G] : F.Glued × F.Glued ⥤ F.Glued where
  obj X m := ⨁ fun p : {p : G × G // p.1 * p.2 = m} => ((box p.2).obj (X.1 p.1.1)).obj (X.2 p.1.2)
  map {X Y} f m := biproduct.map fun p : {p : G × G // p.1 * p.2 = m} =>
    ((box p.2).map (f.1 p.1.1)).app (X.2 p.1.2) ≫ ((box p.2).obj (Y.1 p.1.1)).map (f.2 p.1.2)
  map_id X := by
    funext m
    refine biproduct.hom_ext' _ _ fun p => ?_
    rw [biproduct.ι_map]
    change (((box p.2).map (𝟙 _)).app _ ≫ ((box p.2).obj _).map (𝟙 _)) ≫ _ = _ ≫ 𝟙 (⨁ _)
    simp
  map_comp f g := by
    funext m
    refine biproduct.hom_ext' _ _ fun p => ?_
    rw [biproduct.ι_map]
    change (((box p.2).map (_ ≫ _)).app _ ≫ ((box p.2).obj _).map (_ ≫ _)) ≫ _ =
      _ ≫ biproduct.map _ ≫ biproduct.map _
    simp

end Glued

end Published2.TwoGroupHom

end
