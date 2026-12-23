/-
The data that determine a graded extension of a finite tensor category.
-/
import Canon.TensorCat.Picard.BimodClass

/-!
# Extension data

Etingof, Nikshych and Ostrik classify the extensions of a fusion category `C` graded by a group `G`
by the homomorphisms of categorical 2-groups from `G` to the Brauer–Picard 2-group of `C`.

* `Published5.ExtensionData C G`: such a homomorphism, written out.
-/

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

/-- The data of a `G`-extension of `C`: a homomorphism of categorical 2-groups from `G` to the
Brauer–Picard 2-group of `C`. It consists of
* a finite `C`-bimodule category `M g` for every `g`;
* equivalences `M g ⊠ M h ≃ M (g h)` of bimodule categories, given by universal balanced functors
  `(x, y) ↦ x ⊠ y` from `M g × M h` to `M (g h)`;
* isomorphisms `(x ⊠ y) ⊠ z ≅ x ⊠ (y ⊠ z)` of bimodule functors, which satisfy the pentagon;
* an equivalence `u : C ≃ M 1` of bimodule categories;
* isomorphisms `c ⊙ x ≅ u c ⊠ x` and `x ⊙ c ≅ x ⊠ u c` of bimodule functors, for all `M g`, which
  satisfy the triangle.

So every `M g` is invertible, with inverse `M g⁻¹`. Equivalent data are not identified.

Convention: `C` is any finite tensor category and `G` any group; the source takes a fusion category and a finite group.

See more: gjs-cyclic-extensions-fusion p.5
See more: gjs-cyclic-extensions-fusion p.4
See more: egno-tensor-categories p.282 -/
structure ExtensionData (C : FinTensorCat.{w, w, w + 1} k) (G : Type w) [Group G] where
  /-- The bimodule category of degree `g`. -/
  component (g : G) : FinBimodCat k C C
  /-- The product of two degrees. -/
  product {g h m : G} (p : g * h = m) :
    FinBimodCat.Composite (component g) (component h) (component m)
  /-- The associativity isomorphisms. -/
  assoc {f g h a b m : G} (p : f * g = a) (q : a * h = m) (p' : g * h = b) (q' : f * b = m) :
    BimodClass.AssocIso (product p) (product q) (product p') (product q')
  /-- The pentagon. -/
  pentagon {f g h l a b c d e m : G} (p₁ : f * g = a) (p₂ : g * h = b) (p₃ : h * l = c)
      (p₄ : a * h = d) (p₅ : f * b = d) (p₆ : b * l = e) (p₇ : g * c = e) (p₈ : d * l = m)
      (p₉ : a * c = m) (p₁₀ : f * e = m) (w : (component f).carrier) (x : (component g).carrier)
      (y : (component h).carrier) (z : (component l).carrier) :
    ((product p₈).functor.functor.map ((assoc p₁ p₄ p₂ p₅).iso w x y).hom).app z ≫
        ((assoc p₅ p₈ p₆ p₁₀).iso w (((product p₂).functor.functor.obj x).obj y) z).hom ≫
          ((product p₁₀).functor.functor.obj w).map ((assoc p₂ p₆ p₃ p₇).iso x y z).hom =
      ((assoc p₄ p₈ p₃ p₉).iso (((product p₁).functor.functor.obj w).obj x) y z).hom ≫
        ((assoc p₁ p₉ p₇ p₁₀).iso w x (((product p₃).functor.functor.obj y).obj z)).hom
  /-- The equivalence of `C` with the part of degree one. -/
  unit : FinBimodCat.regular C ⟶ component 1
  /-- It is an equivalence. -/
  unit_isEquivalence : unit.toFunctor.IsEquivalence
  /-- The unit isomorphisms on the left. -/
  leftUnit {g : G} (c : C.carrier) (x : (component g).carrier) :
    c ⊙ₗ x ≅ ((product (one_mul g)).functor.functor.obj (unit.toFunctor.obj c)).obj x
  /-- They are isomorphisms of bimodule functors. -/
  isInducedIso_leftUnit (g : G) :
    (FinBimodCat.Composite.leftUnit (component g)).IsInducedIso (product (one_mul g)) unit (𝟙 _)
      (𝟙 _) leftUnit
  /-- The unit isomorphisms on the right. -/
  rightUnit {g : G} (x : (component g).carrier) (c : C.carrier) :
    x ⊙ᵣ c ≅ ((product (mul_one g)).functor.functor.obj x).obj (unit.toFunctor.obj c)
  /-- They are isomorphisms of bimodule functors. -/
  isInducedIso_rightUnit (g : G) :
    (FinBimodCat.Composite.rightUnit (component g)).IsInducedIso (product (mul_one g)) (𝟙 _) unit
      (𝟙 _) rightUnit
  /-- The triangle. -/
  triangle {g h m : G} (p : g * h = m) (x : (component g).carrier) (c : C.carrier)
      (y : (component h).carrier) :
    ((product p).functor.functor.map (rightUnit x c).hom).app y ≫
        ((assoc (mul_one g) p (one_mul h) p).iso x (unit.toFunctor.obj c) y).hom =
      ((product p).functor.balancing x c y).hom ≫
        ((product p).functor.functor.obj x).map (leftUnit c y).hom

end Published5
