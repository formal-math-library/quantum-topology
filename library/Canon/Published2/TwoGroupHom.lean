/-
Homomorphisms from a group to a 2-group of invertible bimodule categories.
-/
import Canon.TensorCat.Picard.BimodClass
import Canon.TensorCat.TC.Adjunction

/-!
# Homomorphisms from a group to the Brauer–Picard 2-group

The extensions of a fusion category `C` by a group `G` are given by the homomorphisms of categorical
2-groups from `G` to `BrPic(C)`: to each `g` belongs an invertible bimodule category `M_g`, these
multiply as the elements of the group do, and the products are associative up to isomorphisms that
satisfy the pentagon.

## Main definition

* `Published2.TwoGroupHom S G`: the homomorphisms from `G` to the 2-group `S`, for instance
  `TensorCat.brauerPicardClass k C` or `TensorCat.picardClass k C`.
-/

namespace Published2

open CategoryTheory MonoidalCategory TensorCat

universe w v u t s

set_option linter.checkUnivs false in
/-- A *homomorphism of categorical 2-groups* from a group `G` to the 2-group `S` of invertible
bimodule categories over `C`: a monoidal functor from `G`, seen as a monoidal 2-groupoid with
identity morphisms only.  It has an object `M_g` of `S` for every `g` in `G`, equivalences
`M_g ⊠ M_h ≃ M_{gh}`, isomorphisms `(x ⊠ y) ⊠ z ≅ x ⊠ (y ⊠ z)` that satisfy the pentagon, and an
equivalence of `C` with `M_1` that carries the tensor product of `C` to the product of `M_1`.

See more: gjs-cyclic-extensions-fusion p.5 ; gjs-cyclic-extensions-fusion p.4 ; egno-tensor-categories p.282
Convention: the equivalence `M_g ⊠ M_h ≃ M_{gh}` is a presentation of `M_{gh}` as the product; products are indexed by equations `g * h = m`, so that no objects have to be identified; the unit laws follow from the identification of `C` with `M_1`, every object being invertible. -/
structure TwoGroupHom {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}
    (S : BimodClass.{w, v, u, t} k C) (G : Type s) [Group G] where
  /-- The object `M_g`. -/
  obj (g : G) : S.Obj
  /-- The product `M_g ⊠ M_h ≃ M_m`, where `m = g h`. -/
  product {g h m : G} (p : g * h = m) :
    FinBimodCat.Composite (S.toBimod (obj g)) (S.toBimod (obj h)) (S.toBimod (obj m))
  /-- It is a product in the 2-group. -/
  isComposite_product {g h m : G} (p : g * h = m) : S.IsComposite (product p)
  /-- The associativity isomorphisms. -/
  assoc {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m) (q' : g * hl = m) :
    BimodClass.AssocIso (product p) (product p') (product q) (product q')
  /-- They satisfy the pentagon. -/
  pentagon {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl) (p₃ : l * n = ln)
      (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln) (p₇ : h * ln = hln)
      (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
      (a : (S.toBimod (obj g)).carrier) (b : (S.toBimod (obj h)).carrier)
      (c : (S.toBimod (obj l)).carrier) (d : (S.toBimod (obj n)).carrier) :
    ((assoc p₄ p₃ p₈ p₉).iso (((product p₁).functor.functor.obj a).obj b) c d).hom ≫
        ((assoc p₁ p₇ p₉ p₁₀).iso a b (((product p₃).functor.functor.obj c).obj d)).hom =
      ((product p₈).functor.functor.map ((assoc p₁ p₂ p₄ p₅).iso a b c).hom).app d ≫
        ((assoc p₅ p₆ p₈ p₁₀).iso a (((product p₂).functor.functor.obj b).obj c) d).hom ≫
          ((product p₁₀).functor.functor.obj a).map ((assoc p₂ p₃ p₆ p₇).iso b c d).hom
  /-- The identification of `C` with `M_1`. -/
  unit : FinBimodCat.regular C ⟶ S.toBimod (obj 1)
  /-- It is an equivalence. -/
  isEquivalence_unit : unit.toFunctor.IsEquivalence
  /-- It carries the tensor product of `C` to the product of `M_1`. -/
  unitIso (a b : (FinBimodCat.regular C).carrier) :
    unit.toFunctor.obj (a ⊗ b : C.carrier) ≅
      ((product (one_mul 1)).functor.functor.obj (unit.toFunctor.obj a)).obj (unit.toFunctor.obj b)
  /-- These isomorphisms are natural and compatible with the balancings and the actions. -/
  isInducedIso_unitIso :
    (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)).IsInducedIso (product (one_mul 1))
      unit unit unit unitIso

end Published2
