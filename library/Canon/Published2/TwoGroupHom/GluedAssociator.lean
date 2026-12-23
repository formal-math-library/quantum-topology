/-
The associativity isomorphisms of the category glued from invertible bimodule categories.
-/
import Canon.Lemmas.Links2.TwoGroupHom.GluedTensor

/-!
# Associativity in a glued category

The tensor product of the category glued from the bimodule categories `M_g` of a homomorphism from a
finite group to the Brauer–Picard 2-group is associative: on the summand `(X_g ⊠ Y_h) ⊠ Z_l` the
associativity isomorphism is the one of the homomorphism.

## Main definition

* `Published2.TwoGroupHom.Glued.associator X Y Z`: the isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`.
-/

noncomputable section

namespace Published2.TwoGroupHom.Glued

open CategoryTheory TensorCat

universe w v u t s

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {S : BimodClass.{w, v, u, t} k C}
  {G : Type s} [Group G] {F : TwoGroupHom S G} [Finite G] {X Y Z : F.Glued}

private def assocHom (X Y Z : F.Glued) (m : G) :
    (tensor F).obj ((tensor F).obj (X, Y), Z) m ⟶ (tensor F).obj (X, (tensor F).obj (Y, Z)) m :=
  descLeft X Y Z fun {g h _ l} p p' =>
    ((F.assoc p rfl p' (by rw [← mul_assoc, p, p'])).iso (X g) (Y h) (Z l)).hom ≫ ιRight X Y Z rfl _

private theorem ιLeft_assocHom {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl)
    (p' : gh * l = m) (q' : g * hl = m) :
    ιLeft X Y Z p p' ≫ assocHom X Y Z m =
      ((F.assoc p q p' q').iso (X g) (Y h) (Z l)).hom ≫ ιRight X Y Z q q' := by
  subst q
  exact ιLeft_descLeft _ p p'

private def assocInv (X Y Z : F.Glued) (m : G) :
    (tensor F).obj (X, (tensor F).obj (Y, Z)) m ⟶ (tensor F).obj ((tensor F).obj (X, Y), Z) m :=
  descRight X Y Z fun {g h l _} q q' =>
    ((F.assoc rfl q (by rw [mul_assoc, q, q']) q').iso (X g) (Y h) (Z l)).inv ≫ ιLeft X Y Z rfl _

private theorem ιRight_assocInv {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl)
    (p' : gh * l = m) (q' : g * hl = m) :
    ιRight X Y Z q q' ≫ assocInv X Y Z m =
      ((F.assoc p q p' q').iso (X g) (Y h) (Z l)).inv ≫ ιLeft X Y Z p p' := by
  subst p
  exact ιRight_descRight _ q q'

/-- The **associativity isomorphism** `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` of the glued category: it sends
the summand `(X_g ⊠ Y_h) ⊠ Z_l` to the summand `X_g ⊠ (Y_h ⊠ Z_l)` by the associativity isomorphism
of the homomorphism `F`.

See more: bbcw-symmetry-fractionalization-defects p.164
See more: standard notion (Etingof, Nikshych and Ostrik, Fusion categories and homotopy theory, §8) -/
def associator (X Y Z : F.Glued) :
    (tensor F).obj ((tensor F).obj (X, Y), Z) ≅ (tensor F).obj (X, (tensor F).obj (Y, Z)) :=
  Pi.isoMk fun m =>
    { hom := assocHom X Y Z m
      inv := assocInv X Y Z m
      hom_inv_id := hom_ext_left fun {g h a l} p p' => by
        have q' : g * (h * l) = m := by rw [← mul_assoc, p, p']
        rw [← Category.assoc, ιLeft_assocHom p rfl p' q', Category.assoc,
          ιRight_assocInv p rfl p' q', Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := hom_ext_right fun {g h l b} q q' => by
        have p' : g * h * l = m := by rw [mul_assoc, q, q']
        rw [← Category.assoc, ιRight_assocInv rfl q p' q', Category.assoc,
          ιLeft_assocHom rfl q p' q', Iso.inv_hom_id_assoc, Category.comp_id] }

/-- The restriction of the associativity isomorphism to a summand. -/
@[reassoc]
theorem ι_associator (X Y Z : F.Glued) {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl)
    (p' : gh * l = m) (q' : g * hl = m) :
    ((box p').map (ι X Y p)).app (Z l) ≫ ι _ Z p' ≫ (associator X Y Z).hom m =
      ((F.assoc p q p' q').iso (X g) (Y h) (Z l)).hom ≫ ((box q').obj (X g)).map (ι Y Z q) ≫
        ι X _ q' :=
  (Category.assoc _ _ _).symm.trans (ιLeft_assocHom p q p' q')

end Published2.TwoGroupHom.Glued

end
