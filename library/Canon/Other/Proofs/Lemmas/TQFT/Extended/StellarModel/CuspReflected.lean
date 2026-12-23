import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Cusp
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Symmetry

/-!
# The reflected cusp of a stellar algebra

Twisting both elbows and turning the zigzag identifies the zigzag on the second strand with the one
on the first; composed with the cusp this is the reflected cusp.
-/

universe u

namespace Canon.StellarStructure

open CategoryTheory Bicategory Alg2
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A)

/-- Both elbows are twisted and the zigzag is turned. -/
noncomputable abbrev reflectIso :
    zigzagSnd (evMor S.context) (coevMor S.context) ≅
      zigzagFst (evMor S.context) (coevMor S.context) :=
  whiskerLeftIso (leftUnitor A).inv
      (whiskerRightIso (tensorIso S.coevTwistIso (Iso.refl (𝟙 A))) _) ≪≫
    whiskerLeftIso (leftUnitor A).inv (whiskerLeftIso _ (whiskerLeftIso (associator A A A).hom
      (whiskerRightIso (tensorIso (Iso.refl (𝟙 A)) S.evTwistIso) _))) ≪≫
    zigzagFlip (evMor S.context) (coevMor S.context)

/-- The reflected cusp. -/
noncomputable def cuspReflIso :
    zigzagSnd (evMor S.context) (coevMor S.context) ≅ 𝟙 A :=
  S.reflectIso ≪≫ S.cuspIso

/-- The pair of elements of the two bimodules in the zigzag on the second strand. -/
noncomputable abbrev reflectedElt (m : space S.context.hom) (n : space S.context.inv) :
    space (zigzagSnd (evMor S.context) (coevMor S.context)) :=
  Gen.gen (M := zigzagSnd (evMor S.context) (coevMor S.context))
    ((((⟨⟩, (⟨⟩, m)), ⟨⟩), (n, ⟨⟩)), ⟨⟩)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Turning a zigzag flips both elements. -/
lemma app_reflectIso_hom (m : space S.context.hom) (n : space S.context.inv) :
    app S.reflectIso.hom (S.reflectedElt m n) = S.cuspElt (S.flip m) (S.flipInv n) :=
  GenIso.app_gen (e := S.reflectIso) ((((⟨⟩, (⟨⟩, m)), ⟨⟩), (n, ⟨⟩)), ⟨⟩)

/-- The reflected cusp pairs the elements with one flipped. -/
lemma app_cuspReflIso_hom (m : space S.context.hom) (n : space S.context.inv) :
    app S.cuspReflIso.hom (S.reflectedElt m n) = unitPairing S.context n (S.flip m) := by
  rw [cuspReflIso, Iso.trans_hom, app_comp, app_reflectIso_hom, app_cuspIso_hom_cuspElt,
    flipInv_flipInv]

/-- Turning back the zigzag born from two elements flips the element of the context. -/
lemma app_reflectIso_inv_cuspInvMap (m : space S.context.hom) (n : space S.context.inv) :
    app S.reflectIso.inv (S.cuspInvMap (cmk S.context.hom S.context.inv n m)) =
      S.reflectedElt (S.flip m) n := by
  rw [cuspInvMap_cmk]
  conv_lhs => rw [← S.flip_flip m, ← S.app_reflectIso_hom (S.flip m) n]
  exact app_inv_app_hom S.reflectIso _

lemma app_cuspReflIso_inv (a : A) :
    app S.cuspReflIso.inv a =
      app S.reflectIso.inv (S.cuspInvMap (app S.context.unit.hom a)) := by
  rw [← S.app_cuspIso_inv a]
  rfl

end Canon.StellarStructure
