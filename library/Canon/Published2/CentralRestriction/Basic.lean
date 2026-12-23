import Canon.Lemmas.Links2.CentralRestriction.Action
import Canon.Lemmas.Links2.CentralRestriction.Twist
import Canon.PrTensor.Centered
import Canon.Published2.CentralRestriction.AlgFunctor

/-!
# Restriction of centered bimodule categories

Let `A` and `B` be braided tensor categories. A functor `H` of `A`–`B`-central algebras from `C'` to
`C` lets `C'` act on every left module category over `C`. A centered bimodule category between `C`
and `D` becomes a centered bimodule category between `C'` and `D`, and likewise on the right.

## Main definitions

* `Published2.CentralRestriction.restrictLeft H M`, `restrictRight K M`: the restrictions of a
  centered bimodule category.
-/

namespace Published2.CentralRestriction

open CategoryTheory MonoidalCategory PrTensor TensorCat.BimoduleCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

variable {C' C D' D : CentralAlg A B}

section Iso

variable (H : CentralAlgFunctor C' C)

/-- The isomorphism of central functors of `H` at an acting pair. -/
private def isoAt (p : A.carrier × B.bop.carrier) :
    H.functor.obj (C'.functor.obj p).1 ≅ (C.functor.obj p).1 :=
  H.iso.app p

private theorem isoAt_naturality {p q : A.carrier × B.bop.carrier} (f : p ⟶ q) :
    H.functor.map (C'.functor.map f).f ≫ (isoAt H q).hom =
      (isoAt H p).hom ≫ (C.functor.map f).f :=
  H.iso.hom.naturality f

private theorem isoAt_tensor (p q : A.carrier × B.bop.carrier) :
    (isoAt H (p ⊗ q)).hom ≫ (δ C.functor p q).f =
      (H.functor.map (δ C'.functor p q).f ≫
        δ H.functor (C'.functor.obj p).1 (C'.functor.obj q).1) ≫
          ((isoAt H p).hom ⊗ₘ (isoAt H q).hom) :=
  H.iso_tensor p q

private theorem isoAt_halfBraiding (p : A.carrier × B.bop.carrier) (c : C'.carrier) :
    (μ H.functor (C'.functor.obj p).1 c ≫ H.functor.map ((C'.functor.obj p).2.β c).hom ≫
        δ H.functor c (C'.functor.obj p).1) ≫ H.functor.obj c ◁ (isoAt H p).hom =
      (isoAt H p).hom ▷ H.functor.obj c ≫ ((C.functor.obj p).2.β (H.functor.obj c)).hom :=
  H.iso_halfBraiding p c

end Iso

section Left

variable (H : CentralAlgFunctor C' C) (M : CenteredBimod C D)

private theorem left_naturality {p p' : A.carrier × B.bop.carrier} {m m' : M.carrier} (f : p ⟶ p')
    (g : m ⟶ m') :
    (H.functor.map (C'.functor.map f).f ⊵ₗ m ≫ H.functor.obj (C'.functor.obj p').1 ⊴ₗ g) ≫
        (isoAt H p').hom ⊵ₗ m' ≫ (M.centering p' m').hom =
      ((isoAt H p).hom ⊵ₗ m ≫ (M.centering p m).hom) ≫ (g ⊙ᵣₘ (D.functor.map f).f) := by
  rw [Category.assoc, Category.assoc, ← M.centering_naturality, MonoidalLeftAction.actionHom_def,
    MonoidalLeftAction.action_exchange_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
    isoAt_naturality H, MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc]

private theorem left_left (p : A.carrier × B.bop.carrier) (c : C'.carrier) (m : M.carrier) :
    (isoAt H p).hom ⊵ₗ (H.functor.obj c ⊙ₗ m) ≫ (M.centering p (H.functor.obj c ⊙ₗ m)).hom =
      ((αₗ (H.functor.obj (C'.functor.obj p).1) (H.functor.obj c) m).inv ≫
        μ H.functor (C'.functor.obj p).1 c ⊵ₗ m) ≫
        H.functor.map ((C'.functor.obj p).2.β c).hom ⊵ₗ m ≫
          (δ H.functor c (C'.functor.obj p).1 ⊵ₗ m ≫
            (αₗ (H.functor.obj c) (H.functor.obj (C'.functor.obj p).1) m).hom) ≫
          H.functor.obj c ⊴ₗ ((isoAt H p).hom ⊵ₗ m ≫ (M.centering p m).hom) ≫
          (middleAssocIso (H.functor.obj c) m (D.functor.obj p).1).inv := by
  have h := actionHomLeft_comp_exchange (isoAt H p).hom (isoAt_halfBraiding H p c)
    (M.centering p m).hom
  rw [M.centering_left, reassoc_of% h]
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]

private theorem left_right (p : A.carrier × B.bop.carrier) (m : M.carrier) (d : D.carrier) :
    (isoAt H p).hom ⊵ₗ (m ⊙ᵣ d) ≫ (M.centering p (m ⊙ᵣ d)).hom =
      (middleAssocIso (H.functor.obj (C'.functor.obj p).1) m d).inv ≫
        (((isoAt H p).hom ⊵ₗ m ≫ (M.centering p m).hom) ⊵ᵣ d) ≫ (αᵣ m (D.functor.obj p).1 d).inv ≫
          (m ⊴ᵣ ((D.functor.obj p).2.β d).hom) ≫ (αᵣ m d (D.functor.obj p).1).hom := by
  rw [M.centering_right, reassoc_of% actionHomLeft_comp_middle_inv,
    MonoidalRightAction.comp_actionHomLeft_assoc]

private theorem left_tensor (p q : A.carrier × B.bop.carrier) (m : M.carrier) :
    (isoAt H (p ⊗ q)).hom ⊵ₗ m ≫ (M.centering (p ⊗ q) m).hom =
      H.functor.map (δ C'.functor p q).f ⊵ₗ m ≫
        (δ H.functor (C'.functor.obj p).1 (C'.functor.obj q).1 ⊵ₗ m ≫
          (αₗ (H.functor.obj (C'.functor.obj p).1) (H.functor.obj (C'.functor.obj q).1) m).hom) ≫
        H.functor.obj (C'.functor.obj p).1 ⊴ₗ ((isoAt H q).hom ⊵ₗ m ≫ (M.centering q m).hom) ≫
          (middleAssocIso (H.functor.obj (C'.functor.obj p).1) m (D.functor.obj q).1).inv ≫
            (((isoAt H p).hom ⊵ₗ m ≫ (M.centering p m).hom) ⊵ᵣ (D.functor.obj q).1) ≫
              (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
                (m ⊴ᵣ (μ D.functor p q).f) := by
  rw [M.centering_tensor]
  exact (actionHomLeft_comp_tensor _ _ _ _ _ (isoAt_tensor H p q) (M.centering q m).hom
    (M.centering p m).hom _).trans (comp_actionHomLeft_comp _ _ _ _)

end Left

/-- The **restriction of the left action** of a centered `C`–`D`-bimodule category `M` along a
functor `H : C' ⥤ C` of central algebras: the centered `C'`–`D`-bimodule category on `M` in which
`c` sends `m` to `H c ⊙ₗ m`, with the centered structure `H (F' p) ⊙ₗ m ≅ F p ⊙ₗ m ≅ m ⊙ᵣ G p`,
where `F'`, `F` and `G` are the central functors of `C'`, `C` and `D`.

See more: standard textbooks -/
def restrictLeft (H : CentralAlgFunctor C' C) (M : CenteredBimod C D) : CenteredBimod C' D where
  toBimodCatB := M.toBimodCatB.twistLeft H.functor H.isCocontinuousLinear
  centering p m :=
    ((MonoidalLeftAction.curriedAction C.carrier M.carrier).mapIso (isoAt H p)).app m ≪≫
      M.centering p m
  centering_naturality := left_naturality H M
  centering_left := left_left H M
  centering_right := left_right H M
  centering_tensor := left_tensor H M

section Right

variable (K : CentralAlgFunctor D' D) (M : CenteredBimod C D)

private theorem right_naturality {p p' : A.carrier × B.bop.carrier} {m m' : M.carrier} (f : p ⟶ p')
    (g : m ⟶ m') :
    ((C.functor.map f).f ⊙ₗₘ g) ≫ (M.centering p' m').hom ≫ m' ⊴ᵣ (isoAt K p').inv =
      ((M.centering p m).hom ≫ m ⊴ᵣ (isoAt K p).inv) ≫
        g ⊵ᵣ K.functor.obj (D'.functor.obj p).1 ≫ m' ⊴ᵣ K.functor.map (D'.functor.map f).f := by
  have h : (D.functor.map f).f ≫ (isoAt K p').inv =
      (isoAt K p).inv ≫ K.functor.map (D'.functor.map f).f := by
    rw [Iso.comp_inv_eq, Category.assoc, isoAt_naturality K, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, M.centering_naturality, MonoidalRightAction.actionHom_def, Category.assoc,
    Category.assoc, Category.assoc, ← MonoidalRightAction.actionHomRight_comp, h,
    MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.action_exchange_assoc]

private theorem right_left (p : A.carrier × B.bop.carrier) (c : C.carrier) (m : M.carrier) :
    (M.centering p (c ⊙ₗ m)).hom ≫ (c ⊙ₗ m) ⊴ᵣ (isoAt K p).inv =
      (αₗ (C.functor.obj p).1 c m).inv ≫ ((C.functor.obj p).2.β c).hom ⊵ₗ m ≫
        (αₗ c (C.functor.obj p).1 m).hom ≫
          c ⊴ₗ ((M.centering p m).hom ≫ m ⊴ᵣ (isoAt K p).inv) ≫
            (middleAssocIso c m (K.functor.obj (D'.functor.obj p).1)).inv := by
  rw [M.centering_left, MonoidalLeftAction.actionHomRight_comp]
  simp only [Category.assoc]
  rw [actionHomRight_comp_middle_inv]

private theorem right_right (p : A.carrier × B.bop.carrier) (m : M.carrier) (d : D'.carrier) :
    (M.centering p (m ⊙ᵣ K.functor.obj d)).hom ≫ (m ⊙ᵣ K.functor.obj d) ⊴ᵣ (isoAt K p).inv =
      (middleAssocIso (C.functor.obj p).1 m (K.functor.obj d)).inv ≫
        ((M.centering p m).hom ≫ m ⊴ᵣ (isoAt K p).inv) ⊵ᵣ K.functor.obj d ≫
          ((αᵣ m (K.functor.obj (D'.functor.obj p).1) (K.functor.obj d)).inv ≫
            m ⊴ᵣ μ K.functor (D'.functor.obj p).1 d) ≫
            m ⊴ᵣ K.functor.map ((D'.functor.obj p).2.β d).hom ≫
              m ⊴ᵣ δ K.functor d (D'.functor.obj p).1 ≫
                (αᵣ m (K.functor.obj d) (K.functor.obj (D'.functor.obj p).1)).hom := by
  rw [M.centering_right]
  simp only [Category.assoc]
  exact congrArg (_ ≫ ·) ((exchange_comp_actionHomRight (isoAt K p).inv
    (comp_whiskerLeft_inv (isoAt K p) (isoAt_halfBraiding K p d)) (M.centering p m).hom).trans
      (congrArg (_ ≫ ·) ((comp_actionHomRight_comp _ _ _ _ _).trans (Category.assoc _ _ _))))

private theorem right_tensor (p q : A.carrier × B.bop.carrier) (m : M.carrier) :
    (M.centering (p ⊗ q) m).hom ≫ m ⊴ᵣ (isoAt K (p ⊗ q)).inv =
      (δ C.functor p q).f ⊵ₗ m ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
        (C.functor.obj p).1 ⊴ₗ ((M.centering q m).hom ≫ m ⊴ᵣ (isoAt K q).inv) ≫
          (middleAssocIso (C.functor.obj p).1 m (K.functor.obj (D'.functor.obj q).1)).inv ≫
            ((M.centering p m).hom ≫ m ⊴ᵣ (isoAt K p).inv) ⊵ᵣ K.functor.obj (D'.functor.obj q).1 ≫
              ((αᵣ m (K.functor.obj (D'.functor.obj p).1)
                (K.functor.obj (D'.functor.obj q).1)).inv ≫
                m ⊴ᵣ μ K.functor (D'.functor.obj p).1 (D'.functor.obj q).1) ≫
                m ⊴ᵣ K.functor.map (μ D'.functor p q).f := by
  have h₁ : (μ D.functor p q).f ≫ (δ D.functor p q).f = 𝟙 _ :=
    congrArg Center.Hom.f (Functor.Monoidal.μ_δ D.functor p q)
  have h₂ : (δ D'.functor p q).f ≫ (μ D'.functor p q).f = 𝟙 _ :=
    congrArg Center.Hom.f (Functor.Monoidal.δ_μ D'.functor p q)
  have h := comp_inv_tensor h₁ (map_comp_tensor K.functor h₂) (isoAt K (p ⊗ q)) (isoAt K p)
    (isoAt K q) (isoAt_tensor K p q)
  rw [M.centering_tensor]
  exact tensor_comp_actionHomRight _ _ _ _ _ _ h _ _ (M.centering q m).hom (M.centering p m).hom

end Right

/-- The **restriction of the right action** of a centered `C`–`D`-bimodule category `M` along a
functor `K : D' ⥤ D` of central algebras: the centered `C`–`D'`-bimodule category on `M` in which
`d` sends `m` to `m ⊙ᵣ K d`, with the centered structure `F p ⊙ₗ m ≅ m ⊙ᵣ G p ≅ m ⊙ᵣ K (G' p)`,
where `F`, `G` and `G'` are the central functors of `C`, `D` and `D'`.

See more: standard textbooks -/
def restrictRight (K : CentralAlgFunctor D' D) (M : CenteredBimod C D) : CenteredBimod C D' where
  toBimodCatB := M.toBimodCatB.twistRight K.functor K.isCocontinuousLinear
  centering p m := M.centering p m ≪≫
    ((MonoidalRightAction.curriedAction D.carrier M.carrier).mapIso (isoAt K p).symm).app m
  centering_naturality := right_naturality K M
  centering_left := right_left K M
  centering_right := right_right K M
  centering_tensor := right_tensor K M

end Published2.CentralRestriction
