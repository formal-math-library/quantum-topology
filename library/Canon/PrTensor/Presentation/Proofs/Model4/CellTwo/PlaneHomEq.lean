import Canon.PrTensor.Presentation.Proofs.Model.CollageComposition
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeHom
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneHomFullness
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneIconFullness
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.Transport

/-!
# Morphisms of planes that are the identity on both sides

Morphisms of centred collages correspond exactly to the morphisms of their planes that restrict to
the identities of the constant planes on the two sides.

## Main results

* `BraidedDualizability.BrTensModel.CentredCollage.exists_toPlaneHom_eq`: existence;
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.toPlaneHom_injective`: uniqueness.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

/-- The cells of the icon of an equality of morphisms of planes, read backwards. -/
theorem PlaneHom.eqToIso_inv_component {P : Type} [Preorder P] {X Y : Plane k P Q}
    {F G : PlaneHom X Y} (h : F = G) (p q : Q) (g : p ≤ q) (i j : P) (e : i ≤ j) :
    ((eqToIso h).inv.app p q g).app i j e =
      eqToHom (congrArg (fun K : PlaneHom X Y ↦ (K.row p q g).app i j e) h.symm) := by
  subst h
  rfl

/-- The cells of the icon of an equality of morphisms of planes. -/
theorem PlaneHom.eqToHom_component {P : Type} [Preorder P] {X Y : Plane k P Q}
    {F G : PlaneHom X Y} (h : F = G) (p q : Q) (g : p ≤ q) (i j : P) (e : i ≤ j) :
    ((eqToHom h).app p q g).app i j e =
      eqToHom (congrArg (fun K : PlaneHom X Y ↦ (K.row p q g).app i j e) h) := by
  subst h
  rfl

namespace CentredCollage

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : CentredCollage k Q A.Obj A'.Obj}

/-- The identity between the first sides is that of the constant plane. -/
theorem heq_sourceIdentity :
    HEq (sourceIdentity M N) (PlaneHom.id (braidedPlane (k := k) A Q)) :=
  HEq.rfl

/-- The identity between the second sides is that of the constant plane. -/
theorem heq_targetIdentity :
    HEq (targetIdentity M N) (PlaneHom.id (braidedPlane (k := k) A' Q)) :=
  HEq.rfl

/-- The morphism of planes of the morphism of centred collages of a morphism of planes that is
the identity on both sides is that morphism. -/
theorem toPlaneHom_ofPlaneHom {F : PlaneHom M.toPlane N.toPlane}
    (h₀ : sourceIdentity M N = F.restrict sourcePoint OrderHom.id)
    (h₁ : targetIdentity M N = F.restrict targetPoint OrderHom.id) :
    (ofPlaneHom (F := F) (eqToIso h₀) (eqToIso h₁)).toPlaneHom = F := by
  have w : ∀ p q g i j h, (F.row p q g).app i j h =
      ((ofPlaneHom (F := F) (eqToIso h₀) (eqToIso h₁)).toPlaneHom.row p q g).app i j h := by
    intro p q g i j h
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact congrArg (fun K : PlaneHom (M.toPlane.restrict sourcePoint OrderHom.id)
          (N.toPlane.restrict sourcePoint OrderHom.id) ↦ (K.row p q g).app 0 0 le_rfl) h₀.symm
    · rfl
    · exact congrArg (fun K : PlaneHom (M.toPlane.restrict targetPoint OrderHom.id)
          (N.toPlane.restrict targetPoint OrderHom.id) ↦ (K.row p q g).app 0 0 le_rfl) h₁.symm
  refine (PlaneHom.eq_of_icon _ w (toPlaneHomIcon (F := F) _ _) fun p q g i j h ↦ ?_).symm
  change (rowHomIso (F := F) (eqToIso h₀) (eqToIso h₁) p q g).hom.app i j h = _
  obtain rfl | rfl := (by omega : i = 0 ∨ i = 1) <;>
    obtain rfl | rfl := (by omega : j = 0 ∨ j = 1) <;> (try exact absurd h (by decide))
  · exact (rowHomIso_app_source _ _ p q g h).trans
      (PlaneHom.eqToIso_inv_component h₀ p q g 0 0 le_rfl)
  · exact (rowHomIso_app _ _ p q g 0 1 h).trans rfl
  · exact (rowHomIso_app_target _ _ p q g h).trans
      (PlaneHom.eqToIso_inv_component h₁ p q g 0 0 le_rfl)

/-- A morphism of planes that is the identity of the constant planes on both sides is that of a
morphism of centred collages. -/
theorem exists_toPlaneHom_eq (K : PlaneHom M.toPlane N.toPlane)
    (h₀ : HEq (K.restrict sourcePoint OrderHom.id) (PlaneHom.id (braidedPlane A Q)))
    (h₁ : HEq (K.restrict targetPoint OrderHom.id) (PlaneHom.id (braidedPlane A' Q))) :
    ∃ c : Hom M N, c.hom = K.col 0 1 (by decide) ∧ c.toPlaneHom = K :=
  ⟨ofPlaneHom (F := K) (eqToIso (eq_of_heq (heq_sourceIdentity.trans h₀.symm)))
      (eqToIso (eq_of_heq (heq_targetIdentity.trans h₁.symm))), rfl,
    toPlaneHom_ofPlaneHom _ _⟩

namespace Hom

/-- The icon of an equality of morphisms of planes is the identity on both sides. -/
theorem fixesSides_eqToHom {F G : Hom M N} (h : F.toPlaneHom = G.toPlaneHom) :
    FixesSides (eqToHom h) :=
  ⟨(heq_of_eq (eqToHom_map (PlaneHom.restrictFunctor sourcePoint OrderHom.id) h)).trans
      (eqToHom_heq_id_dom _ _ _),
    (heq_of_eq (eqToHom_map (PlaneHom.restrictFunctor targetPoint OrderHom.id) h)).trans
      (eqToHom_heq_id_dom _ _ _)⟩

/-- A morphism of centred collages is determined by its morphism of planes. -/
theorem toPlaneHom_injective :
    Function.Injective (toPlaneHom : Hom M N → PlaneHom M.toPlane N.toPlane) := by
  intro F G h
  have hl := (fixesSides_eqToHom h).left_comm
  have hr := (fixesSides_eqToHom h).right_comm
  have hm : ∀ q, (middleIcon (eqToHom h)).app q q le_rfl =
      eqToHom (congrArg (fun K : PlaneHom M.toPlane N.toPlane ↦
        (K.row q q le_rfl).app 0 1 (by decide)) h) :=
    fun q ↦ PlaneHom.eqToHom_component h q q le_rfl 0 1 (by decide)
  have hh : F.hom = G.hom :=
    congrArg (fun K : PlaneHom M.toPlane N.toPlane ↦ K.col 0 1 (by decide)) h
  obtain ⟨f, l, r⟩ := F
  obtain ⟨g, l', r'⟩ := G
  cases hh
  refine ext_of_eq rfl (fun q a ↦ heq_of_eq (Iso.ext ?_)) fun q b ↦ heq_of_eq (Iso.ext ?_)
  · exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      (congrArg (fun t ↦ t.app ((M.left.obj q).obj a)) (hm q)).symm).trans (hl q a))
  · exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      (congrArg (fun t ↦ t.app ((M.right.obj q).obj b)) (hm q)).symm).trans (hr q b))

end Hom

end CentredCollage

end BraidedDualizability.BrTensModel

end
