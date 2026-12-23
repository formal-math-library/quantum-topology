import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CopowerPairing
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.TrivialPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneProduct

/-!
# Copowers as products of planes

Copowers on the boxes of a plane make the trivial plane act on it from either side: on every row
and on every column they are the products of collages by copowers, and the comparisons of copowers
through the two compositions commute.

## Main definitions

* `BraidedDualizability.BrTensModel.leftPlaneProduct`,
  `BraidedDualizability.BrTensModel.rightPlaneProduct`: the products.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.BrTensModel

open Canon TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- Copowers on the boxes form a product with the trivial plane from the left. -/
def leftPlaneProduct (A : Plane k P Q)
    (c : ∀ (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q), Copower k (A.Cell i j h p q g)) :
    PlaneProduct (trivialPlane k P Q) A A where
  row p q g := leftProduct (A.row p q g) fun i j h ↦ c i j h p q g
  vinterchange {p q r} g g' {i j} h (V : (code k).Obj) X (V' : (code k).Obj) X' :=
    copowerInterchange (A.col i j h) (fun p q g ↦ c i j h p q g) g g' V X V' X'
  vunitIso p {i j} h := ((c i j h p p le_rfl).unitIso ((A.vpoint p).cell i j h)).symm
  vinterchange_naturality {p q r} g g' {i j} h :=
    (leftProduct (A.col i j h) fun p q g ↦ c i j h p q g).interchange_naturality g g'
  vinterchange_assoc {p q r s} g g' g'' {i j} h :=
    (leftProduct (A.col i j h) fun p q g ↦ c i j h p q g).interchange_assoc g g' g''
  vinterchange_lu {p q} g {i j} h :=
    (leftProduct (A.col i j h) fun p q g ↦ c i j h p q g).interchange_lu g
  vinterchange_ru {p q} g {i j} h :=
    (leftProduct (A.col i j h) fun p q g ↦ c i j h p q g).interchange_ru g
  vinterchange_comp {p q r} g g' {i j l} h h' (V : (code k).Obj) X (V' : (code k).Obj) X'
      (W : (code k).Obj) Z (W' : (code k).Obj) Z' := by
    exact pairIso_interchange (c i j h p r _) ((A.vprod g g').functor i j h)
      ((A.vprod g g').cocontinuous_left i j h) ((A.vprod g g').cocontinuous_right i j h)
      ((A.vprod g g').functor j l h') ((A.vprod g g').cocontinuous_left j l h')
      ((A.vprod g g').cocontinuous_right j l h')
      ((A.vprod g g').functor i l (h.trans h')) ((A.vprod g g').cocontinuous_left i l _)
      ((A.vprod g g').cocontinuous_right i l _)
      ((A.row p q g).comp h h') ((A.row p q g).cocontinuous_left h h')
      ((A.row p q g).cocontinuous_right h h')
      ((A.row q r g').comp h h') ((A.row q r g').cocontinuous_left h h')
      ((A.row q r g').cocontinuous_right h h')
      ((A.row p r (g.trans g')).comp h h') ((A.row p r _).cocontinuous_left h h')
      ((A.row p r _).cocontinuous_right h h')
      (c i j h p q g) (c i j h q r g') (c j l h' p q g) (c j l h' q r g')
      (c j l h' p r _) (c i l _ p q g) (c i l _ q r g') (c i l _ p r _)
      ((A.vprod g g').interchange h h')
      (fun {_ _} f {_ _} g₁ {_ _} f' {_ _} g₁' ↦
        (A.vprod g g').interchange_naturality h h' f g₁ f' g₁')
      V V' W W' X X' Z Z' (copowerInterchange_trivial h h' V V' W W')
  vinterchange_unit {p q r} g g' i := by
    change ((A.vprod g g').unitIso i).hom ≫
        bimap ((A.vprod g g').functor i i le_rfl) ((c i i le_rfl p q g).unitIso _).inv
          ((c i i le_rfl q r g').unitIso _).inv ≫
        (copowerInterchange (A.col i i le_rfl) (fun p q g ↦ c i i le_rfl p q g) g g' _ _ _ _).hom =
      ((c i i le_rfl p r (g.trans g')).unitIso _).inv ≫
        bimap (c i i le_rfl p r (g.trans g')).act (tensorCopower.unitIso (𝟙_ (code k).Obj)).inv
          ((A.vprod g g').unitIso i).hom
    refine (congrArg (_ ≫ ·) (pairIso_one (A.col i i le_rfl |>.comp g g') _ _ _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (ι_bimap (c i i le_rfl p r (g.trans g')) _ _ (𝟙 _)).symm
    refine congrArg (_ ≫ ·) (congrArg ((c i i le_rfl p r (g.trans g')).ι _ _) ?_)
    exact (tensorCopower_ι_one.symm).trans (Category.id_comp _).symm
  vunitIso_comp p {i j l} h h' := by
    change ((A.vpoint p).compIso h h').hom ≫ (c i l (h.trans h') p p le_rfl).ι _ _ (𝟙 _) =
      (A.row p p le_rfl).mulHom h h' ((c i j h p p le_rfl).ι _ _ (𝟙 _))
          ((c j l h' p p le_rfl).ι _ _ (𝟙 _)) ≫
        (copowerInterchange (A.row p p le_rfl) (fun i j h ↦ c i j h p p le_rfl) h h'
          _ _ _ _).hom ≫
          bimap (c i l (h.trans h') p p le_rfl).act (λ_ (𝟙_ (code k).Obj)).hom
            ((A.vpoint p).compIso h h').hom
    refine Eq.trans ?_ (mulHom_ι_copowerInterchange_assoc (A.row p p le_rfl)
      (fun i j h ↦ c i j h p p le_rfl) h h' (𝟙 _) (𝟙 _) _).symm
    refine Eq.trans ?_ (ι_bimap _ _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    exact congrArg _ (pair_leftUnitor _).symm
  vunitIso_unit p i := by
    change ((A.vpoint p).unitIso i).hom ≫ (c i i le_rfl p p le_rfl).ι _ _ (𝟙 _) =
      (c i i le_rfl p p le_rfl).ι _ _ (𝟙 _) ≫
        bimap (c i i le_rfl p p le_rfl).act (𝟙 (𝟙_ (code k).Obj)) ((A.vpoint p).unitIso i).hom
    rw [ι_bimap, Category.comp_id]

/-- Copowers on the boxes form a product with the trivial plane from the right. -/
def rightPlaneProduct (A : Plane k P Q)
    (c : ∀ (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q), Copower k (A.Cell i j h p q g)) :
    PlaneProduct A (trivialPlane k P Q) A where
  row p q g := rightProduct (A.row p q g) fun i j h ↦ c i j h p q g
  vinterchange {p q r} g g' {i j} h X (V : (code k).Obj) X' (V' : (code k).Obj) :=
    copowerInterchange (A.col i j h) (fun p q g ↦ c i j h p q g) g g' V X V' X'
  vunitIso p {i j} h := ((c i j h p p le_rfl).unitIso ((A.vpoint p).cell i j h)).symm
  vinterchange_naturality {p q r} g g' {i j} h :=
    (rightProduct (A.col i j h) fun p q g ↦ c i j h p q g).interchange_naturality g g'
  vinterchange_assoc {p q r s} g g' g'' {i j} h :=
    (rightProduct (A.col i j h) fun p q g ↦ c i j h p q g).interchange_assoc g g' g''
  vinterchange_lu {p q} g {i j} h :=
    (rightProduct (A.col i j h) fun p q g ↦ c i j h p q g).interchange_lu g
  vinterchange_ru {p q} g {i j} h :=
    (rightProduct (A.col i j h) fun p q g ↦ c i j h p q g).interchange_ru g
  vinterchange_comp {p q r} g g' {i j l} h h' X (V : (code k).Obj) X' (V' : (code k).Obj)
      Z (W : (code k).Obj) Z' (W' : (code k).Obj) := by
    refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ ·) (bimap_flip (c i l _ p r (g.trans g')).act _ _).symm)
    exact pairIso_interchange (c i j h p r _) ((A.vprod g g').functor i j h)
      ((A.vprod g g').cocontinuous_left i j h) ((A.vprod g g').cocontinuous_right i j h)
      ((A.vprod g g').functor j l h') ((A.vprod g g').cocontinuous_left j l h')
      ((A.vprod g g').cocontinuous_right j l h')
      ((A.vprod g g').functor i l (h.trans h')) ((A.vprod g g').cocontinuous_left i l _)
      ((A.vprod g g').cocontinuous_right i l _)
      ((A.row p q g).comp h h') ((A.row p q g).cocontinuous_left h h')
      ((A.row p q g).cocontinuous_right h h')
      ((A.row q r g').comp h h') ((A.row q r g').cocontinuous_left h h')
      ((A.row q r g').cocontinuous_right h h')
      ((A.row p r (g.trans g')).comp h h') ((A.row p r _).cocontinuous_left h h')
      ((A.row p r _).cocontinuous_right h h')
      (c i j h p q g) (c i j h q r g') (c j l h' p q g) (c j l h' q r g')
      (c j l h' p r _) (c i l _ p q g) (c i l _ q r g') (c i l _ p r _)
      ((A.vprod g g').interchange h h')
      (fun {_ _} f {_ _} g₁ {_ _} f' {_ _} g₁' ↦
        (A.vprod g g').interchange_naturality h h' f g₁ f' g₁')
      V V' W W' X X' Z Z' (copowerInterchange_trivial h h' V V' W W')
  vinterchange_unit {p q r} g g' i := by
    change ((A.vprod g g').unitIso i).hom ≫
        bimap ((A.vprod g g').functor i i le_rfl) ((c i i le_rfl p q g).unitIso _).inv
          ((c i i le_rfl q r g').unitIso _).inv ≫
        (copowerInterchange (A.col i i le_rfl) (fun p q g ↦ c i i le_rfl p q g) g g' _ _ _ _).hom =
      ((c i i le_rfl p r (g.trans g')).unitIso _).inv ≫
        bimap (c i i le_rfl p r (g.trans g')).act.flip ((A.vprod g g').unitIso i).hom
          (tensorCopower.unitIso (𝟙_ (code k).Obj)).inv
    rw [bimap_flip]
    refine (congrArg (_ ≫ ·) (pairIso_one (A.col i i le_rfl |>.comp g g') _ _ _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (ι_bimap (c i i le_rfl p r (g.trans g')) _ _ (𝟙 _)).symm
    refine congrArg (_ ≫ ·) (congrArg ((c i i le_rfl p r (g.trans g')).ι _ _) ?_)
    exact (tensorCopower_ι_one.symm).trans (Category.id_comp _).symm
  vunitIso_comp p {i j l} h h' := by
    change ((A.vpoint p).compIso h h').hom ≫ (c i l (h.trans h') p p le_rfl).ι _ _ (𝟙 _) =
      (A.row p p le_rfl).mulHom h h' ((c i j h p p le_rfl).ι _ _ (𝟙 _))
          ((c j l h' p p le_rfl).ι _ _ (𝟙 _)) ≫
        (copowerInterchange (A.row p p le_rfl) (fun i j h ↦ c i j h p p le_rfl) h h'
          _ _ _ _).hom ≫
          bimap (c i l (h.trans h') p p le_rfl).act.flip ((A.vpoint p).compIso h h').hom
            (λ_ (𝟙_ (code k).Obj)).hom
    rw [bimap_flip]
    refine Eq.trans ?_ (mulHom_ι_copowerInterchange_assoc (A.row p p le_rfl)
      (fun i j h ↦ c i j h p p le_rfl) h h' (𝟙 _) (𝟙 _) _).symm
    refine Eq.trans ?_ (ι_bimap _ _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    exact congrArg _ (pair_leftUnitor _).symm
  vunitIso_unit p i := by
    change ((A.vpoint p).unitIso i).hom ≫ (c i i le_rfl p p le_rfl).ι _ _ (𝟙 _) =
      (c i i le_rfl p p le_rfl).ι _ _ (𝟙 _) ≫
        bimap (c i i le_rfl p p le_rfl).act.flip ((A.vpoint p).unitIso i).hom (𝟙 (𝟙_ (code k).Obj))
    rw [bimap_flip, ι_bimap, Category.comp_id]

end BraidedDualizability.BrTensModel

end
