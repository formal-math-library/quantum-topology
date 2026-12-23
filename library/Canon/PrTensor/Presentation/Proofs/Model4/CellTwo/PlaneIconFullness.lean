import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CompatOfLeftActions
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeCompat
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.RowMap

/-!
# Icons between morphisms of planes of centred collages

An icon between the morphisms of planes of two morphisms of centred collages that is the identity
on both sides is the icon of exactly one icon of centred collages.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredCollage.Hom.FixesSides`: identity on both sides.

## Main results

* `BraidedDualizability.BrTensModel.CentredCollage.Hom.toPlaneHomFunctor_map_bijective`: icons.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentredCollage.Hom

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : CentredCollage k Q A.Obj A'.Obj} {F G : Hom M N}

/-- An icon between the morphisms of planes of two morphisms of centred collages is the identity
on both sides. -/
structure FixesSides (η : F.toPlaneHom ⟶ G.toPlaneHom) : Prop where
  /-- On the first side. -/
  source : HEq ((PlaneHom.restrictFunctor sourcePoint OrderHom.id).map η)
    (𝟙 (F.toPlaneHom.restrict sourcePoint OrderHom.id))
  /-- On the second side. -/
  target : HEq ((PlaneHom.restrictFunctor targetPoint OrderHom.id).map η)
    (𝟙 (F.toPlaneHom.restrict targetPoint OrderHom.id))

/-- Images of icons of centred collages are the identity on both sides. -/
theorem fixesSides_map (η : F ⟶ G) : FixesSides (toPlaneHomFunctor.map η) :=
  ⟨heq_of_eq (PlaneHom.hom_ext_cell fun {p q} g {i j} h X ↦ by
      fin_cases i; fin_cases j; rfl),
    heq_of_eq (PlaneHom.hom_ext_cell fun {p q} g {i j} h X ↦ by
      fin_cases i; fin_cases j; rfl)⟩

variable {η : F.toPlaneHom ⟶ G.toPlaneHom}

theorem FixesSides.source_app (hη : FixesSides η) {p q : Q} (g : p ≤ q) (a : A.Obj) :
    PlaneHom.Icon.cellApp η g (i := 0) (j := 0) le_rfl a = 𝟙 a :=
  congrArg (fun t : F.toPlaneHom.restrict sourcePoint OrderHom.id ⟶
      F.toPlaneHom.restrict sourcePoint OrderHom.id ↦
    PlaneHom.Icon.cellApp t g (i := 0) (j := 0) le_rfl a) (eq_of_heq hη.source)

theorem FixesSides.target_app (hη : FixesSides η) {p q : Q} (g : p ≤ q) (b : A'.Obj) :
    PlaneHom.Icon.cellApp η g (i := 1) (j := 1) le_rfl b = 𝟙 b :=
  congrArg (fun t : F.toPlaneHom.restrict targetPoint OrderHom.id ⟶
      F.toPlaneHom.restrict targetPoint OrderHom.id ↦
    PlaneHom.Icon.cellApp t g (i := 0) (j := 0) le_rfl b) (eq_of_heq hη.target)

/-- The icon of collages in the middle of an icon of planes. -/
def middleIcon (η : F.toPlaneHom ⟶ G.toPlaneHom) : F.hom ⟶ G.hom where
  app p q g := (η.app p q g).app 0 1 (by decide)
  μ_comm g g' X Y :=
    (η.vμ_comm g g' (i := 0) (j := 1) (by decide) X Y).trans (Category.assoc _ _ _)
  ε_comm p := η.vε_comm p (i := 0) (j := 1) (by decide)

/-- An icon that is the identity on the sides fixes the images of the first category. -/
theorem FixesSides.left_comm (hη : FixesSides η) (q : Q) (a : A.Obj) :
    (F.left.iso q a).hom ≫ ((middleIcon η).app q q le_rfl).app ((M.left.obj q).obj a) =
      (G.left.iso q a).hom := by
  have hμ := (η.app q q le_rfl).μ_comm (i := 0) (j := 0) (l := 1) le_rfl (by decide) a
    (M.collage.unit q)
  have hσ := hη.source_app (le_refl q) a
  have hl := LiesOver.icon_pairMap (middleIcon η) (h := le_refl q) (h' := le_refl q)
    (F.left.iso q a).hom (𝟙 ((F.hom.app q q le_rfl).obj (M.collage.unit q)))
  have hμ' : pairMap F.hom le_rfl le_rfl (F.left.iso q a).hom
        (𝟙 ((F.hom.app q q le_rfl).obj (M.collage.unit q))) ≫
      ((middleIcon η).app q q le_rfl).app
        (M.collage.mul le_rfl le_rfl ((M.left.obj q).obj a) (M.collage.unit q)) =
      N.collage.mulRight le_rfl le_rfl (𝟙 ((N.left.obj q).obj a))
          ((F.hom.app q q le_rfl).obj (M.collage.unit q)) ≫
        N.collage.mulLeft le_rfl le_rfl ((N.left.obj q).obj a)
            (((middleIcon η).app q q le_rfl).app (M.collage.unit q)) ≫
          pairMap G.hom le_rfl le_rfl (G.left.iso q a).hom
            (𝟙 ((G.hom.app q q le_rfl).obj (M.collage.unit q))) :=
    hμ.trans (congrArg (fun t : (N.left.obj q).obj a ⟶ (N.left.obj q).obj a ↦
      N.collage.mulRight le_rfl le_rfl t ((F.hom.app q q le_rfl).obj (M.collage.unit q)) ≫ _)
        ((congrArg (N.left.obj q).map hσ).trans ((N.left.obj q).map_id a)))
  rw [hl, Category.id_comp] at hμ'
  rw [show N.collage.mulRight le_rfl le_rfl (𝟙 ((N.left.obj q).obj a))
    ((F.hom.app q q le_rfl).obj (M.collage.unit q)) = 𝟙 _ by simp [Collage.mulRight],
    Category.id_comp] at hμ'
  have hc : LiesOver G.hom
      ((F.left.iso q a).hom ≫ ((middleIcon η).app q q le_rfl).app ((M.left.obj q).obj a))
      (G.left.iso q a).hom (𝟙 _) (𝟙 _) := by
    have hε := (middleIcon η).ε_comm q
    have h₁ := hμ'.trans (pairMap_eq_mulLeft G.hom le_rfl le_rfl (G.left.iso q a).hom
      (((middleIcon η).app q q le_rfl).app (M.collage.unit q))).symm
    refine LiesOver.of_mulRight_unit ?_
    rw [← hε]
    have e : ∀ t : (N.left.obj q).obj a ⟶ (G.hom.app q q le_rfl).obj ((M.left.obj q).obj a),
        pairMap G.hom le_rfl le_rfl t ((F.hom.ε q).hom ≫
          ((middleIcon η).app q q le_rfl).app (M.collage.unit q)) =
        N.collage.mulLeft le_rfl le_rfl ((N.left.obj q).obj a) (F.hom.ε q).hom ≫
          pairMap G.hom le_rfl le_rfl t (((middleIcon η).app q q le_rfl).app (M.collage.unit q)) :=
      fun t ↦ by
        rw [pairMap_eq_mulLeft, N.collage.mulLeft_comp, Category.assoc, ← pairMap_eq_mulLeft]
    unfold LiesOver
    rw [e, e, h₁]
    simp [Collage.mulRight]
  simpa [LiesOver] using hc.eq.symm

/-- An icon that is the identity on the sides fixes the images of the second category. -/
theorem FixesSides.right_comm (hη : FixesSides η) (q : Q) (b : A'.Obj) :
    (F.right.iso q b).hom ≫ ((middleIcon η).app q q le_rfl).app ((M.right.obj q).obj b) =
      (G.right.iso q b).hom := by
  have hμ := (η.app q q le_rfl).μ_comm (i := 0) (j := 1) (l := 1) (by decide) le_rfl
    (M.collage.unit q) b
  have hσ := hη.target_app (le_refl q) b
  have hl := LiesOver.icon_pairMap (middleIcon η) (h := le_refl q) (h' := le_refl q)
    (𝟙 ((F.hom.app q q le_rfl).obj (M.collage.unit q))) (F.right.iso q b).hom
  have hx : N.collage.mulRight le_rfl le_rfl
    (((middleIcon η).app q q le_rfl).app (M.collage.unit q)) ((N.right.obj q).obj b) ≫
      N.collage.mulLeft le_rfl le_rfl ((G.hom.app q q le_rfl).obj (M.collage.unit q))
        (𝟙 ((N.right.obj q).obj b)) =
      N.collage.mulRight le_rfl le_rfl (((middleIcon η).app q q le_rfl).app (M.collage.unit q))
        ((N.right.obj q).obj b) := by
    simp [Collage.mulLeft]
  have hμ' : pairMap F.hom le_rfl le_rfl (𝟙 ((F.hom.app q q le_rfl).obj (M.collage.unit q)))
        (F.right.iso q b).hom ≫
      ((middleIcon η).app q q le_rfl).app
        (M.collage.mul le_rfl le_rfl (M.collage.unit q) ((M.right.obj q).obj b)) =
      (N.collage.mulRight le_rfl le_rfl (((middleIcon η).app q q le_rfl).app (M.collage.unit q))
          ((N.right.obj q).obj b) ≫
        N.collage.mulLeft le_rfl le_rfl ((G.hom.app q q le_rfl).obj (M.collage.unit q))
          (𝟙 ((N.right.obj q).obj b))) ≫
          pairMap G.hom le_rfl le_rfl (𝟙 ((G.hom.app q q le_rfl).obj (M.collage.unit q)))
            (G.right.iso q b).hom :=
    hμ.trans ((congrArg (fun t : (N.right.obj q).obj b ⟶ (N.right.obj q).obj b ↦ _ ≫
      N.collage.mulLeft le_rfl le_rfl ((G.hom.app q q le_rfl).obj (M.collage.unit q)) t ≫ _)
        ((congrArg (N.right.obj q).map hσ).trans ((N.right.obj q).map_id b))).trans
          (Category.assoc _ _ _).symm)
  rw [hx, hl, Category.id_comp] at hμ'
  have hc : LiesOver G.hom
      ((F.right.iso q b).hom ≫ ((middleIcon η).app q q le_rfl).app ((M.right.obj q).obj b))
      (G.right.iso q b).hom (𝟙 _) (𝟙 _) := by
    have hε := (middleIcon η).ε_comm q
    have h₁ := hμ'.trans (pairMap_eq_mulRight G.hom le_rfl le_rfl
      (((middleIcon η).app q q le_rfl).app (M.collage.unit q)) (G.right.iso q b).hom).symm
    refine LiesOver.of_mulLeft_unit ?_
    rw [← hε]
    have e : ∀ t : (N.right.obj q).obj b ⟶ (G.hom.app q q le_rfl).obj ((M.right.obj q).obj b),
        pairMap G.hom le_rfl le_rfl ((F.hom.ε q).hom ≫
          ((middleIcon η).app q q le_rfl).app (M.collage.unit q)) t =
        N.collage.mulRight le_rfl le_rfl (F.hom.ε q).hom ((N.right.obj q).obj b) ≫
          pairMap G.hom le_rfl le_rfl (((middleIcon η).app q q le_rfl).app (M.collage.unit q)) t :=
      fun t ↦ by
        rw [pairMap_eq_mulRight, N.collage.mulRight_comp, Category.assoc, ← pairMap_eq_mulRight]
    unfold LiesOver
    rw [e, e, h₁]
    simp [Collage.mulLeft]
  simpa [LiesOver] using hc.eq.symm

/-- Icons that are the identity on the sides are exactly the icons of centred collages. -/
theorem toPlaneHomFunctor_map_bijective (F G : Hom M N) :
    Function.Bijective fun v : F ⟶ G ↦
      (⟨toPlaneHomFunctor.map v, fixesSides_map v⟩ :
        { η : F.toPlaneHom ⟶ G.toPlaneHom // FixesSides η }) := by
  refine ⟨fun v w h ↦ hom_ext (CollageHom.hom_ext fun p q g ↦ ?_), fun ⟨η, hη⟩ ↦
    ⟨{ icon := middleIcon η, left_comm := hη.left_comm, right_comm := hη.right_comm },
      Subtype.ext (PlaneHom.hom_ext_cell fun {p q} g {i j} h X ↦ ?_)⟩⟩
  · exact congrArg (fun t ↦ (t.1.app p q g).app 0 1 (by decide)) h
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (hη.source_app g X).symm
    · rfl
    · exact (hη.target_app g X).symm

end CentredCollage.Hom

end BraidedDualizability.BrTensModel

end
