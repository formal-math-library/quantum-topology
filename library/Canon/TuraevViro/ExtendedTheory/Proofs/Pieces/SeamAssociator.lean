/-
The associator of composites with cylinders at their seams.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem

/-!
# The associator past two seams

Three composable bordisms with cylinders at both seams are bracketed in two ways, and regrouping
keeps all five parts.  Absorbing the cylinders turns it into the associator of the composition.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.seamAssocDiffeo`: the regrouping.

## Main results

* `seamAssocDiffeo_first` … `seamAssocDiffeo_third`: it keeps the five parts.
* `ofDiffeo_seamAssocDiffeo`: **it is the associator past the seams.**
-/

open Function CategoryTheory Bicategory BordismB DefectTQFT TuraevViro
open BordismPresentation.Surfaces (circles)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

/-- The class of a gluing of isomorphisms is the horizontal composite of their classes. -/
theorem ofDiffeo_glueDiffeo {X Y Z : (BordismBicat 1).carrier} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (p : CollarDiffeo (M := X.as) (N := Y.as) f f')
    (q : CollarDiffeo (M := Y.as) (N := Z.as) g g') :
    Class.ofDiffeo (glueDiffeo p q) =
      Bicategory.whiskerRight (show f ⟶ f' from Class.ofDiffeo p) g ≫
        Bicategory.whiskerLeft f' (show g ⟶ g' from Class.ofDiffeo q) :=
  (Class.hglue_ofDiffeo p q).symm.trans
    (Oriented.CobBicat.whiskerRight_comp_whiskerLeft_eq _ _).symm

/-- The class of a gluing with an identity is a whiskered class. -/
theorem ofDiffeo_glueDiffeo_refl {X Y Z : (BordismBicat 1).carrier} {f f' : X ⟶ Y} (g : Y ⟶ Z)
    (p : CollarDiffeo (M := X.as) (N := Y.as) f f') :
    Class.ofDiffeo (glueDiffeo p (CollarDiffeo.refl g)) =
      Bicategory.whiskerRight (show f ⟶ f' from Class.ofDiffeo p) g :=
  (ofDiffeo_glueDiffeo p _).trans ((congrArg (fun θ => _ ≫ Bicategory.whiskerLeft f' θ)
    (Class.ofDiffeo_refl _)).trans ((congrArg (fun θ => _ ≫ θ)
      (Bicategory.whiskerLeft_id f' g)).trans (Category.comp_id _)))

/-- The class of the seam is the right unitor, whiskered. -/
theorem ofDiffeo_seamDiffeo {a b c : FreeMonoidalCategory PUnit.{1}}
    (f : (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)
    (g : (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c) :
    Class.ofDiffeo (seamDiffeo f g) =
      Bicategory.whiskerRight (Bicategory.rightUnitor f).hom g :=
  (ofDiffeo_glueDiffeo_refl g (exists_rightUnitorDiffeo f).choose).trans
    (congrArg (Bicategory.whiskerRight · g) (exists_rightUnitorDiffeo f).choose_spec)

variable {a b c d : FreeMonoidalCategory PUnit.{1}} (S₁ : BordismB (circles a) (circles b))
  (S₂ : BordismB (circles b) (circles c)) (S₃ : BordismB (circles c) (circles d))

/-- The regrouping of three bordisms with cylinders at both seams. -/
def seamAssocDiffeo :
    CollarDiffeo
      (glue (glue (glue (glue S₁ (cylinder (circles b))) S₂) (cylinder (circles c))) S₃)
      (glue (glue S₁ (cylinder (circles b))) (glue (glue S₂ (cylinder (circles c))) S₃)) :=
  (glueDiffeo (assocDiffeo (glue S₁ (cylinder (circles b))) S₂ (cylinder (circles c)))
    (CollarDiffeo.refl S₃)).trans
      (assocDiffeo (glue S₁ (cylinder (circles b))) (glue S₂ (cylinder (circles c))) S₃)

/-- The first bordism with its cylinder is kept. -/
theorem seamAssocDiffeo_first (w : (glue S₁ (cylinder (circles b))).carrier) :
    seamAssocDiffeo S₁ S₂ S₃ (glueL _ _ (glueL _ _ (glueL _ _ w))) = glueL _ _ w := by
  simp only [seamAssocDiffeo, CollarDiffeo.trans_apply, glueDiffeo_glueL, assocDiffeo_left]

/-- The second bordism is kept. -/
theorem seamAssocDiffeo_second (w : S₂.carrier) :
    seamAssocDiffeo S₁ S₂ S₃ (glueL _ _ (glueL _ _ (glueR _ _ w))) =
      glueR _ _ (glueL _ _ (glueL _ _ w)) := by
  simp only [seamAssocDiffeo, CollarDiffeo.trans_apply, glueDiffeo_glueL, assocDiffeo_middle]

/-- The second cylinder is kept. -/
theorem seamAssocDiffeo_cylinder (w : (cylinder (circles c)).carrier) :
    seamAssocDiffeo S₁ S₂ S₃ (glueL _ _ (glueR _ _ w)) =
      glueR _ _ (glueL _ _ (glueR S₂ _ w)) := by
  simp only [seamAssocDiffeo, CollarDiffeo.trans_apply, glueDiffeo_glueL, assocDiffeo_right,
    assocDiffeo_middle]

/-- The third bordism is kept. -/
theorem seamAssocDiffeo_third (w : S₃.carrier) :
    seamAssocDiffeo S₁ S₂ S₃ (glueR _ _ w) = glueR _ _ (glueR _ _ w) := by
  simp only [seamAssocDiffeo, CollarDiffeo.trans_apply, glueDiffeo_glueR, CollarDiffeo.refl_apply,
    assocDiffeo_right]

/-- Regrouping, absorbing the second seam and then the first is the associator after absorbing
both seams in the other order. -/
theorem associator_seams {B : Type*} [Bicategory B] {X Y Z W : B} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ W) :
    ((α_ (f ≫ 𝟙 Y) g (𝟙 Z)).hom ▷ h ≫ (α_ (f ≫ 𝟙 Y) (g ≫ 𝟙 Z) h).hom) ≫
        (f ≫ 𝟙 Y) ◁ ((ρ_ g).hom ▷ h) ≫ (ρ_ f).hom ▷ (g ≫ h) ≫ (α_ f g h).inv =
      (((ρ_ f).hom ▷ g) ▷ 𝟙 Z) ▷ h ≫ (ρ_ (f ≫ g)).hom ▷ h := by
  bicategory

/-- **The regrouping is the associator past the seams.** -/
theorem ofDiffeo_seamAssocDiffeo
    (f : (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)
    (g : (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c)
    (h : (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) d) :
    Class.vcomp (Class.ofDiffeo (seamAssocDiffeo f g h))
        (Class.vcomp
          (Class.ofDiffeo (glueDiffeo (glueDiffeo (CollarDiffeo.refl f) (CollarDiffeo.refl _))
            (seamDiffeo g h)))
          (Class.vcomp (Class.ofDiffeo (seamDiffeo f (glue g h)))
            (Bicategory.associator f g h).inv)) =
      Class.vcomp
        (Class.ofDiffeo (glueDiffeo (glueDiffeo (seamDiffeo f g) (CollarDiffeo.refl _))
          (CollarDiffeo.refl h)))
        (Class.ofDiffeo (seamDiffeo (glue f g) h)) := by
  have h₁ : Class.ofDiffeo (seamAssocDiffeo f g h) =
      Bicategory.whiskerRight (Bicategory.associator (f ≫ 𝟙 _) g (𝟙 _)).hom h ≫
        (Bicategory.associator (f ≫ 𝟙 _) (g ≫ 𝟙 _) h).hom :=
    (Class.vcomp_ofDiffeo _ _).symm.trans
      (congrArg (Class.vcomp · _) (ofDiffeo_glueDiffeo_refl _ _))
  have h₂ : Class.ofDiffeo (glueDiffeo (glueDiffeo (CollarDiffeo.refl f) (CollarDiffeo.refl
      (cylinder (circles b)))) (seamDiffeo g h)) =
      Bicategory.whiskerLeft (f ≫ 𝟙 _)
        (Bicategory.whiskerRight (Bicategory.rightUnitor g).hom h) := by
    refine (ofDiffeo_glueDiffeo _ _).trans ?_
    refine Eq.trans ?_ ((congrArg (Bicategory.whiskerLeft (f ≫ 𝟙 _))
      (ofDiffeo_seamDiffeo g h)).trans rfl)
    exact (congrArg (· ≫ _) ((congrArg (Bicategory.whiskerRight · _)
      ((ofDiffeo_glueDiffeo_refl _ (CollarDiffeo.refl f)).trans
        ((congrArg (Bicategory.whiskerRight · _) (Class.ofDiffeo_refl _)).trans
          (Bicategory.id_whiskerRight f _)))).trans
      (Bicategory.id_whiskerRight (f ≫ 𝟙 _) _))).trans (Category.id_comp _)
  have h₃ : Class.ofDiffeo (glueDiffeo (glueDiffeo (seamDiffeo f g)
      (CollarDiffeo.refl (cylinder (circles c)))) (CollarDiffeo.refl h)) =
      Bicategory.whiskerRight (Bicategory.whiskerRight
        (Bicategory.whiskerRight (Bicategory.rightUnitor f).hom g) (𝟙 _)) h :=
    (ofDiffeo_glueDiffeo_refl _ _).trans (congrArg (Bicategory.whiskerRight · h)
      ((ofDiffeo_glueDiffeo_refl _ _).trans
        (congrArg (Bicategory.whiskerRight · _) (ofDiffeo_seamDiffeo f g))))
  refine (congrArg₂ Class.vcomp h₁ (congrArg₂ Class.vcomp h₂
    (congrArg (Class.vcomp · _) (ofDiffeo_seamDiffeo f (glue g h))))).trans ?_
  exact (associator_seams (B := (BordismBicat 1).carrier) f g h).trans
    (congrArg₂ Class.vcomp h₃ (ofDiffeo_seamDiffeo (glue f g) h)).symm

end ShortProofs.TuraevViroExtended.Pieces

end
