import Canon.Lemmas.Bicategory.ActionDeloopPivotal
import Canon.Lemmas.Bicategory.Semistrict.Word.Fold
import Canon.Published2.PivotalTwoCategory.Adjunct

/-!
# Tests for adjuncts in a pivotal 2-category

* The duality correspondence is an equivalence of categories. Bending the adjunct of a 1-morphism
  to the left is bending the 1-morphism itself.
* In the pivotal 2-category of a group `Q` acting on a group `A` and on a monoid `K`, whose objects
  are the elements of `Q` and whose 1-morphisms from an object to itself are the elements of `A`,
  the adjunct under an object `a` is the image under `a⁻¹`.
-/

namespace Published2.PivotalTwoCategory.AdjunctSanity

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P)

private theorem ev_congr {A A' : B} (h : A = A') : HEq (V.ev A) (V.ev A') := by
  subst h
  rfl

private theorem evaluation_heq (A : B) : HEq (evaluation V A) (V.ev (V.dualObj A)) :=
  eqToHom_comp_hom_heq _ _

/-- The evaluation of a tensor product, from those of the factors. -/
private theorem comp_evaluation_heq (A X : B) :
    HEq ((M.tensorLeft (V.dualObj X)).obj (eqToHom (M.tensorObj_assoc (V.dualObj A) A X).symm ≫
        (M.tensorRight X).obj (evaluation V A) ≫ eqToHom (M.tensorObj_unit_left X)) ≫
          evaluation V X) (evaluation V (M.tensorObj A X)) := by
  refine HEq.trans ?_ ((evaluation_heq V _).trans (ev_congr V (V.dualObj_tensorObj A X))).symm
  rw [V.ev_tensorObj, M.tensorLeft_comp, M.tensorLeft_comp, M.tensorLeft_eqToHom,
    M.tensorLeft_eqToHom, Bicategory.Strict.assoc, Bicategory.Strict.assoc]
  have hX := V.dualObj_dualObj X
  have hA := V.dualObj_dualObj A
  refine (eqToHom_comp_hom_heq _ _).trans (HEq.trans ?_ (eqToHom_comp_hom_heq _ _).symm)
  refine comp_heq_comp ?_ ?_ rfl ?_ ?_
  · rw [hX, hA]
  · rw [hX]
  · exact M.tensorLeft_obj_congr rfl (by rw [hX, hA]) (by rw [hX])
      (M.tensorRight_obj_congr hX.symm (by rw [hA]) rfl (evaluation_heq V A))
  · exact (eqToHom_comp_hom_heq _ _).trans ((evaluation_heq V X).trans
      (eqToHom_comp_hom_heq _ _).symm)

private theorem source_eq (A X Y : B) :
    M.tensorObj (V.dualObj (M.tensorObj A X)) Y =
      M.tensorObj (V.dualObj X) (M.tensorObj (V.dualObj A) Y) := by
  rw [V.dualObj_tensorObj, M.tensorObj_assoc]

private theorem obj_heq (A X Y : B) (f : Y ⟶ M.tensorObj A X) :
    HEq ((bendLeft V (M.tensorObj (V.dualObj A) Y) X).obj ((adjunct V A X Y).obj f))
      ((bendLeft V Y (M.tensorObj A X)).obj f) := by
  change HEq ((M.tensorLeft (V.dualObj X)).obj ((M.tensorLeft (V.dualObj A)).obj f ≫ _) ≫
    evaluation V X) ((M.tensorLeft (V.dualObj (M.tensorObj A X))).obj f ≫ _)
  rw [M.tensorLeft_comp, Bicategory.Strict.assoc]
  refine comp_heq_comp (source_eq V A X Y).symm (source_eq V A X _).symm rfl ?_
    (comp_evaluation_heq V A X)
  exact (M.tensorLeft_tensorLeft_obj _ _ f).trans
    (M.tensorLeft_obj_congr (V.dualObj_tensorObj A X).symm rfl rfl HEq.rfl)

private theorem map_heq (A X Y : B) {f g : Y ⟶ M.tensorObj A X} (α : f ⟶ g) :
    HEq ((bendLeft V (M.tensorObj (V.dualObj A) Y) X).map ((adjunct V A X Y).map α))
      ((bendLeft V Y (M.tensorObj A X)).map α) := by
  let c := eqToHom (M.tensorObj_assoc (V.dualObj A) A X).symm ≫
    (M.tensorRight X).obj (evaluation V A) ≫ eqToHom (M.tensorObj_unit_left X)
  change HEq ((M.tensorLeft (V.dualObj X)).map ((M.tensorLeft (V.dualObj A)).map α ▷ c) ▷
    evaluation V X) ((M.tensorLeft (V.dualObj (M.tensorObj A X))).map α ▷ _)
  have h (f : Y ⟶ M.tensorObj A X) :
      HEq ((M.tensorLeft (V.dualObj X)).obj ((M.tensorLeft (V.dualObj A)).obj f))
        ((M.tensorLeft (V.dualObj (M.tensorObj A X))).obj f) :=
    (M.tensorLeft_tensorLeft_obj _ _ f).trans
      (M.tensorLeft_obj_congr (V.dualObj_tensorObj A X).symm rfl rfl HEq.rfl)
  have h' : HEq ((M.tensorLeft (V.dualObj X)).map ((M.tensorLeft (V.dualObj A)).map α))
      ((M.tensorLeft (V.dualObj (M.tensorObj A X))).map α) :=
    (M.tensorLeft_tensorLeft_map _ _ α).trans (M.tensorLeft_map_congr
      (V.dualObj_tensorObj A X).symm rfl rfl HEq.rfl HEq.rfl HEq.rfl)
  refine (whiskerRight_cell_heq rfl rfl rfl (heq_of_eq (M.tensorLeft_comp _ _ _))
    (heq_of_eq (M.tensorLeft_comp _ _ _))
    ((heq_of_eq (M.tensorLeft_whiskerRight _ _ _)).trans (eqToHom_conj_cell_heq _ _ _))
    HEq.rfl).trans ((whiskerRight_comp_heq _ _ _).symm.trans ?_)
  exact whiskerRight_cell_heq (source_eq V A X Y).symm (source_eq V A X _).symm rfl (h f) (h g) h'
    (comp_evaluation_heq V A X)

/-- Property. Bending the adjunct of a 1-morphism into `A ⊠ X` to the left is bending the
1-morphism itself. -/
theorem adjunct_comp_bendLeft (A X Y : B) :
    adjunct V A X Y ⋙ bendLeft V (M.tensorObj (V.dualObj A) Y) X =
      bendLeft V Y (M.tensorObj A X) ⋙ homCast (source_eq V A X Y) rfl :=
  Functor.hext (fun f => eq_of_heq ((obj_heq V A X Y f).trans (homCast_obj _ _ _).symm))
    fun _ _ α => (map_heq V A X Y α).trans (homCast_map _ _ _).symm

omit [Strict B] in
private theorem isEquivalence_homCast {a b a' b' : B} (ha : a = a') (hb : b = b') :
    (homCast ha hb : (a ⟶ b) ⥤ (a' ⟶ b')).IsEquivalence := by
  subst ha hb
  exact inferInstanceAs (𝟭 _).IsEquivalence

/-- Property. The duality correspondence is an equivalence of categories. -/
theorem isEquivalence_adjunct (A X Y : B) : (adjunct V A X Y).IsEquivalence := by
  have : (bendLeft V (M.tensorObj (V.dualObj A) Y) X).IsEquivalence := V.isEquivalence_bendLeft _ _
  have : (bendLeft V Y (M.tensorObj A X)).IsEquivalence := V.isEquivalence_bendLeft _ _
  have := isEquivalence_homCast (source_eq V A X Y) (rfl : M.tensorUnit = _)
  have : (adjunct V A X Y ⋙ bendLeft V (M.tensorObj (V.dualObj A) Y) X).IsEquivalence := by
    rw [adjunct_comp_bendLeft]
    infer_instance
  exact Functor.isEquivalence_of_comp_right _ (bendLeft V (M.tensorObj (V.dualObj A) Y) X)

/-- Link. For `X = I` the adjunct of a 1-morphism `Y ⟶ A` is the 1-morphism bent to the left. -/
theorem adjunct_tensorUnit (A Y : B) (f : Y ⟶ A) :
    (adjunct V A M.tensorUnit Y).obj (f ≫ eqToHom (M.tensorObj_unit_right A).symm) =
      (bendLeft V Y A).obj f := by
  change (M.tensorLeft (V.dualObj A)).obj (f ≫ _) ≫ _ = (M.tensorLeft (V.dualObj A)).obj f ≫ _
  rw [M.tensorLeft_comp, M.tensorLeft_eqToHom, Bicategory.Strict.assoc]
  refine congrArg _ (eq_of_heq ?_)
  refine (eqToHom_comp_hom_heq _ _).trans ((eqToHom_conj_hom_heq _ _ _).trans ?_)
  exact M.tensorRight_unit_obj _

section Example

open ActionDeloop

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Group Q] (D : TensorData Q A K)

private theorem evaluation_elt (a : Obj Q A K) : Hom.elt (evaluation (onePivotal D) a) = 0 :=
  (comp_elt₁ _ _).trans (by rw [eqToHom_elt₁, zero_add]; rfl)

/-- Example. In the pivotal 2-category of a group `Q` acting on `A`, the adjunct of a 1-morphism
into `a ⊠ x` is its image under the inverse of `a`. -/
theorem adjunct_obj_elt {a x y : Obj Q A K} (f : y ⟶ (monoidal D).tensorObj a x) :
    Hom.elt ((adjunct (onePivotal D) a x y).obj f) = D.act a.as⁻¹ (Hom.elt f) := by
  refine (comp_elt₁ _ _).trans ?_
  rw [comp_elt₁, comp_elt₁, eqToHom_elt₁, eqToHom_elt₁, monoidal_tensorRight_obj_elt,
    evaluation_elt, add_zero, add_zero, add_zero]
  rfl

end Example

end Published2.PivotalTwoCategory.AdjunctSanity
