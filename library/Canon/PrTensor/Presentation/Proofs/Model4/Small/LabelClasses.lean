import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Labels
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsTwo

/-!
# Labels of equivalent cells

In every presented space isomorphic 3-morphisms and equivalent 2-morphisms of the sub-4-category
label equivalent cells, an object times the category of vector spaces is labelled as the object,
and two 1-morphisms with the same product with the regular algebra of vector spaces label
equivalent arrows. So a set of cells meeting every class gives a set of labels meeting every
class.

## Main results

* `BraidedDualizability.BrTensModel.Small.isEquivalentObj_three_of_iso`
* `BraidedDualizability.BrTensModel.Small.isEquivalentObj_two_of_inverse`
* `BraidedDualizability.BrTensModel.Small.isEquivalentObj_one_of_product_vect`
* `BraidedDualizability.BrTensModel.Small.isEquivalentObj_obj_of_product_vect`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.BrTensModel.Small

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

/-- Isomorphic functors label equivalent 3-morphisms. -/
theorem isEquivalentObj_three_of_iso {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    {f g : S.Three M N} (e : f.1 ≅ g.1) : IsEquivalentObj _ (P.three f) (P.three g) :=
  isEquivalentObj_of_homMk_eq (Reading.isComplete_twoHom P C D)
    ((Reading.threeClass_eq_iff P f g).2 ⟨e⟩)

/-- Centered bimodule categories with inverse functors between them label equivalent
2-morphisms. -/
theorem isEquivalentObj_two_of_inverse {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (f : S.Three M N) (g : S.Three N M) (η : f.1 ≫ g.1 ≅ 𝟙 M.1) (ε : g.1 ≫ f.1 ≅ 𝟙 N.1) :
    IsEquivalentObj _ (P.two M) (P.two N) :=
  isEquivalentObj_of_hoCat_iso (Reading.isComplete_twoHom P C D)
    ⟨Reading.threeClass P f, Reading.threeClass P g,
      (Reading.threeClass_comp P f g).trans
        (((Reading.threeClass_eq_iff P _ ⟨_, S.three_id M.2⟩).2 ⟨η⟩).trans
          (Reading.threeClass_id P M)),
      (Reading.threeClass_comp P g f).trans
        (((Reading.threeClass_eq_iff P _ ⟨_, S.three_id N.2⟩).2 ⟨ε⟩).trans
          (Reading.threeClass_id P N))⟩

/-- Two central algebras with one product with the regular algebra of vector spaces label
equivalent 1-morphisms. -/
theorem isEquivalentObj_one_of_product_vect {X Y X' Y' : S.Obj} {C C' : S.One X Y}
    {D : S.One X' Y'} {PX : BrTensCat.Product X.1 (BrTensCat.vect k) X'.1}
    {PY : BrTensCat.Product Y.1 (BrTensCat.vect k) Y'.1}
    (h : CentralAlg.Product C.1 (CentralAlg.regular (BrTensCat.vect k)) PX PY D.1)
    (h' : CentralAlg.Product C'.1 (CentralAlg.regular (BrTensCat.vect k)) PX PY D.1) :
    IsEquivalentObj _ (P.one C) (P.one C') := by
  let M := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  let V : S.Obj := ⟨BrTensCat.vect k, S.obj_vect⟩
  let W : S.One V V := ⟨CentralAlg.regular V.1, S.one_regular V.2⟩
  obtain ⟨θ, hθ⟩ := Objects.exists_productIso P
  obtain ⟨i⟩ := Objects.nonempty_vectIso P
  have e := hθ (X₂ := V) (Y₂ := V) (D := W) h
  have e' := hθ (X₂ := V) (Y₂ := V) (D := W) h'
  rw [← e', cancel_mono, Objects.arrLabel_regular] at e
  have key : ∀ f : Objects.objLabel P X ⟶ Objects.objLabel P Y,
      (_ ◁ i.hom) ≫ (f ⊗ₘ 𝟙 (Objects.objLabel P V)) = (f ▷ 𝟙_ _) ≫ (_ ◁ i.hom) := fun f => by
    rw [tensorHom_id, whisker_exchange]
  have e₂ := congrArg (fun t => (_ ◁ i.hom) ≫ t) e
  simp only [key, cancel_mono, whiskerRight_iff] at e₂
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  exact isEquivalentObj_of_homMk_eq P.complete
    ((hoPointsFunctor P.monoidal 1).map_injective e₂)

/-- A product of an object with the category of vector spaces labels an equivalent object. -/
theorem isEquivalentObj_obj_of_product_vect {X Y : S.Obj}
    (T : BrTensCat.Product X.1 (BrTensCat.vect k) Y.1) :
    IsEquivalentObj (A.obj (1 : ℕ)) (P.obj X) (P.obj Y) := by
  let M := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  obtain ⟨θ, -⟩ := Objects.exists_productIso P
  obtain ⟨i⟩ := Objects.nonempty_vectIso P
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  exact isEquivalentObj_of_hoCat_iso P.complete ((hoPointsFunctor P.monoidal 1).preimageIso
    ((ρ_ _).symm ≪≫ whiskerLeftIso _ i ≪≫ θ (Y := ⟨_, S.obj_vect⟩) T))

end BraidedDualizability.BrTensModel.Small
