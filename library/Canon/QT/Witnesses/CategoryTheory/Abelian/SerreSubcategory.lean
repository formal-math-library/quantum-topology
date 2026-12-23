import Canon.CategoryTheory.Abelian.SerreSubcategory
import Canon.CategoryTheory.Abelian.SerreSubcategory.Sanity

namespace QT.Witnesses.CategoryTheory.Abelian.SerreSubcategory

open _root_.CategoryTheory _root_.CategoryTheory.Limits

/-- The extension `0 → ℤ →(3·) ℤ →(mod 3) ℤ/3 → 0` of `ℤ/3` by `ℤ` in abelian groups; it is not
split (EGNO, Definition 1.4.2, the standard non-trivial element of `Ext¹(ℤ/3, ℤ)`). -/
def extThree : Extension (AddCommGrpCat.of (ZMod 3)) (AddCommGrpCat.of ℤ) :=
  _root_.CategoryTheory.SerreSubcategory.Sanity.signedExt 1 (by norm_num)

/-- The split extension `0 → ℤ → ℤ ⊞ ℤ → ℤ → 0` of abelian groups. -/
noncomputable def splitInt : Extension (AddCommGrpCat.of ℤ) (AddCommGrpCat.of ℤ) :=
  _root_.CategoryTheory.SerreSubcategory.Sanity.splitExt _ _

/-- The shear `(x, y) ↦ (x + y, y)` of `ℤ ⊞ ℤ`: a morphism of extensions from the split extension
of `ℤ` by `ℤ` to itself (it fixes `ℤ → ℤ ⊞ ℤ` and induces the identity on the quotient `ℤ`). -/
noncomputable def shear : Extension.Hom splitInt splitInt where
  hom := 𝟙 _ + biprod.snd ≫ biprod.inl
  comm_i := by
    change biprod.inl ≫ (𝟙 _ + biprod.snd ≫ biprod.inl) = biprod.inl
    simp [Preadditive.comp_add]
  comm_p := by
    change (𝟙 _ + biprod.snd ≫ biprod.inl) ≫ biprod.snd = biprod.snd
    simp [Preadditive.add_comp]

/-- The shear is not the identity morphism of extensions. -/
theorem shear_ne_id : shear.hom ≠ 𝟙 splitInt.Z := by
  intro h
  change 𝟙 _ + biprod.snd ≫ biprod.inl = 𝟙 _ at h
  have h1 := congrArg (fun f => biprod.inr ≫ f ≫ biprod.fst) h
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.assoc,
    biprod.inr_fst, biprod.inl_fst, biprod.inr_snd_assoc, zero_add] at h1
  have h2 := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => f.hom 1) h1
  simp at h2

end QT.Witnesses.CategoryTheory.Abelian.SerreSubcategory

