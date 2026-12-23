import Canon.PrTensor.Presentation.Proofs.Model.BimoduleRestriction
import Canon.PrTensor.Presentation.Proofs.Model.CollageEdge
import Canon.PrTensor.Presentation.Proofs.Model.CollagePointHom

/-!
# Edges restricted along monoidal equivalences at both vertices

A coded bimodule category restricted along cocontinuous monoidal equivalences maps to the original
one by a morphism of collages with the identity in the middle and the equivalences at the vertices.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory Simplicial
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensModel.Collage

universe u

variable {k : Type u} [Field k] {A A' B B' : PrCode k}
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B'.Obj] [MonoidalPreadditive B'.Obj]
  [MonoidalLinear k B'.Obj] [∀ X : B'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (N : PrCode k) [MonoidalLeftAction A.Obj N.Obj] [MonoidalRightAction B.Obj N.Obj]
  [BimoduleCategory k A.Obj B.Obj N.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj N.Obj]
  (J : A'.Obj ⥤ A.Obj) [J.Monoidal] [J.IsEquivalence] (hJ : IsCocontinuousLinear k J)
  (K : B'.Obj ⥤ B.Obj) [K.Monoidal] [K.IsEquivalence] (hK : IsCocontinuousLinear k K)

/-- The collage of a bimodule category restricted along monoidal functors at both ends. -/
def restrictedEdge : CollageData k ⦋1⦌ :=
  letI := restrictLeftAction J N.Obj
  letI := restrictRightAction K N.Obj
  letI := BimoduleCategory.restrict (M := N.Obj) J K (hJ.isRightExactLinear k)
    (hK.isRightExactLinear k)
  haveI := IsCocontinuousBimodule.restrict (C := A.Obj) (D := B.Obj) (M := N.Obj) J K
  edge A' B' N

/-- The functors from a restricted edge to the original one. -/
def edgeRestrictApp : ∀ i j (h : i ≤ j), (restrictedEdge N J hJ K hK).Cell i j h ⥤
    (edge A B N).Cell i j h := fun i j h ↦ match i, j, h with
  | 0, 0, _ => J
  | 0, 1, _ => 𝟭 N.Obj
  | 1, 1, _ => K
  | 1, 0, h => absurd h (by decide)

/-- The comparisons from a restricted edge to the original one. -/
def edgeRestrictμ : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l)
    (X : (restrictedEdge N J hJ K hK).Cell i j h) (Y : (restrictedEdge N J hJ K hK).Cell j l h'),
    (edge A B N).mul h h' ((edgeRestrictApp N J hJ K hK i j h).obj X)
        ((edgeRestrictApp N J hJ K hK j l h').obj Y) ≅
      (edgeRestrictApp N J hJ K hK i l (h.trans h')).obj
        ((restrictedEdge N J hJ K hK).mul h h' X Y) :=
  fun {i j l} h h' ↦ match i, j, l, h, h' with
  | 0, 0, 0, _, _ => fun (X Y : A'.Obj) ↦ μIso J X Y
  | 0, 0, 1, _, _ => fun _ _ ↦ Iso.refl _
  | 0, 1, 0, _, h => absurd h (by decide)
  | 0, 1, 1, _, _ => fun _ _ ↦ Iso.refl _
  | 1, 0, 0, h, _ => absurd h (by decide)
  | 1, 0, 1, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)
  | 1, 1, 1, _, _ => fun (X Y : B'.Obj) ↦ μIso K X Y

/-- The morphism from a restricted edge to the original one. -/
def edgeRestrictMap : CollageHom (restrictedEdge N J hJ K hK) (edge A B N) where
  app := edgeRestrictApp N J hJ K hK
  cocontinuous i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [hJ, ⟨inferInstanceAs (𝟭 N.Obj).Additive, inferInstanceAs ((𝟭 N.Obj).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{u, u} (𝟭 N.Obj))⟩, hK]
  isEquivalence i := by
    fin_cases i
    exacts [inferInstanceAs J.IsEquivalence, inferInstanceAs K.IsEquivalence]
  μ h h' := edgeRestrictμ N J hJ K hK h h'
  ε := fun i ↦ match i with
    | 0 => εIso J
    | 1 => εIso K
  μ_naturality_left {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact fun {X X'} (f : X ⟶ X') Y ↦ μ_natural_left J f Y
    · exact fun {X X'} (f : X ⟶ X') Y ↦ (Category.comp_id _).trans (Category.id_comp _).symm
    · exact fun {X X'} (f : X ⟶ X') Y ↦ (Category.comp_id _).trans (Category.id_comp _).symm
    · exact fun {X X'} (f : X ⟶ X') Y ↦ μ_natural_left K f Y
  μ_naturality_right {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact fun X {Y Y'} g ↦ μ_natural_right J X g
    · exact fun X {Y Y'} g ↦ (Category.comp_id _).trans (Category.id_comp _).symm
    · exact fun X {Y Y'} g ↦ (Category.comp_id _).trans (Category.id_comp _).symm
    · exact fun X {Y Y'} g ↦ μ_natural_right K X g
  μ_assoc {i j l p} h h' h'' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide))
    · exact fun X Y Z ↦ Functor.LaxMonoidal.associativity J X Y Z
    · intro (X : A'.Obj) (Y : A'.Obj) (Z : N.Obj)
      change μ J X Y ⊵ₗ Z ≫ 𝟙 _ ≫ δ J X Y ⊵ₗ Z ≫ (αₗ (J.obj X) (J.obj Y) Z).hom =
        (αₗ (J.obj X) (J.obj Y) Z).hom ≫ J.obj X ⊴ₗ 𝟙 _ ≫ 𝟙 _
      simp [← MonoidalLeftAction.comp_actionHomLeft_assoc]
    · intro (X : A'.Obj) (Y : N.Obj) (Z : B'.Obj)
      change 𝟙 _ ⊵ᵣ K.obj Z ≫ 𝟙 _ ≫ (BimoduleCategory.middle k (J.obj X) Y (K.obj Z)).hom =
        (BimoduleCategory.middle k (J.obj X) Y (K.obj Z)).hom ≫ J.obj X ⊴ₗ 𝟙 _ ≫ 𝟙 _
      simp
    · intro (X : N.Obj) (Y : B'.Obj) (Z : B'.Obj)
      change 𝟙 _ ⊵ᵣ K.obj Z ≫ 𝟙 _ ≫ (αᵣ X (K.obj Y) (K.obj Z)).inv ≫ X ⊴ᵣ μ K Y Z =
        (αᵣ X (K.obj Y) (K.obj Z)).inv ≫ X ⊴ᵣ μ K Y Z ≫ 𝟙 _
      simp
    · exact fun X Y Z ↦ Functor.LaxMonoidal.associativity K X Y Z
  μ_lu {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact fun X ↦ (Functor.LaxMonoidal.left_unitality J X).symm
    · intro (X : N.Obj)
      change ε J ⊵ₗ X ≫ 𝟙 _ ≫ η J ⊵ₗ X ≫ (λₗ X).hom = (λₗ X).hom
      simp [← MonoidalLeftAction.comp_actionHomLeft_assoc]
    · exact fun X ↦ (Functor.LaxMonoidal.left_unitality K X).symm
  μ_ru {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact fun X ↦ (Functor.LaxMonoidal.right_unitality J X).symm
    · intro (X : N.Obj)
      change X ⊴ᵣ ε K ≫ 𝟙 _ ≫ X ⊴ᵣ η K ≫ (ρᵣ X).hom = (ρᵣ X).hom
      simp [← MonoidalRightAction.actionHomRight_comp_assoc]
    · exact fun X ↦ (Functor.LaxMonoidal.right_unitality K X).symm

/-- All functors of the morphism from a restricted edge are equivalences. -/
theorem isEquivalence_edgeRestrictMap (i j : Fin 2) (h : i ≤ j) :
    ((edgeRestrictMap N J hJ K hK).app i j h).IsEquivalence := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  exacts [inferInstanceAs J.IsEquivalence, inferInstanceAs (𝟭 N.Obj).IsEquivalence,
    inferInstanceAs K.IsEquivalence]

end BraidedDualizability.TensModel.Collage

end
