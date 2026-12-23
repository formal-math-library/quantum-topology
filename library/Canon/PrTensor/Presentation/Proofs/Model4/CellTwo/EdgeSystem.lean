import Canon.PrTensor.Presentation.Proofs.Model.CollageEdge
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.CentralCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CrossingLaws

/-!
# Central systems on edges

Two monoidal functors to the Drinfeld centres of coded tensor categories and a centered crossing
of a bimodule category between them make a central system on the collage on an edge. Its
restrictions to the two points are the systems of the two functors.

## Main definitions

* `BraidedDualizability.BrTensModel.IsCenteredCrossing`: centered crossings.
* `BraidedDualizability.BrTensModel.edgeSystem`: the central system on an edge.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Simplicial
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe w v u u₀ u₀' u₁ u₂ u₃

section Centering

variable (k : Type w) [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  (M : Type u₃) [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {A : Type u₀} [Category.{v} A] [MonoidalCategory A]
  (G₀ : A ⥤ Center C) [G₀.Monoidal] (G₁ : A ⥤ Center D) [G₁.Monoidal]

/-- A crossing between the values of two functors to Drinfeld centres is centered: natural, and
compatible with both actions through the half-braidings and with the tensor constraints. -/
structure IsCenteredCrossing (e : ∀ (a : A) (m : M), (G₀.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G₁.obj a).1) :
    Prop where
  /-- It is natural in the object of `A`. -/
  naturality_left {a b : A} (f : a ⟶ b) (m : M) :
    (G₀.map f).f ⊵ₗ m ≫ (e b m).hom = (e a m).hom ≫ m ⊴ᵣ (G₁.map f).f
  /-- It is natural in the object acted on. -/
  naturality_right (a : A) {m m' : M} (f : m ⟶ m') :
    (G₀.obj a).1 ⊴ₗ f ≫ (e a m').hom = (e a m).hom ≫ f ⊵ᵣ (G₁.obj a).1
  /-- It is compatible with the left action. -/
  crossesLeft (a : A) : CrossesLeft k (fun m ↦ (e a m).hom) (G₀.obj a).2.β
  /-- It is compatible with the right action. -/
  crossesRight (a : A) : CrossesRight k (fun m ↦ (e a m).hom) (G₁.obj a).2.β
  /-- It is compatible with the tensor constraints. -/
  crossesTensor (a b : A) : CrossesTensor k (fun m ↦ (e a m).hom) (fun m ↦ (e b m).hom)
    (fun m ↦ (e (a ⊗ b) m).hom) (μ G₀ a b).f (μ G₁ a b).f

variable {k M G₀ G₁}

/-- A centered crossing seen along a monoidal functor is centered. -/
theorem IsCenteredCrossing.precomp {A' : Type u₀'} [Category.{v} A'] [MonoidalCategory A']
    (F : A' ⥤ A) [F.Monoidal]
    {e : ∀ (a : A) (m : M), (G₀.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G₁.obj a).1}
    (he : IsCenteredCrossing k M G₀ G₁ e) :
    IsCenteredCrossing k M (F ⋙ G₀) (F ⋙ G₁) (fun a ↦ e (F.obj a)) where
  naturality_left f m := he.naturality_left (F.map f) m
  naturality_right a _ _ f := he.naturality_right (F.obj a) f
  crossesLeft a := he.crossesLeft (F.obj a)
  crossesRight a := he.crossesRight (F.obj a)
  crossesTensor a b m := by
    change ((μ G₀ _ _).f ≫ (G₀.map (μ F a b)).f) ⊵ₗ m ≫ (e (F.obj (a ⊗ b)) m).hom =
      (αₗ (G₀.obj (F.obj a)).1 (G₀.obj (F.obj b)).1 m).hom ≫
        (G₀.obj (F.obj a)).1 ⊴ₗ (e (F.obj b) m).hom ≫
          (BimoduleCategory.middle k (G₀.obj (F.obj a)).1 m (G₁.obj (F.obj b)).1).inv ≫
            (e (F.obj a) m).hom ⊵ᵣ (G₁.obj (F.obj b)).1 ≫
              (αᵣ m (G₁.obj (F.obj a)).1 (G₁.obj (F.obj b)).1).inv ≫
                m ⊴ᵣ ((μ G₁ _ _).f ≫ (G₁.map (μ F a b)).f)
    rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, he.naturality_left]
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (he.crossesTensor (F.obj a) (F.obj b) m)).trans ?_)
    simp only [Category.assoc]
    erw [MonoidalRightAction.actionHomRight_comp]

end Centering

variable {k : Type u} [Field k] (P R : PrCode k)
  [MonoidalCategory P.Obj] [MonoidalPreadditive P.Obj]
  [MonoidalLinear k P.Obj] [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory R.Obj] [MonoidalPreadditive R.Obj]
  [MonoidalLinear k R.Obj] [∀ X : R.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : R.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (M : PrCode k) [MonoidalLeftAction P.Obj M.Obj] [MonoidalRightAction R.Obj M.Obj]
  [BimoduleCategory k P.Obj R.Obj M.Obj] [IsCocontinuousBimodule P.Obj R.Obj M.Obj]
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  (G₀ : A ⥤ Center P.Obj) [G₀.Monoidal] (G₁ : A ⥤ Center R.Obj) [G₁.Monoidal]

variable {P R M G₀ G₁}
  (hG₀ : IsCocontinuousLinear k (G₀ ⋙ Center.forget P.Obj))
  (hG₁ : IsCocontinuousLinear k (G₁ ⋙ Center.forget R.Obj))
  (hbr₀ : ∀ a a' : A, μ G₀ a a' ≫ G₀.map (br a a').hom =
    (β_ (G₀.obj a) (G₀.obj a')).hom ≫ μ G₀ a' a)
  (hbr₁ : ∀ a a' : A, μ G₁ a a' ≫ G₁.map (br a a').hom =
    (β_ (G₁.obj a) (G₁.obj a')).hom ≫ μ G₁ a' a)
  {e : ∀ (a : A) (m : M.Obj), (G₀.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G₁.obj a).1}
  (he : IsCenteredCrossing k M.Obj G₀ G₁ e)

/-- The central system on an edge of two functors to Drinfeld centres and a centered crossing. -/
def edgeSystem : CentralSystem (Collage.edge P R M) A br where
  obj
    | 0 => G₀ ⋙ Center.forget P.Obj
    | 1 => G₁ ⋙ Center.forget R.Obj
  cocontinuous
    | 0 => hG₀
    | 1 => hG₁
  μ
    | 0 => (centralSystemOfCenter P G₀ hG₀ hbr₀).μ 0
    | 1 => (centralSystemOfCenter R G₁ hG₁ hbr₁).μ 0
  ε
    | 0 => (centralSystemOfCenter P G₀ hG₀ hbr₀).ε 0
    | 1 => (centralSystemOfCenter R G₁ hG₁ hbr₁).ε 0
  μ_naturality_left
    | 0 => (centralSystemOfCenter P G₀ hG₀ hbr₀).μ_naturality_left 0
    | 1 => (centralSystemOfCenter R G₁ hG₁ hbr₁).μ_naturality_left 0
  μ_naturality_right
    | 0 => (centralSystemOfCenter P G₀ hG₀ hbr₀).μ_naturality_right 0
    | 1 => (centralSystemOfCenter R G₁ hG₁ hbr₁).μ_naturality_right 0
  μ_assoc
    | 0 => (centralSystemOfCenter P G₀ hG₀ hbr₀).μ_assoc 0
    | 1 => (centralSystemOfCenter R G₁ hG₁ hbr₁).μ_assoc 0
  μ_lu
    | 0 => (centralSystemOfCenter P G₀ hG₀ hbr₀).μ_lu 0
    | 1 => (centralSystemOfCenter R G₁ hG₁ hbr₁).μ_lu 0
  μ_ru
    | 0 => (centralSystemOfCenter P G₀ hG₀ hbr₀).μ_ru 0
    | 1 => (centralSystemOfCenter R G₁ hG₁ hbr₁).μ_ru 0
  cross {p q} g := match p, q, g with
    | 0, 0, _ => (centralSystemOfCenter P G₀ hG₀ hbr₀).cross (le_refl 0)
    | 0, 1, _ => e
    | 1, 1, _ => (centralSystemOfCenter R G₁ hG₁ hbr₁).cross (le_refl 0)
    | 1, 0, g => absurd g (by decide)
  cross_naturality_left {p q} g {a b} f X := by
    fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
    · exact (centralSystemOfCenter P G₀ hG₀ hbr₀).cross_naturality_left (le_refl 0) f X
    · exact he.naturality_left f X
    · exact (centralSystemOfCenter R G₁ hG₁ hbr₁).cross_naturality_left (le_refl 0) f X
  cross_naturality_right {p q} g a {X Y} f := by
    fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
    · exact (centralSystemOfCenter P G₀ hG₀ hbr₀).cross_naturality_right (le_refl 0) a f
    · exact he.naturality_right a f
    · exact (centralSystemOfCenter R G₁ hG₁ hbr₁).cross_naturality_right (le_refl 0) a f
  cross_comp {p q r} g g' a X Y := by
    fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide)) <;>
      fin_cases r <;> (try exact absurd g' (by decide))
    · exact (centralSystemOfCenter P G₀ hG₀ hbr₀).cross_comp (le_refl 0) (le_refl 0) a X Y
    · exact he.crossesLeft a X Y
    · exact he.crossesRight a X Y
    · exact (centralSystemOfCenter R G₁ hG₁ hbr₁).cross_comp (le_refl 0) (le_refl 0) a X Y
  cross_tensor {p q} g a a' X := by
    fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
    · exact (centralSystemOfCenter P G₀ hG₀ hbr₀).cross_tensor (le_refl 0) a a' X
    · exact he.crossesTensor a a' X
    · exact (centralSystemOfCenter R G₁ hG₁ hbr₁).cross_tensor (le_refl 0) a a' X
  cross_braiding
    | 0 => (centralSystemOfCenter P G₀ hG₀ hbr₀).cross_braiding 0
    | 1 => (centralSystemOfCenter R G₁ hG₁ hbr₁).cross_braiding 0

end BraidedDualizability.BrTensModel

end
