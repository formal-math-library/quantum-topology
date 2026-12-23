import Canon.PrTensor.Presentation.Proofs.Model.UnitData
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingPlane

/-!
# The faces of the plane of a pairing

The three faces of the plane of a pairing in the direction of the triangles are the planes of the
two factors and of the target.

## Main results

* `BraidedDualizability.BrTensModel.CentredPairing.toPlane_first`,
  `BraidedDualizability.BrTensModel.CentredPairing.toPlane_second`,
  `BraidedDualizability.BrTensModel.CentredPairing.toPlane_composed`: the faces.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

section Heq

variable {P : Type} [Preorder P] {A A' B B' C C' : Collage k P}

/-- Products of equal collages with equal functors and comparisons are equal. -/
theorem collageProduct_heq (hA : A = A') (hB : B = B') (hC : C = C')
    {Φ : CollageProduct A B C} {Ψ : CollageProduct A' B' C'}
    (functor : ∀ i j h, HEq (Φ.functor i j h) (Ψ.functor i j h))
    (interchange : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) X Y X' Y' U V U' V',
      HEq X U → HEq Y V → HEq X' U' → HEq Y' V' →
        HEq (Φ.interchange h h' X Y X' Y') (Ψ.interchange h h' U V U' V'))
    (unitIso : ∀ i, HEq (Φ.unitIso i) (Ψ.unitIso i)) : HEq Φ Ψ := by
  subst hA hB hC
  exact heq_of_eq (CollageProduct.ext_of_heq
    (funext fun i ↦ funext fun j ↦ funext fun h ↦ eq_of_heq (functor i j h))
    (fun h h' X Y X' Y' ↦ interchange h h' X Y X' Y' X Y X' Y' HEq.rfl HEq.rfl HEq.rfl HEq.rfl)
    unitIso)

/-- Points of equal collages with equal cells and comparisons are equal. -/
theorem collagePoint_heq (hB : B = B') {e : CollagePoint B} {e' : CollagePoint B'}
    (cell : ∀ i j h, HEq (e.cell i j h) (e'.cell i j h))
    (compIso : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      HEq (e.compIso h h') (e'.compIso h h'))
    (unitIso : ∀ i, HEq (e.unitIso i) (e'.unitIso i)) : HEq e e' := by
  subst hB
  obtain ⟨c, m, v, _, _, _⟩ := e
  obtain ⟨c', m', v', _, _, _⟩ := e'
  obtain rfl : c = c' := funext fun i ↦ funext fun j ↦ funext fun h ↦ eq_of_heq (cell i j h)
  obtain rfl : @m = @m' := by
    funext i j l h h'
    exact eq_of_heq (compIso h h')
  obtain rfl : v = v' := funext fun i ↦ eq_of_heq (unitIso i)
  rfl

end Heq

attribute [local instance] CentredCollage.cellLeftAction CentredCollage.cellRightAction
  CentredCollage.cellBimodule CentredCollage.cellCocontinuous

namespace CentredPairing

variable {A₁ A₂ A₃ : PrCode k}
  [MonoidalCategory A₁.Obj] [BraidedCategory A₁.Obj] [MonoidalPreadditive A₁.Obj]
  [MonoidalLinear k A₁.Obj] [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₂.Obj] [BraidedCategory A₂.Obj] [MonoidalPreadditive A₂.Obj]
  [MonoidalLinear k A₂.Obj] [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₃.Obj] [BraidedCategory A₃.Obj] [MonoidalPreadditive A₃.Obj]
  [MonoidalLinear k A₃.Obj] [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {X : CentredCollage k Q A₁.Obj A₂.Obj} {Y : CentredCollage k Q A₂.Obj A₃.Obj}
  {Z : CentredCollage k Q A₁.Obj A₃.Obj} (T : CentredPairing X Y Z)

/-- The first face of a triangle is the row of the first factor. -/
theorem triangle_first (p q : Q) (g : p ≤ q) :
    (T.triangle p q g).restrict (SimplexCategory.δ (2 : Fin 3)).toOrderHom = X.row p q g :=
  Collage.composite_pullback_first A₁ A₂ A₃ (X.collage.hom p q g) (Y.collage.hom p q g)
    (Z.collage.hom p q g) (T.balancedFunctor p q g)
    ⟨fun m ↦ T.prod.cocontinuous_left p q g m, fun n ↦ T.prod.cocontinuous_right p q g n⟩

/-- The second face of a triangle is the row of the second factor. -/
theorem triangle_second (p q : Q) (g : p ≤ q) :
    (T.triangle p q g).restrict (SimplexCategory.δ (0 : Fin 3)).toOrderHom = Y.row p q g :=
  Collage.composite_pullback_second A₁ A₂ A₃ (X.collage.hom p q g) (Y.collage.hom p q g)
    (Z.collage.hom p q g) (T.balancedFunctor p q g)
    ⟨fun m ↦ T.prod.cocontinuous_left p q g m, fun n ↦ T.prod.cocontinuous_right p q g n⟩

/-- The composed face of a triangle is the row of the target. -/
theorem triangle_composed (p q : Q) (g : p ≤ q) :
    (T.triangle p q g).restrict (SimplexCategory.δ (1 : Fin 3)).toOrderHom = Z.row p q g :=
  Collage.composite_pullback_composed A₁ A₂ A₃ (X.collage.hom p q g) (Y.collage.hom p q g)
    (Z.collage.hom p q g) (T.balancedFunctor p q g)
    ⟨fun m ↦ T.prod.cocontinuous_left p q g m, fun n ↦ T.prod.cocontinuous_right p q g n⟩

/-- The first face of the plane of a pairing is the plane of the first factor. -/
theorem toPlane_first :
    T.toPlane.restrict (SimplexCategory.δ (2 : Fin 3)).toOrderHom OrderHom.id = X.toPlane :=
  Plane.ext_of_heq (T.triangle_first)
    (fun g g' ↦ collageProduct_heq (T.triangle_first _ _ _) (T.triangle_first _ _ _)
      (T.triangle_first _ _ _)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;>
        first | exact absurd h (by decide) | exact HEq.rfl)
      (fun {i j l} h h' a b a' b' a₁ b₁ a₁' b₁' ea eb ea' eb' ↦ by
        fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
          fin_cases l <;> (try exact absurd h' (by decide)) <;>
          (cases ea; cases eb; cases ea'; cases eb'; exact HEq.rfl))
      fun i ↦ by fin_cases i <;> exact HEq.rfl)
    (fun p ↦ collagePoint_heq (T.triangle_first _ _ _)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;>
        first | exact absurd h (by decide) | exact HEq.rfl)
      (fun {i j l} h h' ↦ by
        fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
          fin_cases l <;> first | exact absurd h' (by decide) | exact HEq.rfl)
      fun i ↦ by fin_cases i <;> exact HEq.rfl)
    (fun _ _ _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)
    (fun _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)
    (fun _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)

/-- The second face of the plane of a pairing is the plane of the second factor. -/
theorem toPlane_second :
    T.toPlane.restrict (SimplexCategory.δ (0 : Fin 3)).toOrderHom OrderHom.id = Y.toPlane :=
  Plane.ext_of_heq (T.triangle_second)
    (fun g g' ↦ collageProduct_heq (T.triangle_second _ _ _) (T.triangle_second _ _ _)
      (T.triangle_second _ _ _)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;>
        first | exact absurd h (by decide) | exact HEq.rfl)
      (fun {i j l} h h' a b a' b' a₁ b₁ a₁' b₁' ea eb ea' eb' ↦ by
        fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
          fin_cases l <;> (try exact absurd h' (by decide)) <;>
          (cases ea; cases eb; cases ea'; cases eb'; exact HEq.rfl))
      fun i ↦ by fin_cases i <;> exact HEq.rfl)
    (fun p ↦ collagePoint_heq (T.triangle_second _ _ _)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;>
        first | exact absurd h (by decide) | exact HEq.rfl)
      (fun {i j l} h h' ↦ by
        fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
          fin_cases l <;> first | exact absurd h' (by decide) | exact HEq.rfl)
      fun i ↦ by fin_cases i <;> exact HEq.rfl)
    (fun _ _ _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)
    (fun _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)
    (fun _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)

/-- The composed face of the plane of a pairing is the plane of the target. -/
theorem toPlane_composed :
    T.toPlane.restrict (SimplexCategory.δ (1 : Fin 3)).toOrderHom OrderHom.id = Z.toPlane :=
  Plane.ext_of_heq (T.triangle_composed)
    (fun g g' ↦ collageProduct_heq (T.triangle_composed _ _ _) (T.triangle_composed _ _ _)
      (T.triangle_composed _ _ _)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;>
        first | exact absurd h (by decide) | exact HEq.rfl)
      (fun {i j l} h h' a b a' b' a₁ b₁ a₁' b₁' ea eb ea' eb' ↦ by
        fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
          fin_cases l <;> (try exact absurd h' (by decide)) <;>
          (cases ea; cases eb; cases ea'; cases eb'; exact HEq.rfl))
      fun i ↦ by fin_cases i <;> exact HEq.rfl)
    (fun p ↦ collagePoint_heq (T.triangle_composed _ _ _)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;>
        first | exact absurd h (by decide) | exact HEq.rfl)
      (fun {i j l} h h' ↦ by
        fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
          fin_cases l <;> first | exact absurd h' (by decide) | exact HEq.rfl)
      fun i ↦ by fin_cases i <;> exact HEq.rfl)
    (fun _ _ _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)
    (fun _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)
    (fun _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)

end CentredPairing

end BraidedDualizability.BrTensModel

end
