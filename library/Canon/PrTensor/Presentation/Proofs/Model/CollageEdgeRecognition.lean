import Canon.PrTensor.Presentation.Proofs.Model.CollageBundled
import Canon.PrTensor.Presentation.Proofs.Model.CollageEdge

/-!
# Every collage on an edge is that of a bimodule category

A collage on an edge is the collage of its middle category, which is a bimodule category with
cocontinuous actions over the two categories at the vertices.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory Simplicial

namespace BraidedDualizability.TensModel.Collage

universe u

variable {k : Type u} [Field k]

attribute [local instance] monoidal leftAction rightAction bimoduleCategory

/-- A collage on `[1]` is the collage of its middle category as a bimodule category over the
two diagonal ones. -/
theorem eq_edge (E : CollageData k ⦋1⦌) :
    letI := E.monoidalPreadditive 0
    letI := E.monoidalLinear 0
    letI := E.monoidalPreadditive 1
    letI := E.monoidalLinear 1
    haveI : ∀ X : E.Cell 0 0 le_rfl, PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
      fun X ↦ (E.cocontinuous_left le_rfl le_rfl X).preservesColimits
    haveI : ∀ X : E.Cell 0 0 le_rfl, PreservesColimitsOfSize.{u, u} (tensorRight X) :=
      fun X ↦ (E.cocontinuous_right le_rfl le_rfl X).preservesColimits
    haveI : ∀ X : E.Cell 1 1 le_rfl, PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
      fun X ↦ (E.cocontinuous_left le_rfl le_rfl X).preservesColimits
    haveI : ∀ X : E.Cell 1 1 le_rfl, PreservesColimitsOfSize.{u, u} (tensorRight X) :=
      fun X ↦ (E.cocontinuous_right le_rfl le_rfl X).preservesColimits
    haveI := E.isCocontinuousBimodule 0 1 (by decide : (0 : Fin 2) ≤ 1)
    E = edge (E.hom 0 0 le_rfl) (E.hom 1 1 le_rfl)
      (E.hom 0 1 _) := by
  refine ext_of_heq (fun i j h ↦ ?_) (fun {i j l} h h' ↦ ?_) (fun i ↦ ?_)
    (fun {i j l p} h h' h'' ↦ ?_) (fun {i j} h ↦ ?_) fun {i j} h ↦ ?_
  · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;> exact HEq.rfl
  · fin_cases i <;> exact HEq.rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide)) <;> exact HEq.rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> exact HEq.rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> exact HEq.rfl

/-- A collage on `[1]` between the collages of two coded tensor categories is that of a coded
bimodule category over them. -/
theorem exists_eq_edge {A B : PrCode k}
    [IA : MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
    [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
    [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
    [IB : MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
    [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
    [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)] (E : CollageData k ⦋1⦌)
    (h₁ : E.pullback (SimplexCategory.const ⦋0⦌ _ 0) = point A)
    (h₀ : E.pullback (SimplexCategory.const ⦋0⦌ _ 1) = point B) :
    ∃ (M : PrCode k) (_ : MonoidalLeftAction A.Obj M.Obj)
      (_ : MonoidalRightAction B.Obj M.Obj) (_ : BimoduleCategory k A.Obj B.Obj M.Obj)
      (_ : IsCocontinuousBimodule A.Obj B.Obj M.Obj),
      E = edge A B M := by
  suffices key : ∀ (V W : CollageData k ⦋0⦌), E.pullback (SimplexCategory.const ⦋0⦌ _ 0) = V →
      E.pullback (SimplexCategory.const ⦋0⦌ _ 1) = W →
      ∀ (IV : MonoidalCategory (V.Cell 0 0 le_rfl)) (IW : MonoidalCategory (W.Cell 0 0 le_rfl))
        (_ : @MonoidalPreadditive (V.Cell 0 0 le_rfl) _ _ IV)
        (_ : @MonoidalPreadditive (W.Cell 0 0 le_rfl) _ _ IW)
        (_ : MonoidalLinear k (V.Cell 0 0 le_rfl)) (_ : MonoidalLinear k (W.Cell 0 0 le_rfl))
        (_ : ∀ X : V.Cell 0 0 le_rfl, PreservesColimitsOfSize.{u, u} (tensorLeft X))
        (_ : ∀ X : V.Cell 0 0 le_rfl, PreservesColimitsOfSize.{u, u} (tensorRight X))
        (_ : ∀ X : W.Cell 0 0 le_rfl, PreservesColimitsOfSize.{u, u} (tensorLeft X))
        (_ : ∀ X : W.Cell 0 0 le_rfl, PreservesColimitsOfSize.{u, u} (tensorRight X)),
        V.monoidal 0 = IV → W.monoidal 0 = IW →
        ∃ (M : PrCode k) (_ : MonoidalLeftAction (V.Cell 0 0 le_rfl) M.Obj)
          (_ : MonoidalRightAction (W.Cell 0 0 le_rfl) M.Obj)
          (_ : BimoduleCategory k (V.Cell 0 0 le_rfl) (W.Cell 0 0 le_rfl) M.Obj)
          (_ : IsCocontinuousBimodule (V.Cell 0 0 le_rfl) (W.Cell 0 0 le_rfl) M.Obj),
          E = edge (V.hom 0 0 le_rfl) (W.hom 0 0 le_rfl) M from
    key (point A) (point B) h₁ h₀ IA IB ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (point_monoidal A 0)
      (point_monoidal B 0)
  rintro V W rfl rfl IV IW _ _ _ _ _ _ _ _ rfl rfl
  exact ⟨E.hom 0 1 (by decide : (0 : Fin 2) ≤ 1), E.leftAction 0 1 (by decide : (0 : Fin 2) ≤ 1),
    E.rightAction 0 1 (by decide : (0 : Fin 2) ≤ 1),
    E.bimoduleCategory 0 1 (by decide : (0 : Fin 2) ≤ 1),
    E.isCocontinuousBimodule 0 1 (by decide : (0 : Fin 2) ≤ 1), eq_edge E⟩

end BraidedDualizability.TensModel.Collage

end
