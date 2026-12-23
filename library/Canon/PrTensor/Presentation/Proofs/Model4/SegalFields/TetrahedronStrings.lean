import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridTetrahedra
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.TriangleStrings

/-!
# Strings of grids of three composable morphisms

A string of length three of grids is known by its faces, and four triangles that fit together are
the faces of one.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.stringCat_ext_faces`: strings with the same faces.
* `BraidedDualizability.BrTensModel.GridCondition.exists_tetrahedronString`: a string with given
  faces.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace GridCondition

variable {k : Type u} [Field k] {C : GridCondition k} {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

/-- Strings of length three with the same faces are equal. -/
theorem stringCat_ext_faces {X Y : C.StringCat m P Q (Fin 4)}
    (h : ∀ i : Fin 4, (restrictVertices (C := C)
        ((SimplexCategory.δ i).toOrderHom : Fin 3 →o Fin 4)).obj X =
      (restrictVertices (C := C) ((SimplexCategory.δ i).toOrderHom : Fin 3 →o Fin 4)).obj Y) :
    X = Y := by
  have key : ∀ β γ δ : Fin 4, ∃ (i : Fin 4) (β' γ' δ' : Fin 3),
      (SimplexCategory.δ i).toOrderHom β' = β ∧ (SimplexCategory.δ i).toOrderHom γ' = γ ∧
        (SimplexCategory.δ i).toOrderHom δ' = δ := by
    intro β γ δ
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, β ≠ i ∧ γ ≠ i ∧ δ ≠ i := by
      revert β γ δ
      decide
    obtain ⟨β', rfl⟩ := Fin.exists_succAbove_eq hi.1
    obtain ⟨γ', rfl⟩ := Fin.exists_succAbove_eq hi.2.1
    obtain ⟨δ', rfl⟩ := Fin.exists_succAbove_eq hi.2.2
    exact ⟨i, β', γ', δ', rfl, rfl, rfl⟩
  obtain ⟨V, x⟩ := X
  obtain ⟨V', y⟩ := Y
  obtain rfl : V = V' := funext fun β ↦ by
    obtain ⟨i, β', -, -, rfl, -⟩ := key β β β
    exact congrFun (congrArg Sigma.fst (h i)) β'
  have hs : ∀ (i : Fin 4) {β γ : Fin 3},
      (SimplexCategory.δ i).toOrderHom β ≤ (SimplexCategory.δ i).toOrderHom γ → β ≤ γ :=
    fun i {β γ} ↦ (Fin.succAboveOrderEmb i).le_iff_le.1
  refine stringCat_ext rfl (GridString.ext_of_heq rfl (fun {β γ} e ↦ ?_) (fun β ↦ ?_)
    fun {β γ δ} e e' ↦ ?_)
  · obtain ⟨i, β', γ', -, rfl, rfl, -⟩ := key β γ γ
    exact congr_arg_heq (fun Z : C.StringCat m P Q (Fin 3) ↦ Z.2.map (hs i e)) (h i)
  · obtain ⟨i, β', -, -, rfl, -⟩ := key β β β
    exact congr_arg_heq (fun Z : C.StringCat m P Q (Fin 3) ↦ Z.2.idIso β') (h i)
  · obtain ⟨i, β', γ', δ', rfl, rfl, rfl⟩ := key β γ δ
    exact congr_arg_heq (fun Z : C.StringCat m P Q (Fin 3) ↦ Z.2.compIso (hs i e) (hs i e')) (h i)

variable {L₀ L₁ L₂ L₃ : C.Obj m P Q} {F : GridHom L₀.1 L₁.1} {G : GridHom L₁.1 L₂.1}
  {K : GridHom L₂.1 L₃.1} {H : GridHom L₀.1 L₂.1} {J : GridHom L₁.1 L₃.1}
  {M : GridHom L₀.1 L₃.1} {τ₃ : F.comp G ≅ H} {τ₁ : H.comp K ≅ M} {τ₂ : F.comp J ≅ M}
  {τ₀ : G.comp K ≅ J}

/-- Four triangles that fit together are the faces of a string of length `3`. -/
theorem exists_tetrahedronString
    (hτ : GridString.IsTetrahedron
      (W := fun β ↦ ((![L₀, L₁, L₂, L₃] : Fin 4 → C.Obj m P Q) β).1) τ₃ τ₁ τ₂ τ₀) :
    ∃ X : C.StringCat m P Q (Fin 4),
      (restrictVertices (C := C) ((SimplexCategory.δ (3 : Fin 4)).toOrderHom :
        Fin 3 →o Fin 4)).obj X = triangleString τ₃ ∧
      (restrictVertices (C := C) ((SimplexCategory.δ (0 : Fin 4)).toOrderHom :
        Fin 3 →o Fin 4)).obj X = triangleString τ₀ ∧
      (restrictVertices (C := C) ((SimplexCategory.δ (2 : Fin 4)).toOrderHom :
        Fin 3 →o Fin 4)).obj X = triangleString τ₂ ∧
      (restrictVertices (C := C) ((SimplexCategory.δ (1 : Fin 4)).toOrderHom :
        Fin 3 →o Fin 4)).obj X = triangleString τ₁ := by
  have h₃ : ((SimplexCategory.δ (3 : Fin 4)).toOrderHom : Fin 3 →o Fin 4) =
      GridString.succMap (GridString.succMap (OrderHom.const (Fin 1) (0 : Fin 2))) :=
    OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)
  have h₂ : ((SimplexCategory.δ (2 : Fin 4)).toOrderHom : Fin 3 →o Fin 4) =
      GridString.succMap (GridString.succMap (Fin.succOrderEmb 1).toOrderHom) :=
    OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)
  have h₁ : ((SimplexCategory.δ (1 : Fin 4)).toOrderHom : Fin 3 →o Fin 4) =
      GridString.succMap (Fin.succOrderEmb 2).toOrderHom :=
    OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)
  have h₀ : ((SimplexCategory.δ (0 : Fin 4)).toOrderHom : Fin 3 →o Fin 4) =
      (Fin.succOrderEmb 3).toOrderHom :=
    OrderHom.ext _ _ (funext fun β ↦ congrFun Fin.succAbove_zero β)
  refine ⟨⟨![L₀, L₁, L₂, L₃], GridString.ofTetrahedron hτ⟩, ?_, ?_, ?_, ?_⟩
  · rw [h₃]
    refine stringCat_ext (funext fun β ↦ by fin_cases β <;> rfl)
      ((GridString.ofTetrahedron_pullback_front hτ).trans ?_)
    apply GridString.heq_ofTriangle
    · exact funext fun β ↦ by fin_cases β <;> rfl
    all_goals exact HEq.rfl
  · rw [h₀]
    refine stringCat_ext (funext fun β ↦ by fin_cases β <;> rfl)
      ((heq_of_eq (GridString.ofTetrahedron_pullback_succ hτ)).trans ?_)
    apply GridString.heq_ofTriangle
    · exact funext fun β ↦ by fin_cases β <;> rfl
    all_goals exact HEq.rfl
  · rw [h₂]
    refine stringCat_ext (funext fun β ↦ by fin_cases β <;> rfl)
      ((GridString.ofTetrahedron_pullback_two hτ).trans ?_)
    apply GridString.heq_ofTriangle
    · exact funext fun β ↦ by fin_cases β <;> rfl
    all_goals exact HEq.rfl
  · rw [h₁]
    refine stringCat_ext (funext fun β ↦ by fin_cases β <;> rfl)
      ((GridString.ofTetrahedron_pullback_one hτ).trans ?_)
    apply GridString.heq_ofTriangle
    · exact funext fun β ↦ by fin_cases β <;> rfl
    all_goals exact HEq.rfl

end GridCondition

end BraidedDualizability.BrTensModel

end
