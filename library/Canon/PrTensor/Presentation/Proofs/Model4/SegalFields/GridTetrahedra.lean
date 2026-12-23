import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringCells

/-!
# Strings of grids of length three

Four triangles of morphisms of grids that fit together form a string of length three, whose faces
they are.

## Main definitions

* `BraidedDualizability.BrTensModel.GridString.IsTetrahedron`: when four triangles fit together.
* `BraidedDualizability.BrTensModel.GridString.ofTetrahedron`: their string.

## Main results

* `GridString.ofTetrahedron_pullback_succ`, `GridString.ofTetrahedron_pullback_one`,
  `GridString.ofTetrahedron_pullback_two`, `GridString.ofTetrahedron_pullback_front`: its faces.
-/

noncomputable section

open CategoryTheory
open Canon

namespace BraidedDualizability.BrTensModel.GridString

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {W : Fin 4 → GridData k m P Q} {F : GridHom (W 0) (W 1)} {G : GridHom (W 1) (W 2)}
  {K : GridHom (W 2) (W 3)} {H : GridHom (W 0) (W 2)} {J : GridHom (W 1) (W 3)}
  {M : GridHom (W 0) (W 3)}

/-- The edges from the first vertex of a tetrahedron. -/
def tetrahedronEdges (F : GridHom (W 0) (W 1)) (H : GridHom (W 0) (W 2))
    (M : GridHom (W 0) (W 3)) : ∀ β : Fin 3, GridHom (W 0) (W β.succ)
  | ⟨0, _⟩ => F
  | ⟨1, _⟩ => H
  | ⟨2, _⟩ => M

variable (τ₃ : F.comp G ≅ H) (τ₁ : H.comp K ≅ M) (τ₂ : F.comp J ≅ M) (τ₀ : G.comp K ≅ J)

/-- The comparisons at the first vertex of a tetrahedron. -/
def tetrahedronIso : ∀ β γ : Fin 3, ∀ h : β ≤ γ,
    (tetrahedronEdges F H M β).comp
        ((ofTriangle (W := fun β : Fin 3 ↦ W β.succ) τ₀).map h) ≅
      tetrahedronEdges F H M γ
  | ⟨0, _⟩, ⟨0, _⟩, _ => GridHom.compIdIso F
  | ⟨0, _⟩, ⟨1, _⟩, _ => τ₃
  | ⟨0, _⟩, ⟨2, _⟩, _ => τ₂
  | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero 0)
  | ⟨1, _⟩, ⟨1, _⟩, _ => GridHom.compIdIso H
  | ⟨1, _⟩, ⟨2, _⟩, _ => τ₁
  | ⟨2, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero 1)
  | ⟨2, _⟩, ⟨1, _⟩, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero 0)
  | ⟨2, _⟩, ⟨2, _⟩, _ => GridHom.compIdIso M

/-- Four triangles form a tetrahedron: the two comparisons of the composite of three morphisms
agree. -/
def IsTetrahedron : Prop :=
  ∀ (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : ((W 0).plane S).Cell i j h p q g),
    (K.box S g h).map (GridHom.Icon.cellApp τ₃.hom S g h X) ≫
        GridHom.Icon.cellApp τ₁.hom S g h X =
      GridHom.Icon.cellApp τ₀.hom S g h ((F.box S g h).obj X) ≫
        GridHom.Icon.cellApp τ₂.hom S g h X

variable {τ₃ τ₁ τ₂ τ₀}

/-- The edges of a tetrahedron satisfy the conditions of an extension. -/
theorem isExtension_tetrahedronIso (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) :
    IsExtension (ofTriangle (W := fun β : Fin 3 ↦ W β.succ) τ₀) (tetrahedronEdges F H M)
      fun {β γ} h ↦ tetrahedronIso τ₃ τ₁ τ₂ τ₀ β γ h where
  comp_id β _ _ _ _ _ _ _ _ := by fin_cases β <;> exact Category.comp_id _
  assoc {β γ δ} h h' S p q g i j hij X := by
    fin_cases β <;> fin_cases γ <;> fin_cases δ <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact hτ S g hij X
        | exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans rfl
        | exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The string of length `3` of a tetrahedron. -/
def ofTetrahedron (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) : GridString W :=
  cons _ (isExtension_tetrahedronIso hτ)

/-- The face of a string of length `3` opposite to its first vertex. -/
theorem ofTetrahedron_pullback_succ (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) :
    (vertices (Fin.succOrderEmb 3).toOrderHom).obj (ofTetrahedron hτ) =
      ofTriangle (W := fun β : Fin 3 ↦ W β.succ) τ₀ :=
  cons_pullback_succ _ (isExtension_tetrahedronIso hτ)

/-- The face of a string of length `3` opposite to its second vertex. -/
theorem ofTetrahedron_pullback_one (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) :
    HEq ((vertices (succMap (Fin.succOrderEmb 2).toOrderHom)).obj (ofTetrahedron hτ))
      (ofTriangle (W := fun β ↦ W (succMap (Fin.succOrderEmb 2).toOrderHom β))
        (F := H) (G := K) (H := M) τ₁) := by
  refine cons_vertices_succMap_heq _ (isExtension_tetrahedronIso hτ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact heq_of_eq (ofTriangle_pullback_succ (W := fun β : Fin 3 ↦ W β.succ) τ₀)
  · refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) <;> exact HEq.rfl
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
        (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0)) fun i ↦ i.elim0)

/-- The face of a string of length `3` opposite to its third vertex. -/
theorem ofTetrahedron_pullback_two (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) :
    HEq ((vertices (succMap (succMap (Fin.succOrderEmb 1).toOrderHom))).obj (ofTetrahedron hτ))
      (ofTriangle (W := fun β ↦ W (succMap (succMap (Fin.succOrderEmb 1).toOrderHom) β))
        (F := F) (G := J) (H := M) τ₂) := by
  refine cons_vertices_succMap_heq _ (isExtension_tetrahedronIso hτ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact ofTriangle_pullback_middle (W := fun β : Fin 3 ↦ W β.succ) τ₀
  · refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) <;> exact HEq.rfl
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
        (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0)) fun i ↦ i.elim0)

/-- The face of a string of length `3` opposite to its last vertex. -/
theorem ofTetrahedron_pullback_front (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) :
    HEq ((vertices (succMap (succMap (OrderHom.const (Fin 1) (0 : Fin 2))))).obj
        (ofTetrahedron hτ))
      (ofTriangle (W := fun β ↦ W (succMap (succMap (OrderHom.const (Fin 1) (0 : Fin 2))) β))
        (F := F) (G := G) (H := H) τ₃) := by
  refine cons_vertices_succMap_heq _ (isExtension_tetrahedronIso hτ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact ofTriangle_pullback_front (W := fun β : Fin 3 ↦ W β.succ) τ₀
  · refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) <;> exact HEq.rfl
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
        (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0)) fun i ↦ i.elim0)

end BraidedDualizability.BrTensModel.GridString

end
