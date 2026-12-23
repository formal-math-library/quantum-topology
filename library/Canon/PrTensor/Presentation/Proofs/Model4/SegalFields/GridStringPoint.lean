import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridHomInverse
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridCondition
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringCells
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringEdge

/-!
# Over a point the strings of grids form groupoids with invertible edges

When the first preorder has one point every box is degenerate there, so every functor of a
morphism of grids is an equivalence and every edge is invertible, and every morphism of strings is
invertible because its components at such boxes are isomorphisms by definition.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.isGroupoid_stringCat_point`: morphisms of
  strings are invertible over a point.
* `BraidedDualizability.BrTensModel.GridCondition.exists_inverses_point`: edges are invertible
  over a point.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q] {R : Type}
  [Preorder R]

namespace GridHom

variable {L L' : GridData k m P Q} [Subsingleton P]

/-- Over one point of the first preorder an icon is invertible as soon as it is so on the boxes
degenerate there. -/
theorem isIso_icon {F G : GridHom L L'} (η : F ⟶ G) (hη : IsIsoDiag η) : IsIso η := by
  refine (isoMk η fun S ↦ ?_).isIso_hom
  refine PlaneHom.isIso_of_isIso_cellApp _ fun {p q} g {i j} h X ↦ ?_
  obtain rfl := Subsingleton.elim i j
  exact (hη S).row g i X

/-- Over one point of the first preorder all functors of a morphism of grids are equivalences. -/
theorem isEquivalence_box (F : GridHom L L') (S : Fin m → Bool) (p q : Q) (g : p ≤ q) (i j : P)
    (h : i ≤ j) : (((F.hom S).row p q g).app i j h).IsEquivalence := by
  obtain rfl := Subsingleton.elim i j
  exact ((F.hom S).row p q g).isEquivalence i

end GridHom

namespace GridCondition

variable {C : GridCondition k}

/-- Over one point of the first preorder morphisms of strings are invertible. -/
theorem isGroupoid_stringCat_point [Subsingleton P] : IsGroupoid (C.StringCat m P Q R) := by
  refine ⟨fun u ↦ ?_⟩
  cases u with
  | mk η =>
    have : IsIso η :=
      (GridString.isoMk η fun h ↦ GridHom.isIso_icon (η.app h) (η.isIso_diag h)).isIso_hom
    exact inferInstanceAs (IsIso ((C.stringIncl _).map η))

/-- Strings of length `1` with equal vertices and isomorphic edges are isomorphic. -/
theorem nonempty_iso_of_vertices {U U' : Fin 2 → C.Obj m P Q} (hU : U = U')
    {x : C.StringsWith U} {y : C.StringsWith U'} {L L' : GridData k m P Q} {F G : GridHom L L'}
    (e : F ≅ G) (hL : (U 0).1 = L) (hL' : (U 1).1 = L')
    (hx : HEq (x.map (Fin.zero_le (1 : Fin 2))) F) (hy : HEq (y.map (Fin.zero_le (1 : Fin 2))) G) :
    Nonempty ((⟨U, x⟩ : C.StringCat m P Q (Fin 2)) ≅ ⟨U', y⟩) := by
  subst hU hL hL'
  cases eq_of_heq hx
  cases eq_of_heq hy
  obtain ⟨i⟩ := GridString.nonempty_iso_of_edge (x := x) (y := y) e
  exact ⟨(C.stringIncl U).mapIso i⟩

/-- An edge all of whose functors are equivalences is the first edge of a triangle with degenerate
long edge. -/
theorem exists_right_inverse (f : C.StringCat m P Q (Fin 2))
    (hf : ∀ S p q g i j h,
      ((((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).row p q g).app i j h).IsEquivalence) :
    ∃ (s : C.StringCat m P Q (Fin 3)) (z : C.StringCat m P Q (Fin 1)),
      Nonempty ((restrictVertices (SimplexCategory.δ 2).toOrderHom).obj s ≅ f) ∧
        Nonempty ((restrictVertices (SimplexCategory.δ 1).toOrderHom).obj s ≅
          (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj z) := by
  obtain ⟨V, x⟩ := f
  let F : GridHom (V 0).1 (V 1).1 := x.map (Fin.zero_le (1 : Fin 2))
  have : ∀ S p q g i j h, (((F.hom S).row p q g).app i j h).IsEquivalence := hf
  let W : Fin 3 → C.Obj m P Q := ![V 0, V 1, V 0]
  refine ⟨⟨W, GridString.ofTriangle (W := fun β ↦ (W β).1) (GridHom.compInverse F)⟩,
    ⟨fun _ ↦ V 0, GridString.single⟩, ?_, ?_⟩
  · exact nonempty_iso_of_vertices (funext fun β ↦ by fin_cases β <;> rfl) (Iso.refl F) rfl rfl
      HEq.rfl HEq.rfl
  · exact nonempty_iso_of_vertices (funext fun β ↦ by fin_cases β <;> rfl)
      (Iso.refl (GridHom.id (V 0).1)) rfl rfl HEq.rfl HEq.rfl

/-- An edge all of whose functors are equivalences is the second edge of a triangle with
degenerate long edge. -/
theorem exists_left_inverse (f : C.StringCat m P Q (Fin 2))
    (hf : ∀ S p q g i j h,
      ((((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).row p q g).app i j h).IsEquivalence) :
    ∃ (t : C.StringCat m P Q (Fin 3)) (z : C.StringCat m P Q (Fin 1)),
      Nonempty ((restrictVertices (SimplexCategory.δ 0).toOrderHom).obj t ≅ f) ∧
        Nonempty ((restrictVertices (SimplexCategory.δ 1).toOrderHom).obj t ≅
          (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj z) := by
  obtain ⟨V, x⟩ := f
  let F : GridHom (V 0).1 (V 1).1 := x.map (Fin.zero_le (1 : Fin 2))
  have : ∀ S p q g i j h, (((F.hom S).row p q g).app i j h).IsEquivalence := hf
  let W : Fin 3 → C.Obj m P Q := ![V 1, V 0, V 1]
  refine ⟨⟨W, GridString.ofTriangle (W := fun β ↦ (W β).1) (GridHom.inverseComp F)⟩,
    ⟨fun _ ↦ V 1, GridString.single⟩, ?_, ?_⟩
  · exact nonempty_iso_of_vertices (funext fun β ↦ by fin_cases β <;> rfl) (Iso.refl F) rfl rfl
      HEq.rfl HEq.rfl
  · exact nonempty_iso_of_vertices (funext fun β ↦ by fin_cases β <;> rfl)
      (Iso.refl (GridHom.id (V 1).1)) rfl rfl HEq.rfl HEq.rfl

/-- Over one point of the first preorder every edge is invertible. -/
theorem exists_inverses_point [Subsingleton P] (f : C.StringCat m P Q (Fin 2)) :
    (∃ (s : C.StringCat m P Q (Fin 3)) (z : C.StringCat m P Q (Fin 1)),
      Nonempty ((restrictVertices (SimplexCategory.δ 2).toOrderHom).obj s ≅ f) ∧
        Nonempty ((restrictVertices (SimplexCategory.δ 1).toOrderHom).obj s ≅
          (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj z)) ∧
    ∃ (t : C.StringCat m P Q (Fin 3)) (z : C.StringCat m P Q (Fin 1)),
      Nonempty ((restrictVertices (SimplexCategory.δ 0).toOrderHom).obj t ≅ f) ∧
        Nonempty ((restrictVertices (SimplexCategory.δ 1).toOrderHom).obj t ≅
          (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj z) :=
  ⟨exists_right_inverse f (GridHom.isEquivalence_box _),
    exists_left_inverse f (GridHom.isEquivalence_box _)⟩

end GridCondition

end BraidedDualizability.BrTensModel

end
