import Canon.PrTensor.Presentation.Proofs.Model4.Colour.GridTuple
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.SingleColour
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringInvertible
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPoint
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPointIso
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.RestrictLemmas

/-!
# Families of strings of length one come from the points

In the diagram of strings of Morita grids with canonical units, with the second index of the
grids fixed, a family of strings of length one on one point with the restrictions of given
diagrams as ends comes from a string on all the points between these diagrams: morphisms of grids
extend from the single colours.

## Main results

* `BraidedDualizability.BrTensModel.moritaGridCondition.exists_tuple_edge_strings`: for strings.
* `moritaGridCondition.exists_tuple_edge_atSecond`: for the diagram with the second index fixed.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridCondition

universe u

variable {k : Type u} [Field k]

namespace moritaGridCondition

/-- Families of strings of length one over single colours, with the restrictions of two grids as
vertices, come from a string on all the colours between these grids. -/
theorem exists_tuple_edge_strings {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
    {φ : Fin m → ColourMap 1 m} (hφ : IsSingleColour fun a ↦ (φ a).toFun fun _ ↦ true)
    (A B : (moritaGridCondition k).Obj m P Q)
    (s : Fin m → (moritaGridCondition k).StringCat 1 P Q (Fin 2))
    (h₀ : ∀ i, (s i).1 0 = A.pullback (φ i) OrderHom.id OrderHom.id)
    (h₁ : ∀ i, (s i).1 1 = B.pullback (φ i) OrderHom.id OrderHom.id) :
    ∃ f : (moritaGridCondition k).StringCat m P Q (Fin 2), f.1 0 = A ∧ f.1 1 = B ∧ ∀ i, Nonempty
      ((restrictStrings (C := moritaGridCondition k) (φ i) OrderHom.id OrderHom.id
        OrderHom.id).obj f ≅ s i) := by
  have hF : ∀ i, ∃ F : GridHom (A.1.pullback (φ i) OrderHom.id OrderHom.id)
      (B.1.pullback (φ i) OrderHom.id OrderHom.id),
      HEq ((s i).2.map (Fin.zero_le (1 : Fin 2))) F := fun i ↦ by
    have key : ∀ {X Y X' Y' : GridData k 1 P Q} (F : GridHom X Y), X = X' → Y = Y' →
        ∃ F' : GridHom X' Y', HEq F F' := by
      intro X Y X' Y' F e e'
      subst e e'
      exact ⟨F, HEq.rfl⟩
    exact key _ (congrArg Subtype.val (h₀ i)) (congrArg Subtype.val (h₁ i))
  choose F hF using hF
  obtain ⟨G, hG⟩ := GridHom.exists_pullback_iso hφ A.2.1 A.2.2 B.2.1 B.2.2 F
  let V : Fin 2 → (moritaGridCondition k).Obj m P Q := ![A, B]
  let x : (moritaGridCondition k).StringsWith V := GridString.ofHom (W := fun β ↦ (V β).1) G
  refine ⟨⟨V, x⟩, rfl, rfl, fun i ↦ ?_⟩
  obtain ⟨e⟩ := hG i
  exact nonempty_iso_of_vertices (funext fun β ↦ by
    fin_cases β
    · exact (h₀ i).symm
    · exact (h₁ i).symm) e rfl rfl HEq.rfl (hF i)

/-- Families of strings of length one over single colours, with the restrictions of two strings of
length zero as ends, come up to isomorphism from a string between these on all the colours. -/
theorem exists_tuple_edge_ends {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
    {φ : Fin m → ColourMap 1 m} (hφ : IsSingleColour fun a ↦ (φ a).toFun fun _ ↦ true)
    (z : Fin 2 → (moritaGridCondition k).StringCat m P Q (Fin 1))
    (s : Fin m → (moritaGridCondition k).StringCat 1 P Q (Fin 2))
    (h : ∀ i j, Nonempty ((restrictVertices (C := moritaGridCondition k)
      (SimplexCategory.δ j : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom).obj (s i) ≅
        (restrictStrings (C := moritaGridCondition k) (φ i) OrderHom.id OrderHom.id
          OrderHom.id).obj (z j))) :
    ∃ f : (moritaGridCondition k).StringCat m P Q (Fin 2),
      (∀ j, Nonempty ((restrictVertices (C := moritaGridCondition k)
        (SimplexCategory.δ j : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom).obj f ≅ z j)) ∧
      ∀ i, Nonempty ((restrictStrings (C := moritaGridCondition k) (φ i) OrderHom.id OrderHom.id
        OrderHom.id).obj f ≅ s i) := by
  have hv : ∀ i j, (s i).1 ((SimplexCategory.δ j : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom 0) =
      ((z j).1 0).pullback (φ i) OrderHom.id OrderHom.id :=
    fun i j ↦ congrFun (fst_eq (h i j).some.hom) 0
  obtain ⟨f, hA, hB, hf⟩ := exists_tuple_edge_strings hφ ((z 1).1 0) ((z 0).1 0) s
    (fun i ↦ hv i 1) (fun i ↦ hv i 0)
  refine ⟨f, fun j ↦ ?_, hf⟩
  have e : ((restrictVertices (C := moritaGridCondition k)
      (SimplexCategory.δ j : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom).obj f).1 0 = (z j).1 0 := by
    fin_cases j
    · exact hB
    · exact hA
  obtain ⟨a⟩ := nonempty_iso_constString ((restrictVertices (C := moritaGridCondition k)
    (SimplexCategory.δ j : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom).obj f)
  obtain ⟨b⟩ := nonempty_iso_constString (z j)
  exact ⟨a.symm ≪≫ eqToIso (congrArg constString e) ≪≫ b⟩

/-- With the second index fixed, families of strings of length one on one point come from all the
points. -/
theorem exists_tuple_edge_atSecond (q : SimplexCategory) {m a : ℕ}
    (z : Fin 2 → ((moritaGridCondition k).stringDiagram.atSecond q).cat m a 0)
    (s : Fin m → ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 a 1)
    (h : ∀ i j, Nonempty
      ((((moritaGridCondition k).stringDiagram.atSecond q).restrB 1 a (SimplexCategory.δ j)).obj
          (s i) ≅
        (((moritaGridCondition k).stringDiagram.atSecond q).restrPoint i a 0).obj (z j))) :
    ∃ f : ((moritaGridCondition k).stringDiagram.atSecond q).cat m a 1,
      (∀ j : Fin 2, Nonempty
        ((((moritaGridCondition k).stringDiagram.atSecond q).restrB m a (SimplexCategory.δ j)).obj
          f ≅ z j)) ∧
      ∀ i, Nonempty
        ((((moritaGridCondition k).stringDiagram.atSecond q).restrPoint i a 1).obj f ≅ s i) := by
  obtain ⟨f, hf, hs⟩ := exists_tuple_edge_ends (P := Fin (a + 1)) (Q := Fin (q.len + 1))
    (isSingleColour_colourMap_proj m) z s fun i j ↦ by
      have e := h i j
      rw [(moritaGridCondition k).restrB_atSecond] at e
      exact e
  refine ⟨f, fun j ↦ ?_, hs⟩
  rw [(moritaGridCondition k).restrB_atSecond]
  exact hf j

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
