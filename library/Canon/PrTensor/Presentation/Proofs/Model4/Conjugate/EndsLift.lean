import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.GridLift
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringCells
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringInvertible
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPoint
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPointIso

/-!
# Lifting invertible strings from the ends of an edge

A grid on an edge of the first direction over one colour and strings of length one out of its two
vertices come, up to isomorphism, from one invertible string out of that grid.

## Main results

* `BraidedDualizability.BrTensModel.moritaGridCondition.exists_lift_invertible_atSecond`.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

variable {k : Type u} [Field k]

namespace moritaGridCondition

/-- Strings starting at the vertices of a grid on an edge of the first direction over one colour
lift, up to isomorphism, to an invertible string starting at that grid. -/
theorem exists_lift_invertible_atSecond (q : SimplexCategory)
    (x : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 1 0)
    (e : Fin 2 → ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 0 1)
    (he : ∀ i, Nonempty
      ((((moritaGridCondition k).stringDiagram.atSecond q).restrB 1 0
          (SimplexCategory.δ 1)).obj (e i) ≅
        (((moritaGridCondition k).stringDiagram.atSecond q).restrA 1
          (SimplexCategory.δ i) 0).obj x)) :
    ∃ f : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 1 1,
      Universe.IsInvertibleString
          (((moritaGridCondition k).stringDiagram.atSecond q).column (SegalGamma.mk 1) (op ⦋1⦌))
          f ∧
      Nonempty ((((moritaGridCondition k).stringDiagram.atSecond q).restrB 1 1
        (SimplexCategory.δ 1)).obj f ≅ x) ∧
      ∀ i, Nonempty ((((moritaGridCondition k).stringDiagram.atSecond q).restrA 1
        (SimplexCategory.δ i) 1).obj f ≅ e i) := by
  obtain ⟨V, s⟩ := x
  let L : GridData k 1 (Fin 2) (Fin (q.len + 1)) := (V 0).1
  have hv : ∀ i, ((e i).1 0).1 =
      L.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom OrderHom.id := fun i ↦ by
    have h := congrArg Subtype.val (congrFun (GridCondition.fst_eq (he i).some.hom) 0)
    exact (((e i).1 0).1.pullback_id).symm.trans h
  have hK : ∀ i, ∃ K : GridHom
      (L.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom OrderHom.id) ((e i).1 1).1,
      HEq ((e i).2.map (Fin.zero_le (1 : Fin 2))) K := fun i ↦ by
    have key : ∀ (M N : GridData k 1 (Fin 1) (Fin (q.len + 1))) (E : GridHom M N) M', M = M' →
        ∃ K : GridHom M' N, HEq E K := by
      rintro M N E M' rfl
      exact ⟨E, HEq.rfl⟩
    exact key _ _ _ _ (hv i)
  choose K hK using hK
  have : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨L', F, hL', hM', hF, hW⟩ := GridData.exists_lift_points L (V 0).2.2
    ((V 0).2.1.plane (fullColour 1)) (fun i ↦ (SimplexCategory.δ i).toOrderHom)
    (fun i i' a a' h ↦ by
      revert h
      fin_cases i <;> fin_cases i' <;> fin_cases a <;> fin_cases a' <;> decide)
    (fun i ↦ ((e i).1 1).1) (fun i ↦ ((e i).1 1).2.2) K
  let U : Fin 2 → (moritaGridCondition k).Obj 1 (Fin 2) (Fin (q.len + 1)) :=
    ![V 0, ⟨L', ⟨hM', hL'⟩⟩]
  let f : (moritaGridCondition k).StringCat 1 (Fin 2) (Fin (q.len + 1)) (Fin 2) :=
    ⟨U, GridString.ofHom (W := fun β ↦ (U β).1) F⟩
  have hedge : f.2.map (Fin.zero_le (1 : Fin 2)) = F := rfl
  refine ⟨f, ?_, ?_, fun i ↦ ?_⟩
  · have hf : ∀ S p r g a b h,
        ((((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).row p r g).app a b h).IsEquivalence :=
      fun S p r g a b h ↦ hedge ▸ hF S p r g a b h
    have h := And.intro (GridCondition.exists_right_inverse f hf)
      (GridCondition.exists_left_inverse f hf)
    simp only [← GridCondition.map_lengths (C := moritaGridCondition k) (SegalGamma.mk 1) (op ⦋1⦌)
      (op q)] at h
    exact h
  · have e₀ : (U 0).pullback (ColourMap.id 1) OrderHom.id OrderHom.id = V 0 :=
      Subtype.ext L.pullback_id
    exact ⟨(GridCondition.nonempty_iso_constString _).some.symm ≪≫
      eqToIso (congrArg (GridCondition.constString (R := Fin 1)) e₀) ≪≫
        (GridCondition.nonempty_iso_constString ⟨V, s⟩).some⟩
  · obtain ⟨hWi, G, hG, ⟨η⟩⟩ := hW i
    refine GridCondition.nonempty_iso_of_vertices (L' := ((e i).1 1).1) (funext fun β ↦ ?_) η
      rfl hWi ?_ (hK i)
    · fin_cases β
      · exact Subtype.ext (hv i).symm
      · exact Subtype.ext hWi
    · exact (heq_of_eq (congrArg (fun T ↦ GridHom.pullback T (ColourMap.id 1)
        (SimplexCategory.δ i).toOrderHom OrderHom.id) hedge)).trans hG

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
