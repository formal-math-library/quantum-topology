import Canon.TangleGeneral.DimensionOne.Proofs.AlignedData
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOldRow
import Canon.TangleGeneral.Values.Proofs.CubeRelative

/-!
# Old data in two colours are regular

Away from the box of the minimum the old data of an aligned turn are read from values on
configurations in two colours along the grid.  So they have invertible regular boxes, and their
bottom after the first cut and top before the last are idle, as the grid is empty there.

## Main definitions

* `TangleGeneral.DimensionOne.gridValue`: values in two colours on the old data without the box.

## Main results

* `TangleGeneral.DimensionOne.facesMember_M_eq_empty`: where the grid read in the plane is empty.
* `TangleGeneral.DimensionOne.isRegularOld_of_gridValue`: **old data with these values are
  regular.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Local (pairIndex pairOld)
open CobordismGeneral.Generation (cubePairIndex cubeFaces cubeFaces_mono cubeFaces_le_cubeWith
  lastFace cubeOld)
open TangleGeneral.Values (Faces shape shapeMap plane pairMap pairValue labelledFace cubeReading
  prefixFace lastFace_prefixFace)
open Canon (mapSpace IsInjectivelyFibrant)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {P : Type} [TopologicalSpace P] (col : Fin 3 → P)
  (a : C(P, RealGrassmannian (0 + (j + 1)) (EuclideanSpace ℝ (Fin 0 ⊕ Fin ((j + 1) + 0)))))

/-- Faces on which no end changes within its box, in configurations with intervals of time. -/
abbrev facesMember {r : Bool} {S : Faces (cubePairIndex j)}
    (hS : shape S ≤ gridPart (j := j) (cubePairIndex j) r) :
    (shape S).toDiagram ⟶ timedLabelled (k := j + 1) (n := 0) a :=
  Local.Sub.homOfLE hS ≫ gridMember r (isGridIndex_cubePairIndex j) col a

/-- The old data without the box of the minimum, in configurations with intervals of time. -/
abbrev oldMember : (shape (cubeGridOld j)).toDiagram ⟶ timedLabelled (k := j + 1) (n := 0) a :=
  facesMember col a (cubeGridOld_le_gridPart j)

variable {Z : Local.Diagram (j + 2)}

/-- **The values in two colours away from the box of the minimum.** -/
abbrev gridValue : mapSpace (timedLabelled (k := j + 1) (n := 0) a) Z ⟶
    mapSpace (shape (cubeGridOld j)).toDiagram Z :=
  mapSpace.precomp (oldMember col a) Z

/-- The old faces without the box of the minimum are old. -/
theorem gridOldFaces_le : gridOldFaces ≤ pairOld :=
  inf_le_left.trans inf_le_left

/-- The cube over them lies in their relative faces. -/
theorem cubeFaces_gridOldFaces_le : cubeFaces j gridOldFaces ≤ cubeGridOld j :=
  cubeFaces_le_cubeWith j (gridOldFaces_le.trans pairOld_le_region)

/-- The vertices of a selection with the whole cube in front. -/
theorem exists_eq_prefixFace {p : Fin 2 → SimplexCategory} {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op p ⟶ J) (i : Fin (j + 2)) (e : Fin 2) (h : (i : ℕ) = j + e) (x) :
    ∃ y, ((f.unop e).toOrderHom y : ℕ) = ((prefixFace j f).unop i).toOrderHom x := by
  obtain ⟨y, hy, hyx⟩ := exists_mem_lastFace j (labelledFace (prefixFace j f)) i e h _
    (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
  rw [lastFace_prefixFace] at hy
  obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨y', hyx⟩

/-- A face of the plane with its vertices in two sets which exclude the faces left out is an
old face without the box of the minimum. -/
theorem mem_gridOldFaces_of_subset {G : CobordismLow.Local.Face 1 pairIndex}
    (A : Finset (Fin 4)) (B : Finset (Fin 3)) (hA : G.1 0 ⊆ A) (hB : G.1 1 ⊆ B)
    (h : ∀ s ∈ ([({2}, {0, 1}), ({2}, {0, 2}), ({1}, {1, 2}), ({1}, {0, 2}), ({0, 3}, {1, 2}),
        ({0, 3}, {0, 2}), ({0, 2}, {1, 2}), ({1, 3}, {0, 1}), ({0, 3}, {0, 1})] :
        List (Finset (Fin 4) × Finset (Fin 3))), ¬(s.1 ⊆ A ∧ s.2 ⊆ B)) :
    G ∈ gridOldFaces := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -⟩ := h
  have no : ∀ {a' : Finset (Fin 4)} {b' : Finset (Fin 3)}, ¬(a' ⊆ A ∧ b' ⊆ B) →
      G ∈ CobordismLow.Local.avoiding (k := pairIndex) a' b' := fun h h' ↦
    h ⟨h'.2.1.trans hA, h'.2.2.trans hB⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨no h₁, no h₂⟩, no h₃⟩, no h₄⟩, no h₅⟩, no h₆⟩, no h₇⟩, no h₉⟩, no h₈⟩

/-- The vertices of a face of the plane are among those of the two maps. -/
theorem labelledFace_pairMap_subset {d e : ℕ} {α : ⦋d⦌ ⟶ ⦋3⦌} {β : ⦋e⦌ ⟶ ⦋2⦌}
    {A : Finset (Fin 4)} {B : Finset (Fin 3)} (hα : ∀ x, α.toOrderHom x ∈ A)
    (hβ : ∀ x, β.toOrderHom x ∈ B) :
    (labelledFace (pairMap α β)).1 0 ⊆ A ∧ (labelledFace (pairMap α β)).1 1 ⊆ B :=
  ⟨fun y hy ↦ by obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy; exact hα x,
    fun y hy ↦ by obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy; exact hβ x⟩

section Member

variable {r : Bool} {s : Faces pairIndex} {S : Faces (cubePairIndex j)} (hs : cubeFaces j s ≤ S)
  (hS : shape S ≤ gridPart (j := j) (cubePairIndex j) r)
  (v : (shape s).toDiagram ⟶ plane j (timedLabelled (k := j + 1) (n := 0) a))
  (hv : mapSpace.ofHom v = (cubeReading j hs _).app (op ⦋0⦌)
    (mapSpace.ofHom (facesMember col a hS)))

include hv in
/-- An edge of the reading at a level with the axis beyond the ends kept there is empty. -/
theorem facesMember_M_eq_empty {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌}
    (h : labelledFace (pairMap α β) ∈ s)
    (hαβ : ∀ e : Fin 3, gridSide r e (β.toOrderHom 0) →
      (∀ x, (e : ℕ) < α.toOrderHom x) ∨ ∀ x, (α.toOrderHom x : ℕ) ≤ e) :
    (pairValue (mapSpace.ofHom v) α β h).1.M = ∅ := by
  rw [hv, show pairValue ((cubeReading j hs _).app (op ⦋0⦌)
      (mapSpace.ofHom (facesMember col a hS))) α β h = _ from
    Values.faceValue_cubeShapeMaps j s _ _ (pairMap α β) h]
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  let g := (prefixFace j (pairMap α β)).unop
  obtain ⟨e, he, hxe⟩ := (mem_gridPoints_M r (isGridIndex_cubePairIndex j) col a g x).1 hx.1
  obtain ⟨b₀, b₁⟩ := bounds_of_inBox j g (inBox_of_mem hxe hx.2)
  obtain ⟨y₀, e₀⟩ := exists_eq_prefixFace (pairMap α β) (cutAxis j).castSucc 0 rfl 0
  obtain ⟨y₁, e₁⟩ := exists_eq_prefixFace (pairMap α β) (cutAxis j).castSucc 0 rfl (Fin.last _)
  obtain ⟨z, ez⟩ := exists_eq_prefixFace (pairMap α β) (Fin.last (j + 1)) 1 rfl 0
  have hside : gridSide r e ((β.toOrderHom z : Fin 3) : ℕ) := by
    have := he 0
    rwa [← ez] at this
  rw [Subsingleton.elim (α := Fin 1) z 0] at hside
  rcases hαβ e hside with h' | h'
  · exact absurd (e₀.trans_le b₀) (h' y₀).not_ge
  · exact absurd (b₁.trans_eq e₁.symm) (h' y₁).not_gt

include hv in
/-- Data which restrict to values on these faces are read as these values in the plane. -/
theorem cubeReading_eq_of_facesMember {t : Faces pairIndex} {T : Faces (cubePairIndex j)}
    (hst : s ≤ t) (hST : S ≤ T) (ht : cubeFaces j t ≤ T)
    (ψ : timedLabelled (k := j + 1) (n := 0) a ⟶ Z)
    (o : (mapSpace (shape T).toDiagram Z) _⦋0⦌)
    (ho : (mapSpace.precomp (shapeMap hST) Z).app (op ⦋0⦌) o =
      (mapSpace.precomp (facesMember col a hS) Z).app (op ⦋0⦌) (mapSpace.ofHom ψ)) :
    (mapSpace.precomp (shapeMap hst) (plane j Z)).app (op ⦋0⦌)
        ((cubeReading j ht Z).app (op ⦋0⦌) o) =
      mapSpace.ofHom (v ≫ Functor.whiskerLeft _ ψ) := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (Values.cubeReading_precomp (Z := Z)
    hst hST hs ht) (op ⦋0⦌)) o
  refine h₁.trans ?_
  rw [NatTrans.comp_app_apply, ho]
  refine Eq.trans ?_ (congrArg ((mapSpace.postcomp _ (Functor.whiskerLeft _ ψ)).app (op ⦋0⦌))
    hv).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Values.cubeShapeMaps_postcomp j
    s ψ) (op ⦋0⦌)) ((mapSpace.precomp (shapeMap hs) _).app _
      (mapSpace.ofHom (facesMember col a hS)))

end Member

/-- **Old data with the values in two colours are regular.** -/
theorem isRegularOld_of_gridValue (hY : Values.IsPlane (plane j Z))
    (c : (mapSpace (timedLabelled (k := j + 1) (n := 0) a) Z) _⦋0⦌)
    (o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌)
    (ho : (mapSpace.precomp (shapeMap (cubeGridOld_le j)) Z).app (op ⦋0⦌) o =
      (gridValue col a).app (op ⦋0⦌) c) :
    Values.IsRegularOld
      ((cubeReading j (Values.cubeFaces_pairOld_le j) Z).app (op ⦋0⦌) o) := by
  obtain ⟨ψ, rfl⟩ := Canon.mapSpace.ofHom_surjective c
  obtain ⟨v, hv⟩ := Canon.mapSpace.ofHom_surjective
    ((cubeReading j (cubeFaces_gridOldFaces_le (j := j)) _).app (op ⦋0⦌)
      (mapSpace.ofHom (oldMember col a)))
  have hmem : ∀ {d e : ℕ} {α : ⦋d⦌ ⟶ ⦋3⦌} {β : ⦋e⦌ ⟶ ⦋2⦌}
      (A : Finset (Fin 4)) (B : Finset (Fin 3)), (∀ x, α.toOrderHom x ∈ A) →
      (∀ x, β.toOrderHom x ∈ B) →
      (∀ s ∈ ([({2}, {0, 1}), ({2}, {0, 2}), ({1}, {1, 2}), ({1}, {0, 2}), ({0, 3}, {1, 2}),
          ({0, 3}, {0, 2}), ({0, 2}, {1, 2}), ({1, 3}, {0, 1}), ({0, 3}, {0, 1})] :
          List (Finset (Fin 4) × Finset (Fin 3))), ¬(s.1 ⊆ A ∧ s.2 ⊆ B)) →
      labelledFace (pairMap α β) ∈ gridOldFaces := fun A B hα hβ ↦
    mem_gridOldFaces_of_subset A B (labelledFace_pairMap_subset hα hβ).1
      (labelledFace_pairMap_subset hα hβ).2
  refine isRegularOld_of_configurations v hY (Functor.whiskerLeft _ ψ) _ gridOldFaces_le
    (cubeReading_eq_of_facesMember col a _ _ v hv _ (cubeGridOld_le j) _ ψ o ho)
    (hmem {0, 1} {0, 1} (by decide) (by decide) (by decide +kernel))
    (hmem {2, 3} {1, 2} (by decide) (by decide) (by decide +kernel))
    (hb := hmem {1, 3} {0} (by decide) (by decide) (by decide +kernel))
    (facesMember_M_eq_empty col a _ _ v hv _ fun e he ↦ ?_)
    (ht := hmem {0, 2} {2} (by decide) (by decide) (by decide +kernel))
    (facesMember_M_eq_empty col a _ _ v hv _ fun e he ↦ ?_)
  · refine Or.inl fun x ↦ ?_
    have key : ∀ (e : Fin 3) (x : Fin 2), ![(0 : ℕ) ≤ 1, (0 : ℕ) = 1, 1 ≤ (0 : ℕ)] e →
        (e : ℕ) < ![1, 3] x := by
      intro e x
      fin_cases e <;> fin_cases x <;> simp
    exact (key e x he).trans_eq (by fin_cases x <;> rfl)
  · refine Or.inr fun x ↦ ?_
    have key : ∀ (e : Fin 3) (x : Fin 2), ![(2 : ℕ) ≤ 1, (2 : ℕ) = 1, 1 ≤ (2 : ℕ)] e →
        ![0, 2] x ≤ (e : ℕ) := by
      intro e x
      fin_cases e <;> fin_cases x <;> simp
    exact (Eq.trans_le (by fin_cases x <;> rfl) (key e x he))

end TangleGeneral.DimensionOne
