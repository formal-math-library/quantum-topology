import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedMirrorOld
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOldValues

/-!
# Mirrored old data in two colours are regular

Away from the box of the minimum the mirrored old data of an aligned turn are read from values on
configurations in two colours along the grid of the other chirality, which is empty on the bottom
before the last cut and on the top after the first.  So they are regular.

## Main definitions

* `TangleGeneral.DimensionOne.mirrorGridValue`: values in two colours on the mirrored old data
  without the box.

## Main results

* `TangleGeneral.DimensionOne.isRegularMirroredOld_of_gridValue`: **mirrored old data with these
  values are regular.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open HigherCat hiding cellIndex
open CobordismLow.Local (pairIndex)
open CobordismGeneral.Generation (cubePairIndex cubeFaces cubeFaces_le_cubeWith)
open TangleGeneral.Values (Faces shape shapeMap plane pairMap labelledFace cubeReading reflectFace
  reflectFaces reflectFaces_mono reflectFaces_pairOld_le cubeMirrorOld)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {P : Type} [TopologicalSpace P] (col : Fin 3 → P)
  (a : C(P, RealGrassmannian (0 + (j + 1)) (EuclideanSpace ℝ (Fin 0 ⊕ Fin ((j + 1) + 0)))))
  {Z : Local.Diagram (j + 2)}

/-- **The values in two colours away from the box of the minimum, mirrored.** -/
abbrev mirrorGridValue : mapSpace (timedLabelled (k := j + 1) (n := 0) a) Z ⟶
    mapSpace (shape (cubeGridMirrorOld j)).toDiagram Z :=
  mapSpace.precomp (facesMember col a (cubeGridMirrorOld_le_gridPart j)) Z

/-- The cube over the mirrored faces without that box lies in their relative faces. -/
theorem cubeFaces_gridMirrorOldFaces_le :
    cubeFaces j (reflectFaces 0 gridOldFaces) ≤ cubeGridMirrorOld j :=
  cubeFaces_le_cubeWith j ((reflectFaces_mono 0 gridOldFaces_le).trans reflectFaces_pairOld_le)

/-- A face of the plane is a mirrored old face without the box when its reflected vertices
exclude the faces left out. -/
theorem labelledFace_mem_gridMirrorOldFaces {d e : ℕ} {α : ⦋d⦌ ⟶ ⦋3⦌} {β : ⦋e⦌ ⟶ ⦋2⦌}
    (A : Finset (Fin 4)) (B : Finset (Fin 3)) (hα : ∀ x, Fin.rev (α.toOrderHom x) ∈ A)
    (hβ : ∀ x, β.toOrderHom x ∈ B)
    (h : ∀ s ∈ ([({2}, {0, 1}), ({2}, {0, 2}), ({1}, {1, 2}), ({1}, {0, 2}), ({0, 3}, {1, 2}),
        ({0, 3}, {0, 2}), ({0, 2}, {1, 2}), ({1, 3}, {0, 1}), ({0, 3}, {0, 1})] :
        List (Finset (Fin 4) × Finset (Fin 3))), ¬(s.1 ⊆ A ∧ s.2 ⊆ B)) :
    labelledFace (pairMap α β) ∈ reflectFaces 0 gridOldFaces := by
  refine mem_gridOldFaces_of_subset A B (fun y hy ↦ ?_) (fun y hy ↦ ?_) h
  · obtain ⟨y', hy', rfl⟩ :=
      Finset.mem_image.1 (show y ∈ ((labelledFace (pairMap α β)).1 0).image Fin.rev from hy)
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy'
    exact hα x
  · obtain ⟨x, -, rfl⟩ :=
      Finset.mem_image.1 (show y ∈ (labelledFace (pairMap α β)).1 1 from hy)
    exact hβ x

/-- **Mirrored old data with the values in two colours are regular.** -/
theorem isRegularMirroredOld_of_gridValue (hY : Values.IsPlane (plane j Z))
    (c : (mapSpace (timedLabelled (k := j + 1) (n := 0) a) Z) _⦋0⦌)
    (o : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌)
    (ho : (mapSpace.precomp (shapeMap (cubeGridMirrorOld_le j)) Z).app (op ⦋0⦌) o =
      (mirrorGridValue col a).app (op ⦋0⦌) c) :
    Values.IsRegularMirroredOld
      ((cubeReading j (cubeFaces_le_cubeWith j reflectFaces_pairOld_le) Z).app (op ⦋0⦌) o) := by
  obtain ⟨ψ, rfl⟩ := Canon.mapSpace.ofHom_surjective c
  obtain ⟨v, hv⟩ := Canon.mapSpace.ofHom_surjective
    ((cubeReading j (cubeFaces_gridMirrorOldFaces_le (j := j)) _).app (op ⦋0⦌)
      (mapSpace.ofHom (facesMember col a (cubeGridMirrorOld_le_gridPart j))))
  refine isRegularMirroredOld_of_configurations v hY (Functor.whiskerLeft _ ψ) _
    (reflectFaces_mono 0 gridOldFaces_le)
    (cubeReading_eq_of_facesMember col a _ _ v hv _ (cubeGridMirrorOld_le j) _ ψ o ho)
    (labelledFace_mem_gridMirrorOldFaces {0, 1} {0, 1} (by decide) (by decide)
      (by decide +kernel))
    (labelledFace_mem_gridMirrorOldFaces {2, 3} {1, 2} (by decide) (by decide)
      (by decide +kernel))
    (hb := labelledFace_mem_gridMirrorOldFaces {1, 3} {0} (by decide) (by decide)
      (by decide +kernel))
    (facesMember_M_eq_empty col a _ _ v hv _ fun e he ↦ ?_)
    (ht := labelledFace_mem_gridMirrorOldFaces {0, 2} {2} (by decide) (by decide)
      (by decide +kernel))
    (facesMember_M_eq_empty col a _ _ v hv _ fun e he ↦ ?_)
  · refine Or.inr fun x ↦ ?_
    have key : ∀ (e : Fin 3) (x : Fin 2), ![(0 : ℕ) ≤ 1, (0 : ℕ) = 1, 1 ≤ (0 : ℕ)] e.rev →
        ![0, 2] x ≤ (e : ℕ) := by
      intro e x
      fin_cases e <;> fin_cases x <;> simp
    exact Eq.trans_le (by fin_cases x <;> rfl) (key e x he)
  · refine Or.inl fun x ↦ ?_
    have key : ∀ (e : Fin 3) (x : Fin 2), ![(2 : ℕ) ≤ 1, (2 : ℕ) = 1, 1 ≤ (2 : ℕ)] e.rev →
        (e : ℕ) < ![1, 3] x := by
      intro e x
      fin_cases e <;> fin_cases x <;> simp
    exact (key e x he).trans_eq (by fin_cases x <;> rfl)

end TangleGeneral.DimensionOne
