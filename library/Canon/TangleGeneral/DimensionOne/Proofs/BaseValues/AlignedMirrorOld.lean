import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOld
import Canon.TangleGeneral.Values.Proofs.Exports.Mirrored
import Canon.TangleGeneral.Values.Proofs.Mirror.Extension

/-!
# The mirrored old data of an aligned turn in two colours

Read backwards in the first direction the old data without the box of the minimum are the mirrored
ones, and the ends of a zigzag change their sides of the middle time.  So on these faces no end of
the zigzag of the other chirality changes within its box.

## Main definitions

* `TangleGeneral.DimensionOne.cubeGridMirrorOld j`: the mirrored old faces without that box, over
  the cube.
* `TangleGeneral.DimensionOne.mirrorOldToGrid j`: these as selections of the grid.
-/

open CategoryTheory Opposite
open CobordismLow.Local (pairIndex)
open CobordismGeneral.Generation (cubePairIndex lastFace cubeWith cubeWith_mono)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Values (Faces shape labelledFace reflectFace reflectFaces reflectFaces_mono
  reflectFaces_pairRegion cubeMirrorOld)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (j : ℕ)

/-- The mirrored old faces without the box of the minimum, over the cube, with the ends of the
cube. -/
abbrev cubeGridMirrorOld : Faces (cubePairIndex j) :=
  cubeWith j mirrorRegion (reflectFaces 0 gridOldFaces)

/-- They are mirrored old data. -/
theorem cubeGridMirrorOld_le : cubeGridMirrorOld j ≤ cubeMirrorOld j :=
  cubeWith_mono j (reflectFaces_mono 0 (inf_le_left.trans inf_le_left))

/-- **On the mirrored old faces without the box of the minimum no end changes within its box.** -/
theorem cubeGridMirrorOld_le_gridPart :
    shape (cubeGridMirrorOld j) ≤ gridPart (j := j) (cubePairIndex j) false := by
  intro K L f hf e he
  obtain ⟨hreg, hold⟩ := hf
  rcases hold with hold | hends
  · have htime : ∀ x, ∃ y ∈ (lastFace j (labelledFace f)).1 1,
        (y : ℕ) = (f.unop (Fin.last (j + 1))).toOrderHom x := fun x ↦
      exists_mem_lastFace j (labelledFace f) (Fin.last (j + 1)) 1 rfl _
        (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
    have hcut : ∀ x, ∃ y ∈ (reflectFace 0 (lastFace j (labelledFace f))).1 0,
        (y : ℕ) = 3 - (f.unop (cutAxis j).castSucc).toOrderHom x := fun x ↦ by
      obtain ⟨y, hy, ey⟩ := exists_mem_lastFace j (labelledFace f)
        (cutAxis j).castSucc 0 rfl _
        (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
      refine ⟨Fin.rev y, ?_, ?_⟩
      · exact (Finset.mem_image_of_mem Fin.rev hy :
          Fin.rev y ∈ ((lastFace j (labelledFace f)).1 0).image Fin.rev)
      · have ey' : (y : ℕ) = (f.unop (cutAxis j).castSucc).toOrderHom x := ey
        have h3 : (pairIndex 0).len = 3 := rfl
        rw [Fin.val_rev, ← ey']
        omega
    have hl : (0 : Fin 1) ∈ (lastFace j (labelledFace f)).2 := by
      rw [CobordismGeneral.Generation.lastFace_snd]
      exact CobordismLow.Local.mem_labels.2 (fun h ↦ Fin.succ_ne_zero (0 : Fin 1) h)
    obtain ⟨b₀, b₁⟩ := bounds_of_inBox j f.unop he
    have hrev : (e.rev : ℕ) = 2 - (e : ℕ) := by rw [Fin.val_rev]; omega
    obtain ⟨y₀, hy₀, ey₀⟩ := hcut (Fin.last _)
    obtain ⟨y₁, hy₁, ey₁⟩ := hcut 0
    have hreg' : reflectFace 0 (lastFace j (labelledFace f)) ∈ CobordismLow.Local.pairRegion :=
      (SetLike.ext_iff.1 reflectFaces_pairRegion _).2 hreg
    obtain ⟨⟨⟨⟨⟨hc₁, hc₂⟩, ho⟩, hg₂⟩, hg₁⟩, hr⟩ := And.intro hold hreg'
    rcases gridSide_dichotomy e.rev _ _ ⟨y₀, hy₀, by omega⟩ ⟨y₁, hy₁, by omega⟩
      (List.forall_mem_cons.2 ⟨fun h ↦ hr.1.1.1 ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hr.1.1.2 ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hr.1.2 ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hr.2 ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hc₁.2 ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hc₂ ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ ho ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hg₁ ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hg₂ ⟨hl, h⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) with h | h
    · refine Or.inl fun x ↦ ?_
      obtain ⟨y, hy, ey⟩ := htime x
      rw [gridSide, cond_false, ← ey]
      exact h y hy
    · refine Or.inr fun x ↦ ?_
      obtain ⟨y, hy, ey⟩ := htime x
      rw [gridSide, cond_false, ← ey]
      exact h y hy
  · exfalso
    obtain ⟨i, hi, h⟩ := exists_notMem_of_mem_cubeEnds hends
    obtain ⟨e₀, e₁⟩ := ends_of_inBox j f.unop he ⟨i, by omega⟩ hi
    rcases h with h | h
    · exact h _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩) e₀
    · exact h _ (Finset.mem_image.2 ⟨Fin.last _, Finset.mem_univ _, rfl⟩) e₁

/-- **The mirrored old data without the box of the minimum, as selections of the grid.** -/
def mirrorOldToGrid :
    (shape (cubeGridMirrorOld j)).toDiagram ⟶
      (gridPart (j := j) (cubePairIndex j) false).toDiagram :=
  Local.Sub.homOfLE (cubeGridMirrorOld_le_gridPart j)

end TangleGeneral.DimensionOne
