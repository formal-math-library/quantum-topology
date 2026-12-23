import Canon.TangleGeneral.Higher.Proofs.Pairs.ExchangeMembers
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatBirths
import Canon.TangleGeneral.Higher.Proofs.Pairs.OldCells

/-!
# The old data of births have degenerate regular boxes in the plane

Over the two regular boxes the old data of the configurations of births have values without
critical points, whatever marks move with the parameters.  So their readings in the plane have
these boxes degenerate, and maps out of the step are chosen by their corners alone.

## Main results

* `TangleGeneral.Higher.exists_regular_of_movingMark`: the values over the regular boxes.
* `TangleGeneral.Higher.exists_degenerate_of_movingMark`: readings with any moving marks.
* `TangleGeneral.Higher.exists_degenerate_birthOldCells`: **readings with degenerate boxes.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace_mem pairFace_mem_old)
open CobordismLow.Local (pairOld)
open CobordismGeneral.Generation (cubeOld cubeRegion)
open TangleGeneral.Values (shape shapeMap plane planeIndex cubeReading cubeFaces_pairOld_le
  prefixFace prefixFace_mem_cubeFaces pairMap labelledFace IsDegenerateBox)
open TangleGeneral.Continuous (movingMark)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)} {S : SSet.{0}}
  (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))
  (hle : cubeOld (k + n) ≤ cubeRegion (k + n))

section Moving

variable (a : S _⦋0⦌) {l : ℕ} (g : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)))
  {u : (shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S ⟶
    (markedPart k (n + 1) l).toDiagram}
  (hu : u ≫ (markedPart k (n + 1) l).ι = Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫
    movingMark (n := n + 2) (pairConfigurationTang ι) g)

include hu in
/-- Over the regular boxes the values are in the bottom step, whatever marks move with the
parameters. -/
theorem exists_regular_of_movingMark {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
    (h : labelledFace (pairMap α β) ∈ pairOld)
    (hr : CobordismGeneral.Generation.IsRegularBoxFace (labelledFace (pairMap α β))) :
    ∃ r, (u.app (op ((planeIndex (k + n)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
        (⟨prefixFace (k + n) (pairMap α β),
          cubeFaces_pairOld_le _ (prefixFace_mem_cubeFaces (k + n) h)⟩, a) =
      ((Local.Sub.homOfLE
        (monotone_markedPart (k := k) (n := n + 1) (Nat.zero_le l))).app _).app (op ⦋0⦌) r := by
  let z : (((shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S).obj
      (op ((planeIndex (k + n)).obj (cellIndex 1 1)))).obj (op ⦋0⦌) :=
    (⟨prefixFace (k + n) (pairMap α β),
      cubeFaces_pairOld_le _ (prefixFace_mem_cubeFaces (k + n) h)⟩, a)
  refine ⟨⟨((u.app _).app (op ⦋0⦌) z).1, ?_⟩, Subtype.ext rfl⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hu
    (op ((planeIndex (k + n)).obj (cellIndex 1 1)))) (op ⦋0⦌)) z
  refine (congrArg (fun y ↦ (markedPart k (n + 1) 0).Mem y) e).mpr ?_
  exact (Member.movingValue_mem_zero_iff _ _).2
    (Member.slope_ne_zero_of_regularBox_bases (prefixFace (k + n) (pairMap α β)).unop
      ((Values.lastFace_prefixFace (k + n) (pairMap α β)).symm ▸ hr) fun s ↦ by
        obtain ⟨M', A, hA, hp', hf, hh, hpath⟩ :=
          (isFlatBirth_pairFamily ι true a).exists_aligned
            (contDiff_pairAxisProfile true contDiff_const) s
        exact ⟨M', A, hA, hpath, hp', hf, hh⟩)

include hu in
/-- **The readings at a parameter have degenerate regular boxes**, whatever marks move
with the parameters.** -/
theorem exists_degenerate_of_movingMark :
    ∃ w : (shape pairOld).toDiagram ⟶
        plane (k + n) (markedPart k (n + 1) l).toDiagram,
      mapSpace.ofHom w = (cubeReading (k + n) (cubeFaces_pairOld_le _) _).app (op ⦋0⦌)
          (mapSpace.ofHom (Local.insertAt _ a ≫ u)) ∧
        IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
          (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_old (pairFace_mem (by decide) (by decide))
            (by decide) (by decide) (by decide)) ∧
        IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
          (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_old (pairFace_mem (by decide) (by decide))
            (by decide) (by decide) (by decide)) := by
  obtain ⟨w, hw⟩ := Canon.mapSpace.ofHom_surjective
    ((cubeReading (k + n) (cubeFaces_pairOld_le _) _).app (op ⦋0⦌)
      (mapSpace.ofHom (Local.insertAt _ a ≫ u)))
  refine ⟨w, hw, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := exists_regular_of_movingMark ι hle a g hu
      (α := SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) (β := SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))
      (Or.inl (Values.labelledFace_pairMap_le
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩)
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩) rfl))
    exact isDegenerateBox_of_regularMarked
      (Local.Sub.homOfLE (monotone_markedPart (k := k) (n := n + 1) (Nat.zero_le l)))
      w r ((pairValue_member_of_le _ _ a hw _ _ _).trans hr)
  · obtain ⟨r, hr⟩ := exists_regular_of_movingMark ι hle a g hu
      (α := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (β := SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))
      (Or.inr (Values.labelledFace_pairMap_le
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩)
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩) rfl))
    exact isDegenerateBox_of_regularMarked
      (Local.Sub.homOfLE (monotone_markedPart (k := k) (n := n + 1) (Nat.zero_le l)))
      w r ((pairValue_member_of_le _ _ a hw _ _ _).trans hr)

end Moving

/-- **The readings of the old data at a parameter have degenerate regular boxes.** -/
theorem exists_degenerate_birthOldCells (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)}
    (hv : ReadsRows p v) (a : S _⦋0⦌) :
    ∃ w : (shape pairOld).toDiagram ⟶
        plane (k + n) (markedPart k (n + 1) ((p : ℕ) + 1)).toDiagram,
      mapSpace.ofHom w = (cubeReading (k + n) (cubeFaces_pairOld_le _) _).app (op ⦋0⦌)
          (mapSpace.ofHom (Local.insertAt _ a ≫ birthOldCells ι hle hp hv)) ∧
        IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
          (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_old (pairFace_mem (by decide) (by decide))
            (by decide) (by decide) (by decide)) ∧
        IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
          (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_old (pairFace_mem (by decide) (by decide))
            (by decide) (by decide) (by decide)) :=
  exists_degenerate_of_movingMark ι hle a
    { app := fun L ↦ ↾fun _ ↦ ContinuousMap.const _ v } (u := birthOldCells ι hle hp hv) rfl

end TangleGeneral.Higher

end
