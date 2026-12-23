/-
The level of the two crossings in the picture of the S-move.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Lanes.LabelledLanes
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Algebra

/-!
# The two crossings of the picture

Five ribbons run up through the middle level of the picture: `V` stays aside, `X` passes in front
of `Y` and `Y'` in front of `X'`.  The value of such a diagram is the morphism of the middle
level.

## Main results

* `BordismPresentation.ModularFunctor.isLaneValue_crossingLevel`.
* `BordismPresentation.ModularFunctor.presentedVal_middle`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein
open scoped ContDiff

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The bracketed labels below the two crossings. -/
def lowMiddle : FreeMonoidalCategory (Fin 5) :=
  (FreeMonoidalCategory.of 0).tensor ((FreeMonoidalCategory.of 1).tensor
    (((FreeMonoidalCategory.of 2).tensor (.of 3)).tensor (.of 4)))

/-- The bracketed labels above the two crossings. -/
def highMiddle : FreeMonoidalCategory (Fin 5) :=
  (FreeMonoidalCategory.of 0).tensor ((FreeMonoidalCategory.of 2).tensor
    (((FreeMonoidalCategory.of 1).tensor (.of 4)).tensor (.of 3)))

/-- The ranks: of two ribbons the one further to the left at the bottom is in front. -/
def middleRank (i : Fin 5) : ℝ :=
  -(i : ℕ)

variable {C : Type u}

/-- The signed colours of the five ribbons. -/
abbrev middlePoint (V X Y Y' X' : C) (i : Fin 5) : C × Bool :=
  (![V, X, Y, Y', X'] i, true)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
  (V X X' Y Y' : C)

/-- **The value of the two crossings is the morphism of the middle level.** -/
theorem isLaneValue_crossingLevel :
    LabelledLanes.IsLaneValue (middlePoint V X Y Y' X') hθ middleRank lowMiddle highMiddle
      (crossingLevel V X X' Y Y') := by
  have hXY := LabelledLanes.isLaneValue_braiding (pt := middlePoint V X Y Y' X') hθ
    (rank := middleRank) (.of 1) (.of 2) fun a ha b hb => by
      rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]
      norm_num [middleRank]
  have hYX := LabelledLanes.isLaneValue_braiding (pt := middlePoint V X Y Y' X') hθ
    (rank := middleRank) (.of 3) (.of 4) fun a ha b hb => by
      rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]
      norm_num [middleRank]
  exact (((LabelledLanes.isLaneValue_associator hθ (.of 2) (.of 3) (.of 4)).whiskerLeft
      (.of 1)).comp ((LabelledLanes.isLaneValue_associatorInv hθ (.of 1) (.of 2) _).comp
    ((hXY.tensor hYX).comp ((LabelledLanes.isLaneValue_associator hθ (.of 2) (.of 1) _).comp
      ((LabelledLanes.isLaneValue_associatorInv hθ (.of 1) (.of 4) (.of 3)).whiskerLeft
        (.of 2)))))).whiskerLeft (.of 0)

/-- **The middle level of the picture.**  Five ribbons run up between the centred rows
`[V, X, Y, Y', X']` and `[V, Y, X, X', Y']`, framed towards the front, and whenever two of them
have the same second coordinate the one further to the left at the bottom is in front. -/
theorem presentedVal_middle (W : MovingPoints (Fin 5) C) (hcol : W.colour = ![V, X, Y, Y', X'])
    (hdir : ∀ i, W.dir i = true) (hframe : ∀ i t, 0 < (W.frame i t).1)
    (hend₀ : ∀ i, W.frame i 0 = (1, 0) ∧ (W.pos i 0).1 = 1 / 2)
    (hend₁ : ∀ i, W.frame i 1 = (1, 0) ∧ (W.pos i 1).1 = 1 / 2)
    (hlay : ∀ t i j, i < j → (W.pos i t).2 = (W.pos j t).2 → (W.pos j t).1 < (W.pos i t).1)
    (h₀ : StrictMono fun i => (W.pos i 0).2)
    (h₁ : StrictMono fun i => (W.pos (![0, 2, 1, 4, 3] i) 1).2)
    {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred) (hAp : A.pts = (W.boundary 0).pts)
    (hBp : B.pts = (W.boundary 1).pts)
    (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') lowMiddle))
    (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') highMiddle))
    {D : Diagram A B} (hD : D.figure = W.figure) :
    D.presentedVal hθ hA hB = (LabelledLanes.rowComparison A _ eA).hom ≫
      crossingLevel V X X' Y Y' ≫ (LabelledLanes.rowComparison B _ eB).inv := by
  obtain ⟨δ, hδ, hc⟩ := W.const_near
  let L : Lanes 5 :=
    { pos := W.pos
      contDiff_pos := W.pos_contDiff
      pos_mem := W.pos_mem
      pos_injective := W.pos_injective
      const_near := ⟨δ, hδ, fun i t => ⟨fun ht => ((hc i t).1 ht).1,
        fun ht => ((hc i t).2 ht).1⟩⟩
      fst_zero := fun i => (hend₀ i).2
      fst_one := fun i => (hend₁ i).2 }
  have hL₀ : LabelledLanes.HasLabels L id 0 lowMiddle :=
    ⟨Equiv.refl _, h₀, rfl⟩
  have hL₁ : LabelledLanes.HasLabels L id 1 highMiddle := by
    refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 3 4), ?_, ?_⟩
    · convert h₁ using 4 with i
      fin_cases i <;> rfl
    · rfl
  have hpts : ∀ t, (∀ i, W.frame i t = (1, 0)) → (W.boundary t).pts =
      ((LabelledLanes.labelTracks (middlePoint V X Y Y' X') L id).boundary t).pts := fun t ht => by
    refine congrArg Set.range (funext fun i => ?_)
    simp [L, Lanes.tracks, ht, hcol, hdir]
  have hA' := hAp.trans (hpts 0 fun i => (hend₀ i).1)
  have hB' := hBp.trans (hpts 1 fun i => (hend₁ i).1)
  obtain ⟨E, hE⟩ := (LabelledLanes.labelTracks (middlePoint V X Y Y' X') L id).exists_diagram
    A B hA' hB'
  have hflat : D.presentedVal hθ hA hB = E.presentedVal hθ hA hB := by
    refine MovingPoints.presentedVal_eq_of_homotopy hθ (fun i z => W.pos i z.2)
      (fun i z => (1 - z.1) • W.frame i z.2 + z.1 • ((1 : ℝ), (0 : ℝ)))
      (fun i => (W.pos_contDiff i).comp contDiff_snd) (fun i => ?_) (fun i _ _ t => W.pos_mem i t)
      (fun i u hu t h0 => ?_) (fun i j _ _ t h => W.pos_injective i j t h) ?_ W
      (LabelledLanes.labelTracks (middlePoint V X Y Y' X') L id) ?_ ?_
      (fun i t => ⟨rfl, by simp⟩) (fun i t => ⟨rfl, by simp [Lanes.tracks]⟩) hA hB hAp hBp hD hE
    · exact ((contDiff_const.sub contDiff_fst).smul ((W.frame_contDiff i).comp contDiff_snd)).add
        (contDiff_fst.smul contDiff_const)
    · have := congrArg Prod.fst h0
      simp at this
      nlinarith [hframe i t, hu.1, hu.2, mul_nonneg (sub_nonneg.2 hu.2) (hframe i t).le]
    · refine ⟨δ, hδ, fun i u _ t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
      · refine ⟨((hc i t).1 ht).1, ?_⟩
        simp only [((hc i t).1 ht).2, (hend₀ i).1, ← add_smul, sub_add_cancel, one_smul,
          sub_zero, zero_smul, add_zero]
      · refine ⟨((hc i t).2 ht).1, ?_⟩
        simp only [((hc i t).2 ht).2, (hend₁ i).1, ← add_smul, sub_add_cancel, one_smul,
          sub_zero, zero_smul, add_zero]
    · exact hcol.symm
    · exact funext fun i => (hdir i).symm
  rw [hflat]
  refine (isLaneValue_crossingLevel hθ V X X' Y Y').presentedVal_eq (by
      change (List.map middleRank [0, 1, 2, 3, 4]).Nodup
      simp [middleRank]) hL₀ hL₁ ?_ hA hB hA' hB' eA eB hE
  intro t i j hy hij
  refine hlay t j i ?_ hy.symm
  simpa [middleRank] using hij

end BordismPresentation.ModularFunctor

end
