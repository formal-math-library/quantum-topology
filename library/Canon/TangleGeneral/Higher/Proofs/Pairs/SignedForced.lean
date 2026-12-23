import Canon.TangleGeneral.Higher.Proofs.Pairs.RowComponents
import Canon.TangleGeneral.Higher.Proofs.Pairs.SeamValues
import Canon.TangleGeneral.Higher.Proofs.Pairs.SignedCaps

/-!
# Old data of births with marks of either sign are forced

At the top axis the first covector of the marks may have either sign.  At the turn of a graph or
at the reflected one a mark which reads the negative squares, as it stands or with the axis of
space mirrored, gives the old data a capped corner, so they are forced.  Every component of the
parameters over the rows has one of the two turns, so for a constant mark reading the rows the old
data over the rows are forced.

## Main results

* `TangleGeneral.Higher.exists_cappedCorner_of_parameter`: **the corner equation** for either
  sign.
* `TangleGeneral.Higher.exists_forced_member_of_eitherSign`,
  `exists_forced_member_of_eitherSign_dimensionTwo`: **old data with marks of either sign are
  forced.**
* `TangleGeneral.Higher.exists_forced_member_birthOldCells`: **old data over the rows below the
  top axis are forced.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open HigherCat (extSimplexTop)
open CobordismLow.Local (pairOld pairCorner pairCorner_le_old)
open CobordismGeneral.Generation (cubeOld cubeRegion)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Continuous (movingMark)
open TangleGeneral.Local (classesOver)
open TangleGeneral.Values (shape shapeMap edgePlane plane planeIndex solid solidLevel cubeReading
  cubeFaces_pairOld_le cubeUnitClasses memberStep axisFlip graphTurn)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {j m c i : ℕ} {S : SSet.{0}} {p : Fin (m + 2)}
  (ι : S ⟶ (rowFrameSet (j + 1) (m + 1) p : SSet.{0}))
  (hle : cubeOld (j + 1 + m) ≤ cubeRegion (j + 1 + m))
  (g : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark (j + 1) (m + 1)))
  {u : (shape (cubeOld (j + 1 + m))).toDiagram ⋙ tensorRight S ⟶ (memberStep j m i).toDiagram}
  (hu : u ≫ (memberStep j m i).ι = Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫
    movingMark (n := m + 2) (pairConfigurationTang (k := j + 1) (n := m) ι) g)
  (a : S _⦋0⦌) {v : Mark (j + 1) (m + 1)}
  (hg : ∀ s, (show C(ExtSimplex 0, Mark (j + 1) (m + 1)) from g.app _ a) s = v)

include hu hg in
/-- **The corner at a parameter with the turn of a graph or the reflected one is capped** when
its mark reads the squares, as it stands or mirrored, in any index of the last three directions. -/
theorem exists_cappedCorner_of_parameter (hp : (p : ℕ) = c + 1) (hi : c + 2 ≤ i)
    (hv : ReadsSquares c v ∨ ReadsSquares c v.mirrored)
    (hx : (∀ s t, (smoothPoint (ι.app _ a) s).1.1 t = graphTurn j (m + 1) t) ∨
      ∀ s t, (smoothPoint (ι.app _ a) s).1.1 t = (axisFlip j).comp (graphTurn j (m + 1) t))
    {Ψ : (Fin 3 → SimplexCategory) ⥤ (Fin (j + 1 + (m + 2)) → SimplexCategory)}
    (e : solidLevel j m = Ψ) (e₂ : consIndex (.mk 1) 2 ⋙ Ψ = planeIndex (j + 1 + m)) :
    ∃ c₀ : (shape pairCorner).toDiagram ⟶ edgePlane (Ψ.op ⋙ (memberStep j m i).toDiagram),
      IsCappedCorner c₀ ∧
      ∀ w : (shape pairOld).toDiagram ⟶ plane (j + 1 + m) (memberStep j m i).toDiagram,
        mapSpace.ofHom w = (cubeReading (j + 1 + m) (cubeFaces_pairOld_le _) _).app (op ⦋0⦌)
            (mapSpace.ofHom (Local.insertAt _ a ≫ u)) →
          SSet.π₀.mk (mapSpace.ofHom (c₀ ≫
              eqToHom (congrArg (fun F ↦ F.op ⋙ (memberStep j m i).toDiagram) e₂))) =
            SSet.π₀.mk (mapSpace.ofHom (shapeMap pairCorner_le_old ≫ w)) := by
  have hc : c ≤ m := by have := p.isLt; omega
  obtain ⟨ε, h⟩ := exists_isTailSigns hc
  obtain rfl : p = h.axis := Fin.ext hp
  obtain ⟨w₁, hw₁⟩ := Canon.mapSpace.ofHom_surjective
    ((cubeReading (j + 1 + m) (cubeFaces_pairOld_le _) _).app (op ⦋0⦌)
      (mapSpace.ofHom (Local.insertAt _ a ≫ u)))
  have hS : memberStep j m (c + 2) ≤ memberStep j m i := monotone_markedPart hi
  have hwv := fun {J} f hf ↦ exists_value_of_movingMark ι hle g hu a hg hw₁ (J := J) f hf
  obtain ⟨hφ, hφ₀, hφ₁⟩ := onwardTime_one
  have hcap : ∃ c₀ : (shape pairCorner).toDiagram ⟶
        edgePlane ((solidLevel j m).op ⋙ (memberStep j m i).toDiagram),
      IsCappedCorner c₀ ∧
      SSet.π₀.mk (mapSpace.ofHom (c₀ ≫ eqToHom (Values.edgePlane_solidLevel j m _))) =
        SSet.π₀.mk (mapSpace.ofHom (shapeMap pairCorner_le_old ≫ w₁)) := by
    rcases hx with hx | hx
    · obtain ⟨hd, ha, ht⟩ := pairFamily_member_of_graphTurn ι true hx
      exact exists_cappedCorner_of_graph h (𝟙 _) hS (isFlatBirth_pairFamily ι true a) ⟨_, hφ⟩ hφ₀
        hφ₁ hwv hv (fun s ↦ hd _) (fun s ↦ ha _) ht
    · obtain ⟨hd, ha, ht⟩ := pairFamily_member_of_flippedTurn ι true hx
      exact exists_cappedCorner_of_flipped h (𝟙 _) hS (isFlatBirth_pairFamily ι true a) ⟨_, hφ⟩
        hφ₀ hφ₁ hwv hv (fun s ↦ hd _) (fun s ↦ ha _) ht
  obtain ⟨c₀, hcap₀, he⟩ := hcap
  obtain ⟨c₁, hcap₁, he₁⟩ := exists_cappedCorner_of_eq (X := (memberStep j m i).toDiagram) hcap₀ e
    (Values.consIndex_comp_solidLevel j m) e₂ he
  refine ⟨c₁, hcap₁, fun w hw ↦ ?_⟩
  obtain rfl : w = w₁ := mapSpace.ofHom_injective (hw.trans hw₁.symm)
  exact he₁

/-- **Old data with moving marks in dimension three and more are forced** when every component of
the parameters has one at the turn of a graph or at the reflected one whose mark reads the
squares, as it stands or mirrored. -/
theorem exists_forced_member_of_eitherSign {j n c l : ℕ} {S : SSet.{0}} {p : Fin (n + 1 + 2)}
    {C : Local.Diagram (j + 1 + (n + 1 + 2))} (hC : IsTangleTarget (j + 1) C)
    (ι : S ⟶ (rowFrameSet (j + 1) (n + 1 + 1) p : SSet.{0}))
    (hle : cubeOld (j + 1 + (n + 1)) ≤ cubeRegion (j + 1 + (n + 1)))
    (g : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark (j + 1) (n + 1 + 1)))
    (u : (shape (cubeOld (j + 1 + (n + 1)))).toDiagram ⋙ tensorRight S ⟶
      (markedPart (j + 1) (n + 1 + 1) l).toDiagram)
    (hu : u ≫ (markedPart (j + 1) (n + 1 + 1) l).ι =
      Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫
        movingMark (n := n + 1 + 2) (pairConfigurationTang (k := j + 1) (n := n + 1) ι) g)
    (hp : (p : ℕ) = c + 1) (hl : c + 2 ≤ l)
    (hS : ∀ a : S _⦋0⦌, ∃ a', SSet.π₀.mk a' = SSet.π₀.mk a ∧
      (∀ s, let v := (show C(ExtSimplex 0, Mark (j + 1) (n + 1 + 1)) from g.app _ a') s
        ReadsSquares (j := j) (m := n + 1) c v ∨ ReadsSquares (j := j) (m := n + 1) c v.mirrored) ∧
      ((∀ s t, (smoothPoint (ι.app _ a') s).1.1 t = graphTurn j (n + 1 + 1) t) ∨
        ∀ s t, (smoothPoint (ι.app _ a') s).1.1 t =
          (axisFlip j).comp (graphTurn j (n + 1 + 1) t)))
    (a : S _⦋0⦌) :
    ∃ (a' : S _⦋0⦌) (w : (shape (cubeOld (j + 1 + (n + 1)))).toDiagram ⟶
        (markedPart (j + 1) (n + 1 + 1) l).toDiagram),
      SSet.π₀.mk a' = SSet.π₀.mk a ∧
      mapSpace.ofHom w = (Local.member _ _ S).app (op ⦋0⦌) (a', mapSpace.ofHom u) ∧
      classesOver (Canon.InjectiveReplacement.obj C) w
        (cubeUnitClasses (j := j + 1 + (n + 1))
          (Values.plane_replacement hC (Nat.le_add_right (j + 1) (n + 1 + 1))).1) = Set.univ :=
  exists_forced_member_of_cappedMark hC ι hle g u hu (fun b ↦ by
    obtain ⟨a', ha, hv, hx⟩ := hS b
    let s₀ : ExtSimplex 0 := ⟨fun _ ↦ 1, by simp⟩
    obtain ⟨c₀, hcap, he⟩ := exists_cappedCorner_of_parameter (m := n + 1) ι hle g hu a'
      (fun s ↦ congrArg _ (Subsingleton.elim (α := ExtSimplex 0) s s₀)) hp hl (hv s₀) hx
      (Values.solidLevel_succ j n) (Values.planeIndex_succ (j + 1 + n)).symm
    exact ⟨a', c₀, ha, hcap, he⟩) a

/-- **Old data with moving marks in dimension two are forced** when every component of the
parameters has one at the turn of a graph or at the reflected one whose mark reads the squares,
as it stands or mirrored. -/
theorem exists_forced_member_of_eitherSign_dimensionTwo {j c l : ℕ} {S : SSet.{0}}
    {p : Fin (0 + 2)} {C : Local.Diagram (j + 1 + (0 + 2))} (hC : IsTangleTarget (j + 1) C)
    (ι : S ⟶ (rowFrameSet (j + 1) (0 + 1) p : SSet.{0}))
    (hle : cubeOld (j + 1 + 0) ≤ cubeRegion (j + 1 + 0))
    (g : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark (j + 1) (0 + 1)))
    (u : (shape (cubeOld (j + 1 + 0))).toDiagram ⋙ tensorRight S ⟶
      (markedPart (j + 1) (0 + 1) l).toDiagram)
    (hu : u ≫ (markedPart (j + 1) (0 + 1) l).ι =
      Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫
        movingMark (n := 0 + 2) (pairConfigurationTang (k := j + 1) (n := 0) ι) g)
    (hp : (p : ℕ) = c + 1) (hl : c + 2 ≤ l)
    (hS : ∀ a : S _⦋0⦌, ∃ a', SSet.π₀.mk a' = SSet.π₀.mk a ∧
      (∀ s, let v := (show C(ExtSimplex 0, Mark (j + 1) (0 + 1)) from g.app _ a') s
        ReadsSquares (j := j) (m := 0) c v ∨ ReadsSquares (j := j) (m := 0) c v.mirrored) ∧
      ((∀ s t, (smoothPoint (ι.app _ a') s).1.1 t = graphTurn j (0 + 1) t) ∨
        ∀ s t, (smoothPoint (ι.app _ a') s).1.1 t = (axisFlip j).comp (graphTurn j (0 + 1) t)))
    (a : S _⦋0⦌) :
    ∃ (a' : S _⦋0⦌) (w : (shape (cubeOld (j + 1 + 0))).toDiagram ⟶
        (markedPart (j + 1) (0 + 1) l).toDiagram),
      SSet.π₀.mk a' = SSet.π₀.mk a ∧
      mapSpace.ofHom w = (Local.member _ _ S).app (op ⦋0⦌) (a', mapSpace.ofHom u) ∧
      classesOver (Canon.InjectiveReplacement.obj C) w
        (cubeUnitClasses (j := j + 1 + 0)
          (Values.plane_replacement hC (Nat.le_add_right (j + 1) (0 + 1))).1) = Set.univ :=
  exists_forced_member_of_cappedMark_dimensionTwo hC ι hle g u hu (fun b ↦ by
    obtain ⟨a', ha, hv, hx⟩ := hS b
    let s₀ : ExtSimplex 0 := ⟨fun _ ↦ 1, by simp⟩
    obtain ⟨c₀, hcap, he⟩ := exists_cappedCorner_of_parameter (m := 0) ι hle g hu a'
      (fun s ↦ congrArg _ (Subsingleton.elim (α := ExtSimplex 0) s s₀)) hp hl (hv s₀) hx
      (Values.solidLevel_zero j) (Values.planeIndex_succ j).symm
    exact ⟨a', c₀, ha, hcap, he⟩) a

/-- **Old data over the rows in dimension three and more are forced** below the top axis. -/
theorem exists_forced_member_birthOldCells {j n : ℕ} {p : Fin (n + 1 + 2)} (hp₀ : 1 ≤ (p : ℕ))
    (hp : (p : ℕ) ≤ n + 1) {C : Local.Diagram (j + 1 + (n + 1 + 2))}
    (hC : IsTangleTarget (j + 1) C) (hle : cubeOld (j + 1 + (n + 1)) ≤ cubeRegion (j + 1 + (n + 1)))
    {v : Mark (j + 1) (n + 1 + 1)} (hv : ReadsRows p v)
    (a : (rowFrameSet (j + 1) (n + 1 + 1) p : SSet.{0}) _⦋0⦌) :
    ∃ (a' : (rowFrameSet (j + 1) (n + 1 + 1) p : SSet.{0}) _⦋0⦌)
      (w : (shape (cubeOld (j + 1 + (n + 1)))).toDiagram ⟶
        (markedPart (j + 1) (n + 1 + 1) ((p : ℕ) + 1)).toDiagram),
      SSet.π₀.mk a' = SSet.π₀.mk a ∧
      mapSpace.ofHom w = (Local.member _ _ (rowFrameSet (j + 1) (n + 1 + 1) p : SSet.{0})).app
        (op ⦋0⦌) (a', mapSpace.ofHom (birthOldCells (k := j + 1) (n := n + 1) (𝟙 _) hle hp hv)) ∧
      classesOver (Canon.InjectiveReplacement.obj C) w
        (cubeUnitClasses (j := j + 1 + (n + 1))
          (Values.plane_replacement hC (Nat.le_add_right (j + 1) (n + 1 + 1))).1) = Set.univ :=
  exists_forced_member_of_eitherSign (c := (p : ℕ) - 1) hC (𝟙 _) hle
    { app := fun _ ↦ ↾fun _ ↦ ContinuousMap.const _ v }
    (birthOldCells (k := j + 1) (n := n + 1) (𝟙 _) hle hp hv) rfl (by omega) (by omega)
    (fun b ↦ by
      have hs := hv.readsSquares (j := j) (c := (p : ℕ) - 1) (by omega)
      rcases exists_π₀_mk_eq_graphFrames (SSet.π₀.mk b) with h | h
      exacts [⟨_, h.symm, fun _ ↦ Or.inl hs, Or.inl fun _ _ ↦ rfl⟩,
        ⟨_, h.symm, fun _ ↦ Or.inl hs, Or.inr fun _ _ ↦ rfl⟩]) a

end TangleGeneral.Higher

end
