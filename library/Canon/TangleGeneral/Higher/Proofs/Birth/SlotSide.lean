import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallIntervals
import Canon.TangleGeneral.Higher.Proofs.Morse.Centred
import Canon.TangleGeneral.Higher.Proofs.Pairs.BendProfile
import Canon.TangleGeneral.Higher.Proofs.Pairs.StartEnd
import Canon.TangleGeneral.Higher.Proofs.Birth.StarLeg

/-!
# The sides at the marked points of a slot

The slot of a point between the intervals says on which side of it each interval is, and the
intervals of the start in a slot are on these sides of the origin, at the distances of the long
box.  So the intervals of a family of a slot are on the sides of its marked points on which those
of the start are of the origin.

## Main results

* `TangleGeneral.Higher.slotAt_startIntervals`: **the slot of the origin in a start.**
* `TangleGeneral.Higher.sideOf_eq_startIntervals`: **sides are slots.**
* `TangleGeneral.Higher.IsCentredStep.slotAt_eq_of_middleSlot`: the families of a slot.
* `TangleGeneral.Higher.startIntervals_sides`: the distances of the start on these sides.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open CobordismGeneral.Generation (prefixGrid_cubeBox_last zero_mem_prefixGrid_cubeBox)
open CobordismLow.Local (longVertices)
open TangleGeneral.Continuous
open TangleGeneral.Generation (IsBetween side slotAt slotAt_cell slotAt_reindex side_eq_one_iff
  OffBoundary newPart)

noncomputable section

namespace TangleGeneral.Higher

/-- Intervals avoid a number which is between them. -/
theorem avoids_of_isBetween {K l : ℕ} {c : ExtSimplex l → ℝ} {I : IntSimplex K l}
    (h : ∀ s, IsBetween I s (c s)) : Avoids c I := fun s j ↦
  (not_and_or.1 (h s j)).imp not_le.1 not_le.1

/-- **The sides are those of the number at any parameter.** -/
theorem sideOf_eq_true_iff {K l : ℕ} {c : ExtSimplex l → ℝ} {I : IntSimplex K l}
    (h : ∀ s, IsBetween I s (c s)) (hc : Continuous c) (s : ExtSimplex l) (j : Fin (K + 1)) :
    sideOf c I j = true ↔ side I s (c s) j = 1 := by
  have hs := (avoids_of_isBetween h).sideOf_spec hc s j
  rw [side_eq_one_iff (h s)]
  refine ⟨fun e ↦ (hs.1 e).trans (I.lt j s), fun e ↦ ?_⟩
  by_contra hf
  exact (hs.2 (Bool.eq_false_iff.2 hf)).not_gt e

variable {k m : ℕ} {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (g : K.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)))

/-- **Zero is between the intervals of a start.** -/
theorem isBetween_startIntervals (s : ExtSimplex L.unop.len) (i : Fin (k + (m + 2))) :
    IsBetween (startIntervals (L := L) g i) s 0 := fun x ↦ by
  let g' : K.unop ⟶ CobordismGeneral.Generation.cubeIndex (k + m + 2) :=
    fun a ↦ g a ≫ eqToHom (congrFun (cellIndex_eq_cubeIndex (k + m + 2) :
      HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) =
        CobordismGeneral.Generation.cubeIndex (k + m + 2)) a)
  rcases lt_or_ge (i : ℕ) (k + m) with hi | hi
  · rintro ⟨ha, hb⟩
    rcases ((pairIntervals_walls (g' ≫ cubeLongMap (k + m)) s).1 i hi x).1 with e | e
    · linarith [hb.trans e]
    · linarith [e.trans ha]
  · obtain e | e : i = (Fin.last (k + m)).castSucc ∨ i = Fin.last (k + m + 1) := by
      rcases eq_or_lt_of_le hi with e | e
      · exact Or.inl (Fin.ext e.symm)
      · exact Or.inr (Fin.ext (by simp; omega))
    all_goals subst e; rintro ⟨ha, hb⟩
    · rcases (longIntervals_outside g' x 0 s).1 with e | e
      · linarith [hb.trans e]
      · linarith [e.trans ha]
    · rcases (longIntervals_outside g' 0 x s).2 with e | e
      · linarith [hb.trans e]
      · linarith [e.trans ha]

/-- **The slot of the origin in a start** is the one it starts in. -/
theorem slotAt_startIntervals (s : ExtSimplex L.unop.len) :
    slotAt (startIntervals (L := L) g) s 0 = g := by
  let J := startIntervals (L := L)
    (K := op (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)))) (𝟙 _)
  have hbox : ((0 : Fin (k + (m + 2)) → ℝ), s) ∈ boxFamily J := fun i ↦ by
    let D := CobordismLow.Sites.pairGrid PUnit.{1}
    suffices h : (longIntervals (k + m) L.unop.len i).a 0 s < 0 ∧
        0 < (longIntervals (k + m) L.unop.len i).b 1 s by
      refine ⟨lt_of_eq_of_lt ?_ h.1, lt_of_lt_of_eq h.2 ?_⟩
      · exact congrArg (fun x ↦ (longIntervals (k + m) L.unop.len i).a x s) (Fin.ext (by simp))
      · exact congrArg (fun x ↦ (longIntervals (k + m) L.unop.len i).b x s) (Fin.ext (by simp))
    rcases lt_or_ge (i : ℕ) (k + m) with hi | hi
    · exact zero_mem_prefixGrid_cubeBox D longVertices (k + m) i hi PUnit.unit
    · obtain e | e : i = (Fin.last (k + m)).castSucc ∨ i = Fin.last (k + m + 1) := by
        rcases eq_or_lt_of_le hi with e | e
        · exact Or.inl (Fin.ext e.symm)
        · exact Or.inr (Fin.ext (by simp; omega))
      all_goals subst e
      · have h₀ := prefixGrid_cubeBox_last D longVertices (k + m) (Fin.last (k + m)).castSucc 0 rfl
        exact ⟨((DFunLike.congr_fun (h₀ 0).1 PUnit.unit).trans
          (show D.lo 0 (longVertices 0 0) PUnit.unit = -4 from rfl)).trans_lt (by norm_num),
          lt_of_lt_of_eq (show (0 : ℝ) < 4 by norm_num)
            ((DFunLike.congr_fun (h₀ 1).2 PUnit.unit).trans
              (show D.hi 0 (longVertices 0 1) PUnit.unit = 4 from rfl)).symm⟩
      · have h₀ := prefixGrid_cubeBox_last D longVertices (k + m) (Fin.last (k + m + 1)) 1 rfl
        exact ⟨((DFunLike.congr_fun (h₀ 0).1 PUnit.unit).trans
          (show D.lo 1 (longVertices 1 0) PUnit.unit = -3 from rfl)).trans_lt (by norm_num),
          lt_of_lt_of_eq (show (0 : ℝ) < 3 by norm_num)
            ((DFunLike.congr_fun (h₀ 1).2 PUnit.unit).trans
              (show D.hi 1 (longVertices 1 1) PUnit.unit = 3 from rfl)).symm⟩
  exact (slotAt_reindex (I := J) (K := op _) g.op).trans
    ((congrArg (g ≫ ·) (slotAt_cell (fun i ↦ isBetween_startIntervals _ s i) hbox)).trans
      (Category.comp_id g))

variable {l : ℕ} {I : ∀ i, IntSimplex (K.unop i).len l}
  {c : Fin (k + (m + 2)) → ExtSimplex l → ℝ}

/-- **Sides are slots**: at a point between the intervals which has the slot of a start the
intervals are on the sides on which those of the start are of the origin. -/
theorem sideOf_eq_startIntervals (hb : ∀ i s, IsBetween (I i) s (c i s))
    (hc : ∀ i, Continuous (c i)) {s : ExtSimplex l} (hs : slotAt I s (fun i ↦ c i s) = g)
    (i : Fin (k + (m + 2))) :
    sideOf (c i) (I i) =
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals g i) := by
  funext j
  let s₀ : ExtSimplex L.unop.len := ExtSimplex.vertex 0
  have e : side (I i) s (c i s) j = side (startIntervals (L := L) g i) s₀ 0 j := by
    have h₁ := congrArg (fun f ↦ (((f i).toOrderHom j : Fin _) : ℕ))
      (hs.trans (slotAt_startIntervals g s₀).symm)
    exact Fin.ext h₁
  rw [Bool.eq_iff_iff, sideOf_eq_true_iff (hb i) (hc i) s,
    sideOf_eq_true_iff (fun t ↦ isBetween_startIntervals g t i) continuous_const s₀, e]

/-- **The intervals of a start on their sides**: eight from the origin before the last two
directions, three in the next and two in the last. -/
theorem startIntervals_sides (s : ExtSimplex L.unop.len) (i : Fin (k + (m + 2)))
    (j : Fin ((K.unop i).len + 1)) :
    (sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals g i) j = true →
        ((i : ℕ) < k + m → 8 ≤ (startIntervals g i).a j s) ∧
          ((i : ℕ) = k + m → 3 ≤ (startIntervals g i).a j s) ∧
            ((i : ℕ) = k + m + 1 → 2 ≤ (startIntervals g i).a j s)) ∧
      (sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals g i) j = false →
        ((i : ℕ) < k + m → (startIntervals g i).b j s ≤ -8) ∧
          ((i : ℕ) = k + m → (startIntervals g i).b j s ≤ -3) ∧
            ((i : ℕ) = k + m + 1 → (startIntervals g i).b j s ≤ -2)) := by
  let g' : K.unop ⟶ CobordismGeneral.Generation.cubeIndex (k + m + 2) :=
    fun a ↦ g a ≫ eqToHom (congrFun (cellIndex_eq_cubeIndex (k + m + 2) :
      HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) =
        CobordismGeneral.Generation.cubeIndex (k + m + 2)) a)
  have hspec := (avoids_of_isBetween
    (fun t ↦ isBetween_startIntervals (L := L) g t i)).sideOf_spec continuous_const s j
  have hlt := (startIntervals (L := L) g i).lt j s
  have key : ∀ r : ℝ, 0 ≤ r →
      (startIntervals (L := L) g i).b j s ≤ -r ∨ r ≤ (startIntervals (L := L) g i).a j s →
      (sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals g i) j = true →
        r ≤ (startIntervals g i).a j s) ∧
      (sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals g i) j = false →
        (startIntervals g i).b j s ≤ -r) := fun r hr h ↦
    ⟨fun e ↦ h.resolve_left fun h' ↦ by linarith [hspec.1 e],
      fun e ↦ h.resolve_right fun h' ↦ by linarith [hspec.2 e]⟩
  have h₈ := fun hi : (i : ℕ) < k + m ↦
    key 8 (by norm_num) ((pairIntervals_walls (g' ≫ cubeLongMap (k + m)) s).1 i hi j).1
  have h₃ := fun hi : (i : ℕ) = k + m ↦ key 3 (by norm_num) (by
    obtain rfl : i = (Fin.last (k + m)).castSucc := Fin.ext hi
    exact (longIntervals_outside g' j 0 s).1)
  have h₂ := fun hi : (i : ℕ) = k + m + 1 ↦ key 2 (by norm_num) (by
    obtain rfl : i = Fin.last (k + m + 1) := Fin.ext hi
    exact (longIntervals_outside g' 0 j s).2)
  exact ⟨fun e ↦ ⟨fun hi ↦ (h₈ hi).1 e, fun hi ↦ (h₃ hi).1 e, fun hi ↦ (h₂ hi).1 e⟩,
    fun e ↦ ⟨fun hi ↦ (h₈ hi).2 e, fun hi ↦ (h₃ hi).2 e, fun hi ↦ (h₂ hi).2 e⟩⟩

namespace IsCentredStep

/-- **The marked points of a family of a middle slot have this slot.** -/
theorem slotAt_eq_of_middleSlot {N : ℕ} {F : Local.Diagram N} {M : PointMarking F}
    {U : Local.Sub F} (h : IsCentredStep M U) {K : (Fin N → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {Z : (F.obj K).Subcomplex}
    {t : OffBoundary (HigherCat.cellIndex N N) K}
    (z : ((Z ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex) : SSet.{0}).obj L)
    (ht : ((h.middleSlot Z).app L z : OffBoundary (HigherCat.cellIndex N N) K) = t)
    {y : Fin N → ℝ} {s : ExtSimplex L.unop.len} (hy : M.IsPoint z.1 y s) :
    slotAt (M.intervals z.1) s y = t.1 :=
  (h.slot_eq ⟨z.1, z.2.2⟩ hy).symm.trans (congrArg Subtype.val ht)

end IsCentredStep

end TangleGeneral.Higher

end
