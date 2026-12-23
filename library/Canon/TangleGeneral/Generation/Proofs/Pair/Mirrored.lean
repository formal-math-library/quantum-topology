import Canon.CobordismGeneral.Values.Proofs.Reverse.Index
import Canon.TangleGeneral.Generation.Proofs.Pair.Configuration
import Canon.TangleGeneral.Values.Proofs.Mirror.Extension

/-!
# The mirrored configuration of a cancelling pair

Read backwards in the second last direction the intervals of the configuration of a pair are
those of the mirrored configuration, and a graph placed over given intervals is, read backwards,
placed over the reflected ones. So the standard cubic read backwards is placed on the faces of the
mirrored configuration.

## Main definitions

* `TangleGeneral.Generation.mirrorGrid`: the intervals of the mirrored configuration.

## Main results

* `TangleGeneral.Generation.reflectFaces_cubeRegion`: its faces are the reflected ones.
* `TangleGeneral.Generation.isGraphPlaced_mirrorGrid`: **the cubic read backwards is placed.**
-/

open CategoryTheory Opposite Set HigherBord
open CobordismLow (MovingGrid)
open CobordismLow.Sites (pairProfile)
open CobordismGeneral.Generation (cubePairIndex cubeRegion cubeFaces lastFace pairCubeGrid)
open CobordismGeneral.Values (mirrorRegion revMap revMap_self revMap_of_ne revDirections)

noncomputable section

namespace TangleGeneral.Generation

variable {m l : ℕ} {K : Fin (m + 2) → SimplexCategory}

/-- The second last direction. -/
abbrev axisIndex (m : ℕ) : Fin (m + 2) :=
  (Fin.last m).castSucc

/-- An update in a successor is an update of the tail. -/
theorem update_succ {n : ℕ} {α : Fin (n + 1) → Type} (f : ∀ i, α i) (c : Fin n) (v : α c.succ) :
    (fun i : Fin n ↦ Function.update f c.succ v i.succ) =
      Function.update (β := fun i ↦ α i.succ) (fun i ↦ f i.succ) c v := by
  funext i
  rcases eq_or_ne i c with rfl | h
  · simp
  · simp [Function.update_of_ne h,
      Function.update_of_ne (fun h' ↦ h (Fin.succ_injective _ h') : i.succ ≠ c.succ)]

/-- The part in the last two directions of a face reflected in the second last one is the
reflected part. -/
theorem lastFace_reflectFace {p : Fin 2 → SimplexCategory} : ∀ (m : ℕ)
    (G : CobordismLow.Local.Face 1 (CobordismGeneral.Generation.prefixIndex m p)),
    lastFace m (Values.reflectFace (axisIndex m) G) = Values.reflectFace 0 (lastFace m G)
  | 0, _ => rfl
  | m + 1, G => by
    refine Eq.trans (congrArg (lastFace m) ?_) (lastFace_reflectFace m (fun i ↦ G.1 i.succ, G.2))
    refine Prod.ext ?_ rfl
    have e : axisIndex (m + 1) = (axisIndex m).succ := Fin.ext (by simp)
    change (fun i : Fin (m + 2) ↦ (Values.reflectFace (axisIndex (m + 1)) G).1 i.succ) = _
    rw [e]
    exact update_succ G.1 (axisIndex m) _

/-- **The reflected configuration is the mirrored one** over the cube. -/
theorem reflectFaces_cubeRegion (m : ℕ) :
    Values.reflectFaces (axisIndex m) (cubeRegion m) = cubeFaces m mirrorRegion :=
  SetLike.ext fun G ↦ by
    rw [← Values.reflectFaces_pairRegion, Values.mem_reflectFaces]
    change lastFace m (Values.reflectFace (axisIndex m) G) ∈ CobordismLow.Local.pairRegion ↔ _
    rw [lastFace_reflectFace]
    rfl

/-- The intervals of the configuration read backwards in the second last direction. -/
def mirrorGrid (m : ℕ) : MovingGrid PUnit.{1} fun i ↦ (cubePairIndex m i).len where
  lo i x := if i = axisIndex m then -(pairCubeGrid PUnit.{1} m).hi i x.rev
    else (pairCubeGrid PUnit.{1} m).lo i x
  hi i x := if i = axisIndex m then -(pairCubeGrid PUnit.{1} m).lo i x.rev
    else (pairCubeGrid PUnit.{1} m).hi i x
  lo_lt_hi i x s := by
    split_ifs
    · simpa using (pairCubeGrid PUnit.{1} m).lo_lt_hi i x.rev s
    · exact (pairCubeGrid PUnit.{1} m).lo_lt_hi i x s
  monotone_lo i s x y h := by
    dsimp only
    split_ifs
    · simpa using (pairCubeGrid PUnit.{1} m).monotone_hi i s (Fin.rev_le_rev.2 h)
    · exact (pairCubeGrid PUnit.{1} m).monotone_lo i s h
  monotone_hi i s x y h := by
    dsimp only
    split_ifs
    · simpa using (pairCubeGrid PUnit.{1} m).monotone_lo i s (Fin.rev_le_rev.2 h)
    · exact (pairCubeGrid PUnit.{1} m).monotone_hi i s h

/-- On a face the mirrored intervals are those of the reversed face, read backwards. -/
theorem mirrorGrid_faceIntervals (g : K ⟶ cubePairIndex m) (i : Fin (m + 2))
    (x : Fin ((K i).len + 1)) (s : ExtSimplex l) :
    ((faceIntervals (mirrorGrid m) g l i).a x s =
        if i = axisIndex m then -(pairIntervals (revMap (axisIndex m) g) l i).b x.rev s
        else (pairIntervals (revMap (axisIndex m) g) l i).a x s) ∧
      (faceIntervals (mirrorGrid m) g l i).b x s =
        if i = axisIndex m then -(pairIntervals (revMap (axisIndex m) g) l i).a x.rev s
        else (pairIntervals (revMap (axisIndex m) g) l i).b x s := by
  have hv : i = axisIndex m → (revMap (axisIndex m) g i).toOrderHom x.rev =
      ((g i).toOrderHom x).rev := by
    rintro rfl
    rw [revMap_self]
    exact congrArg (fun z ↦ Fin.rev ((g (axisIndex m)).toOrderHom z)) (Fin.rev_rev x)
  change (if i = axisIndex m then _ else _ : C(PUnit.{1}, ℝ)) PUnit.unit = _ ∧
    (if i = axisIndex m then _ else _ : C(PUnit.{1}, ℝ)) PUnit.unit = _
  split_ifs with h
  · constructor
    · change -(pairCubeGrid PUnit.{1} m).hi i ((g i).toOrderHom x).rev PUnit.unit =
        -(pairCubeGrid PUnit.{1} m).hi i ((revMap (axisIndex m) g i).toOrderHom x.rev) PUnit.unit
      rw [hv h]
    · change -(pairCubeGrid PUnit.{1} m).lo i ((g i).toOrderHom x).rev PUnit.unit =
        -(pairCubeGrid PUnit.{1} m).lo i ((revMap (axisIndex m) g i).toOrderHom x.rev) PUnit.unit
      rw [hv h]
  · constructor
    · change (pairCubeGrid PUnit.{1} m).lo i ((g i).toOrderHom x) PUnit.unit =
        (pairCubeGrid PUnit.{1} m).lo i ((revMap (axisIndex m) g i).toOrderHom x) PUnit.unit
      rw [revMap_of_ne _ g h]
    · change (pairCubeGrid PUnit.{1} m).hi i ((g i).toOrderHom x) PUnit.unit =
        (pairCubeGrid PUnit.{1} m).hi i ((revMap (axisIndex m) g i).toOrderHom x) PUnit.unit
      rw [revMap_of_ne _ g h]

/-- A point of the graph read backwards in the mirrored box is a point of the graph in the box. -/
theorem graphInBox_mirrorGrid (g : K ⟶ cubePairIndex m) (s : ExtSimplex l) {X h : ℝ}
    (hX : GraphInBox (faceIntervals (mirrorGrid m) g l) s X h) :
    GraphInBox (pairIntervals (revMap (axisIndex m) g) l) s (-X) h := by
  obtain ⟨h₀, hA, hH⟩ := hX
  refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
  · have hne : i ≠ axisIndex m := fun e ↦ by simp [e] at hi
    have := h₀ i hi
    rwa [(mirrorGrid_faceIntervals g i _ s).1, (mirrorGrid_faceIntervals g i _ s).2, if_neg hne,
      if_neg hne] at this
  · rw [(mirrorGrid_faceIntervals g _ _ s).1, (mirrorGrid_faceIntervals g _ _ s).2, if_pos rfl,
      if_pos rfl, Fin.rev_zero, Fin.rev_last] at hA
    exact ⟨by linarith [hA.2], by linarith [hA.1]⟩
  · have hne : Fin.last (m + 1) ≠ axisIndex m := (Fin.castSucc_lt_last _).ne'
    rwa [(mirrorGrid_faceIntervals g _ _ s).1, (mirrorGrid_faceIntervals g _ _ s).2, if_neg hne,
      if_neg hne] at hH

/-- **The cubic read backwards is placed on the mirrored configuration.** -/
theorem isGraphPlaced_mirrorGrid (g : K ⟶ cubePairIndex m)
    (hg : spannedFace g ∈ cubeFaces m mirrorRegion) :
    IsGraphPlaced (faceIntervals (mirrorGrid m) g l) fun q ↦ pairProfile 0 (-q.1) := by
  have hg' : spannedFace (revMap (axisIndex m) g) ∈ cubeRegion m := by
    rw [← reflectFaces_cubeRegion, Values.mem_reflectFaces] at hg
    exact (congrArg (· ∈ cubeRegion m) (Values.labelledFace_revOp_map (axisIndex m)
      (J := op K) g.op)).mpr hg
  have P := isGraphPlaced_pairIntervals (l := l) _ hg'
  refine ⟨fun i hi j s ↦ ?_, fun s X hX j ↦ ?_, fun s X hX hd j ↦ ?_⟩
  · have hne : i ≠ axisIndex m := fun e ↦ by simp [e] at hi
    rw [(mirrorGrid_faceIntervals g i j s).1, (mirrorGrid_faceIntervals g i j s).2, if_neg hne,
      if_neg hne]
    exact P.zero_notMem i hi j s
  · have h := P.abscissa_notMem s _ (graphInBox_mirrorGrid g s hX) j.rev
    rw [(mirrorGrid_faceIntervals g _ j s).1, (mirrorGrid_faceIntervals g _ j s).2, if_pos rfl,
      if_pos rfl]
    exact fun h' ↦ h ⟨by linarith [h'.2], by linarith [h'.1]⟩
  · have hne : Fin.last (m + 1) ≠ axisIndex m := (Fin.castSucc_lt_last _).ne'
    rw [deriv_comp_neg, neg_eq_zero] at hd
    rw [(mirrorGrid_faceIntervals g _ j s).1, (mirrorGrid_faceIntervals g _ j s).2, if_neg hne,
      if_neg hne]
    exact P.height_notMem s (-X) (graphInBox_mirrorGrid g s hX) hd j

end TangleGeneral.Generation
