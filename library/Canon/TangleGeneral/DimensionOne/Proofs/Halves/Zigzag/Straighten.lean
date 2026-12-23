import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Shape
import Canon.TangleGeneral.Generation.Proofs.Exports.PathParameters

/-!
# Straightening the zigzag on the boundary of a birth

With the straightening the time along a second edge the stages are, in the moving intervals of the
cell, curves with only extrema over the boundary of the cell times the edge relative to its ends.
At the start of the second edge this is the zigzag on the shape, pulled back to the boundary.

## Main definitions

* `TangleGeneral.DimensionOne.straightFamily`: the natural families of the straightening.
* `TangleGeneral.DimensionOne.straightening`: the homotopy of maps of the boundary.

## Main results

* `TangleGeneral.DimensionOne.straightening_start`: it starts at the zigzag.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle HigherCat
open SSet.stdSimplex (asOrderHom)
open TangleGeneral.Generation
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

namespace StageData

variable {l : ℕ} (D D' : StageData k l) {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- Data which agree on the simplex give the same marked curves. -/
theorem marked_eq (hI : (D.curve I).IsPlaced) (hI' : (D'.curve I).IsPlaced)
    (hB : ∀ s, D'.turns s = D.turns s) (hT : ∀ s : ExtSimplex l, D'.time s.1 = D.time s.1)
    (hW : ∀ s : ExtSimplex l, D'.straight s.1 = D.straight s.1) :
    D'.marked hI' = D.marked hI := by
  have e : (fun i ↦ (I i).spatial id) = I := funext fun i ↦ IntSimplex.spatial_id _
  refine (D'.marked_congr e.symm hI' (e.symm ▸ hI')).trans
    ((D.marked_spatial D' id hI (e.symm ▸ hI') (fun s ↦ ?_) (fun s ↦ ?_) fun s ↦ ?_).trans
      (MarkedSimplex.spatial_id _))
  · rw [ExtSimplex.map_id]
    exact hB s
  · rw [ExtSimplex.map_id]
    exact hT s
  · rw [ExtSimplex.map_id]
    exact hW s

/-- The moving intervals commute with maps of vertices. -/
theorem intervals_spatial {m : ℕ} (E : StageData k m) (f : Fin (m + 1) → Fin (l + 1))
    (hW : ∀ s : ExtSimplex m, E.straight s.1 = D.straight (ExtSimplex.map f s).1) :
    (fun i ↦ (D.intervals i).spatial f) = E.intervals := by
  funext i
  refine IntSimplex.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
  · rw [(E.intervals_ends i j s).1, show E.blend s.1 = D.blend (ExtSimplex.map f s).1 by
      rw [blend, blend, hW]]
    exact (D.intervals_ends i j (ExtSimplex.map f s)).1
  · rw [(E.intervals_ends i j s).2, show E.blend s.1 = D.blend (ExtSimplex.map f s).1 by
      rw [blend, blend, hW]]
    exact (D.intervals_ends i j (ExtSimplex.map f s)).2

/-- Without straightening the moving intervals are those of the long cell, doubled in time. -/
theorem intervals_of_straight_eq_zero (hW : ∀ s : ExtSimplex l, D.straight s.1 = 0) :
    D.intervals = fun i ↦ (longIntervals k l i).reindex (doubleTime k i).toOrderHom := by
  have hb : ∀ s : ExtSimplex l, D.blend s.1 = 0 := fun s ↦ by
    rw [blend, hW, Real.smoothTransition.zero_of_nonpos (by norm_num)]
  funext i
  refine IntSimplex.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
  · rw [(D.intervals_ends i j s).1, hb, sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · rw [(D.intervals_ends i j s).2, hb, sub_zero, one_mul, zero_mul, add_zero]
    rfl

/-- Straightened, the moving intervals are those of the paths of births. -/
theorem intervals_of_straight_eq_one (hW : ∀ s : ExtSimplex l, D.straight s.1 = 1) :
    D.intervals = BirthPath.intervals k l := by
  have hb : ∀ s : ExtSimplex l, D.blend s.1 = 1 := fun s ↦ by
    rw [blend, hW, Real.smoothTransition.one_of_one_le (by norm_num)]
  funext i
  refine IntSimplex.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
  · rw [(D.intervals_ends i j s).1, hb, sub_self, zero_mul, zero_add, one_mul]
    rfl
  · rw [(D.intervals_ends i j s).2, hb, sub_self, zero_mul, zero_add, one_mul]
    rfl

end StageData

variable {S : SSet.{0}} (ι : S ⟶ signedTurnSet 0 k) (hι : BirthPath.HasSmoothStarts ι)

/-- The stages with the times along two edges as time and straightening. -/
def straightData {L : SimplexCategoryᵒᵖ} (z : ((S ⊗ Δ[1]) ⊗ Δ[1]).obj L) :
    StageData k L.unop.len where
  toData := BirthPath.pathData ι hι z.1
  straight := edgeTime L.unop (SSet.stdSimplex.objEquiv z.2)
  smooth_straight := contDiff_edgeTime _ _

/-- **The families of the straightening.** -/
def straightFamily : CellFamily k ((S ⊗ Δ[1]) ⊗ Δ[1]) where
  member z := (straightData ι hι z).marked (straightData ι hι z).isPlaced_intervals
  member_map {L L'} f z := by
    have hW : ∀ s : ExtSimplex L'.unop.len,
        (straightData ι hι (((S ⊗ Δ[1]) ⊗ Δ[1]).map f z)).straight s.1 =
          (straightData ι hι z).straight (ExtSimplex.map f.unop.toOrderHom s).1 :=
      fun s ↦ edgeTime_comp f.unop _ s
    have e := (straightData ι hι z).intervals_spatial
      (straightData ι hι (((S ⊗ Δ[1]) ⊗ Δ[1]).map f z)) f.unop.toOrderHom hW
    refine Eq.trans ?_ ((straightData ι hι z).marked_spatial
      (straightData ι hι (((S ⊗ Δ[1]) ⊗ Δ[1]).map f z)) f.unop.toOrderHom
      (straightData ι hι z).isPlaced_intervals (by rw [e]; exact StageData.isPlaced_intervals _)
      (fun s ↦ congrArg (fun b : C(ExtSimplex L'.unop.len, Turn 0 k × Bool) ↦ b s)
        (NatTrans.naturality_apply ι f z.1.1))
      (fun s ↦ edgeTime_comp f.unop _ s) hW)
    exact StageData.marked_congr _ e.symm _ _

variable {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {g : K.unop ⟶ cellIndex (k + 1) (k + 1)} {w : (Δ[1] : SSet.{0}).obj L}

/-- **On the boundary relative to the ends the straightening has only extrema.** -/
theorem mem_maximaCurves_straightFamily
    (hz : (relBoundary (cellIndex (k + 1) (k + 1)) (SSet.boundary 1)).Mem (K := K) (l := L)
      (ULift.up g, w)) (u : S.obj L) (v : (Δ[1] : SSet.{0}).obj L) :
    (maximaCurves k).Mem
      (((straightFamily ι hι).cellMap.app K).app L (ULift.up g, ((u, w), v))) := by
  let D := straightData ι hι ((u, w), v)
  rcases hz with h | h
  · rw [IsOnBoundary, mem_representableBoundaryPresheaf_iff] at h
    obtain ⟨i, hi⟩ := h
    have hc : (g i).toOrderHom 0 = (g i).toOrderHom (Fin.last _) := by
      refine Fin.ext (by_contra fun hne ↦ hi fun y ↦ ?_)
      have h₁ := ((g i).toOrderHom 0).isLt
      have h₂ := ((g i).toOrderHom (Fin.last _)).isLt
      have h₃ := y.isLt
      have h₄ : ((g i).toOrderHom 0 : ℕ) ≤ (g i).toOrderHom (Fin.last _) :=
        (g i).toOrderHom.monotone (Fin.zero_le _)
      have h₅ : (cellIndex (k + 1) (k + 1) i).len = 1 := cellLengths_eq i
      rcases (show (y : ℕ) = (g i).toOrderHom 0 ∨ (y : ℕ) = (g i).toOrderHom (Fin.last _) by
        omega) with h | h
      exacts [⟨_, Fin.ext h.symm⟩, ⟨_, Fin.ext h.symm⟩]
    have hI : (D.curve fun i ↦ (D.intervals i).reindex (g i).toOrderHom).IsPlaced :=
      OpenCurve.IsPlaced.reindex (D.curve D.intervals) _ D.isPlaced_intervals
    show ((D.marked D.isPlaced_intervals).reindex fun i ↦ (g i).toOrderHom).HasPoints extremumPoint
    rw [D.marked_reindex _ _ hI]
    intro x hx hh
    refine (hasPoints_noPoint_of_single hI _ rfl ⟨i, fun s ↦ le_of_eq ?_⟩ x hx hh).elim
    show (D.intervals i).b ((g i).toOrderHom (Fin.last _)) s =
      (D.intervals i).b ((g i).toOrderHom 0) s
    rw [hc]
  · refine MarkedSimplex.HasPoints.reindex ?_ isLocalCondition_extremumPoint _
    have hw := (BirthPath.mem_pathEnds_iff (S := S) (u, w)).1
      ((mem_pathEnds_iff_mem_boundary (u, w)).2 h)
    obtain ⟨e, he⟩ := hw
    have ht : ∀ s : ExtSimplex L.unop.len, D.time s.1 = (e : ℕ) := fun s ↦
      time_shapeData ι hι u he s
    fin_cases e
    · exact D.hasPoints_extremum _ fun s ↦ (ht s).trans (by simp)
    · exact fun x hx hh ↦ (D.hasPoints_noPoint _ (fun s ↦ (ht s).trans (by simp)) x hx hh).elim

/-- The boundary of a birth times parameters times an edge, in the cell with the parameters and
both edges. -/
def straightDomain (k : ℕ) (S : SSet.{0}) :
    ((relBoundary (cellIndex (k + 1) (k + 1)) (SSet.boundary 1)).toDiagram ⋙ tensorRight S) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ cellWith k ((S ⊗ Δ[1]) ⊗ Δ[1]) where
  app _ :=
    { app := fun _ ↦ TypeCat.ofHom fun z ↦ (z.1.1.1.1, ((z.1.2, z.1.1.1.2), z.2))
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- **The straightening**, a homotopy of maps of the boundary into the curves with extrema. -/
def straightening :
    ((relBoundary (cellIndex (k + 1) (k + 1)) (SSet.boundary 1)).toDiagram ⋙ tensorRight S) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ (maximaCurves k).toDiagram :=
  Sub.lift (straightDomain k S ≫ (straightFamily ι hι).cellMap) _ fun z ↦
    mem_maximaCurves_straightFamily ι hι (g := ULift.down z.1.1.1.1) (w := z.1.1.1.2) z.1.1.2
      z.1.2 z.2

/-- **The straightening starts at the zigzag** on the shape. -/
theorem straightening_start (j : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ (straightening ι hι).app j =
      (Functor.whiskerRight (boundaryToShape k) (tensorRight S) ≫ zigzagShape ι hι).app j := by
  ext L y
  refine Subtype.ext ?_
  let g : j.unop ⟶ cellIndex (k + 1) (k + 1) := ULift.down y.1.1.1
  let z : ((S ⊗ Δ[1]) ⊗ Δ[1]).obj L :=
    ((y.2, y.1.1.2), (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 0)))
  have hv : (SSet.ι₀.app L y : (_ ⊗ Δ[1] : SSet.{0}).obj L) = (y, z.2) :=
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ by
      induction L using Opposite.rec with
      | op n =>
        induction n using SimplexCategory.rec with
        | _ d => exact SSet.ι₀_app_snd_apply y i)
  change ((straightDomain k S ≫ (straightFamily ι hι).cellMap).app j).app L
    (SSet.ι₀.app L y) = _
  rw [hv]
  let D := straightData ι hι z
  have hW : ∀ s : ExtSimplex L.unop.len, D.straight s.1 = 0 := fun s ↦ by
    show edgeTime L.unop _ s.1 = 0
    simp [z, edgeTime_const]
  have hmem := mem_birthShape_doubleTimeMap y.1.2
  have hI := isPlaced_shapeData ι hι (g := g ≫ doubleTime k) (w := y.1.1.2) hmem y.2
  have e := D.intervals_of_straight_eq_zero hW
  have hI' : (D.curve fun i ↦ ((longIntervals k L.unop.len i).reindex
      (doubleTime k i).toOrderHom).reindex (g i).toOrderHom).IsPlaced := by
    have := OpenCurve.IsPlaced.reindex (D.curve D.intervals) (fun i ↦ (g i).toOrderHom)
      D.isPlaced_intervals
    exact (congrArg (fun J : ∀ i, IntSimplex (cellLengths k i) L.unop.len ↦
      (D.curve fun i ↦ (J i).reindex (g i).toOrderHom).IsPlaced) e).mp this
  show (D.marked D.isPlaced_intervals).reindex (fun i ↦ (g i).toOrderHom) =
    (shapeData ι hι (y.2, y.1.1.2)).marked hI
  exact ((D.marked_reindex _ _ (OpenCurve.IsPlaced.reindex (D.curve D.intervals) _
    D.isPlaced_intervals)).trans (D.marked_congr (congrArg (fun J : ∀ i,
      IntSimplex (cellLengths k i) L.unop.len ↦ fun i ↦ (J i).reindex (g i).toOrderHom) e)
        _ hI')).trans (StageData.marked_eq _ D hI hI' (fun _ ↦ rfl) (fun _ ↦ rfl) hW)

end TangleGeneral.DimensionOne
