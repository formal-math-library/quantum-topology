import Canon.Lemmas.HigherCat.CellBoundary
import Canon.TangleGeneral.Generation.Proofs.BirthPath.Naturality
import Canon.TangleGeneral.Generation.Proofs.Parameters
import Canon.TangleGeneral.Generation.Proofs.PathBoundary

/-!
# The cell of the birth paths

For parameters whose turns have smooth starts, the paths of births give a map of the cell times
the parameters times an edge into the curves with framed heights. It goes to the curves with
extrema alone exactly over the boundary of the cell and over the two ends of the edge: over the
start it is a minimum and a maximum in one cell, and over the boundary and the other end it has no
horizontal point.

## Main definitions

* `TangleGeneral.Generation.BirthPath.pathMap`: the map of the cell with parameters.

## Main results

* `TangleGeneral.Generation.BirthPath.mem_maximaCurves_iff`: where there are only extrema.
* `TangleGeneral.Generation.BirthPath.mem_regularCurves`: the boundary and the straight end.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation.BirthPath

variable {k : ℕ} {S : SSet.{0}}

/-- The starts of the turns of parameters are smooth. -/
def HasSmoothStarts (ι : S ⟶ signedTurnSet 0 k) : Prop :=
  ∀ (l : SimplexCategoryᵒᵖ) (z : S.obj l) (i : Fin k),
    ExtSimplex.IsSmooth fun s : ExtSimplex l.unop.len ↦
      ((Turn.start ((show C(ExtSimplex l.unop.len, Turn 0 k × Bool) from ι.app l z) s).1).1 :
        EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i.castSucc)

variable (ι : S ⟶ signedTurnSet 0 k) (hι : HasSmoothStarts ι)

/-- The data of a parameter and a simplex of the edge. -/
def pathData {l : SimplexCategoryᵒᵖ} (z : (S ⊗ Δ[1]).obj l) : Data k l.unop.len where
  turns := (show C(ExtSimplex l.unop.len, Turn 0 k × Bool) from ι.app l z.1)
  smooth_start := hι l z.1
  time := edgeTime l.unop (SSet.stdSimplex.objEquiv z.2)
  smooth_time := contDiff_edgeTime _ _
  time_mem _ := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The natural families of the paths of births. -/
def pathFamily : CellFamily k (S ⊗ Δ[1]) where
  member z := (pathData ι hι z).family
  member_map {l l'} f z := by
    refine Data.family_spatial (pathData ι hι z) _ f.unop.toOrderHom (fun s ↦ ?_) fun s ↦ ?_
    · exact congrArg (fun g : C(ExtSimplex l'.unop.len, Turn 0 k × Bool) ↦ g s)
        (NatTrans.naturality_apply ι f z.1)
    · exact edgeTime_comp f.unop _ s

/-- **The map of the cell times parameters times an edge by the paths of births.** -/
def pathMap : cellWith k (S ⊗ Δ[1]) ⟶ Marked k :=
  (pathFamily ι hι).cellMap

/-- The ends of the paths are the simplices over one vertex of the edge. -/
theorem mem_pathEnds_iff {l : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1]).obj l) :
    y ∈ (pathEnds S).obj l ↔
      ∃ e, ∀ j, SSet.stdSimplex.asOrderHom y.2 j = e := by
  induction l using Opposite.rec with
  | op n =>
    induction n using SimplexCategory.rec with
    | _ d =>
      refine ⟨?_, fun ⟨e, he⟩ ↦ ?_⟩
      · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
        exacts [⟨0, SSet.ι₀_app_snd_apply x⟩, ⟨1, SSet.ι₁_app_snd_apply x⟩]
      · fin_cases e
        · exact Or.inl ⟨y.1, Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j ↦
            (SSet.ι₀_app_snd_apply y.1 j).trans (he j).symm)⟩
        · exact Or.inr ⟨y.1, Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j ↦
            (SSet.ι₁_app_snd_apply y.1 j).trans (he j).symm)⟩

variable {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
  (z : ((cellWith k (S ⊗ Δ[1])).obj K).obj l)

/-- Over an end the time is constant. -/
theorem time_of_mem_pathEnds {y : (S ⊗ Δ[1]).obj l} (h : y ∈ (pathEnds S).obj l) :
    (∀ s : ExtSimplex l.unop.len, (pathData ι hι y).time s.1 = 0) ∨
      ∀ s : ExtSimplex l.unop.len, (pathData ι hι y).time s.1 = 1 := by
  obtain ⟨e, he⟩ := (mem_pathEnds_iff y).1 h
  have hc : SSet.stdSimplex.objEquiv y.2 = SimplexCategory.const l.unop ⦋1⦌ e :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext he))
  have ht : ∀ s : ExtSimplex l.unop.len, (pathData ι hι y).time s.1 = ((e : Fin 2) : ℕ) :=
    fun s ↦ by
    change edgeTime l.unop _ s.1 = _
    rw [hc, edgeTime_const]
  fin_cases e
  · exact Or.inl fun s ↦ (ht s).trans (by simp)
  · exact Or.inr fun s ↦ (ht s).trans (by simp)

/-- **The paths have only extrema exactly on the boundary and over the ends.** -/
theorem mem_maximaCurves_iff : (maximaCurves k).Mem (((pathMap ι hι).app K).app l z) ↔
    IsOnBoundary (HigherCat.cellIndex (k + 1) (k + 1)) z.1.down ∨ z.2 ∈ (pathEnds S).obj l := by
  rw [IsOnBoundary, HigherCat.mem_representableBoundaryPresheaf_iff]
  constructor
  · refine fun h ↦ Classical.byContradiction fun hn ↦ ?_
    rw [not_or, not_exists] at hn
    obtain ⟨hs, he⟩ := hn
    have he' : Function.Surjective (SSet.stdSimplex.asOrderHom z.2.2) := fun y ↦ by
      by_contra hy
      refine he ((mem_pathEnds_iff _).2 ⟨1 - y, fun j ↦ ?_⟩)
      have hj : SSet.stdSimplex.asOrderHom z.2.2 j ≠ y := fun h' ↦ hy ⟨j, h'⟩
      revert hj
      generalize SSet.stdSimplex.asOrderHom z.2.2 j = x
      fin_cases x <;> fin_cases y <;> simp
    obtain ⟨i, hi⟩ := he' 0
    obtain ⟨j, hj⟩ := he' 1
    obtain ⟨s, hs'⟩ := exists_edgeTime_eq_half hi hj
    exact (pathData ι hι z.2).not_hasPoints_extremum_reindex
      (fun i ↦ (z.1.down i).toOrderHom) (fun i ↦ not_not.1 (hs i)) hs' h
  · rintro (h | h)
    · exact minimaCurves_le_maximaCurves k _ (regularCurves_le_minimaCurves k _
        ((pathData ι hι z.2).hasPoints_noPoint_reindex _ h))
    · refine ((pathData ι hι z.2).hasPoints_extremum fun s ↦ ?_).reindex
        isLocalCondition_extremumPoint _
      rcases time_of_mem_pathEnds ι hι h with h' | h' <;> rw [h' s] <;> norm_num

/-- **On the boundary and over the straight end there is no horizontal point.** -/
theorem mem_regularCurves
    (h : IsOnBoundary (HigherCat.cellIndex (k + 1) (k + 1)) z.1.down ∨
      ∀ j, SSet.stdSimplex.asOrderHom z.2.2 j = 1) :
    (regularCurves k).Mem (((pathMap ι hι).app K).app l z) := by
  rcases h with h | h
  · rw [IsOnBoundary, HigherCat.mem_representableBoundaryPresheaf_iff] at h
    exact (pathData ι hι z.2).hasPoints_noPoint_reindex _ h
  · refine ((pathData ι hι z.2).hasPoints_noPoint fun s ↦ ?_).reindex isLocalCondition_noPoint _
    have hc : SSet.stdSimplex.objEquiv z.2.2 = SimplexCategory.const l.unop ⦋1⦌ 1 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
    change 1 / 2 < edgeTime l.unop _ s.1
    rw [hc, edgeTime_const]
    norm_num

end TangleGeneral.Generation.BirthPath
