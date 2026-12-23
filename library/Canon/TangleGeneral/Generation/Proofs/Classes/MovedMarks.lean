import Canon.TangleGeneral.Generation.Proofs.Boxmove
import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration
import Canon.TangleGeneral.Generation.Proofs.Classes.Moved

/-!
# Moves of marked families of curves

A move of the box coordinates carries a marked family of curves along, the mark of a point
multiplied by the factors of the move there.  The conditions on horizontal points of the
filtration are kept.

## Main definitions

* `TangleGeneral.Generation.BoxMove.moveMarked`: the moved marked family.
* `TangleGeneral.Generation.IsMovedCondition`: the conditions that moves keep.

## Main results

* `TangleGeneral.Generation.BoxMove.hasPoints_moveMarked`: moves keep the classes.
-/

open HigherBord HigherTangle
open TangleGeneral.Labels (points)

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {kk kk' : Fin (k + 1) → ℕ}

namespace BoxMove

/-- A marked family of curves moved along the box coordinates, the marks multiplied by the
factors of the move. -/
def moveMarked (φ : BoxMove (k + 1) l) (σ : MarkedSimplex kk l) : MarkedSimplex kk l where
  toTangSimplex := φ.moveTangles σ.toTangSimplex
  mark :=
    ⟨fun q i => deriv (φ.toFun i q.1.2) (q.1.1 (Sum.inr i)) *
      σ.mark ⟨(φ.mapV q.1.2 q.1.1, q.1.2), q.2⟩ i, by
      have hv : Continuous fun q : points (φ.moveTangles σ.toTangSimplex).M => q.1 :=
        continuous_subtype_val
      refine continuous_pi fun i => Continuous.mul ((φ.continuous_deriv i).comp (hv.snd.prodMk
        (((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).comp hv.fst))) ?_
      exact (continuous_apply i).comp (σ.mark.continuous.comp
        (((φ.continuous_mapV hv.snd hv.fst).prodMk hv.snd).subtype_mk _))⟩

/-- The mark at a point of a moved family. -/
theorem markAt_moveMarked (φ : BoxMove (k + 1) l) (σ : MarkedSimplex kk l)
    {x : Total 0 (k + 1) l} (hx : φ.pullback x ∈ σ.M) :
    (φ.moveMarked σ).markAt (x := x) hx = φ.factor x * σ.markAt hx := by
  refine funext fun i => congrArg (fun w : Fin (k + 1) → ℝ => φ.factor x i * w i) ?_
  refine congrArg σ.mark (Subtype.ext (Prod.ext ?_ rfl))
  ext j
  rcases j with j | j
  · exact j.elim0
  · rfl

/-- Moves commute with pulling back. -/
theorem moveMarked_spatial (φ : BoxMove (k + 1) l) (f : Fin (m + 1) → Fin (l + 1))
    (σ : MarkedSimplex kk l) :
    (φ.moveMarked σ).spatial f = (φ.spatial f).moveMarked (σ.spatial f) :=
  MarkedSimplex.ext_mark (φ.moveTangles_spatial f σ.toTangSimplex) fun _ _ _ => rfl

/-- Moves commute with selecting intervals. -/
theorem moveMarked_reindex (φ : BoxMove (k + 1) l)
    (g : ∀ i : Fin (k + 1), Fin (kk' i + 1) →o Fin (kk i + 1)) (σ : MarkedSimplex kk l) :
    (φ.moveMarked σ).reindex g = φ.moveMarked (σ.reindex g) :=
  MarkedSimplex.ext_mark (φ.moveTangles_reindex g σ.toTangSimplex) fun _ _ _ => rfl

/-- A move that changes no coordinate changes no marked family. -/
theorem moveMarked_of_forall_eq (φ : BoxMove (k + 1) l) (h : ∀ i s t, φ.toFun i s t = t)
    (σ : MarkedSimplex kk l) : φ.moveMarked σ = σ := by
  refine MarkedSimplex.ext_mark (φ.moveTangles_of_forall_eq h _) fun q hq hq' => funext fun i => ?_
  have h1 : deriv (φ.toFun i q.2) (q.1 (Sum.inr i)) = 1 := by
    rw [show φ.toFun i q.2 = fun t => t from funext (h i q.2)]
    simp
  have h2 : φ.mapV q.2 q.1 = q.1 := by
    ext j
    rcases j with j | j
    · rfl
    · exact h j _ _
  change deriv (φ.toFun i q.2) (q.1 (Sum.inr i)) * σ.mark ⟨(φ.mapV q.2 q.1, q.2), _⟩ i = _
  rw [h1, one_mul]
  refine congrFun (congrArg σ.mark (Subtype.ext ?_)) i
  exact Prod.ext h2 rfl

end BoxMove

/-- A condition on horizontal points that moves keep. -/
def IsMovedCondition (P : PointCondition k) : Prop :=
  ∀ {l : ℕ} {kk : Fin (k + 1) → ℕ} (σ : PBordSimplex 0 1 (k + 1) kk l) (φ : BoxMove (k + 1) l)
    (x : Total 0 (k + 1) l) (w : Fin (k + 1) → ℝ), φ.pullback x ∈ σ.M →
      P σ.M (φ.pullback x) w → P (φ.pullback ⁻¹' σ.M) x (φ.factor x * w)

/-- The condition that no point is horizontal is kept by moves. -/
theorem isMovedCondition_noPoint : IsMovedCondition (noPoint (k := k)) :=
  fun _ _ _ _ _ h => h

/-- The condition of the extrema is kept by moves. -/
theorem isMovedCondition_extremumPoint : IsMovedCondition (extremumPoint (k := k)) :=
  fun σ φ _ w hx h => h.imp (φ.isMinimum_pullback_iff σ hx).2 (φ.isMaximum_pullback_iff σ hx w).2

/-- A move keeps the classes of marked families. -/
theorem BoxMove.hasPoints_moveMarked {P : PointCondition k} (hP : IsMovedCondition P)
    (φ : BoxMove (k + 1) l) {σ : MarkedSimplex kk l} (h : σ.HasPoints P) :
    (φ.moveMarked σ).HasPoints P := fun x hx hh => by
  rw [φ.markAt_moveMarked σ hx]
  exact hP σ.toPBordSimplex φ x _ hx
    (h _ hx ((φ.isHorizontal_pullback_iff σ.toPBordSimplex hx).1 hh))

end TangleGeneral.Generation
