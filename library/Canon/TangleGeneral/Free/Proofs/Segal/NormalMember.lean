import Canon.TangleGeneral.Free.Proofs.Segal.Basic
import Canon.TangleGeneral.Free.Proofs.Segal.TimeMoved
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalDeformation

/-!
# Normalising members with labels

In a direction with a marked interval the intervals of a family are normalised by changes of the
times, standardising the other directions and taking the marked interval to `[0, 1]`.  The members
with labels are moved along and narrowed.  This begins at the family and commutes with changes of
parameters and with selections keeping the marked interval and the other directions.

## Main definitions

* `TangleGeneral.Segal.normalMember v i t u`: the members at the stage `u` of normalising.
* `TangleGeneral.Segal.pathMember v i t u`: the members at the stage `u` normalised and narrowed.

## Main results

* `TangleGeneral.Segal.isMemberChange_normalMember`: normalising is a change of members.
* `TangleGeneral.Segal.pathMember_eq_self`: the path begins at the family.
* `TangleGeneral.Segal.pathMember_reindex`: the path commutes with selections and parameters.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Free (timeMoved inverseTime rateTurn changeMember turnLabel)
open TangleGeneral.Labels (labelModel regridLabels)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Segal

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' : Fin (k + n) → ℕ} {L L' : SimplexCategoryᵒᵖ}

/-- The intervals of a family of members, as a grid. -/
abbrev gridOf (v : ((labelModel π).level K).obj L) : IntervalGrid K L.unop.len :=
  CutModel.intervals v

variable (v : ((labelModel π).level K).obj L) (i : Fin (k + n)) (t : Fin (K i + 1))
  (u : C(Canon.TopologicalSimplex L.unop.len, unitInterval))

/-- The members at the stage `u` of normalising. -/
def normalMember : Canon.TopologicalSimplex L.unop.len → TangMember π K :=
  timeMoved (.normalize (gridOf v) i t u) ((gridOf v).normalize i t u) v.1

/-- The members at the stage `u` normalised and narrowed by as much. -/
def pathMember (s : Canon.TopologicalSimplex L.unop.len) : TangMember π K :=
  narrow (u s : ℝ) (normalMember v i t u s)

/-- Normalising is a change of members. -/
theorem isMemberChange_normalMember :
    Free.IsMemberChange v.1 (ParamGrid.ofIntervalGrid ((gridOf v).normalize i t u))
      (inverseTime (.normalize (gridOf v) i t u)) (rateTurn (.normalize (gridOf v) i t u)) := by
  have h := AmbientMove.mapsGrid_normalize (gridOf v) i t u
  refine Free.isMemberChange_timeMoved (Free.surjective_time_normalize _ i t u) v.2 _
    (fun s j y hy ↦ ?_) fun s j e y hy hj ↦ ⟨e, h.mem_Icc j e s y hy hj⟩
  rw [h.lo_zero, h.hi_last] at hy
  exact ⟨((AmbientMove.normalize _ i t u).strictMono_time j s).lt_iff_lt.1 hy.1,
    ((AmbientMove.normalize _ i t u).strictMono_time j s).lt_iff_lt.1 hy.2⟩

/-- Before normalising starts the members are unchanged. -/
theorem normalMember_eq_self {s : Canon.TopologicalSimplex L.unop.len} (hu : u s = 0) :
    normalMember v i t u s = v.1 s := by
  refine (Free.timeMoved_eq_regridLabels (Free.surjective_time_normalize (gridOf v) i t u)
    (AmbientMove.time_normalize_of_eq_zero _ i t u hu) _ v.1).trans ?_
  refine Eq.trans ?_ ((labelModel π).regrid_self v.2 s)
  have hlo : ∀ j e, ((gridOf v).normalize i t u j).lo e s = (v.1 s).base.lo j e ∧
      ((gridOf v).normalize i t u j).hi e s = (v.1 s).base.hi j e := fun j e ↦ by
    simp only [IntervalGrid.normalize]
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact ⟨IntervalFamily.normalTime_of_eq_zero _ t u hu _,
        IntervalFamily.normalTime_of_eq_zero _ t u hu _⟩
    · rw [Function.update_of_ne hj]
      constructor <;> simp [IntervalGrid.standardize, IntervalFamily.standardize,
        IntervalFamily.preLo, IntervalFamily.preHi, IntervalFamily.timeMap, CutModel.intervals,
        labelModel, hu]
  simp only [hlo]
  rfl

/-- The path begins at the family. -/
theorem pathMember_eq_self {s : Canon.TopologicalSimplex L.unop.len} (hu : u s = 0) :
    pathMember v i t u s = v.1 s := by
  rw [pathMember, normalMember_eq_self v i t u hu, hu]
  refine Eq.trans ?_ ((labelModel π).regrid_self v.2 s)
  simp [narrow, labelModel]

/-- Normalising ends at normal intervals. -/
theorem isNormalAt_normalMember {s : Canon.TopologicalSimplex L.unop.len} (hu : u s = 1) :
    IsNormalAt i t (normalMember v i t u s).base := by
  have h1 : IntervalFamily.normalize (gridOf v i) t u =
      (gridOf v).normalize i t u i := by rw [IntervalGrid.normalize, Function.update_self]
  obtain ⟨h₀, h₁⟩ := h1 ▸ (gridOf v i).normalize_of_eq_one t u hu
  refine ⟨fun j hj e ↦ ?_, h₀, h₁⟩
  change ((gridOf v).normalize i t u j).lo e s = _ ∧ ((gridOf v).normalize i t u j).hi e s = _
  rw [IntervalGrid.normalize, Function.update_of_ne hj]
  constructor <;> simp [IntervalGrid.standardize, IntervalFamily.standardize,
    IntervalFamily.preLo, IntervalFamily.preHi, IntervalFamily.timeMap, IntervalFamily.leftNode,
    IntervalFamily.rightNode, knotMap_knot ((gridOf v j).strictMono_node s), hu]

variable {v i t u}

/-- Normalising commutes with selections and changes of parameters. -/
theorem normalMember_reindex (g : ∀ j, Fin (K' j + 1) →o Fin (K j + 1)) (f : L'.unop ⟶ L.unop)
    {v' : ((labelModel π).level K').obj L'}
    (hv' : ∀ s, v'.1 s = (labelModel π).select g (v.1 (Canon.TopologicalSimplex.map f s)))
    {t' : Fin (K' i + 1)} (ht : g i t' = t)
    (hg : ∀ j, j ≠ i → K' j = K j ∧ ∀ y, (g j y : ℕ) = y)
    (s : Canon.TopologicalSimplex L'.unop.len) :
    normalMember v' i t' (u.comp (Canon.TopologicalSimplex.map f)) s =
      (labelModel π).select g (normalMember v i t u (Canon.TopologicalSimplex.map f s)) := by
  have hI : gridOf v' = (gridOf v).reindex g f := intervals_eq_reindex hv'
  set r := Canon.TopologicalSimplex.map f s
  set F := AmbientMove.normalize (gridOf v) i t u with hFdef
  set F' := AmbientMove.normalize (gridOf v') i t' (u.comp (Canon.TopologicalSimplex.map f))
    with hF'def
  set J := (gridOf v).normalize i t u with hJdef
  have hJ : (gridOf v').normalize i t' (u.comp (Canon.TopologicalSimplex.map f)) =
      J.reindex g f := by
    rw [hI, IntervalGrid.normalize_reindex i t _ u g f t' ht hg]
  have htime : ∀ j x, F'.time j (x, s) = F.time j (x, r) := fun j x ↦ by
    rw [hF'def, hI]
    exact AmbientMove.time_normalize_reindex i t _ u g f t' ht hg j x s
  have hF := Free.surjective_time_normalize (gridOf v) i t u
  have hF' := Free.surjective_time_normalize (gridOf v') i t'
    (u.comp (Canon.TopologicalSimplex.map f))
  have hinv : ∀ x, inverseTime F' (x, s) = inverseTime F (x, r) :=
    Free.inverseTime_eq_of_time_eq hF hF' htime
  have hrate : ∀ x, rateTurn F' (x, s) = rateTurn F (x, r) := fun x ↦ by
    unfold Free.rateTurn
    simp only [hinv, htime]
  unfold normalMember Free.timeMoved
  rw [← hJdef, ← hFdef, ← hF'def, hJ, hv' s]
  simp only [hinv, hrate]
  refine Free.changeMember_regridLabels _ _ _ _ _ _ _ _ _ (fun e he j ↦
    ⟨((J j).monotone_lo r (Fin.zero_le _)).trans_lt (he j).1,
      (he j).2.trans_le ((J j).monotone_hi r (Fin.le_last _))⟩) fun e he j ↦ ?_
  have h := AmbientMove.mapsGrid_normalize (gridOf v') i t'
    (u.comp (Canon.TopologicalSimplex.map f))
  have e₁ := h.lo_zero j s
  have e₂ := h.hi_last j s
  rw [hJ, htime, hI] at e₁ e₂
  constructor
  · refine (F.strictMono_time j r).lt_iff_lt.1 ?_
    rw [Free.time_inverseTime hF (e.2, r) j]
    exact e₁.symm.trans_lt (he j).1
  · refine (F.strictMono_time j r).lt_iff_lt.1 ?_
    rw [Free.time_inverseTime hF (e.2, r) j]
    exact (he j).2.trans_eq e₂

/-- Narrowing commutes with selections at members of families. -/
theorem narrow_select {P : Type} [TopologicalSpace P] {w : P → TangMember π K}
    (hw : IsTangFamily w) (g : ∀ j, Fin (K' j + 1) →o Fin (K j + 1)) {a : ℝ}
    (ha : a ∈ unitInterval) (s : P) :
    narrow a ((labelModel π).select g (w s)) = (labelModel π).select g (narrow a (w s)) := by
  obtain ⟨G, hG⟩ := hw.isMemberFamily
  have hlt : ∀ j e, (w s).base.lo j e < (w s).base.hi j e := by
    rw [← congrFun hG s]; exact fun j e ↦ G.grid.lo_lt_hi j e s
  have hlo : ∀ j, Monotone ((w s).base.lo j) := by
    rw [← congrFun hG s]; exact fun j ↦ G.grid.monotone_lo j s
  have hhi : ∀ j, Monotone ((w s).base.hi j) := by
    rw [← congrFun hG s]; exact fun j ↦ G.grid.monotone_hi j s
  refine Eq.trans ((labelModel π).regrid_regrid (w s) fun j ↦ ?_)
    ((labelModel π).regrid_regrid (w s) fun j ↦ ?_).symm
  · change (w s).base.lo j (g j 0) ≤
        (1 - a / 4) * (w s).base.lo j (g j 0) + a / 4 * (w s).base.hi j (g j 0) ∧
      (1 - a / 4) * (w s).base.hi j (g j (Fin.last _)) +
        a / 4 * (w s).base.lo j (g j (Fin.last _)) ≤ (w s).base.hi j (g j (Fin.last _))
    constructor <;> nlinarith [hlt j (g j 0), hlt j (g j (Fin.last _)), ha.1, ha.2]
  · constructor
    · exact add_le_add (mul_le_mul_of_nonneg_left (hlo j (Fin.zero_le _)) (by linarith [ha.2]))
        (mul_le_mul_of_nonneg_left (hhi j (Fin.zero_le _)) (by linarith [ha.1]))
    · exact add_le_add (mul_le_mul_of_nonneg_left (hhi j (Fin.le_last _)) (by linarith [ha.2]))
        (mul_le_mul_of_nonneg_left (hlo j (Fin.le_last _)) (by linarith [ha.1]))

/-- The path commutes with selections and changes of parameters. -/
theorem pathMember_reindex (g : ∀ j, Fin (K' j + 1) →o Fin (K j + 1)) (f : L'.unop ⟶ L.unop)
    {v' : ((labelModel π).level K').obj L'}
    (hv' : ∀ s, v'.1 s = (labelModel π).select g (v.1 (Canon.TopologicalSimplex.map f s)))
    {t' : Fin (K' i + 1)} (ht : g i t' = t)
    (hg : ∀ j, j ≠ i → K' j = K j ∧ ∀ y, (g j y : ℕ) = y)
    (hfam : IsTangFamily (normalMember v i t u))
    (s : Canon.TopologicalSimplex L'.unop.len) :
    pathMember v' i t' (u.comp (Canon.TopologicalSimplex.map f)) s =
      (labelModel π).select g (pathMember v i t u (Canon.TopologicalSimplex.map f s)) := by
  rw [pathMember, normalMember_reindex g f hv' ht hg]
  exact narrow_select hfam g (u _).2 _

end TangleGeneral.Segal
