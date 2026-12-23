/-
Tests for spiders.
-/
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Published2.EulerStructure.SpiderBasic
import Mathlib.Analysis.Convex.PathConnected

/-!
# Tests for spiders

* A spider exists exactly when some point can be joined to a point of each set of the family.
* A non-empty CW complex has a spider with feet in its open cells exactly when it is path connected.
* In a vector space there is a spider with given body, given feet and straight legs.
* On the circle, the legs of a spider are not determined by its body and its feet.
-/

namespace Published2.EulerStructure.SpiderBasicSanity

open Topology

/-- A spider exists exactly when some point can be joined to a point of each set of the family. -/
theorem nonempty_iff {ι E : Type*} [TopologicalSpace E] (C : ι → Set E) :
    Nonempty (Spider C) ↔ ∃ x : E, ∀ c, ∃ y ∈ C c, Joined x y := by
  constructor
  · rintro ⟨s⟩
    exact ⟨s.body, fun c => ⟨s.foot c, (s.foot c).2, ⟨s.leg c⟩⟩⟩
  · rintro ⟨x, h⟩
    choose y hy hxy using h
    exact ⟨⟨x, fun c => ⟨y c, hy c⟩, fun c => (hxy c).some⟩⟩

/-- A non-empty CW complex `X` has a spider with feet in its open cells exactly when it is path
connected. -/
theorem nonempty_openCell_iff {X : Type*} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
    [Nonempty X] :
    Nonempty (Spider fun c : Σ n, RelCWComplex.cell (Set.univ : Set X) n =>
      RelCWComplex.openCell c.1 c.2) ↔ PathConnectedSpace X := by
  rw [nonempty_iff]
  constructor
  · rintro ⟨a, ha⟩
    have h (x : X) : Joined a x := by
      have hx : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set X) n),
          RelCWComplex.openCell n j := by
        rw [CWComplex.iUnion_openCell_eq_complex]
        exact Set.mem_univ x
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hn
      have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) n j
      have hc := isPathConnected_iff_pathConnectedSpace.2
        (inferInstance : PathConnectedSpace (RelCWComplex.openCell (C := (Set.univ : Set X)) n j))
      obtain ⟨y, hy, hay⟩ := ha ⟨n, j⟩
      exact hay.trans (hc.joinedIn _ hy _ hj).joined
    exact ⟨inferInstance, fun x y => (h x).symm.trans (h y)⟩
  · intro h
    exact ⟨Classical.arbitrary X, fun c => ⟨RelCWComplex.map c.1 c.2 0,
      ⟨0, Metric.mem_ball_self one_pos, rfl⟩, PathConnectedSpace.joined _ _⟩⟩

/-- In a vector space there is a spider with given body, given feet and straight legs. -/
theorem exists_straight {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ι → Set E)
    (x : E) (y : ∀ c, C c) :
    ∃ s : Spider C, s.body = x ∧ s.foot = y ∧
      ∀ c t, s.leg c t = AffineMap.lineMap x (y c : E) (t : ℝ) :=
  ⟨⟨x, y, fun c => ⟨⟨fun t => AffineMap.lineMap x (y c : E) (t : ℝ), by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop⟩, by simp, by simp⟩⟩, rfl, rfl, fun _ _ => rfl⟩

/-- On the circle, the legs of a spider are not determined by its body and its feet: a leg may be a
loop that runs once around the circle. -/
theorem exists_ne_circle :
    ∃ s s' : Spider fun _ : Unit => ({0} : Set UnitAddCircle),
      s.body = s'.body ∧ s.foot = s'.foot ∧ s ≠ s' := by
  let l : Path (0 : UnitAddCircle) 0 :=
    { toFun := fun t => ((t : ℝ) : UnitAddCircle)
      continuous_toFun := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
      source' := by simp
      target' := by simp }
  refine ⟨⟨0, fun _ => ⟨0, rfl⟩, fun _ => Path.refl 0⟩, ⟨0, fun _ => ⟨0, rfl⟩, fun _ => l⟩,
    rfl, rfl, fun h => ?_⟩
  have h' := congrArg (fun s => s.leg () ⟨2⁻¹, by norm_num, by norm_num⟩) h
  exact UnitAddCircle.half_ne_zero h'.symm

end Published2.EulerStructure.SpiderBasicSanity
