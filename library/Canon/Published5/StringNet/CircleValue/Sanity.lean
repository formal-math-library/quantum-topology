import Canon.Published5.StringNet.CircleValue
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests for boundary values on the circle

* A boundary value lists its points in the order of their angles (`exists_two_points`).
* It is determined by the points with their objects (`eq_of_mem_iff`).
* Different points of the list are different on the circle (`eq_of_coe_eq`).
* Every finite set of points with an object at each occurs (`exists_circleValue`).
-/

namespace Published5.StringNet.CircleValueSanity

universe u

open Set

variable {C : Type u}

/-- A boundary value with two points, in the order of their angles. -/
theorem exists_two_points (X Y : C) :
    ∃ V : CircleValue C, V.points = [(0, X), (1 / 2, Y)] :=
  ⟨⟨_, by simp, by norm_num⟩, rfl⟩

/-- The list of a boundary value is determined by its members. -/
theorem eq_of_mem_iff {V W : CircleValue C} (h : ∀ x, x ∈ V.points ↔ x ∈ W.points) : V = W := by
  have key : ∀ U : CircleValue C, U.points.Nodup := fun U =>
    U.pairwise.imp fun h e => absurd (congrArg Prod.fst e) h.ne
  refine CircleValue.ext (((List.perm_ext_iff_of_nodup (key V) (key W)).2 h).eq_of_pairwise
    (fun x y _ _ h1 h2 => (lt_asymm h1 h2).elim) V.pairwise W.pairwise)

/-- The points of a boundary value are different points of the circle. -/
theorem eq_of_coe_eq (V : CircleValue C) {x y : ℝ × C} (hx : x ∈ V.points) (hy : y ∈ V.points)
    (h : (x.1 : AddCircle (1 : ℝ)) = y.1) : x = y := by
  by_contra hxy
  have key : V.points.Pairwise fun x y => x.1 ≠ y.1 := V.pairwise.imp fun h => h.ne
  have : Std.Symm fun x y : ℝ × C => x.1 ≠ y.1 := ⟨fun _ _ h => Ne.symm h⟩
  refine key.forall hx hy hxy ?_
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using V.mem x hx)
    (by simpa using V.mem y hy)).1 h

/-- Every finite set of points of the circle with an object at each of them is a boundary value. -/
theorem exists_circleValue (B : Finset (AddCircle (1 : ℝ))) (f : AddCircle (1 : ℝ) → C) :
    ∃ V : CircleValue C, ∀ x X, (∃ t : ℝ, (t, X) ∈ V.points ∧ (t : AddCircle (1 : ℝ)) = x) ↔
      x ∈ B ∧ X = f x := by
  classical
  have hI : ∀ x : AddCircle (1 : ℝ), (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) ∈ Ico (0 : ℝ) 1 :=
    fun x => by simpa using (AddCircle.equivIco (1 : ℝ) 0 x).2
  have hc : ∀ x : AddCircle (1 : ℝ),
      ((AddCircle.equivIco (1 : ℝ) 0 x : ℝ) : AddCircle (1 : ℝ)) = x :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply
  let P := (B.image fun x => (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)).sort
  have hP : ∀ t, t ∈ P ↔ ∃ x ∈ B, (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) = t := by simp [P]
  refine ⟨⟨P.map fun t => (t, f t), List.pairwise_map.2 (Finset.sortedLT_sort _).pairwise,
    List.forall_mem_map.2 fun t ht => ?_⟩, fun x X => ?_⟩
  · obtain ⟨x, -, rfl⟩ := (hP t).1 ht
    exact hI x
  · constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, hs, e⟩ := List.mem_map.1 ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨x, hx, rfl⟩ := (hP s).1 hs
      rw [hc]
      exact ⟨hx, rfl⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨_, List.mem_map.2 ⟨_, (hP _).2 ⟨x, hx, rfl⟩, by rw [hc]⟩, hc x⟩

end Published5.StringNet.CircleValueSanity
