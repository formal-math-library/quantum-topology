import Canon.Lemmas.Published5.AddCoordinate
import Canon.Lemmas.Published5.BurnsideEdge
import Canon.Published5.BoxStabilization
import Canon.Published5.Burnside.Suspension

/-!
# Tests for the suspension of spatial refinements

The new boxes as sets, and their relation to the stabilization of little boxes; the maps of the
suspension, which are the suspensions of the maps; refinements of all higher dimensions; the
suspension of a refinement of dimension zero; an example on the cube of dimension one.
-/

namespace Published5

namespace Burnside

namespace SuspensionSanity

open CategoryTheory BoxMap _root_.Burnside

universe v u₁ u

variable {C : Type u₁} [Category.{v} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}

/-- Property. The new box of an element is the product of the unit interval with its old box, as a
set of points of the space of one more dimension. -/
theorem mem_suspendBoxes_iff (B : LittleBoxes F k) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : (F.map (composePath p).toLoc).carrier)
    (r : ℝ) (q : Fin k → ℝ) :
    (Fin.cons r q : Fin (k + 1) → ℝ) ∈
        Set.Icc ((SpatialRefinement.suspendBoxes B p t).lower a)
          ((SpatialRefinement.suspendBoxes B p t).upper a) ↔
      r ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc ((B p t).lower a) ((B p t).upper a) := by
  refine (and_congr Fin.forall_fin_succ Fin.forall_fin_succ).trans ?_
  exact and_and_and_comm

/-- Property. The rotation of the coordinates that moves the first one to the last place sends the
new boxes to those of the stabilization of little boxes, where the interval is the last factor. -/
theorem suspendBoxes_rotate (B : LittleBoxes F k) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : (F.map (composePath p).toLoc).carrier) :
    (SpatialRefinement.suspendBoxes B p t).lower a ∘ finRotate (k + 1) =
        (boxStabilization k _ (B p t)).lower a ∧
      (SpatialRefinement.suspendBoxes B p t).upper a ∘ finRotate (k + 1) =
        (boxStabilization k _ (B p t)).upper a := by
  constructor <;> refine funext (Fin.forall_fin_succ'.2 ⟨fun j => ?_, ?_⟩) <;>
  simp [SpatialRefinement.suspendBoxes, intervalProd, Config.ofCoord, boxStabilization]

/-- Property. The little boxes of the suspension are the products of the interval with the little
boxes of the refinement. -/
theorem suspend_boxes (R : SpatialRefinement F k) :
    (SpatialRefinement.suspend R).boxes = SpatialRefinement.suspendBoxes R.boxes :=
  rfl

/-- Property (Proposition 5.22 (3)). The maps of the suspension are the suspensions of the maps of
the refinement: where a map sends the point `q` of the sphere of `a` to the point `q'` of the sphere
of `b`, its suspension sends `(r, q)` to `(r, q')`, for every `r` in the interval. -/
theorem suspend_map_of_map_eq_mk (R : SpatialRefinement F k) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) {a : (F.obj ⟨x⟩).carrier} {b : (F.obj ⟨y⟩).carrier}
    {q q' : Fin k → unitInterval} (h : R.diagram.map p (t, Wedge.mk a q) = Wedge.mk b q')
    (r : unitInterval) :
    (SpatialRefinement.suspend R).diagram.map p (t, Wedge.mk a (Fin.cons r q)) =
      Wedge.mk b (Fin.cons r q') :=
  (induced_intervalProd _ _ (R.boxes p t) r (Wedge.mk a q)).trans
    (congrArg (addCoord r) ((R.map_eq p t _).symm.trans h))

/-- Property (Proposition 5.22 (3)). Where a map of the refinement sends the point `q` of the sphere
of `a` to the base point, its suspension sends `(r, q)` to the base point, for every `r` in the
interval. -/
theorem suspend_map_of_map_eq_base (R : SpatialRefinement F k) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) {a : (F.obj ⟨x⟩).carrier} {q : Fin k → unitInterval}
    (h : R.diagram.map p (t, Wedge.mk a q) = Wedge.base) (r : unitInterval) :
    (SpatialRefinement.suspend R).diagram.map p (t, Wedge.mk a (Fin.cons r q)) = Wedge.base :=
  (induced_intervalProd _ _ (R.boxes p t) r (Wedge.mk a q)).trans
    (congrArg (addCoord r) ((R.map_eq p t _).symm.trans h))

/-- Property. A diagram with a spatial refinement of dimension `k` has spatial refinements of all
dimensions `m ≥ k`. -/
theorem nonempty_of_le {m : ℕ} (h : k ≤ m) (R : SpatialRefinement F k) :
    Nonempty (SpatialRefinement F m) := by
  induction h with
  | refl => exact ⟨R⟩
  | step _ ih => exact ih.map SpatialRefinement.suspend

/-- Degenerate case. The little boxes of the suspension of a refinement of dimension zero are whole
unit intervals. -/
theorem suspend_boxes_zero (R : SpatialRefinement F 0) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : (F.map (composePath p).toLoc).carrier) :
    ((SpatialRefinement.suspend R).boxes p t).lower a = 0 ∧
      ((SpatialRefinement.suspend R).boxes p t).upper a = 1 :=
  ⟨funext (Fin.forall_fin_one.2 rfl), funext (Fin.forall_fin_one.2 rfl)⟩

open BurnsideEdge

/-- Example. The functor of Example 4.32 of the source has four elements in its correspondence, and
a spatial refinement of dimension one in which the element `i` has the interval
`[2i/7, (2i+1)/7]`. The map of the suspension keeps the first coordinate of the points and stretches
the second one over this interval: it sends `(s, (2i+r)/7)` to `(s, r)`. -/
theorem exists_suspend_map_edge :
    ∃ R : SpatialRefinement (cubeArrowFunctor fourArrows) 1,
      ∀ (i : Fin 4) (q r s : unitInterval), (7 : ℝ) * q = 2 * i + r →
        (SpatialRefinement.suspend R).diagram.map edge.toPath
            (fun _ => 0, Wedge.mk (fourArrows.source i) ![s, q]) =
          Wedge.mk (fourArrows.target i) ![s, r] := by
  obtain ⟨R, hR⟩ := exists_boxes_eq fourArrows intervals
  refine ⟨R, fun i q r s h => ?_⟩
  have key : ∀ c d : unitInterval,
      (Fin.cons c (fun _ : Fin 1 => d) : Fin 2 → unitInterval) = ![c, d] :=
    fun c d => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [← key s q, ← key s r]
  exact suspend_map_of_map_eq_mk R edge.toPath _
    ((map_eq_induced fourArrows intervals R _ (hR _) _).trans (induced_intervals i h)) s

/-- Non-example. A refinement of positive dimension need not be a suspension: that functor has
refinements of dimension one, and none of them is the suspension of a refinement of dimension zero,
because two different elements of its correspondence have the same source. -/
theorem exists_ne_suspend :
    ∃ R : SpatialRefinement (cubeArrowFunctor fourArrows) 1, ∀ R₀ : SpatialRefinement _ 0,
      SpatialRefinement.suspend R₀ ≠ R := by
  obtain ⟨R, -⟩ := exists_boxes_eq fourArrows intervals
  refine ⟨R, fun R₀ _ => ?_⟩
  have h := (R₀.boxes edge.toPath fun _ => 0).injective_of_zero
  rw [cubeArrowFunctor_map] at h
  exact absurd (h (show fourArrows.source (1 : Fin 4) = fourArrows.source (2 : Fin 4) from rfl))
    (show (1 : Fin 4) ≠ 2 by decide)

end SuspensionSanity

end Burnside

end Published5
