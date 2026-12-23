/-
Tests for the suspension of a spatial refinement.
-/
import Canon.Published3.Burnside.RefinementSuspension
import Canon.Published3.HomotopyCoherent.DiagramMap
import Canon.Published3.HomotopyCoherent.SuspensionDiagram

/-!
# Tests for the suspension of a spatial refinement

* The coordinates of the stabilised boxes, and the boxes of the suspension of a refinement.
* The diagram of the suspension of a refinement is the suspension of its diagram.
* The homeomorphism of the realisations on points, and the stable homotopy type.
-/

namespace Published3.BurnsideFunctor.Sanity

universe v₁ u₁ u

open CategoryTheory Burnside BoxMap HomotopyCoherentDiagram

/-- The coordinates of the product of a box with the unit interval. -/
theorem stabilize_corners {A X : Type*} {k : ℕ} {s : A → X} (e : Config k s) (a : A) :
    (∀ j : Fin k, (stabilize e).lower a j.castSucc = e.lower a j ∧
      (stabilize e).upper a j.castSucc = e.upper a j) ∧
      (stabilize e).lower a (Fin.last k) = 0 ∧ (stabilize e).upper a (Fin.last k) = 1 :=
  ⟨fun j => ⟨e.suspend_lower_castSucc a j, e.suspend_upper_castSucc a j⟩,
    e.suspend_lower_last a, e.suspend_upper_last a⟩

/-- The stabilisation embeds the space of little boxes of dimension `k` in that of dimension
`k + 1`. -/
theorem stabilize_injective {A X : Type*} {k : ℕ} {s : A → X} :
    Continuous (stabilize : Config k s → Config (k + 1) s) ∧
      Function.Injective (stabilize : Config k s → Config (k + 1) s) := by
  refine ⟨Config.continuous_suspend, fun e e' h => ?_⟩
  refine Config.ext' (funext fun a => funext fun j => ?_) (funext fun a => funext fun j => ?_)
  · rw [← ((stabilize_corners e a).1 j).1, h, ((stabilize_corners e' a).1 j).1]
  · rw [← ((stabilize_corners e a).1 j).2, h, ((stabilize_corners e' a).1 j).2]

section Diagram

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}
  (R : SpatialRefinement F k)

/-- The boxes of the suspension are the stabilised boxes of the refinement. -/
theorem refinementSuspension_boxes {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) :
    (refinementSuspension R).boxes p t = stabilize (R.boxes p t) :=
  rfl

/-- **The diagram of the suspension of a refinement is the suspension of its diagram**, under the
homeomorphisms of the suspensions of the wedges of spheres `S^k` with the wedges of spheres
`S^(k + 1)`. -/
theorem exists_diagram_equiv :
    ∃ φ : CoherentDiagramMap (suspensionDiagram R.diagram) (refinementSuspension R).diagram,
      (∀ c, IsHomeomorph (φ.toFun c)) ∧
        ∀ (c : C) (x : (F.obj ⟨c⟩).carrier) (b : Fin k → unitInterval) (s : unitInterval),
          φ.toFun c (Quot.mk _ (Wedge.mk x b, s)) =
            Wedge.mk x (Fin.snoc (α := fun _ => unitInterval) b s) :=
  ⟨StrictMap.ofHomeomorph _ _ (fun c => Wedge.suspensionHomeomorph (F.obj ⟨c⟩).carrier k)
    (fun _ => rfl) (fun p t => Quot.ind fun a => R.suspend_map_ofCylinder p t a.1 a.2),
    fun c => (Wedge.suspensionHomeomorph (F.obj ⟨c⟩).carrier k).isHomeomorph, fun _ _ _ _ => rfl⟩

end Diagram

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  (R : SpatialRefinement F k)

/-- The homeomorphism of the realisations preserves the base point. -/
theorem realizationSuspension_pt :
    realizationSuspension R (PointedTopCat.suspension.obj R.realization.space).pt =
      (refinementSuspension R).realization.space.pt :=
  rfl

/-- The homeomorphism of the realisations on the points of the cells. -/
theorem realizationSuspension_mk {v : Cube n} {y : CubePlus n}
    (p : Quiver.Path (CubePlus.vertex v) y) (t : Fin p.length → unitInterval)
    (x : (F.obj ⟨v⟩).carrier) (b : Fin k → unitInterval) (s : unitInterval) :
    realizationSuspension R
        (Quot.mk _ (Hocolim.mk (CubePlus.extend R.diagram) p t (Wedge.mk x b), s)) =
      Hocolim.mk (CubePlus.extend (refinementSuspension R).diagram) p t
        (Wedge.mk x (Fin.snoc (α := fun _ => unitInterval) b s)) :=
  rfl

/-- The suspension of a refinement has the same realisation up to stable homotopy equivalence, since
the realisation is the formal `k`-fold desuspension. -/
theorem stablyEquivalent_refinementSuspension :
    (refinementSuspension R).realization.StablyEquivalent R.realization :=
  R.suspend_realization_stablyEquivalent

end Published3.BurnsideFunctor.Sanity
