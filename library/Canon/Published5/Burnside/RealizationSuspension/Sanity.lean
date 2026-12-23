import Canon.Burnside.CellularClass
import Canon.Published5.Burnside.RealizationSuspension

/-!
# Tests for the suspension of realisations

The values of the homeomorphism and of its inverse; it keeps the base points and it is cellular;
the realisation, as a formal desuspension, does not change under the suspension of the refinement.
-/

namespace Published5

namespace Burnside

namespace RealizationSuspensionSanity

open CategoryTheory BoxMap _root_.Burnside HomotopyCoherentDiagram PointedTopCat

universe u

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- Value. The homeomorphism adds the coordinate of the suspension to the coordinates of the point
of the box: it sends the class of `(fₘ, …, f₁; t₁, …, tₘ; (x, q))` and `s` to
`(fₘ, …, f₁; t₁, …, tₘ; (x, (s, q)))`. -/
theorem homeomorph_mk (R : SpatialRefinement F k) {v : Cube n} {y : CubePlus n}
    (p : Quiver.Path (CubePlus.vertex v) y) (t : Fin p.length → unitInterval)
    (x : (F.obj ⟨v⟩).carrier) (q : Fin k → unitInterval) (s : unitInterval) :
    SpatialRefinement.realizationSuspensionHomeomorph R
        (Quot.mk _ (Hocolim.mk (CubePlus.extend R.diagram) p t (Wedge.mk x q), s)) =
      Hocolim.mk (CubePlus.extend (SpatialRefinement.suspend R).diagram) p t
        (Wedge.mk x (Fin.cons s q)) :=
  rfl

/-- Value. The homeomorphism sends the base point to the base point. -/
theorem homeomorph_pt (R : SpatialRefinement F k) :
    SpatialRefinement.realizationSuspensionHomeomorph R (suspension.obj R.realization.space).pt =
      (SpatialRefinement.suspend R).realization.space.pt :=
  rfl

/-- Value. The inverse takes the first coordinate of the point of the box as the coordinate of the
suspension. -/
theorem homeomorph_symm_mk (R : SpatialRefinement F k) {v : Cube n} {y : CubePlus n}
    (p : Quiver.Path (CubePlus.vertex v) y) (t : Fin p.length → unitInterval)
    (x : (F.obj ⟨v⟩).carrier) (q : Fin (k + 1) → unitInterval) :
    (SpatialRefinement.realizationSuspensionHomeomorph R).symm
        (Hocolim.mk (CubePlus.extend (SpatialRefinement.suspend R).diagram) p t (Wedge.mk x q)) =
      Quot.mk _ (Hocolim.mk (CubePlus.extend R.diagram) p t (Wedge.mk x (Fin.tail q)), q 0) :=
  (Homeomorph.symm_apply_eq _).2 (congrArg (Hocolim.mk _ p t)
    (congrArg (Wedge.mk x) (Fin.cons_self_tail q).symm))

/-- Property (Proposition 6.1). The homeomorphism is cellular: for every element `x` of the sets of
the diagram it sends the suspension of the closed cell of `x` onto the closed cell of `x`. -/
theorem image_cell (R : SpatialRefinement F k) (v : Cube n) (x : (F.obj ⟨v⟩).carrier) :
    (SpatialRefinement.realizationSuspensionHomeomorph R) '' {w | ∃ z ∈ R.cell v x, ∃ s,
        w = Quot.mk _ (z, s)} = (SpatialRefinement.suspend R).cell v x := by
  ext w
  constructor
  · rintro ⟨_, ⟨_, ⟨y, p, t, q, rfl⟩, s, rfl⟩, rfl⟩
    exact ⟨y, p, t, Fin.cons s q, rfl⟩
  · rintro ⟨y, p, t, q, rfl⟩
    exact ⟨_, ⟨_, ⟨y, p, t, Fin.tail q, rfl⟩, q 0, rfl⟩,
      ((Homeomorph.symm_apply_eq _).1 (homeomorph_symm_mk R p t x q)).symm⟩

/-- Property (Proposition 6.1). The homeomorphism sends the suspension of every stage of the
filtration by cells onto the same stage. -/
theorem image_skeleton (R : SpatialRefinement F k) (m : ℕ) :
    (SpatialRefinement.realizationSuspensionHomeomorph R) '' {w | ∃ z ∈ R.skeleton m, ∃ s,
        w = Quot.mk _ (z, s)} = (SpatialRefinement.suspend R).skeleton m := by
  ext w
  constructor
  · rintro ⟨_, ⟨_, rfl | ⟨v, y, p, t, a, hv, rfl⟩, s, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨v, y, p, t, addCoord s a, hv, rfl⟩
  · rintro (rfl | ⟨v, y, p, t, a, hv, rfl⟩)
    · exact ⟨_, ⟨_, Or.inl rfl, 0, rfl⟩, rfl⟩
    · obtain ⟨s, a, rfl⟩ := exists_spaceMap_addCoord_eq (CubePlus.vertex v) a
      exact ⟨_, ⟨_, Or.inr ⟨v, y, p, t, a, hv, rfl⟩, s, rfl⟩, rfl⟩

/-- Property. The suspension of a refinement does not change its realisation: the space is suspended
once, and one more desuspension is taken. -/
theorem stablyEquivalent_realization_suspend (R : SpatialRefinement F k) :
    R.realization.StablyEquivalent (SpatialRefinement.suspend R).realization := by
  refine ⟨1, 0, ?_, ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph
    (SpatialRefinement.realizationSuspensionHomeomorph R) rfl⟩
  change -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) - 0
  push_cast
  ring

end RealizationSuspensionSanity

end Burnside

end Published5
