/-
Tests for the realisations of a subfunctor and of its quotient.
-/
import Canon.Published3.Burnside.RefinementRestriction
import Canon.Burnside.CellularClass
import Canon.Lemmas.Burnside.RestrictCofibre
import Canon.Lemmas.Links3.Burnside.MarkedGenerators

/-!
# Tests for the realisations of a subfunctor and of its quotient

* The little boxes of the refinement of a restriction, and the maps of the diagrams on the spheres.
* The realisation of a subfunctor is the union of the cells of its elements.
* The realisations of a subfunctor, of the functor and of the quotient form a cofibre sequence.
* Extreme cases: the projection by the empty subfunctor identifies no points, and the quotient by
  the whole functor is a point.
-/

namespace Published3.BurnsideFunctor.Sanity

universe v₁ u₁ u

open CategoryTheory Burnside BoxMap HomotopyCoherentDiagram Set Topology

section Refinement

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}
  {P : ∀ c : C, Set (F.obj ⟨c⟩).carrier} (R : SpatialRefinement F k)

/-- The boxes of the refinement of a restriction are boxes of the refinement. -/
theorem refinementRestriction_boxes (hP : IsIntervalClosed F P) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : (F.map (composePath p).toLoc).carrier)
    (h : (F.map (composePath p).toLoc).source a ∈ P x ∧
      (F.map (composePath p).toLoc).target a ∈ P y) :
    ((refinementRestriction R hP).boxes p t).lower ⟨a, h⟩ = (R.boxes p t).lower a ∧
      ((refinementRestriction R hP).boxes p t).upper ⟨a, h⟩ = (R.boxes p t).upper a :=
  ⟨rfl, rfl⟩

/-- The inclusion of the diagram of a subfunctor on a sphere. -/
theorem diagramInclusion_mk (hP : IsDownwardClosed (elementsIn F P)) (c : C) (x : P c)
    (b : Fin k → unitInterval) :
    (diagramInclusion R hP).toFun c (Wedge.mk x b) = Wedge.mk x.1 b :=
  rfl

/-- The projection to the diagram of the quotient is the identity on the spheres of the elements
outside the subfunctor, and collapses the spheres of the subfunctor. -/
theorem diagramProjection_mk (hP : IsDownwardClosed (elementsIn F P)) (c : C)
    (x : (F.obj ⟨c⟩).carrier) (b : Fin k → unitInterval) :
    (∀ h : x ∉ P c, (diagramProjection R hP).toFun c (Wedge.mk x b) = Wedge.mk ⟨x, h⟩ b) ∧
      (x ∈ P c → (diagramProjection R hP).toFun c (Wedge.mk x b) = Wedge.base) :=
  ⟨fun h => wedgeCollapse_mk_of_mem (Q := (P c)ᶜ) h b,
    fun h => wedgeCollapse_mk_of_notMem (Q := (P c)ᶜ) (fun h' => h' h) b⟩

end Refinement

/-- **Example.** Let `p` be a marked arc of an oriented link diagram.  A spatial refinement of its
Khovanov functor induces spatial refinements of the two reduced Khovanov functors, the restrictions
to the generators with the label `x₊` at `p` and to the other generators. -/
theorem exists_refinement_marked {D : Diagram.PD} {o : D.Orientation} {J : Set ℤ} {k : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
    (hF : KhovanovB.IsBurnsideFunctor D o J F) (p : D.Edge) (R : SpatialRefinement F k) :
    ∃ (P : ∀ v : Cube D.numCrossings, Set (F.obj ⟨v⟩).carrier)
      (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
        {l : D.Circle s → Bool //
          (KhovanovB.EnhancedState.mk s l).qDegree +
            (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J})
      (h : IsIntervalClosed F P) (h' : IsIntervalClosed F fun v => (P v)ᶜ),
      (∀ v x, x ∈ P v ↔ (e v.vertex x).1 (D.circleOf v.vertex p) = false) ∧
        Nonempty (SpatialRefinement (restriction F P h) k) ∧
          Nonempty (SpatialRefinement (restriction F (fun v => (P v)ᶜ) h') k) := by
  obtain ⟨e, h⟩ := exists_isDownwardClosed_marked hF p
  have h' := h.isIntervalClosed_compl
  exact ⟨_, e, h.isIntervalClosed, h', fun _ _ => Iff.rfl,
    ⟨refinementRestriction R h.isIntervalClosed⟩, ⟨refinementRestriction R h'⟩⟩

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {P : ∀ v : Cube n, Set (F.obj ⟨v⟩).carrier} (R : SpatialRefinement F k)

/-- **The realisation of a subfunctor is a subcomplex**: its image is the union of the base point
and of the cells of the elements of the subfunctor. -/
theorem range_realizationInclusion (hP : IsDownwardClosed (elementsIn F P)) :
    range (realizationInclusion R hP) =
      {R.realization.space.pt} ∪ ⋃ (v : Cube n) (x : (F.obj ⟨v⟩).carrier) (_ : x ∈ P v),
        R.cell v x := by
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using Hocolim.induction_on with
    | base => exact Or.inl rfl
    | @mk x y p t a =>
      cases x with
      | star =>
        cases CubePlus.eq_star_of_path p
        exact Or.inl ((congrArg (Hocolim.mk _ p t) (Subsingleton.elim (α := PUnit) _ _)).trans
          (Hocolim.mk_base (CubePlus.extend R.diagram) p t))
      | vertex v =>
        rcases Wedge.eq_base_or_eq_mk (X := P v) a with rfl | ⟨x, b, rfl⟩
        · exact Or.inl (Hocolim.mk_base (CubePlus.extend R.diagram) p t)
        · exact Or.inr (mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨x.1, mem_iUnion.2
            ⟨x.2, y, p, t, b, rfl⟩⟩⟩)
  · rintro z (rfl | hz)
    · exact ⟨(refinementRestriction R hP.isIntervalClosed).realization.space.pt, rfl⟩
    · obtain ⟨v, hz⟩ := mem_iUnion.1 hz
      obtain ⟨x, hz⟩ := mem_iUnion.1 hz
      obtain ⟨hx, y, p, t, b, rfl⟩ := mem_iUnion.1 hz
      exact ⟨Hocolim.mk (CubePlus.extend (refinementRestriction R hP.isIntervalClosed).diagram) p t
        (Wedge.mk (⟨x, hx⟩ : P v) b), rfl⟩

/-- **The cofibre sequence of a subfunctor**: the realisation of a subfunctor is a cofibred subspace
of the realisation of the functor, and the realisation of the quotient is the quotient space. -/
theorem isCofibreSequence (hP : IsDownwardClosed (elementsIn F P)) :
    IsCofibreSequence (realizationInclusion R hP) (realizationProjection R hP) := by
  have hcT := SpatialRefinement.compactSpace_wedge (restriction F P hP.isIntervalClosed) k
  have hcS := SpatialRefinement.compactSpace_wedge F k
  have hcU := SpatialRefinement.compactSpace_wedge
    (restriction F (fun v => (P v)ᶜ) hP.isIntervalClosed_compl) k
  refine Hocolim.isCofibreSequence_map CubePlus.eq_of_hom (CubePlus.chainLengthLE n)
    (CubePlus.extendStrictMap (diagramInclusion R hP))
    (CubePlus.extendStrictMap (diagramProjection R hP)) (fun c => ?_) (fun c => ?_) (fun c => ?_)
    (fun c a => ?_) (fun c a a' h hne => ?_)
  · exact CubePlus.Space.map_injective (fun v => wedge_map_val_injective (P v)) c
  · cases c with
    | vertex v => exact Wedge.cofibred_range_map _
    | star =>
      rw [CubePlus.range_extendStrictMap_toFun_star]
      exact cofibred_univ
  · exact CubePlus.Space.map_surjective (fun v => wedgeCollapse_surjective (P v)ᶜ) c
  · cases c with
    | vertex v => exact wedgeCollapse_compl_eq_base_iff (P v) a
    | star => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  · cases c with
    | vertex v => exact eq_of_wedgeCollapse_eq (P v)ᶜ h hne
    | star => rfl

/-- The projection by the empty subfunctor identifies no points. -/
theorem realizationProjection_injective (hP : IsDownwardClosed (elementsIn F P))
    (h : ∀ v, P v = ∅) : Function.Injective (realizationProjection R hP) := by
  have hr : range (realizationInclusion R hP) ⊆ {R.realization.space.pt} := by
    rw [range_realizationInclusion]
    refine union_subset subset_rfl (iUnion_subset fun v => iUnion_subset fun x =>
      iUnion_subset fun hx => ?_)
    rw [h v] at hx
    exact hx.elim
  intro z z' hz
  rcases ((isCofibreSequence R hP).isCollapse.2 z z').1 hz with hz | ⟨hz, hz'⟩
  · exact hz
  · exact (hr hz).trans (hr hz').symm

/-- The quotient by the whole functor has a point as its realisation. -/
theorem subsingleton_quotient (hP : IsDownwardClosed (elementsIn F P)) (h : ∀ v, P v = univ) :
    Subsingleton
      (refinementRestriction R hP.isIntervalClosed_compl).realization.space.right := by
  have hr : ∀ z, z ∈ range (realizationInclusion R hP) := by
    intro z
    rw [range_realizationInclusion]
    induction z using Hocolim.induction_on with
    | base => exact Or.inl rfl
    | @mk x y p t a =>
      cases x with
      | star =>
        exact Or.inl ((congrArg (Hocolim.mk _ p t) (Subsingleton.elim (α := PUnit) _ _)).trans
          (Hocolim.mk_base (CubePlus.extend R.diagram) p t))
      | vertex v =>
        rcases Wedge.eq_base_or_eq_mk a with rfl | ⟨x, b, rfl⟩
        · exact Or.inl (Hocolim.mk_base (CubePlus.extend R.diagram) p t)
        · exact Or.inr (mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨x, mem_iUnion.2
            ⟨h v ▸ mem_univ x, y, p, t, b, rfl⟩⟩⟩)
  have hc := (isCofibreSequence R hP).isCollapse
  refine ⟨fun z z' => ?_⟩
  obtain ⟨w, rfl⟩ := hc.1.surjective z
  obtain ⟨w', rfl⟩ := hc.1.surjective z'
  exact hc.eq_of_mem (hr w) (hr w')

end Published3.BurnsideFunctor.Sanity
