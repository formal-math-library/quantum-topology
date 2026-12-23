import Canon.HigherCat.HomotopyFiberProduct.Sanity
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Published2.HomotopyFibreProduct.MappingPathMaps
import Canon.Published2.SimplicialPathFibration

/-!
# Tests for the mapping path fibration of a map of simplicial sets

* The map is the inclusion by constant paths followed by the end point map. The inclusion is a weak
  homotopy equivalence, and for Kan complexes the end point map is a Kan fibration.
* A vertex of the target is the end of a path exactly when an edge leads to it from the image of the
  map. For the two vertices of `Δ[1]` this shows the direction of the paths.
* The mapping path space is the homotopy fibre product of the map and the identity. So it is the
  value at each index of the mapping path space of a map of diagrams of simplicial sets.
-/

namespace Published2.SimplicialPathFibration.Tests

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- The projection of the mapping path space to the source. -/
noncomputable def proj : space f ⟶ X :=
  pullback.fst f (pathSpace.ev Y 0)

/-- The projection of the mapping path space to the space of paths. -/
noncomputable def path : space f ⟶ pathSpace Y :=
  pullback.snd f (pathSpace.ev Y 0)

/-- The paths start at the images of the points of the source. -/
theorem proj_comp : proj f ≫ f = path f ≫ pathSpace.ev Y 0 :=
  pullback.condition

/-- The end point of a path. -/
theorem endPoint_eq : endPoint f = path f ≫ pathSpace.ev Y 1 :=
  rfl

/-- The components of the inclusion by constant paths. -/
theorem constPaths_comp :
    constPaths f ≫ proj f = 𝟙 X ∧ constPaths f ≫ path f = f ≫ pathSpace.const Y :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- The map factors through its mapping path space. -/
theorem constPaths_endPoint : constPaths f ≫ endPoint f = f := by
  rw [endPoint_eq, ← Category.assoc, (constPaths_comp f).2, Category.assoc, pathSpace.const_ev,
    Category.comp_id]

/-- A map into the mapping path space is determined by its components. -/
theorem hom_ext {W : SSet.{u}} {g h : W ⟶ space f} (h1 : g ≫ proj f = h ≫ proj f)
    (h2 : g ≫ path f = h ≫ path f) : g = h :=
  pullback.hom_ext h1 h2

/-- The mapping path space is the homotopy fibre product of the map and the identity of the
target. -/
theorem exists_iso_hoPullback : ∃ e : space f ≅ hoPullback f (𝟙 Y),
    e.hom ≫ hoPullback.fst f (𝟙 Y) = proj f ∧ e.hom ≫ hoPullback.snd f (𝟙 Y) = endPoint f ∧
      constPaths f ≫ e.hom = hoPullback.lift (a := 𝟙 X) (b := f) (by simp) := by
  obtain ⟨φ, ⟨h1, h2, h3⟩, -⟩ := existsUnique_hom_hoPullback f (𝟙 Y) (proj f) (endPoint f) (path f)
    (proj_comp f) (Category.comp_id _)
  let ψ : hoPullback f (𝟙 Y) ⟶ space f :=
    pullback.lift (hoPullback.fst f (𝟙 Y)) (hoPullback.path f (𝟙 Y)) (hoPullback_fst_comp f (𝟙 Y))
  have hψ1 : ψ ≫ proj f = hoPullback.fst f (𝟙 Y) := pullback.lift_fst _ _ _
  have hψ2 : ψ ≫ path f = hoPullback.path f (𝟙 Y) := pullback.lift_snd _ _ _
  have hend := (Category.comp_id _).symm.trans (hoPullback_snd_comp f (𝟙 Y))
  have hc := hoPullback_lift_comp (a := 𝟙 X) (b := f) (f := f) (g := 𝟙 Y) (by simp)
  refine ⟨⟨φ, ψ, hom_ext f ?_ ?_, hoPullback.hom_ext ?_ ?_ ?_⟩, h1, h2,
    hoPullback.hom_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, hψ1, h1, Category.id_comp]
  · rw [Category.assoc, hψ2, h3, Category.id_comp]
  · rw [Category.assoc, h1, hψ1, Category.id_comp]
  · rw [Category.assoc, h2, endPoint_eq, ← Category.assoc, hψ2, Category.id_comp, hend]
  · rw [Category.assoc, h3, hψ2, Category.id_comp]
  · rw [Category.assoc, h1, (constPaths_comp f).1, hc.1]
  · rw [Category.assoc, h2, constPaths_endPoint, hc.2.1]
  · rw [Category.assoc, h3, (constPaths_comp f).2, hc.2.2, Category.id_comp]

/-- The mapping path space of a map of diagrams is at each index the mapping path space of the map
there, with the same projection to the source and the same end points. -/
theorem exists_iso_mappingPathSpace {J : Type*} [Category J] {F G : J ⥤ SSet.{u}} (φ : F ⟶ G)
    (j : J) : ∃ e : space (φ.app j) ≅ (HomotopyFibreProduct.mappingPathSpace φ).obj j,
      e.hom ≫ (HomotopyFibreProduct.mappingPathSpace.source φ).app j = proj (φ.app j) ∧
      e.hom ≫ (HomotopyFibreProduct.mappingPathSpace.endpoint φ).app j = endPoint (φ.app j) := by
  obtain ⟨e, h1, h2, -⟩ := exists_iso_hoPullback (φ.app j)
  exact ⟨e, h1, h2⟩

/-- The inclusion by constant paths is a weak homotopy equivalence. -/
theorem isWeakEquivalence_constPaths : IsWeakEquivalence (constPaths f) := by
  obtain ⟨e, -, -, he⟩ := exists_iso_hoPullback f
  have h : IsPullback (𝟙 X) f f (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h' := isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration h
  have e' : constPaths f = hoPullback.lift h.w ≫ e.inv := by
    rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [e']
  exact h'.comp (isWeakEquivalence_of_isIso _)

/-- For Kan complexes the end point map is a Kan fibration. -/
theorem fibration_endPoint [SSet.KanComplex X] [SSet.KanComplex Y] : Fibration (endPoint f) := by
  obtain ⟨e, -, he, -⟩ := exists_iso_hoPullback f
  have h := fibration_hoPullback_snd f (𝟙 Y)
  rw [← he]
  infer_instance

/-- A vertex of the target is the end of a path in the mapping path space exactly when an edge leads
to it from the image of a vertex. -/
theorem mem_range_endPoint_iff (y : Y _⦋0⦌) :
    y ∈ Set.range ((endPoint f).app (Opposite.op ⦋0⦌)) ↔
      ∃ x : X _⦋0⦌, Nonempty (SSet.Edge (f.app _ x) y) := by
  obtain ⟨e, -, he, -⟩ := exists_iso_hoPullback f
  have he' : e.inv ≫ endPoint f = hoPullback.snd f (𝟙 Y) := by rw [← he, e.inv_hom_id_assoc]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨_, (exists_vertex_hoPullback_iff f (𝟙 Y) _ _).1 ⟨e.hom.app _ v, rfl, ?_⟩⟩
    exact congrArg (fun φ : space f ⟶ Y ↦ φ.app (Opposite.op ⦋0⦌) v) he
  · rintro ⟨x, h⟩
    obtain ⟨v, -, hv⟩ := (exists_vertex_hoPullback_iff f (𝟙 Y) x y).2 h
    exact ⟨e.inv.app _ v, (congrArg (fun φ : hoPullback f (𝟙 Y) ⟶ Y ↦ φ.app (Opposite.op ⦋0⦌) v)
      he').trans hv⟩

/-- Value. For the inclusion of the vertex `i` of `Δ[1]` the vertex `j` is the end of a path exactly
when `i ≤ j`: both vertices are for `i = 0`, and only the vertex `1` is for `i = 1`. -/
theorem vertex_mem_range_endPoint_iff (i j : Fin 2) :
    SSet.stdSimplex.obj₀Equiv.symm j ∈ Set.range ((endPoint (SSet.const
      (SSet.stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Opposite.op ⦋0⦌)) ↔
        i ≤ j := by
  rw [mem_range_endPoint_iff, ← stdSimplex_nonempty_edge_iff (n := 1) i j]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨SSet.stdSimplex.obj₀Equiv.symm 0, h⟩⟩

end Published2.SimplicialPathFibration.Tests
