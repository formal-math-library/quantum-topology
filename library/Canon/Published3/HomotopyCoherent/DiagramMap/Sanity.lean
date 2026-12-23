/-
Tests for the maps of homotopy colimits.
-/
import Canon.Published3.HomotopyCoherent.DiagramMap
import Canon.Lemmas.Burnside.CubeConstant
import Canon.Lemmas.HomotopyCoherent.CommutativeDiagram
import Canon.Lemmas.HomotopyCoherent.HocolimPoint

/-!
# Tests for the maps of homotopy colimits

* The strictly natural maps between two commutative diagrams are the natural transformations.
* The induced map of homotopy colimits on the points, its functoriality, and the homeomorphism.
* Example: on a category with one object and its identity, the induced map is the given map.
* Non-example: the identities of the spaces form a strictly natural map between two diagrams with
  these spaces only if the diagrams agree, their higher homotopies included.
-/

namespace Published3.CoherentDiagramMap.Sanity

universe v u w w' w''

open CategoryTheory HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C] {X : C → Type w} {X' : C → Type w'} {X'' : C → Type w''}
  [∀ c, TopologicalSpace (X c)] [∀ c, TopologicalSpace (X' c)] [∀ c, TopologicalSpace (X'' c)]
  {pt : ∀ c, X c} {pt' : ∀ c, X' c} {pt'' : ∀ c, X'' c}
  {F : HomotopyCoherentDiagram X pt} {G : HomotopyCoherentDiagram X' pt'}
  {H : HomotopyCoherentDiagram X'' pt''}

/-- The source's case: between two commutative diagrams of pointed spaces the strictly natural maps
are the natural transformations that preserve the base points. -/
theorem exists_eq_iff_natTrans {D E : C ⥤ TopCat.{w}} {d : ∀ c, D.obj c} {e : ∀ c, E.obj c}
    (hd : ∀ {x y : C} (f : x ⟶ y), D.map f (d x) = d y)
    (he : ∀ {x y : C} (f : x ⟶ y), E.map f (e x) = e y) (φ : ∀ c, C(D.obj c, E.obj c)) :
    (∃ ψ : CoherentDiagramMap (ofCommutative D d hd) (ofCommutative E e he), ψ.toFun = φ) ↔
      (∀ c, φ c (d c) = e c) ∧ ∃ η : D ⟶ E, ∀ c, η.app c = TopCat.ofHom (φ c) :=
  exists_natTrans_iff φ

/-- The induced map on the points of the homotopy colimit. -/
theorem hocolimMap_mk (φ : CoherentDiagramMap F G) {x y : C} (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) (a : X x) :
    hocolimMap φ (Hocolim.mk F p t a) = Hocolim.mk G p t (φ.toFun x a) :=
  rfl

/-- The induced map preserves the base point. -/
theorem hocolimMap_pt (φ : CoherentDiagramMap F G) : hocolimMap φ (Hocolim F).pt = (Hocolim G).pt :=
  rfl

/-- The induced map of a composite is the composite of the induced maps. -/
theorem hocolimMap_comp (ψ : CoherentDiagramMap G H) (φ : CoherentDiagramMap F G) :
    hocolimMap (ψ.comp φ) = (hocolimMap ψ).comp (hocolimMap φ) :=
  Hocolim.map_comp ψ φ

/-- The homeomorphism of homotopy colimits is the induced map. -/
theorem hocolimHomeomorph_apply (φ : CoherentDiagramMap F G) (hφ : ∀ c, IsHomeomorph (φ.toFun c))
    (z : (Hocolim F).right) : hocolimHomeomorph φ hφ z = hocolimMap φ z := by
  induction z using Hocolim.induction_on F with
  | base => rfl
  | mk p t a => rfl

/-- A strictly natural map of a diagram to itself that consists of homeomorphisms acts on the
homotopy colimit by the formula for its points. -/
theorem hocolimHomeomorph_mk (φ : CoherentDiagramMap F F) (hφ : ∀ c, IsHomeomorph (φ.toFun c))
    {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval) (a : X x) :
    hocolimHomeomorph φ hφ (Hocolim.mk F p t a) = Hocolim.mk F p t (φ.toFun x a) :=
  rfl

/-- Example. The cube of dimension zero has one vertex and its identity. The homotopy colimit of the
diagram of a pointed space on it is the space, and the induced map of a pointed map `f` is `f`. -/
theorem exists_hocolimMap_eq {Y Y' : Type w} [TopologicalSpace Y] [TopologicalSpace Y']
    {y : Y} {y' : Y'} (f : C(Y, Y')) (hf : f y = y') :
    ∃ (e : Y ≃ₜ (Hocolim (Burnside.Cube.constDiagram 0 Y y)).right)
      (e' : Y' ≃ₜ (Hocolim (Burnside.Cube.constDiagram 0 Y' y')).right),
      ∀ a, hocolimMap (Burnside.Cube.constDiagramMap 0 f hf) (e a) = e' (f a) := by
  have h : ∀ {v : Burnside.Cube 0} (g : (⟨Fin.elim0⟩ : Burnside.Cube 0) ⟶ v),
      ∃ h : ⟨Fin.elim0⟩ = v, g = eqToHom h := fun {v} g =>
    have h : (⟨Fin.elim0⟩ : Burnside.Cube 0) = v := by
      obtain ⟨v⟩ := v
      exact congrArg Burnside.Cube.mk (Subsingleton.elim _ _)
    ⟨h, Burnside.Cube.hom_eq_eqToHom g h⟩
  have h' : ∀ v : Burnside.Cube 0, v = ⟨Fin.elim0⟩ := fun ⟨v⟩ =>
    congrArg Burnside.Cube.mk (Subsingleton.elim _ _)
  obtain ⟨e, -, he⟩ := Hocolim.exists_homeomorph_of_forall_eqToHom
    (Burnside.Cube.constDiagram 0 Y y) h fun c hc => (hc (h' c)).elim
  obtain ⟨e', -, he'⟩ := Hocolim.exists_homeomorph_of_forall_eqToHom
    (Burnside.Cube.constDiagram 0 Y' y') h fun c hc => (hc (h' c)).elim
  exact ⟨e, e', fun a => by rw [he, he']; rfl⟩

/-- Non-example. The identities of the spaces are a strictly natural map between two diagrams only
if the maps of the diagrams agree for all sequences of morphisms and all parameters. -/
theorem exists_eq_id_iff (F F' : HomotopyCoherentDiagram X pt) :
    (∃ φ : CoherentDiagramMap F F', ∀ c, φ.toFun c = ContinuousMap.id (X c)) ↔
      ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (a : X x),
        F'.map p (t, a) = F.map p (t, a) := by
  constructor
  · rintro ⟨φ, hφ⟩ x y p t a
    have h := φ.map_map p t a
    rwa [hφ, hφ] at h
  · exact fun h =>
      ⟨⟨fun c => ContinuousMap.id (X c), fun _ => rfl, fun p t a => h p t a⟩, fun _ => rfl⟩

end Published3.CoherentDiagramMap.Sanity
