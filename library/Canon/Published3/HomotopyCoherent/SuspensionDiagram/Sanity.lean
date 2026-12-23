/-
Tests for the homotopy colimit of the suspension of a homotopy coherent diagram.
-/
import Canon.Lemmas.Burnside.CubeConstant
import Canon.Lemmas.HomotopyCoherent.HocolimPoint
import Canon.Published3.HomotopyCoherent.SuspensionDiagram

/-!
# Tests for homotopy colimits and suspensions

* The homeomorphism of the homotopy colimits on points and on the base point.
* Example: on the cube of dimension zero the homotopy colimit of the suspension of a pointed space
  is the suspended space.
-/

namespace Published3.SuspensionDiagram.Sanity

universe v u w

open CategoryTheory HomotopyCoherentDiagram PointedTopCat

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {pt : ∀ c, X c} (G : HomotopyCoherentDiagram X pt)

/-- The homeomorphism of the homotopy colimits on points. -/
theorem hocolimSuspensionHomeomorph_mk {x y : C} (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) (a : X x) (s : unitInterval) :
    hocolimSuspensionHomeomorph G (Quot.mk _ (Hocolim.mk G p t a, s)) =
      Hocolim.mk (suspensionDiagram G) p t (Quot.mk _ (a, s)) :=
  rfl

/-- The homeomorphism of the homotopy colimits preserves the base points. -/
theorem hocolimSuspensionHomeomorph_pt :
    hocolimSuspensionHomeomorph G (suspension.obj (Hocolim G)).pt =
      (Hocolim (suspensionDiagram G)).pt :=
  rfl

/-- Example. On the cube of dimension zero the homotopy colimit of the suspension of the diagram of
a pointed space is the suspension of the space. -/
theorem nonempty_homeomorph_suspension (Y : Type w) [TopologicalSpace Y] (y : Y) :
    Nonempty ((suspension.obj (PointedTopCat.of Y y)).right ≃ₜ
      (Hocolim (suspensionDiagram (Burnside.Cube.constDiagram 0 Y y))).right) := by
  have h' : ∀ v : Burnside.Cube 0, v = ⟨Fin.elim0⟩ := fun ⟨v⟩ =>
    congrArg Burnside.Cube.mk (Subsingleton.elim _ _)
  obtain ⟨e, -⟩ := Hocolim.exists_homeomorph_of_forall_eqToHom
    (suspensionDiagram (Burnside.Cube.constDiagram 0 Y y)) (x₀ := ⟨Fin.elim0⟩)
    (fun {v} g => ⟨(h' v).symm, Burnside.Cube.hom_eq_eqToHom g _⟩) fun c hc => (hc (h' c)).elim
  exact ⟨e⟩

end Published3.SuspensionDiagram.Sanity
