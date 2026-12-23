/-
Classical knots and links among virtual knots and links: statements.
-/
import Canon.Diagram.Projection
import Canon.GaussDiagram.Realizable
import Canon.GaussDiagram.Reidemeister
import Canon.Virtual.GaussDiagramOf
import Canon.Virtual.VirtualLink

/-!
# Classical knots and links embed into virtual knots and links

A knot in `ℝ³` has plane diagrams, a plane diagram has a Gauss diagram, and a Gauss diagram
represents a virtual knot.  The statements of this file say that this gives a well defined and
injective map from isotopy classes of knots to virtual knots, that a chain of moves between two
realizable Gauss diagrams can be taken through realizable diagrams, and that two links with plane
diagrams whose Gauss diagrams are virtually equivalent are equivalent links, so that the classes
of links with a given number of components map injectively to the virtual links.
-/

open scoped Manifold

namespace Virtual

/-- Every knot in `ℝ³` has a plane diagram with a Gauss diagram, and there is a map `φ` from the
isotopy classes of knots in `ℝ³` to the virtual knots, the virtual links with one component, which
sends the class of a knot `K` to the virtual knot of which `G` is a diagram, whenever `G` is a
Gauss diagram of a plane diagram of `K`; this map is injective.  So the virtual knot of a knot
does not depend on the diagram chosen, and two knots with plane diagrams whose Gauss diagrams are
joined by Reidemeister moves on Gauss diagrams are isotopic.  Moreover, two realizable Gauss
diagrams on one circle that are joined by a chain of Reidemeister moves on Gauss diagrams are
joined by such a chain that goes only through realizable diagrams.

Catalogue: qt-prop-classical-knots-embed-into-virtual-knots
First proved or stated (we believe): Goussarov, Polyak, Viro (1998), Finite-type invariants of classical and virtual knots. -/
theorem classical_knots_embed_into_virtual_knots :
    (∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∃ (D : Diagram.PlaneDiagram 1) (G : GaussDiagramB 1),
        D.IsDiagramOf K ∧ D.HasGaussDiagram G) ∧
    (∃ φ : Quot (Knot.Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → VirtualLink 1,
      (∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (D : Diagram.PlaneDiagram 1) (G : GaussDiagramB 1),
          D.IsDiagramOf K → D.HasGaussDiagram G → G ∈ (φ (Quot.mk _ K)).diagrams) ∧
        Function.Injective φ) ∧
    ∀ G G' : GaussDiagramB 1, G.IsRealizable → G'.IsRealizable → G.VirtualEquiv G' →
      G.RealizableEquiv G' :=
  sorry

/-- Let `D` and `D'` be plane diagrams of the links `L` and `L'` in `ℝ³`, with Gauss diagrams `G`
and `G'`.  If `G` and `G'` are joined by Reidemeister moves on Gauss diagrams, that is, if they
give the same virtual link, then `L` and `L'` are equivalent as oriented links.  Equivalently:
every link in `ℝ³` has a plane diagram with a Gauss diagram, and there is a map from the classes
of oriented links with `n` components in `ℝ³` to the virtual links with `n` components, which
sends the class of a link `L` to the virtual link of which `G` is a diagram, whenever `G` is a
Gauss diagram of a plane diagram of `L`; this map is injective.

Catalogue: qt-cor-classical-links-embed-into-virtual-links
First proved or stated (we believe): Goussarov, Polyak, Viro (1998), Finite-type invariants of classical and virtual knots (knots); Kuperberg (2002), What is a virtual link? (links). -/
theorem classical_links_embed_into_virtual_links (n : ℕ) :
    (∀ (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D D' : Diagram.PlaneDiagram n) (G G' : GaussDiagramB n),
        D.IsDiagramOf L → D'.IsDiagramOf L' → D.HasGaussDiagram G → D'.HasGaussDiagram G' →
          G.VirtualEquiv G' → L.Equivalent L') ∧
    (∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      ∃ (D : Diagram.PlaneDiagram n) (G : GaussDiagramB n),
        D.IsDiagramOf L ∧ D.HasGaussDiagram G) ∧
    ∃ φ : Quot (Knot.Link.Equivalent (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := n)) → VirtualLink n,
      (∀ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
          (D : Diagram.PlaneDiagram n) (G : GaussDiagramB n),
          D.IsDiagramOf L → D.HasGaussDiagram G → G ∈ (φ (Quot.mk _ L)).diagrams) ∧
        Function.Injective φ :=
  sorry

end Virtual
