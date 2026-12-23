/-
Dual bases of signed words and the graphs of tube cells.
-/
import Canon.Topology.ThreeManifold.TuraevViro.StateSum
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Dual bases of signed words and tube graphs

For a word of signed objects the pairing with its reversal is by nested caps. Only these local
data are defined here: the state sum over a cell decomposition with tubes is not.

## Main definitions

* `TuraevViro.SignedDualBases`: bases of the state spaces of a signed word and of its reversal,
  dual under the pairing.
* `TuraevViro.TubeCellGraph`: spherical graphs with arcs all coloured by one object of the centre.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace TuraevViro

open Topology.CellDecomposition

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The objects of a signed word. -/
abbrev signedWord (s : List (C × Bool)) : List C :=
  s.map fun x => SphericalGraph.signedObj x.1 x.2

/-- The nested caps of a signed word against its reversal, innermost first. -/
def signedCap (p : ∀ X : C, X ≅ ᘁ(ᘁX : C)) : (s : List (C × Bool)) →
    (tensorList (signedWord s) ⊗ tensorList (signedWord (FreeGroup.invRev s)) ⟶ 𝟙_ C)
  | [] => (λ_ (𝟙_ C)).hom
  | x :: s => ((tensorListAppendIso [SphericalGraph.signedObj x.1 x.2] (signedWord s)).hom ⊗ₘ
      (eqToHom (congrArg tensorList
          ((congrArg (List.map _) FreeGroup.invRev_cons).trans (List.map_append ..))) ≫
        (tensorListAppendIso (signedWord (FreeGroup.invRev s))
          [SphericalGraph.signedObj x.1 (!x.2)]).hom)) ≫
      (α_ _ _ _).hom ≫ SphericalGraph.signedObj x.1 x.2 ◁ (α_ _ _ _).inv ≫
      SphericalGraph.signedObj x.1 x.2 ◁ (signedCap p s ▷ _) ≫
      SphericalGraph.signedObj x.1 x.2 ◁ (λ_ _).hom ≫ SphericalGraph.legCap p x.1 x.2

/-- Bases of the multiplicity spaces of a signed word and of its reversal whose nested-cap pairing
is the identity on equal indices and zero otherwise. -/
structure SignedDualBases (k : Type w) [Field k] [Preadditive C] [Linear k C]
    (p : ∀ X : C, X ≅ ᘁ(ᘁX : C)) (s : List (C × Bool)) where
  /-- The index set of the bases. -/
  index : Type
  /-- The index set is finite. -/
  finite_index : Finite index
  /-- The basis at the word. -/
  coupon : Module.Basis index k (MultiplicitySpace (signedWord s))
  /-- The dual basis at the reversed word. -/
  vector : Module.Basis index k (MultiplicitySpace (signedWord (FreeGroup.invRev s)))
  pairing_self : ∀ i, (λ_ (𝟙_ C)).inv ≫ (coupon i ⊗ₘ vector i) ≫ signedCap p s = 𝟙 (𝟙_ C)
  pairing_ne : ∀ i j, i ≠ j →
    (λ_ (𝟙_ C)).inv ≫ (coupon i ⊗ₘ vector j) ≫ signedCap p s = 0

/-- A spherical graph with arcs in which every outgoing arc has the colour `Y`, as in the graph on
the boundary of a tube cell whose longitude is coloured by `Y`. The cell itself is not recorded. -/
structure TubeCellGraph (Y : Center C) (H : Type) [Finite H] where
  /-- The graph with its arcs and crossings. -/
  graph : SphericalGraphWithArcs C H
  arcColor_eq : ∀ h, graph.isArc h → graph.graph.isOut h → graph.arcColor h = Y

end TuraevViro
