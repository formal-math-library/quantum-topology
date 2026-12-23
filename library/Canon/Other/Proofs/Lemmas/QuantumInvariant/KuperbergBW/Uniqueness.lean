import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.TransverseSystems
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Unique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Computes

/-!
# Exactly one Kuperberg invariant

Every invariant is the number read from a code of the manifold, so the manifold is connected and
there is only one. Conversely a connected manifold has a flow whose cores are transverse, and
these give it an invariant.

## Main results

* `IsKuperbergInvariant.connectedSpace`: only connected manifolds have invariants;
* `IsKuperbergInvariant.unique`: there is at most one;
* `exists_isKuperbergInvariant`: a connected manifold has one;
* `existsUnique_isKuperbergInvariant_iff`: exactly the connected manifolds have exactly one.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon

open Floer.Heegaard

universe u v

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  [IsInvolutoryHopf k H] [NeZero (finrank k H : k)] {M : ClosedOrientedManifold 3}

/-- A manifold with an invariant is connected. -/
theorem IsKuperbergInvariant.connectedSpace {x : k} (h : IsKuperbergInvariant k H M x) :
    ConnectedSpace M.carrier :=
  (Kuperberg.IsKuperbergInvariant.computes h).connectedSpace

/-- A manifold has at most one invariant: the diagrams, directions and starting points all give one
number. No hypothesis on the manifold or on the field is needed. -/
theorem IsKuperbergInvariant.unique {x y : k} (hx : IsKuperbergInvariant k H M x)
    (hy : IsKuperbergInvariant k H M y) : x = y :=
  (Kuperberg.IsKuperbergInvariant.computes hx).unique (Kuperberg.IsKuperbergInvariant.computes hy)

/-- A connected manifold has an invariant. -/
theorem exists_isKuperbergInvariant [ConnectedSpace M.carrier] :
    ∃ x : k, IsKuperbergInvariant k H M x := by
  obtain ⟨F, m, g, a, b, hab, hs, hr, hup, hlow, hhigh⟩ :=
    exists_middleSurface_transverse_systems M
  have := m.connectedSpace
  obtain ⟨z, hz⟩ := CodeValue.exists_isCurveValue (E := Kuperberg.codeValue k H)
    m.surface.orientation (CodeValue.pairwise_disjoint_curve a)
    (CodeValue.pairwise_disjoint_curve b) fun i j => hab j i
  exact ⟨_, Kuperberg.isKuperbergInvariant_of_isCurveValue hz hab m.isLocalDiffeomorph m.injective
    (fun p => m.preservesOrientation (p, 0)) hs hr
    (fun p t ht => Or.inr ⟨(p, t), ⟨mem_univ _, ht.le⟩, rfl⟩)
    (fun p t ht => hup ▸ Or.inr ⟨(p, t), ⟨mem_univ _, ht.le⟩, rfl⟩) hlow hhigh⟩

/-- The invariant has exactly one value on a connected manifold and none on any other. -/
theorem existsUnique_isKuperbergInvariant_iff :
    (∃! x : k, IsKuperbergInvariant k H M x) ↔ ConnectedSpace M.carrier :=
  ⟨fun ⟨_, hx, _⟩ => hx.connectedSpace, fun _ =>
    exists_isKuperbergInvariant.elim fun x hx => ⟨x, hx, fun _ hy => hy.unique hx⟩⟩

end Canon

end
