import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.OfDiscSystem
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Computes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.DiagramSystems
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Orientation

/-!
# Kuperberg invariants are numbers read from codes

A one-pointed diagram of a manifold gives two maximal cut systems, which cut the two sides of its
splitting into balls, so it is a diagram of the manifold with the code of these systems, and
Kuperberg's number is the normalised value of this code.

## Main results

* `Kuperberg.IsKuperbergInvariant.computes`.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon.Kuperberg

open Floer.Heegaard

universe u v

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  [IsInvolutoryHopf k H] [NeZero (finrank k H : k)]

/-- Every Kuperberg invariant of a manifold is read from a code of it. -/
theorem IsKuperbergInvariant.computes {M : ClosedOrientedManifold 3} {x : k}
    (h : IsKuperbergInvariant k H M x) : (codeValue k H).Computes M x := by
  obtain ⟨Hd, ι, U, V, g, a, b, z, hι, hg, hab, hU, hV, hz, rfl⟩ := h.exists_systems
  obtain ⟨hsm, hs, hr, -, -, hν⟩ := hι
  obtain ⟨n, upper, lower, s, tA, tB, hcode, rfl⟩ := hz
  rw [hg] at hs
  have hconn : ∀ x : CutVertex g Hd.toClosedSurface.carrier,
      IsPreconnected ((U ∩ V) \ ⋃ i, ι '' (x.curve i).range) := fun x => by
    rw [← hr, ← image_iUnion, ← image_univ, ← image_sdiff hsm.isEmbedding.injective,
      ← compl_eq_univ_sdiff]
    exact x.isCutSystem.2.isPreconnected.image ι hsm.isEmbedding.continuous.continuousOn
  have hp := hr ▸ mem_range_self (Hd.curves.base ⟨0, Hd.numBasepoints_pos⟩)
  have : ConnectedSpace M.carrier := by
    have := hs.isHandlebody_left.connectedSpace
    have := hs.isHandlebody_right.connectedSpace
    have : Nonempty M.carrier := ⟨ι (Hd.curves.base ⟨0, Hd.numBasepoints_pos⟩)⟩
    refine connectedSpace_iff_univ.2 ⟨univ_nonempty, ?_⟩
    rw [← hs.union_eq_univ]
    exact IsPreconnected.union _ hp.1 hp.2 (isPreconnected_iff_preconnectedSpace.2 inferInstance)
      (isPreconnected_iff_preconnectedSpace.2 inferInstance)
  refine ⟨g, g, n, ⟨upper, lower, s⟩, g,
    ⟨{ surface := Hd.toClosedSurface
       connectedSpace := inferInstance
       lowerCurve := a.curve
       upperCurve := b.curve
       pairwise_disjoint_lower := fun _ _ h => a.isCutSystem.1 h
       pairwise_disjoint_upper := fun _ _ h => b.isCutSystem.1 h
       isTransverse := fun i j => hab j i
       lowerTime := tA
       upperTime := tB
       isCrossingCode := hcode
       lowerSystem := a
       upperSystem := b
       lowerIndex := id
       upperIndex := id
       lowerCurve_lowerIndex := fun _ => rfl
       upperCurve_upperIndex := fun _ => rfl
       incl := ι
       low := U
       high := V
       isEmbedding_incl := hsm.isEmbedding
       isClosed_low := hs.isClosed_left
       isClosed_high := hs.isClosed_right
       union_eq_univ := hs.union_eq_univ
       range_incl := hr
       cuttingMap_low := hs.nonempty_cuttingMap_left hU (hconn a)
       cuttingMap_high := hs.nonempty_cuttingMap_right hV (hconn b)
       boundsDiscSystem_low := hU
       boundsDiscSystem_high := hV
       areOrientedHomeomorphic := fun M' N φ Ψ hφ hΨ hlow hhigh => ?_ }⟩, ?_⟩
  · obtain ⟨y⟩ := (inferInstance : Nonempty Hd.toClosedSurface.carrier)
    obtain ⟨ν, h1, h2, h3⟩ := hν y
    exact SplittingNode.areOrientedHomeomorphic_of_normal hφ hΨ hlow hhigh hsm.contMDiff y h1 h2 h3
  · simp [CodeValue.normalised, codeValue, div_eq_inv_mul]

end Canon.Kuperberg

end
