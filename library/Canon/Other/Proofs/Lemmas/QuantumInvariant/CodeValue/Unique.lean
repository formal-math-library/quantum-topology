import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Computes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.NodeValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.Family
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Node

/-!
# A manifold has one number

A diagram of a manifold gives a node of an oriented manifold diffeomorphic to it whose side value
is the normalised value of the code. All nodes have one side value, so all diagrams of a manifold
give one number.

## Main results

* `CodeDiagram.connectedSpace_manifold`: only connected manifolds have diagrams;
* `CodeDiagram.exists_node`: the node of a diagram;
* `CodeValue.Computes.unique`: a manifold has at most one number.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

universe u

variable {M : ClosedOrientedManifold 3} {g₁ g' n g : ℕ} {c : CrossingCode g₁ g' n}

namespace CodeDiagram

/-- A manifold with a diagram is connected: both sides are images of balls and share the
surface. -/
theorem connectedSpace_manifold (D : CodeDiagram M c g) : ConnectedSpace M.carrier := by
  have := D.connectedSpace
  obtain ⟨p⟩ := (inferInstance : Nonempty D.surface.carrier)
  have hp : D.incl p ∈ D.low ∩ D.high := D.range_incl ▸ mem_range_self p
  obtain ⟨PU⟩ := D.cuttingMap_low
  obtain ⟨PV⟩ := D.cuttingMap_high
  have hlow : IsPreconnected D.low :=
    PU.image_eq ▸ (convex_closedBall 0 1).isPreconnected.image _ PU.continuousOn_toFun
  have hhigh : IsPreconnected D.high :=
    PV.image_eq ▸ (convex_closedBall 0 1).isPreconnected.image _ PV.continuousOn_toFun
  have : Nonempty M.carrier := ⟨D.incl p⟩
  refine connectedSpace_iff_univ.2 ⟨univ_nonempty, ?_⟩
  rw [← D.union_eq_univ]
  exact IsPreconnected.union _ hp.1 hp.2 hlow hhigh

variable {k : Type u} [Field k] (E : CodeValue k)

/-- The normalised value of a diagram is the side value of a node in a manifold diffeomorphic to
the given one with the same orientation. -/
theorem exists_node (D : CodeDiagram M c g) :
    ∃ (M' : ClosedOrientedManifold 3) (N : SplittingNode M')
      (Φ : M'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier),
      IsOrientationPreserving M'.orientation M.orientation Φ ∧
        CodeValue.IsSideValue E M' N.middle.lowSide N.genus (E.normalised c g) := by
  have := D.connectedSpace
  have := D.connectedSpace_manifold
  obtain ⟨PU⟩ := D.cuttingMap_low
  obtain ⟨PV⟩ := D.cuttingMap_high
  set a := D.lowerSystem
  set b := D.upperSystem
  obtain ⟨M', N, φ, Ψ, hφ, hgN, hx, hy, hΨ, hlow, hhigh⟩ := a.exists_node_homeomorph b
    D.isEmbedding_incl D.isClosed_low D.isClosed_high D.union_eq_univ D.range_incl PU PV
  have : ConnectedSpace M'.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  obtain ⟨e, he⟩ := D.areOrientedHomeomorphic M' N φ Ψ hφ hΨ hlow hhigh
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_homeomorph M'.orientation M.orientation e he
  refine ⟨M', N, Φ, hΦ, ?_⟩
  have hab : ∀ i j, (a.curve j).IsTransverse (b.curve i) := fun i j => by
    rw [← D.lowerCurve_lowerIndex, ← D.upperCurve_upperIndex]
    exact D.isTransverse _ _
  obtain ⟨z, hz⟩ := CodeValue.exists_isCurveValue (E := E) D.surface.orientation
    (CodeValue.pairwise_disjoint_curve a) (CodeValue.pairwise_disjoint_curve b) hab
  have hfull := (hz.of_cutVertex_lower a D.lowerCurve_lowerIndex D.pairwise_disjoint_lower
      (CodeValue.pairwise_disjoint_curve b) (fun i j => D.upperCurve_upperIndex i ▸
        D.isTransverse (D.upperIndex i) j) b.containsCutSystem).of_cutVertex_upper b
    D.upperCurve_upperIndex D.pairwise_disjoint_lower D.pairwise_disjoint_upper D.isTransverse
    (a.containsCutSystem_of_eq D.lowerCurve_lowerIndex)
  have hv : E.value c = E.upperFactor ^ (g₁ - g) * (E.lowerFactor ^ (g' - g) * z) :=
    CodeValue.IsCurveValue.unique ⟨n, c.upper, c.lower, c.isPositive, D.lowerTime, D.upperTime,
      D.isCrossingCode, rfl⟩ hfull
  have hn : E.normalised c g = (E.handleFactor ^ g)⁻¹ * z := by
    have := E.lowerFactor_ne_zero
    have := E.upperFactor_ne_zero
    have := E.handleFactor_ne_zero
    rw [CodeValue.normalised, hv]
    field_simp
  have hrange : ∀ (v : CutVertex g D.surface.carrier) (i : Fin g),
      (fun p => N.middle.collar (p, 0)) '' ((v.map φ).curve i).range =
        (fun p => N.middle.collar (φ p, 0)) '' (v.curve i).range := fun v i => by
    rw [CutVertex.range_map_curve, image_image]
  rw [hn, hgN]
  exact ⟨N.middle.surface, N.middle.collar, a.map φ, b.map φ, N.middle.connectedSpace,
    N.middle.isSideCollar, N.middle.preservesOrientation, by simpa only [hrange] using hx,
    by simpa only [hrange] using hy, b.map φ, z, .refl _,
    fun i j => (hab i j).mapDiffeomorph φ, hz.mapDiffeomorph φ hφ, rfl⟩

end CodeDiagram

namespace CodeValue

variable {k : Type u} [Field k] {E : CodeValue k} {x y : k}

/-- Only connected manifolds have a number. -/
theorem Computes.connectedSpace (h : E.Computes M x) : ConnectedSpace M.carrier := by
  obtain ⟨g₁, g', n, c, g, ⟨D⟩, -⟩ := h
  exact D.connectedSpace_manifold

/-- A manifold has at most one number: all its diagrams give the same. -/
theorem Computes.unique (hx : E.Computes M x) (hy : E.Computes M y) : x = y := by
  have := hx.connectedSpace
  obtain ⟨_, _, _, c₁, g₁, ⟨D₁⟩, rfl⟩ := hx
  obtain ⟨_, _, _, c₂, g₂, ⟨D₂⟩, rfl⟩ := hy
  obtain ⟨M₁, N₁, Φ₁, h₁, hv₁⟩ := D₁.exists_node E
  obtain ⟨M₂, N₂, Φ₂, h₂, hv₂⟩ := D₂.exists_node E
  have : ConnectedSpace M₂.carrier :=
    Φ₂.symm.toHomeomorph.surjective.connectedSpace Φ₂.symm.continuous
  exact SplittingNode.eq_of_isSideValue_of_diffeomorph (Φ₁.trans Φ₂.symm)
    (IsOrientationPreserving.comp (f := Φ₁) (g := Φ₂.symm) h₂.symm_diffeomorph h₁
      (Φ₂.symm.mdifferentiable (by simp)) (Φ₁.mdifferentiable (by simp))) hv₁ hv₂

end CodeValue

end Canon

end
