import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Birth
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CommonFrontier
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.Stabilisation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.DiffeomorphImage
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.SystemInvariance

/-!
# One number for all splittings of a manifold

The number of a side does not depend on the collar and the systems by which it is computed, moves
and stabilisations keep it, and any two middle surfaces of a connected manifold are joined by
these. So all middle surfaces of diffeomorphic manifolds have one number.

## Main results

* `SplittingNode.isSideValue_unique`: the side below a node has one number;
* `SplittingNode.eq_of_isSideValue`: so do all nodes of a connected manifold;
* `SplittingNode.eq_of_isSideValue_of_diffeomorph`: and of diffeomorphic ones.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon

universe u

variable {k : Type u} [Field k] {E : CodeValue k}

namespace SplittingNode

variable {M M' : ClosedOrientedManifold 3}

/-- The side below a node has only one number. -/
theorem isSideValue_unique (N : SplittingNode M) {z z' : k}
    (h : CodeValue.IsSideValue E M N.middle.lowSide N.genus z)
    (h' : CodeValue.IsSideValue E M N.middle.lowSide N.genus z') : z = z' := by
  have := N.middle.connectedSpace
  have key : ∀ {z : k}, CodeValue.IsSideValue E M N.middle.lowSide N.genus z →
      ∃ x y : CutVertex N.genus N.middle.surface.carrier,
        BoundDisjointDiscsIn N.middle.lowSide
            (fun i => (fun p => N.middle.collar (p, 0)) '' (x.curve i).range) ∧
          BoundDisjointDiscsIn (closure N.middle.lowSide)ᶜ
            (fun i => (fun p => N.middle.collar (p, 0)) '' (y.curve i).range) ∧
          CodeValue.IsSystemValue E N.middle.surface.orientation x y z := by
    rintro z ⟨S, C, x, y, hS, hC, hCo, hx, hy, hz⟩
    obtain ⟨f, hf, hfC⟩ := hC.exists_levelDiffeomorph N.middle.isSideCollar hCo
      N.middle.preservesOrientation
    have hrim : ∀ T : Set S.carrier,
        (fun p => N.middle.collar (p, 0)) '' (f '' T) = (fun p => C (p, 0)) '' T := fun T => by
      rw [image_image]
      exact image_congr fun p _ => hfC p
    refine ⟨x.map f, y.map f, ?_, ?_, hz.map f hf⟩
    · simpa only [CutVertex.range_map_curve, hrim] using hx
    · simpa only [CutVertex.range_map_curve, hrim] using hy
  obtain ⟨x, y, hx, hy, hz⟩ := key h
  obtain ⟨x', y', hx', hy', hz'⟩ := key h'
  exact (hz.of_neutralPath ((N.isNeutralChain_of_boundDisjointDiscsIn rfl x x').1 hx hx')
    ((N.isNeutralChain_of_boundDisjointDiscsIn rfl y y').2 hy hy')).eq hz'

/-- Joined nodes have the same numbers. -/
theorem IsEdge.isSideValue_iff {N N' : SplittingNode M} (h : N.IsEdge N') (z : k) :
    CodeValue.IsSideValue E M N.middle.lowSide N.genus z ↔
      CodeValue.IsSideValue E M N'.middle.lowSide N'.genus z := by
  rcases h with ⟨hg, hm⟩ | ⟨hg, V, hV, hm⟩
  · obtain ⟨f, hf, hfU⟩ := hm.exists_diffeomorph
    rw [hg, ← hfU]
    refine ⟨fun h => h.image f hf, fun h => ?_⟩
    have := h.image f.symm hf.symm_diffeomorph
    rwa [f.symm_image_image] at this
  · obtain ⟨f, hf, hfV⟩ := hm.exists_diffeomorph
    have := N'.middle.connectedSpace
    obtain ⟨x', -⟩ := N'.exists_systems
    have hfwd : ∀ z : k, CodeValue.IsSideValue E M N.middle.lowSide N.genus z →
        CodeValue.IsSideValue E M N'.middle.lowSide N'.genus z := fun z h => by
      revert x'
      rw [hg]
      intro x'
      exact (h.image f hf).stabilise (hfV ▸ hV.image f) N'.middle.isSideCollar
        N'.middle.preservesOrientation x'
    obtain ⟨z₀, hz₀⟩ := N.exists_isSideValue (E := E)
    refine ⟨hfwd z, fun h => ?_⟩
    rw [N'.isSideValue_unique h (hfwd z₀ hz₀)]
    exact hz₀

/-- All nodes of a connected manifold have one number. -/
theorem eq_of_isSideValue [ConnectedSpace M.carrier] {N N' : SplittingNode M} {z z' : k}
    (h : CodeValue.IsSideValue E M N.middle.lowSide N.genus z)
    (h' : CodeValue.IsSideValue E M N'.middle.lowSide N'.genus z') : z = z' := by
  have key : ∀ A B : SplittingNode M, Relation.EqvGen IsEdge A B → ∀ w : k,
      (CodeValue.IsSideValue E M A.middle.lowSide A.genus w ↔
        CodeValue.IsSideValue E M B.middle.lowSide B.genus w) := fun A B hAB => by
    induction hAB with
    | rel A B e => exact e.isSideValue_iff
    | refl A => exact fun w => Iff.rfl
    | symm A B _ ih => exact fun w => (ih w).symm
    | trans A B C _ _ ih ih' => exact fun w => (ih w).trans (ih' w)
  exact N'.isSideValue_unique ((key N N' (eqvGen_isEdge N N') z).1 h) h'

/-- Nodes of diffeomorphic connected manifolds have one number. -/
theorem eq_of_isSideValue_of_diffeomorph [ConnectedSpace M'.carrier] {N : SplittingNode M}
    {N' : SplittingNode M'} (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier)
    (hφ : IsOrientationPreserving M.orientation M'.orientation φ) {z z' : k}
    (h : CodeValue.IsSideValue E M N.middle.lowSide N.genus z)
    (h' : CodeValue.IsSideValue E M' N'.middle.lowSide N'.genus z') : z = z' := by
  refine eq_of_isSideValue (N := N.map φ hφ) ?_ h'
  rw [lowSide_map, genus_map]
  exact h.image φ hφ

end SplittingNode

end Canon

end
