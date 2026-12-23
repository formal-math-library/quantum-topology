import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.NodeSystems
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DiscImage
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.SystemValue

/-!
# The value of one side of a splitting

An open set of an oriented three-manifold with a collar of its frontier and maximal cut systems of
the frontier bounding disjoint discs on the two sides has the number of the two systems.

## Main definitions

* `CodeValue.IsSideValue E M U g z`: `z` is the number of the side `U` of genus `g`.

## Main results

* `IsSideValue.image`: orientation-preserving diffeomorphisms keep it;
* `SplittingNode.exists_isSideValue`: every node has one.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon.CodeValue

universe u

variable {k : Type u} [Field k] (E : CodeValue k)

/-- `z` is the number of two systems of `g` curves on the surface of an oriented collar of `U`,
the first bounding disjoint discs in `U` and the second outside it. -/
def IsSideValue (M : ClosedOrientedManifold 3) (U : Set M.carrier) (g : ℕ) (z : k) : Prop :=
  ∃ (S : ClosedOrientedManifold 2) (C : S.carrier × ℝ → M.carrier) (x y : CutVertex g S.carrier),
    ConnectedSpace S.carrier ∧ IsSideCollar C U ∧
      IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real) M.orientation C ∧
      BoundDisjointDiscsIn U (fun i => (fun p => C (p, 0)) '' (x.curve i).range) ∧
      BoundDisjointDiscsIn (closure U)ᶜ (fun i => (fun p => C (p, 0)) '' (y.curve i).range) ∧
      IsSystemValue E S.orientation x y z

variable {E} {M M' : ClosedOrientedManifold 3} {U : Set M.carrier} {g : ℕ} {z : k}

/-- An orientation-preserving diffeomorphism keeps the number of a side. -/
theorem IsSideValue.image (h : IsSideValue E M U g z)
    (f : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier)
    (hf : IsOrientationPreserving M.orientation M'.orientation f) :
    IsSideValue E M' (f '' U) g z := by
  obtain ⟨S, C, x, y, hS, hC, hCo, hx, hy, hz⟩ := h
  refine ⟨S, f ∘ C, x, y, hS, hC.image f, IsOrientationPreserving.comp hf hCo
    (f.mdifferentiable (by simp)) (hC.isLocalDiffeomorph.mdifferentiable (by simp)),
    ?_, ?_, hz⟩
  · simp only [show (fun p => (f ∘ C) (p, 0)) = f ∘ fun p => C (p, 0) from rfl, image_comp]
    exact hx.image isOpen_univ (subset_univ _) (fun _ => subset_univ _)
      (fun p _ => f.isLocalDiffeomorph p) f.injective.injOn (mapsTo_image f U)
  · simp only [show (fun p => (f ∘ C) (p, 0)) = f ∘ fun p => C (p, 0) from rfl, image_comp]
    refine hy.image isOpen_univ (subset_univ _) (fun _ => subset_univ _)
      (fun p _ => f.isLocalDiffeomorph p) f.injective.injOn fun p hp => ?_
    rw [show closure (f '' U) = f '' closure U from (f.toHomeomorph.image_closure U).symm]
    exact fun h => hp (f.injective.mem_set_image.1 h)

/-- A node has a number. -/
theorem _root_.Canon.SplittingNode.exists_isSideValue (N : SplittingNode M) :
    ∃ z : k, IsSideValue E M N.middle.lowSide N.genus z := by
  have := N.middle.connectedSpace
  obtain ⟨x, y, hx, hy⟩ := N.exists_systems
  obtain ⟨z, hz⟩ := exists_isSystemValue (E := E) N.middle.surface.orientation x y
  exact ⟨z, N.middle.surface, N.middle.collar, x, y, N.middle.connectedSpace,
    N.middle.isSideCollar, N.middle.preservesOrientation, hx, hy, hz⟩

end Canon.CodeValue

end
