/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Topology.ThreeManifold.Moise.Proofs.Collar.PushFamily
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.CollarExtension

/-!
# A three-manifold with boundary as a smooth domain

Every topological three-manifold, possibly with boundary, is homeomorphic to a closed domain with
smooth boundary in a smooth three-manifold without boundary.

Route: the manifold is the part below height one of its open collar extension, smoothed so that
the height is a coordinate at that level.

## Main results

* `Manifold3.exists_smoothDomain`
-/

open Set Filter Topology Canon
open scoped Manifold ContDiff

universe u

namespace Manifold3

/-- A topological three-manifold is homeomorphic to a closed subset of a smooth three-manifold
without boundary which near each of its points is a neighbourhood or a half-space of a chart. -/
theorem exists_smoothDomain {M : Type u} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X), IsManifold (𝓡 3) ∞ X ∧
      ∃ D : Set X, IsClosed D ∧
        (∀ x ∈ D, D ∈ 𝓝 x ∨ ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X, x ∈ φ.source ∧
          ∀ q ∈ φ.source, q ∈ D ↔ 0 ≤ φ q 0) ∧
        Nonempty (D ≃ₜ M) := by
  have h := hM.toOther
  have := h.t2Space
  have := h.secondCountable
  obtain ⟨cs, hcs, hlevel⟩ := exists_smoothStructure_collarExtension h
  obtain ⟨f⟩ := OpenCollarExtension.nonempty_homeomorph_below_one h
  refine ⟨OpenCollarExtension 3 M, inferInstance, inferInstance,
    IsInducing.subtypeVal.secondCountableTopology, cs, hcs,
    OpenCollarExtension.below 3 (fun _ => (1 : ℝ)),
    OpenCollarExtension.isClosed_below continuous_const, fun z hz => ?_, ⟨f.symm⟩⟩
  rcases (show z.1.2 ≤ 1 from hz).lt_or_eq with hlt | heq
  · exact Or.inl (Filter.mem_of_superset ((isOpen_lt (continuous_snd.comp continuous_subtype_val)
      continuous_const).mem_nhds hlt) fun q hq => le_of_lt (α := ℝ) hq)
  · obtain ⟨φ, hφ, hzφ, hval⟩ := hlevel z heq
    refine Or.inr ⟨φ, hφ, hzφ, fun q hq => ?_⟩
    rw [hval q hq, sub_nonneg]
    exact Iff.rfl

end Manifold3
