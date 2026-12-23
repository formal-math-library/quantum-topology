/-
Hyperbolic space and its open subsets as hyperbolic manifolds.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.Lemmas.Hyperbolic.ManifoldStructure

/-!
# Hyperbolic space as a hyperbolic manifold

Hyperbolic space `Hᵈ` is itself a hyperbolic manifold, with the identity as a chart, and so is
every open subset `U` of `Hᵈ`, with its inclusion as a chart. The charts that are compatible with
the given one are the maps that agree near each point with an isometry of `Hᵈ`.

## Main definitions

* `Published3.Hyperbolic.spaceStructure d`: hyperbolic space of dimension `d` as a hyperbolic
  manifold.
* `Published3.Hyperbolic.openStructure U`: an open subset `U` of hyperbolic space as a hyperbolic
  manifold.
-/

namespace Published3.Hyperbolic

open Topology _root_.Hyperbolic

/-- Hyperbolic space `Hᵈ` as a hyperbolic manifold. Its charts are the homeomorphisms between open
subsets of `Hᵈ` that agree near each point with an isometry of `Hᵈ`. The identity of `Hᵈ` is a
chart, and this is the only hyperbolic structure of which it is one.

See more: thurston-gt3m-notes p.39 ; thurston-gt3m-notes p.37
Convention: the structure is given by its maximal atlas; the isometry with which a chart agrees may vary from point to point. -/
def spaceStructure (d : ℕ) : ManifoldStructure d (Space d) where
  atlas := {φ | ∀ x ∈ φ.source, ∃ g : Space d ≃ᵢ Space d, ∀ᶠ y in 𝓝 x, φ y = g y}
  exists_mem_atlas x :=
    ⟨.refl _, fun _ _ => ⟨1, .of_forall fun _ => rfl⟩, Set.mem_univ x⟩
  compatible φ hφ ψ hψ x hx := by
    obtain ⟨g, hg⟩ := hφ x hx.1
    obtain ⟨h, hh⟩ := hψ x hx.2
    refine ⟨h * g⁻¹, ?_⟩
    filter_upwards [hg, hh] with y hy hy'
    rw [hy, hy']
    exact congrArg h (g.symm_apply_apply y).symm
  maximal φ hφ x hx :=
    hφ (.refl _) (fun _ _ => ⟨1, .of_forall fun _ => rfl⟩) x ⟨hx, Set.mem_univ x⟩
  t2Space := inferInstance
  secondCountableTopology := inferInstance

/-- An open subset `U` of hyperbolic space `Hᵈ` as a hyperbolic manifold. Its charts are the
homeomorphisms from open subsets of `U` onto open subsets of `Hᵈ` that agree near each point with
an isometry of `Hᵈ`. The inclusion of `U` in `Hᵈ` is a chart, and the structure is the one that
the inclusion induces on `U`.

See more: thurston-gt3m-notes p.45 ; thurston-gt3m-notes p.37
Convention: the structure is given by its maximal atlas; the isometry with which a chart agrees may vary from point to point; `U` may be empty. -/
def openStructure {d : ℕ} (U : TopologicalSpace.Opens (Space d)) : ManifoldStructure d U where
  atlas := {φ | ∀ x ∈ φ.source, ∃ g : Space d ≃ᵢ Space d, ∀ᶠ y in 𝓝 x, φ y = g y}
  exists_mem_atlas x :=
    ⟨U.openPartialHomeomorphSubtypeCoe ⟨x⟩, fun _ _ => ⟨1, .of_forall fun _ => rfl⟩,
      Set.mem_univ x⟩
  compatible φ hφ ψ hψ x hx := by
    obtain ⟨g, hg⟩ := hφ x hx.1
    obtain ⟨h, hh⟩ := hψ x hx.2
    refine ⟨h * g⁻¹, ?_⟩
    filter_upwards [hg, hh] with y hy hy'
    rw [hy, hy']
    exact congrArg h (g.symm_apply_apply (y : Space d)).symm
  maximal φ hφ x hx :=
    hφ (U.openPartialHomeomorphSubtypeCoe ⟨x⟩) (fun _ _ => ⟨1, .of_forall fun _ => rfl⟩) x
      ⟨hx, Set.mem_univ x⟩
  t2Space := inferInstance
  secondCountableTopology := inferInstance

end Published3.Hyperbolic
