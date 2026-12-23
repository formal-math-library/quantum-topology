import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.QuantumInvariant.CGP.Extension

/-!
# Compatibility and admissibility pass along diffeomorphisms

## Main results

* `Canon.ColouredTriple.IsDiffeomorphic.connectedSpace`
* `Canon.ColouredTriple.IsCompatible.of_isDiffeomorphic`
* `Canon.ColouredTriple.IsAdmissible.of_isDiffeomorphic`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r}

/-- Diffeomorphic triples are connected together. -/
theorem IsDiffeomorphic.connectedSpace (h : X.IsDiffeomorphic Y)
    (hc : ConnectedSpace X.manifold.carrier) : ConnectedSpace Y.manifold.carrier := by
  obtain ⟨φ, -⟩ := h
  exact φ.toHomeomorph.surjective.connectedSpace φ.continuous

/-- A triple diffeomorphic to a compatible one is compatible. -/
theorem IsCompatible.of_isDiffeomorphic (hX : X.IsCompatible) (h : X.IsDiffeomorphic Y) :
    Y.IsCompatible := by
  obtain ⟨φ, ho, hc, f, hf, hω⟩ := h
  intro e γ hγ
  obtain ⟨e', ρ, hρ, hρc, hD, hcol, hcur⟩ := hc.symm.exists_strand e
  have hmem : ∀ w, φ.symm (γ w) ∈ X.graph.imageᶜ := fun w hm => (γ w).2 <| by
    rw [← φ.apply_symm_apply (γ w).1]
    exact hc.image_eq.subset (mem_image_of_mem _ hm)
  let γ₀ : C(Circle, ↥X.graph.imageᶜ) :=
    ⟨fun w => ⟨φ.symm (γ w), hmem w⟩,
      (φ.symm.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
  have hγ₀ : IsMeridianLoop X.manifold.orientation X.graph.image (X.graph.curve e')
      (X.graph.domain e') γ₀ :=
    hγ.map_isLocalDiffeomorph φ.symm.isLocalDiffeomorph φ.symm.injective ho.symm_diffeomorph
      (fun y => ⟨fun hm => by
        rw [← φ.apply_symm_apply y]
        exact hc.image_eq.subset (mem_image_of_mem _ hm),
        fun hm => hc.symm.image_eq.subset (mem_image_of_mem _ hm)⟩) hρ hρc hD hcur
      fun w => rfl
  have hfγ : f.comp γ₀ = γ := ContinuousMap.ext fun w =>
    Subtype.ext ((hf _).trans (φ.apply_symm_apply _))
  rw [← hfγ, ← singularHomologyMap_loopHomologyClass, hω, ← hcol]
  exact hX e' γ₀ hγ₀

/-- A connected triple diffeomorphic to an admissible one is admissible. -/
theorem IsAdmissible.of_isDiffeomorphic (hX : X.IsAdmissible) (h : X.IsDiffeomorphic Y)
    (hc : ConnectedSpace Y.manifold.carrier) : Y.IsAdmissible := by
  refine ⟨hX.1.of_isDiffeomorphic h, fun y => ?_⟩
  have huniv : connectedComponent y = univ :=
    PreconnectedSpace.connectedComponent_eq_univ y
  obtain ⟨φ, -, hcar, f, hf, hω⟩ := h
  rcases hX.2 (φ.symm y) with ⟨e, he, -⟩ | ⟨γ, -, hγ⟩
  · obtain ⟨e', -, -, -, -, hcol, -⟩ := hcar.exists_strand e
    exact .inl ⟨e', hcol ▸ he, huniv ▸ mem_univ _⟩
  · refine .inr ⟨f.comp γ, huniv ▸ mem_univ _, fun m => ?_⟩
    rw [← singularHomologyMap_loopHomologyClass, hω]
    exact hγ m

end Canon.ColouredTriple

end
