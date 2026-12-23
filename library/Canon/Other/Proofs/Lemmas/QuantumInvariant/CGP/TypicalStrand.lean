import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.DoubleModificationExists
import Canon.Other.Proofs.QuantumInvariant.CGP.Triple

/-!
# Compatible triples with a strand of non-integral degree

The class of a compatible triple with a strand whose colour has no integral degree takes a value
that is no integer, on the meridian of that strand.

## Main results

* `Canon.ColouredTriple.IsCompatible.exists_omega_ne_int_of_degree`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}

/-- A compatible triple with a strand whose colour has no integral degree has a non-integral
value on some loop. -/
theorem IsCompatible.exists_omega_ne_int_of_degree (hX : X.IsCompatible) {e : X.graph.Strand}
    (he : ∀ g, weightDegree g (X.graph.strandColour e) →
      ∀ m : ℤ, g ≠ QuotientAddGroup.mk (m : ℂ)) :
    ∃ γ : C(Circle, ↥X.graph.imageᶜ),
      ∀ m : ℤ, X.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ) := by
  obtain ⟨t, ht⟩ : (interior (X.graph.domain e)).Nonempty := by
    rcases e with i | i
    · exact ⟨0, by simp [EmbeddedRibbonGraph.domain]⟩
    · refine ⟨1 / 2, ?_⟩
      show (1 / 2 : ℝ) ∈ interior (Icc (0 : ℝ) 1)
      rw [interior_Icc]
      constructor <;> norm_num
  obtain ⟨φ, s, hφ, -, -, hint⟩ :=
    X.graph.exists_meridianChart X.manifold.orientation ht univ_mem
  obtain ⟨μ, -, hμw⟩ := hφ.exists_loop
  have hd := hX e μ ⟨φ, hφ.localDiffeomorph, hφ.injective, hφ.oriented, hφ.mem_iff,
    ⟨s, hφ.strictMono, hφ.continuous_param, fun z => ⟨interior_subset (hint z), hφ.axis z⟩⟩, hμw⟩
  exact ⟨μ, he _ hd⟩

end Canon.ColouredTriple

end
