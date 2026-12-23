/-
The setting of the quantum SU(n) representations of mapping classes.
-/
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs
import Canon.QuantumRep.SUn.Representation.Proofs.Markings

/-!
# The setting of the quantum `SU(n)` representations

In genus two the hyperelliptic mapping classes exist and have order two.

## Main results

* `QuantumRep.SUn.hyperelliptic_genus_two`: hyperelliptic classes in genus two.
-/

noncomputable section

open scoped Manifold ContDiff

namespace QuantumRep.SUn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g)

/-- A closed oriented surface of genus two has hyperelliptic classes, and each has order two. -/
theorem hyperelliptic_genus_two (hg : g = 2) :
    (∃ H, Surface.IsHyperellipticInvolution Sg H) ∧
      ∀ H : Surface.Mod Sg.orientation (∅ : Set S),
        Surface.IsHyperellipticInvolution Sg H → orderOf H = 2 := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  obtain ⟨-, -, -, -, h⟩ := QuantumRep.asymptotic_faithfulness_proved Sg
  exact ⟨(h (Or.inr hg)).1, fun H hH => ((h (Or.inr hg)).2 H hH).1⟩

end QuantumRep.SUn
