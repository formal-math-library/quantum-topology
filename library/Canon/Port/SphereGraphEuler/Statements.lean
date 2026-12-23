import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Surface.EmbeddedSphereGraph
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Euler's formula for graphs in the sphere
-/

namespace Surface.EmbeddedSphereGraph

open AlgebraicTopology

universe u v

/-- Euler's formula for graphs embedded in the 2-sphere. If the graph has finitely many vertices,
at least one, finitely many darts, a dart at every vertex and finitely many faces, then the Euler
characteristics `χ R` of the faces are at most one and satisfy `2|V| - |D| + 2 ∑ χ R = 4`, a face
with `χ R = 1` has connected complement, and all darts beside one such face lie in one cycle of
the face-tracing permutation.

Catalogue: qt-thm-w-port-exists-eulerchar -/
theorem exists_eulerChar {V : Type u} {D : Type v} [Finite V] [Nonempty V] [Finite D]
    (G : EmbeddedSphereGraph V D) (hbase : Function.Surjective G.base) (hF : G.faces.Finite) :
    (∀ R ∈ G.faces, eulerCharacteristic ↥R ≤ 1) ∧
      2 * (Nat.card V : ℤ) - Nat.card D + 2 * ∑ R ∈ hF.toFinset, eulerCharacteristic ↥R = 4 ∧
      (∀ R ∈ G.faces, eulerCharacteristic ↥R = 1 → IsConnected Rᶜ) ∧
      ∀ d d', eulerCharacteristic ↥(G.face d) = 1 → G.face d' = G.face d →
        G.faceStep.SameCycle d d' :=
  sorry

end Surface.EmbeddedSphereGraph
