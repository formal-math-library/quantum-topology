import Canon.CombinatorialMap.Chain
import Canon.CombinatorialMap.SquareTorus
import Canon.Quantum.Entropy
import Canon.Quantum.GroundSpace
import Canon.TensorCat.QuantumDimension
import Canon.TensorCat.ToricCode
import Canon.TensorCat.ToricCode.Rigid
import Canon.TensorCat.TotalQuantumDimension
import Canon.ToricCode
import Canon.ToricCode.Region
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Topological entanglement entropy of the toric code: statement
-/

namespace ToricCode

open CategoryTheory MonoidalCategory CombinatorialMapB

/-- Topological entanglement entropy of the toric code. On the `L × L` torus, `L ≥ 3`, the ground
space of `H = -∑ A_s - ∑ B_p` is the non-zero common fixed space of all `A_s` and `B_p`. For
`1 ≤ a, b ≤ L - 2` the edges `Λ` of an `a × b` rectangle, the sides of its faces, are the edges with
both end points in its block of `(a + 1) × (b + 1)` vertices; the union of its closed squares in the
torus `(ℝ/Lℤ)²` is homeomorphic to the closed disc; and its boundary, the sum modulo 2 of the
boundaries of its faces, is a closed path of `n = 2 (a + b)` edges through distinct vertices. Every
unit ground state has entanglement entropy exactly `n log 2 - log 2` on `Λ`, so `α = log 2` and
`γ = log 2 = log D`: the toric code category has four simple objects, each of quantum dimension `1`,
and its total quantum dimension `D` is `2`.

Catalogue: qt-thm-w-topological-entanglement-entropy-of-the-z-2-tori
First proved or stated (we believe): Hamma, Ionicioiu, Zanardi (2005), Ground state entanglement and geometric entropy in the Kitaev model. -/
theorem topologicalEntanglementEntropy (L : ℕ) [NeZero L] (hL : 3 ≤ L) (a b : ℕ) (ha : 1 ≤ a)
    (ha' : a ≤ L - 2) (hb : 1 ≤ b) (hb' : b ≤ L - 2) (v : ZMod L × ZMod L) :
    Quantum.groundSpace (hamiltonian L 1 1) = codeSpace L ∧
    codeSpace L ≠ ⊥ ∧
    (∀ e, e ∈ rectangleEdges v a b ↔
      ∀ d, (squareTorus L).edge d = e → ∃ x ≤ a, ∃ y ≤ b,
        (squareTorus L).vert d = (v.1 + (x : ZMod L), v.2 + (y : ZMod L))) ∧
    Nonempty (closedRegion (rectangleFaces v a b) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    (∃ γ w, (squareTorus L).IsPath γ w w ∧ (γ.map (squareTorus L).vert).Nodup ∧
      γ.length = 2 * (a + b) ∧
      (squareTorus L).pathChain γ = ∑ p ∈ rectangleFaces v a b, (squareTorus L).dual.star p) ∧
    (∀ ψ ∈ codeSpace L, ‖ψ‖ = 1 →
      Quantum.vonNeumannEntropy (Quantum.reducedState (rectangleEdges v a b) ψ) =
        (2 * (a + b) : ℕ) * Real.log 2 - Real.log 2) ∧
    TensorCat.rank TensorCat.ToricCode.1 = 4 ∧
    (∀ c : TensorCat.SimpleClass TensorCat.ToricCode.1,
      TensorCat.quantumDimension ℂ TensorCat.ToricCode.2.2.2.2.2.2 c.out = 1) ∧
    TensorCat.totalQuantumDimension TensorCat.ToricCode.2.2.2.2.2.2 = 2 :=
  sorry

end ToricCode
