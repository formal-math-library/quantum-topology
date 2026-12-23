import Canon.Diagram.BottomClosure
import Canon.Hadic.Antipode
import Canon.Hadic.BottomTangleInvariant
import Canon.Hadic.RibbonElement
import Canon.Hopf.QuantumTrace

/-!
# Quantum link invariants from the universal invariant

A ribbon Hopf algebra attaches to a bottom tangle `T` its universal invariant `J_T`.  Modules that
colour the components turn it into a power series: the quantum trace in the module of each
component is applied to the tensor factor of that component.  This power series is the quantum
invariant of the closure of `T`, a framed link in the 3-sphere, coloured by the modules.

## Main definition

* `TopologicalHopfAlgebra.IsQuantumLinkInvariant`: the values of this invariant.
-/

open PowerSeries
open scoped Manifold

namespace TopologicalHopfAlgebra

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The power series `c` is the quantum invariant of the framed link `L` in the 3-sphere, whose
`i`-th component is coloured by the module `V i`, for a topological ribbon Hopf algebra `A` with
universal R-matrix `R` and ribbon element `r`.  The modules are free of finite rank over `k⟦X⟧`,
and `A` acts on `V i` through `ρ i`.  The relation says that `L` is the closure of a bottom tangle
`T` with

`(tr_q^{V 0} ⊗̂ ⋯ ⊗̂ tr_q^{V (n - 1)}) (J_T) = c`.

Here `J_T` is the universal invariant of `T`, and `tr_q^V (x)`, the quantum trace, is the trace of
`g x` in `V` for the balancing element `g = u r⁻¹`, where `u` is the Drinfeld element of `R`.

The components of `L` are numbered and directed, as those of the bottom tangle are.  Operations
`Δ`, `ε`, `S` that make `A` no topological Hopf algebra, and elements `R` and `r` that are no
universal R-matrix with a ribbon element, have no invariants.

See more: habiro-le-unified-simple-lie p.20
Convention: a relation between coloured links and power series: that all bottom tangles with the closure `L` give the same power series is a theorem and no part of the definition. -/
def IsQuantumLinkInvariant (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧)
    (S : A →ₗ[k⟦X⟧] A) (R : Hadic.completedTensor k A A) (r : A) {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k⟦X⟧ (V i)]
    [∀ i, Module.Free k⟦X⟧ (V i)] [∀ i, Module.Finite k⟦X⟧ (V i)]
    (ρ : ∀ i, A →ₐ[k⟦X⟧] Module.End k⟦X⟧ (V i)) (c : k⟦X⟧) : Prop :=
  Hadic.IsAntipode k Δ ε S ∧ Hadic.IsRibbonElement k Δ ε S R r ∧
    ∃ w : List (List Diagram.Elementary), Diagram.Sliced.IsClosureLink w n L ∧
      Hadic.completedPowerForm k
        (fun i => Hopf.quantumCharacter (ρ i) (Hadic.drinfeldElement k S R * Ring.inverse r))
        (Hadic.bottomTangleInvariant k S R (Hadic.drinfeldElement k S R * Ring.inverse r) w n) = c

end TopologicalHopfAlgebra
