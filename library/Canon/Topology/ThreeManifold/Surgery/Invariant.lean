import Canon.RingTheory.HopfAlgebra.Transmutation
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic
import Canon.Topology.Knot.BottomTangle.UniversalInvariant

/-!
# Bead values of bottom tangle diagrams

Given a finite expansion `R = ∑ r'_a ⊗ r''_a`, every label met along a component of a bottom
tangle diagram contributes a power of the antipode of one leg of `R`, or a power of a chosen
unit `κ`.  Multiplying these along the components and applying a functional gives the bare
number that is normalised into a Hennings value of a bottom tangle diagram.  The calculus on
sliced link diagrams is `Hennings.graphicalValue`; here the link is given by a bottom tangle.

## Main definitions

* `HopfAlgebra.diagramBead`: the bead of a label.
* `hkrValue`: the sum over states of the products of the functional on the words of beads.
-/

open scoped TensorProduct

noncomputable section

namespace HopfAlgebra

/-- A bead on a diagram with `n` crossings: either a leg of `R` at a crossing, raised by a power
of the antipode, or a power of the unit `κ`. -/
abbrev DiagramBead (n : ℕ) : Type := (Fin n × Bool × ℤ) ⊕ ℤ

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- The element carried by a bead when crossing `j` takes the term `s j` of the expansion. -/
def diagramBeadValue (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (κ : Hˣ) {A : Type*}
    (r' r'' : A → H) {n : ℕ} (s : Fin n → A) : DiagramBead n → H
  | .inl (j, b, p) => (antipodeEquiv hS ^ p) (if b then r'' (s j) else r' (s j))
  | .inr p => ((κ ^ p : Hˣ) : H)

/-- The bead of a label.  A positive crossing puts the first leg of `R` on string `0` and the
second on string `1`; a negative one puts the second on string `0` and the antipode of the first
on string `1`; an upward string takes one more antipode.  A turn run left to right carries `κ`
at a minimum and `κ⁻¹` at a maximum, the other turns carry `1`. -/
def diagramBead {n : ℕ} (D : BottomTangleDiagram n) :
    FundamentalTangle.Label → DiagramBead D.crossings.length
  | .crossing c s up =>
    if h : c < D.crossings.length then
      if D.crossings[c] = .positive then .inl (⟨c, h⟩, s == 1, if up then 1 else 0)
      else .inl (⟨c, h⟩, s == 0, (if s = 1 then 1 else 0) + if up then 1 else 0)
    else .inr 0
  | .turn isMax true => .inr (if isMax then -1 else 1)
  | .turn _ false => .inr 0

end HopfAlgebra

open HopfAlgebra in
/-- The bare bead value of a bottom tangle diagram: the sum over the states of the product over
the components of `integral` applied to the beads, the last one met standing leftmost. -/
def hkrValue {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (κ : Hˣ)
    (integral : Module.Dual k H) {A : Type*} [Fintype A] (r' r'' : A → H) (R : H ⊗[k] H)
    (_hR : ∑ a, r' a ⊗ₜ[k] r'' a = R) {n : ℕ} (D : BottomTangleDiagram n) : k :=
  ∑ s : Fin D.crossings.length → A, ∏ i,
    integral ((D.word i).reverse.map (diagramBeadValue hS κ r' r'' s ∘ diagramBead D)).prod
