/-
The weight system of a Lie algebra on chord diagrams on strands.
-/
import Canon.Lemmas.ChordDiagram.LieStateSum
import Canon.Lemmas.Links3.StrandChord.StateSum
import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# The weight system of a Lie algebra on chord diagrams on strands

Let `L` be a Lie algebra with an invariant form and a basis that is orthonormal for it.  A state of
a chord diagram on strands gives a basis element to every chord; multiplying the elements met along
each strand in the universal enveloping algebra `U(L)` gives a tensor with one factor for each
strand.  The sum of these tensors over all states respects the four-term relations and is
multiplicative for stacking.

## Main definitions

* `Published3.strandLieWeight B hB b hb ι`: the weight system, a map of algebras from the chord
  diagrams on the strands `ι` to the tensor power of `U(L)` with one factor for each strand.
-/

noncomputable section

namespace Published3

open StrandChord
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis κ K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace strandLieWeight

variable (κ) in
/-- The states of a chord diagram on strands: the labellings of the end points of its chords by `κ`
that take the same value at the two end points of every chord.  Here `a i h` is the label of the end
point of height `h` on the strand `i`. -/
def states (D : Diagram ι) : Finset ((i : ι) → Fin (D.count i) → κ) :=
  {a | ∀ i h j k, s((i, ↑h), (j, ↑k)) ∈ D.chords → a i h = a j k}

/-- The sum over the states of a chord diagram of the tensors whose factor at a strand is the
product in `U(L)` of the basis elements at the end points on this strand, from the top to the
bottom. -/
def value (D : Diagram ι) : ⨂[K] _ : ι, UniversalEnvelopingAlgebra K L :=
  ∑ a ∈ states κ D, ⨂ₜ[K] i,
    (List.ofFn fun h => UniversalEnvelopingAlgebra.ι K (b (a i h))).reverse.prod

/-- The value of a diagram as a state sum over a set of chords. -/
theorem value_eq_stateSum (D : Diagram ι) : value b D =
    stateSum K (fun k => UniversalEnvelopingAlgebra.ι K (b k)) D.chords D.count 1 :=
  sum_states (fun k => UniversalEnvelopingAlgebra.ι K (b k)) D fun a => by simp [states]

include hB hb in
/-- The images in `U(L)` of an orthonormal basis for an invariant form are an invariant family. -/
theorem isInvariantFamily (M : Type*) [AddCommGroup M] [Module K M] :
    IsInvariantFamily K (fun k => UniversalEnvelopingAlgebra.ι K (b k)) M := by
  intro F j
  have h := ChordDiagram.sum_bilin_lie_orthonormal B hB b hb
    (F.compl₁₂ (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ _).toLinearMap
      (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ _).toLinearMap) (b j)
  simp only [LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, LieHom.map_lie, Ring.lie_def, map_sub,
    LinearMap.sub_apply] at h
  rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  abel

/-- The value of a diagram, as a multiplicative map for stacking. -/
def valueHom : Diagram ι →* ⨂[K] _ : ι, UniversalEnvelopingAlgebra K L where
  toFun := value b
  map_one' := by
    rw [value_eq_stateSum, Diagram.chords_one, stateSum_empty, word_one]
  map_mul' D E := by simp only [value_eq_stateSum, stateSum_mul]

end strandLieWeight

variable (ι) in
/-- The **weight system of a Lie algebra** `L` on chord diagrams on strands: the map of algebras
from the chord diagrams on the strands `ι`, modulo the four-term relations, to the tensor power
`U(L)^⊗ι` of the universal enveloping algebra, for an invariant form `B` on `L` and a basis `b` that
is orthonormal for `B`.

A state of a chord diagram `D` gives an index `a p` to every end point `p` of a chord, the same one
at the two ends of each chord.  On each strand one multiplies the elements `b (a p)` in `U(L)`, over
the end points `p` on this strand from the top to the bottom.  The value at `D` is the sum over all
states of the tensor of these products.

See more: le-murakami-universal-vk p.21
Convention: the source's value at `D` has the further factor `h ^ d` for `d` chords; its strings run downwards where the library's strands run upwards, in both cases the products are read from the top; any invariant form with an orthonormal basis over a commutative ring, in place of a Killing form. -/
def strandLieWeight : ChordAlgebra K ι →ₐ[K] ⨂[K] _ : ι, UniversalEnvelopingAlgebra K L :=
  ChordAlgebra.lift K ι (strandLieWeight.valueHom b) (by
    rintro _ _ ⟨D, p, q, r, hpq, rfl, rfl⟩
    simp only [map_add, MonoidAlgebra.lift_of]
    change strandLieWeight.value b _ + strandLieWeight.value b _ =
      strandLieWeight.value b _ + strandLieWeight.value b _
    simp only [strandLieWeight.value_eq_stateSum]
    exact strandLieWeight.stateSum_diagram_fourTerm
      (strandLieWeight.isInvariantFamily B hB b hb _) (Diagram.isFourTermQuad_fourTerm hpq r))

end Published3

end
