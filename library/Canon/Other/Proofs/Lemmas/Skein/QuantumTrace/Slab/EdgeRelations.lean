import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CapBottom
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CapTop
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.TripleBottom
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.TripleTop

/-!
# The relations at the edges for the model value

The model value satisfies both relations of stated tangles at the edges: that of a small arc and
that of a boundary triple.

## Main results

* `Canon.QuantumTrace.modelValue_eq_smul_of_isCapExtension`
* `Canon.QuantumTrace.modelValue_eq_add_of_isBoundaryTriple`
-/

noncomputable section

open scoped Manifold

namespace Canon.QuantumTrace

open Skein StripModel

variable {R : Type*} [CommRing R] {ω : Rˣ} {A : Type*} [Ring A] [Algebra R A]
  (W : RowWeights ω A) {α α' β : StatedTangle (surface false).punctured}

/-- A small arc added at an edge multiplies the value by the weight of a maximum. -/
theorem modelValue_eq_smul_of_isCapExtension {ε ε' : ℤˣ}
    (h : IsCapExtension (surface false).puncturedOrientation ε ε' β α) :
    modelValue W α = capWeight ω ε' ε • modelValue W β :=
  modelValue_capExtension h
    (fun _ _ _ hψ hcol hgap hag _ _ _ _ _ he he' hp =>
      slabValue_capExtension_bottom hψ hcol hgap hag _ _ _ _ _ he he' hp)
    fun _ _ _ hψ hcol hgap hag _ _ _ _ _ he he' hp =>
      slabValue_capExtension_top ω hψ hcol hgap hag he he' hp

/-- A boundary triple gives its relation between the values. -/
theorem modelValue_eq_add_of_isBoundaryTriple
    (h : IsBoundaryTriple (surface false).puncturedOrientation α α' β) :
    modelValue W α = ((ω⁻¹ : Rˣ) : R) ^ 4 • modelValue W α' + (ω : R) • modelValue W β :=
  modelValue_boundaryTriple h
    (fun _ _ _ _ _ hψ hcol hgap hag hagβ _ _ _ _ _ he he' hp =>
      slabValue_turnback_bottom ω hψ hcol hgap hag hagβ _ he he' hp)
    fun _ _ _ _ _ hψ hcol hgap hag hagβ _ _ _ _ _ he he' hp =>
      slabValue_boundaryTriple_top ω hψ hcol hgap hag hagβ he he' hp

end Canon.QuantumTrace
