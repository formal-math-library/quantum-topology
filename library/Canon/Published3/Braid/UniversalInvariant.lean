/-
The universal invariant of braids given by an R-matrix.
-/
import Canon.Braid.Perm
import Canon.Published3.Braid.Word
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The universal invariant of braids

An invertible element `R` of `A ⊗ A` puts beads, which are elements of the algebra `A`, on the
strands of a braid diagram, two for each crossing. The products of the beads along the strands form
an element of the tensor power of `A` with one factor for each strand.

## Main definitions

* `Published3.crossingBeads R a`: the beads of one crossing.
* `Published3.braidBeads R w`: the universal invariant of the braid drawn by the word `w`.
-/

open scoped TensorProduct

namespace Published3

universe u v

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A] {n : ℕ}

/-- The linear map that takes `a ⊗ b` to the element of the tensor power with `a` in the factor `i`,
`b` in the factor `j` and `1` in the other factors. -/
noncomputable def twoLegs (i j : Fin n) : A ⊗[k] A →ₗ[k] ⨂[k] _ : Fin n, A :=
  LinearMap.mul' k _ ∘ₗ
    TensorProduct.map (PiTensorProduct.singleAlgHom (A := fun _ => A) i).toLinearMap
      (PiTensorProduct.singleAlgHom (A := fun _ => A) j).toLinearMap

/-- The **beads of a crossing** of a braid whose strands are directed downwards. Let `R = ∑ α ⊗ β`
and `R⁻¹ = ∑ α' ⊗ β'`. At the positive crossing `(i, true)` the strand that comes from the place
`i` gets the bead `α` and the strand that comes from the place `i + 1` gets `β`. At the negative
crossing `(i, false)` the strand from `i` gets `β'` and the strand from `i + 1` gets `α'`. The
other strands have the bead `1`.

See more: habiro-bottom-tangles p.44
Convention: places are counted from 0. In the source `R` is the universal R-matrix of a ribbon Hopf algebra; here it is any invertible element of `A ⊗ A`. -/
noncomputable def crossingBeads (R : (A ⊗[k] A)ˣ) : Fin (n - 1) × Bool → ⨂[k] _ : Fin n, A
  | (i, true) => twoLegs ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (R : A ⊗[k] A)
  | (i, false) => twoLegs ⟨i + 1, by omega⟩ ⟨i, by omega⟩ (↑R⁻¹ : A ⊗[k] A)

/-- The **universal invariant of a braid**, drawn downwards from the first letter of its word with
strands directed downwards. The beads of the crossings are multiplied along every strand against
its direction, so that the lowest bead is the first factor of the product. The product for the
strand that starts at the place `i` is in the factor `i` of the tensor power.

See more: habiro-bottom-tangles p.43
Convention: the components are numbered by their upper ends. In the source `R` is the universal R-matrix of a ribbon Hopf algebra, and then the invariant depends only on the braid; here it is any invertible element of `A ⊗ A`. -/
noncomputable def braidBeads (R : (A ⊗[k] A)ˣ) : Braid.Word n → ⨂[k] _ : Fin n, A
  | [] => 1
  | a :: w =>
    PiTensorProduct.reindex k (fun _ => A) (_root_.Braid.BraidGroup.adjSwap n a.1)
      (braidBeads R w) * crossingBeads R a

end Published3
