/-
The braid group representation of a Drinfeld associator.
-/
import Canon.Lemmas.Links2.AssociatorBraid.Relations

/-!
# The braid group representation of a Drinfeld associator

The elements that a Drinfeld associator assigns to the crossings of neighbouring strands satisfy the
relations of the braid group.  They define a homomorphism from the braid group on `n` strands to the
semidirect product of the invertible formal series of horizontal chord diagrams on `n` strands with
the permutations of the strands.

## Main definitions

* `Published2.AssociatorBraid.representation hΦ n`: the homomorphism.
-/

namespace Published2.AssociatorBraid

open ChordDiagram.HorizontalAlgebra

variable {k : Type*} [CommRing k] [Algebra ℚ k]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- The representation of the braid group on `n` strands that a Drinfeld associator `Φ(A, B)` with
parameter `1` defines: the homomorphism that sends the generator `σ i` to the pair of the series
`Φ_i⁻¹ exp(t / 2) s_i(Φ_i)` and the transposition `s_i` of the strands `i` and `i + 1`.  The first
component of the image of a braid is the universal finite type invariant of the braid with values in
the formal series of horizontal chord diagrams, computed with the associator `Φ`; the second
component is the permutation of the braid.

See more: le-murakami-universal-vk p.23
Convention: the source takes the Knizhnik–Zamolodchikov associator over the complex numbers, with `A` and `B` divided by `2πi`; any associator with parameter `1` is allowed here. -/
noncomputable def representation (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) (n : ℕ) :
    Braid.BraidGroup n →*
      (GradedCompletion (gradedPart k n))ˣ ⋊[relabelUnits k n] Equiv.Perm (Fin n) :=
  Braid.BraidGroup.lift (crossing hΦ n) (crossing_comm hΦ) (crossing_braid hΦ)

end Published2.AssociatorBraid
