import Canon.Lemmas.LambdaLattice.Shift

/-!
# The 2-shift of a λ-lattice

The lattice of higher relative commutants of a subfactor does not change when the tower of the basic
construction is entered two steps later. In a λ-lattice this is an endomorphism of the union of the
algebras, which carries each `A i j` onto `A (i + 2) (j + 2)`.

## Main definition

* `Published3.TracialLattice.twoShift L`: the 2-shift of the λ-lattice `L`.
-/

namespace Published3.TracialLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **The 2-shift map** of a λ-lattice, as an endomorphism `S` of the union of its algebras. For `x`
in `A i j` with `i ≤ j`, the element `S x` of `A (i + 2) (j + 2)` is the one for which `S x * u`
equals `u * x`, where `u` is the word `e (i + 1) * e (i + 2) * ⋯ * e (j + 1)`.

See more: chen-standard-lambda-lattices p.11
Convention: the maps of the source, one for each `A i j`, extend each other, and this is their common extension. -/
noncomputable def twoShift (L : LambdaLattice 𝔄) : 𝔄 →⋆ₐ[ℂ] 𝔄 :=
  L.shiftHom

end Published3.TracialLattice
