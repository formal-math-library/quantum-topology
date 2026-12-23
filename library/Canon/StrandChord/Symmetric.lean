/-
Symmetric elements of the completed algebra of chord diagrams on two strands.
-/
import Canon.StrandChord.Completion

/-!
# Symmetric chord diagrams on two strands

An element of the completed algebra of chord diagrams on two strands is symmetric when the
exchange of the two strands does not change it.  The elements by which associators are twisted
are symmetric.

## Main definitions

* `StrandChord.CompletedChordAlgebra.IsSymmetric D`: the element `D` on two strands is
  symmetric.
-/

namespace StrandChord

namespace CompletedChordAlgebra

/-- An element `D` of the completed algebra of chord diagrams on two strands is **symmetric**
when `D²¹ = D`, where `D²¹` is obtained from `D` by exchanging the two strands that carry the
diagrams.

See more: le-murakami-universal-vk p.13
See more: le-murakami-universal-vk p.20
See more: le-murakami-universal-vk p.13
Convention: the two strands are numbered `0` and `1`, and `D²¹` is `permute R (Equiv.swap 0 1) D`; the coefficients are any commutative ring `R`, the complex numbers in the source, whose space is the completed algebra over `ℂ`. -/
def IsSymmetric {R : Type*} [CommRing R] (D : CompletedChordAlgebra R (Fin 2)) : Prop :=
  permute R (Equiv.swap 0 1) D = D

end CompletedChordAlgebra

end StrandChord
