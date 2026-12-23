import Canon.Other.Proofs.Subfactor.BasicConstruction

/-!
# Pimsner–Popa bases

A finite subset `B` of a II₁ factor `M` is a basis over a subfactor `N` if `∑ b e b⋆ = 1` on
`L²(M)`, where `e` is the orthogonal projection on `L²(N)`.

## Main definitions

* `Canon.Subfactor.IsPimsnerPopaBasis N B`.
-/

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- A Pimsner–Popa basis of `M` over `N`: a finite subset `B` of `M` with `∑ b e b⋆ = 1` on `L²(M)`,
where `e` is the Jones projection and `M` acts by left multiplication.
-/
def IsPimsnerPopaBasis (N : Subfactor M) (B : Finset M) : Prop :=
  ∑ b ∈ B, leftMul b * N.jonesProjection * leftMul (star b) = 1

end Canon.Subfactor
