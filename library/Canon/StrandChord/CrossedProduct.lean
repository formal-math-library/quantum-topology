/-
The crossed product of the completed algebra of chord diagrams on `n` strands with the group
algebra of the symmetric group.
-/
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Canon.Lemmas.StrandChord.PullComp

/-!
# The crossed product `P_n ⋊ R[S_n]`

The symmetric group `S_n` acts on the completed algebra `P_n` of chord diagrams on `n` vertical
strands by permuting the strands.  The crossed product `P_n ⋊ R[S_n]` is spanned by the pairs
`(D, s)` of an element `D` of `P_n` and a permutation `s`, with the product
`(D₁, s₁) (D₂, s₂) = (D₁ · s₁(D₂), s₁ s₂)`.

## Main definitions

* `StrandChord.crossedProduct R n`: the algebra `P_n ⋊ R[S_n]` over `R`.
* `StrandChord.crossedProduct.pair R D s`: the pair `(D, s)`.
-/

namespace StrandChord

/-- The action of the symmetric group `S_n` on the completed algebra `P_n` of chord diagrams on
`n` strands, by automorphisms of the algebra: `s • D` is `permute R s D`, the element `s(D)` in
which every end point of a chord of `D` has moved from its strand `a` to the strand `s a`. -/
@[instance_reducible]
noncomputable def CompletedChordAlgebra.permAction (R : Type*) [CommRing R] (n : ℕ) :
    MulSemiringAction (Equiv.Perm (Fin n)) (CompletedChordAlgebra R (Fin n)) where
  smul s D := permute R s D
  one_smul D := permute_one R D
  mul_smul s t D := (permute_permute R s t D).symm
  smul_zero s := map_zero (permute R s)
  smul_add s D E := map_add (permute R s) D E
  smul_one s := map_one (permute R s)
  smul_mul s D E := map_mul (permute R s) D E

/-- The action of the symmetric group on the completed algebra of chord diagrams commutes with
the multiplication by the scalars of `R`. -/
theorem CompletedChordAlgebra.permAction_smulCommClass (R : Type*) [CommRing R] (n : ℕ) :
    letI := permAction R n
    SMulCommClass (Equiv.Perm (Fin n)) R (CompletedChordAlgebra R (Fin n)) :=
  letI := permAction R n
  ⟨fun s r D => map_smul (permute R s) r D⟩

/-- The **crossed product** (smash product) algebra `P_n ⋊ R[S_n]` of the completed algebra
`P_n` of chord diagrams on `n` vertical strands with the group algebra of the symmetric group
`S_n`, over `R`.  A permutation `s` acts on `P_n` by the automorphism `D ↦ s(D)` that permutes
the strands, `CompletedChordAlgebra.permute R s`.  The crossed product is spanned by the pairs
`(D, s)` with `D` in `P_n` and `s` in `S_n`, written `crossedProduct.pair R D s`; a pair is
linear in `D`, pairs with distinct permutations are independent, and so the module is
`P_n ⊗ R[S_n]`: an element is a finite sum `∑ (D_s, s)` over permutations `s`.  The product is
`(D₁, s₁) (D₂, s₂) = (D₁ · s₁(D₂), s₁ s₂)`, with the product of `P_n` in the first place, and the
unit is `(1, 1)`.

It is the skew monoid algebra of `S_n` over `P_n` for the action
`CompletedChordAlgebra.permAction`, as an object of the category of algebras over `R`.

See more: le-murakami-universal-vk p.23
Convention: the coefficients are any commutative ring, the complex numbers in the source; the strands are numbered from `0`; in a product of `P_n` the first factor is on top, and `s(D)` has every end point of a chord of `D` moved from its strand `a` to the strand `s a`. -/
noncomputable def crossedProduct (R : Type*) [CommRing R] (n : ℕ) : AlgCat R :=
  letI : MulSemiringAction (Equiv.Perm (Fin n)) (CompletedChordAlgebra R (Fin n)) :=
    CompletedChordAlgebra.permAction R n
  letI : SMulCommClass (Equiv.Perm (Fin n)) R (CompletedChordAlgebra R (Fin n)) :=
    CompletedChordAlgebra.permAction_smulCommClass R n
  AlgCat.of R (SkewMonoidAlgebra (CompletedChordAlgebra R (Fin n)) (Equiv.Perm (Fin n)))

/-- The pair `(D, s)` of an element `D` of `P_n` and a permutation `s` of the `n` strands, a
generator of the crossed product `P_n ⋊ R[S_n]`. -/
noncomputable def crossedProduct.pair (R : Type*) [CommRing R] {n : ℕ}
    (D : CompletedChordAlgebra R (Fin n)) (s : Equiv.Perm (Fin n)) : crossedProduct R n :=
  SkewMonoidAlgebra.single s D

end StrandChord
