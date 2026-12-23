/-
The low weight spaces of a λ-lattice.
-/
import Canon.LambdaLattice.Basic

/-!
# Low weight spaces

The elements of a subfactor planar algebra that every cap annihilates are the lowest weight vectors
of the planar algebra as a module over the annular tangles.  Here the planar algebra is given by its
λ-lattice: its spaces are the algebras `A i j`.

## Main definition

* `Published2.LambdaLattice.lowWeightSpace L i j`: the elements of `A i j` that every cap
  annihilates.
-/

namespace Published2.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The **low weight space** in the algebra `A i j` of a λ-lattice: the elements that capping any
two adjacent strings annihilates.  An element of `A i j` has `j - i` strings on either side.  The
cap that joins two adjacent strings on one side annihilates `x` exactly if `x` has the product zero
with the Jones projection of these strings on that side.  The caps at the two ends join the last
strings of the two sides, or the first ones: they are the conditional expectations onto
`A i (j - 1)` and `A (i + 1) j`.

See more: amp-classification-subfactors-index p.6
See more: jones-morrison-snyder-index-5 p.15
Convention: the planar algebra is given by its λ-lattice, with `P (n, +) = A 0 n` and `P (n, -) = A 1 (n + 1)`; without strings, for `i = j`, there is no condition. -/
def lowWeightSpace (L : LambdaLattice 𝔄) (i j : ℕ) : Submodule ℂ 𝔄 where
  carrier := {x | x ∈ L.alg i j ∧ (∀ k, i < k → k < j → L.e k * x = 0 ∧ x * L.e k = 0) ∧
    (i < j → L.cond i (j - 1) x = 0 ∧ L.cond (i + 1) j x = 0)}
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1,
    fun k hi hj => by simp [mul_add, add_mul, hx.2.1 k hi hj, hy.2.1 k hi hj],
    fun h => by simp [hx.2.2 h, hy.2.2 h]⟩
  zero_mem' := ⟨zero_mem _, by simp, by simp⟩
  smul_mem' c x hx := ⟨SMulMemClass.smul_mem c hx.1,
    fun k hi hj => by simp [hx.2.1 k hi hj], fun h => by simp [hx.2.2 h]⟩

end Published2.LambdaLattice
