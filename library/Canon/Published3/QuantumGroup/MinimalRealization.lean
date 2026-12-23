/-
The minimal realization of a generalized Cartan matrix in coordinates.
-/
import Canon.QuantumGroup.Realization
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The minimal realization of a generalized Cartan matrix

Let `A = (a i j)` be a generalized Cartan matrix with index set `I`.  A realization of `A` on the
space with a basis made of the simple coroots `h i`, `i : I`, and of further vectors `d s`, one for
each unit of the corank of `A`, is given by the values of the simple roots on this basis.  When `A`
is invertible there are no further vectors; the affine matrices need one.

## Main definition

* `Published3.minimalRealization C e hS he`: this realization, on the space `I ⊕ S → ℂ` of
  coordinate vectors.
-/

noncomputable section

namespace Published3

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The values of the `j`-th simple root on the basis `h i`, `d s`: the `j`-th column of the Cartan
matrix, followed by `1` or `0` according as `j` lies in the set `e s` or not. -/
def rootValues (C : CartanDatum I) {S : Type*} (e : S → Set I) (j : I) : I ⊕ S → ℂ :=
  Sum.elim (fun i => (C.cartan i j : ℂ)) fun s => (e s).indicator 1 j

/-- The **minimal realization** of the generalized Cartan matrix `A = (a i j)` of the Cartan datum
`C`, in coordinates. The space has a basis that consists of the simple coroots `h i`, one for each
index `i`, and of `|I| - rank A` vectors `d s`; it is the space `I ⊕ S → ℂ` of coordinate vectors
for this basis. The `j`-th simple root takes the value `a i j` at `h i`, and at `d s` the value `1`
if `j` lies in the set `e s` and `0` otherwise. The sets `e s` are to be chosen such that the simple
roots become linearly independent.

See more: kolb-quantum-symmetric-kac p.8
Convention: the ground field is the field of complex numbers, and the matrix may be decomposable. -/
def minimalRealization (C : CartanDatum I) {S : Type*} [Fintype S] [DecidableEq S] (e : S → Set I)
    (hS : Fintype.card S + (C.cartan.map (Int.cast : ℤ → ℂ)).rank = Fintype.card I)
    (he : LinearIndependent ℂ (rootValues C e)) : Realization C (I ⊕ S → ℂ) where
  root j := Fintype.linearCombination ℂ (rootValues C e j)
  coroot i := Pi.single (Sum.inl i) 1
  linearIndependent_root := by
    rw [Fintype.linearIndependent_iff] at he ⊢
    intro g hg
    refine he g (funext fun x => ?_)
    simpa [Fintype.linearCombination_apply, Pi.single_apply] using
      LinearMap.congr_fun hg (Pi.single x 1)
  linearIndependent_coroot := by
    simpa [Function.comp_def] using
      (Pi.basisFun ℂ (I ⊕ S)).linearIndependent.comp _ Sum.inl_injective
  root_coroot i j := by
    simp [Fintype.linearCombination_apply, Pi.single_apply, rootValues]
  rank_add_rank := by
    rw [rank_fun', Fintype.card_sum, ← Nat.cast_add, add_assoc, hS, two_mul]

end Published3
