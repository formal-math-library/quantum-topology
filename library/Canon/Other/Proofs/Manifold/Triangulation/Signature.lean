import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The signature of an oriented combinatorial 4-manifold

The cup square of real simplicial 2-cocycles, evaluated on the signed sum of the 4-simplices, is a
quadratic form on cocycles with the coboundaries in its radical. Its signature is that of the
intersection form.
-/

noncomputable section

namespace Canon

universe u

variable {V : Type u} [DecidableEq V]

namespace OrderedSimplicialComplex

/-- The simplicial coboundary of cochains on the ordered simplices: a cochain `a` goes to the
cochain whose value at a simplex is the alternating sum of the values of `a` at its faces. -/
def simplicialCoboundary (K : OrderedSimplicialComplex V) (R : Type*) [CommRing R] (n : ℕ) :
    (K.Simplex n → R) →ₗ[R] (K.Simplex (n + 1) → R) where
  toFun a s := ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * a (s.face i)
  map_add' a b := funext fun s => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := funext fun s => by simp [Finset.mul_sum, mul_left_comm]

variable [Fintype V] (K : OrderedSimplicialComplex V) (sign : K.Simplex 4 → ℤˣ)

/-- The cup product of two real 2-cochains evaluated on the signed sum of the 4-simplices: the
first cochain is read on the front triangle, the second on the back one. -/
def cupPairing : LinearMap.BilinForm ℝ (K.Simplex 2 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun a b => ∑ t : K.Simplex 4,
      ((sign t : ℤ) : ℝ) *
        (a (t.triangle 0 1 2 (by decide)) * b (t.triangle 2 3 4 (by decide))))
    (fun a a' b => by simp [add_mul, mul_add, Finset.sum_add_distrib])
    (fun c a b => by
      simp only [smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring)
    (fun a b b' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c a b => by
      simp only [smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring)

/-- The quadratic form `a ↦ ⟨a ∪ a, Σ ± t⟩` on the real simplicial 2-cocycles. -/
def cupForm : QuadraticForm ℝ (LinearMap.ker (K.simplicialCoboundary ℝ 2)) :=
  (LinearMap.BilinMap.toQuadraticMap (K.cupPairing sign)).comp (Submodule.subtype _)

/-- The signature of the cup form: the largest dimension of a positive definite subspace of
cocycles minus that of a negative definite one. -/
def cupSignature : ℤ :=
  (sigPos (K.cupForm sign) : ℤ) - sigNeg (K.cupForm sign)

end OrderedSimplicialComplex

namespace OrientedCombinatorialFourManifold

variable [Fintype V] (M : OrientedCombinatorialFourManifold V)

/-- The signature of an oriented combinatorial 4-manifold: the number of positive minus that of
negative entries in a diagonalisation of its intersection form, computed on real simplicial
2-cocycles by their cup product on the signed sum of the 4-simplices.


-/
def signature : ℤ :=
  M.toOrderedSimplicialComplex.cupSignature M.sign

end OrientedCombinatorialFourManifold

end Canon

end
