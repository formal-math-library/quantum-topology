/-
Finiteness of the fusion categories of a given rank whose Frobenius–Perron dimension is an
integer, and of the semisimple quasi-Hopf algebras whose number of matrix blocks is given.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Data.Matrix.Basic
import Canon.Hopf.QuasiBialgebra
import Canon.TensorCat.Basic
import Canon.TensorCat.FPdim
import Canon.TensorCat.Functor
import Canon.TensorCat.Simples

/-!
# Finiteness for integer Frobenius–Perron dimension

For each rank there are, up to tensor equivalence, only finitely many fusion categories
whose Frobenius–Perron dimension is an integer, and for each number of matrix blocks only
finitely many semisimple quasi-Hopf algebras up to twist equivalence.  The ground field `k`
is algebraically closed and `CharZero k` holds.  Finiteness up to equivalence is phrased by
a bound: for some `B`, among any `B + 1` objects of the kind considered two are equivalent.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u x

/-- **Finiteness of fusion categories of given rank and integer Frobenius–Perron
dimension**, with its special case for quasi-Hopf algebras (ENO 8.38).  Let `k` be
algebraically closed with `CharZero k`, and `N` a positive integer.  First: some bound `B`
exists such that whenever `B + 1` fusion categories over `k` are given, each with exactly
`N` isomorphism classes of simple objects and with `FPdim` an integer, two of them are
tensor equivalent.  Second: some bound `B` exists such that whenever `B + 1` quasi-Hopf
algebras over `k` are given, each semisimple, finite-dimensional and isomorphic as an
algebra to a product of `N` matrix algebras over `k` of positive sizes, two of them are
twist equivalent.

Catalogue: qt-prop-finiteness-of-fusion-categories-of-integer-frobenius-perron
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2005), On fusion categories. -/
theorem finite_fusion_of_rank_of_integer_FPdimCat (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (N : ℕ) (hN : 0 < N) :
    (∃ B : ℕ, ∀ (D : Fin (B + 1) → Type u) [∀ i, Category.{v} (D i)]
        [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
        [∀ i, IsFusion k (D i)],
        (∀ i, rank (D i) = N) → (∀ i, ∃ n : ℤ, FPdimCat k (D i) = n) →
        ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j)) ∧
      ∃ B : ℕ, ∀ (H : Fin (B + 1) → Type x) [∀ i, Ring (H i)] [∀ i, Algebra k (H i)]
        (Q : ∀ i, Hopf.QuasiBialgebra k (H i)),
        (∀ i, (Q i).IsQuasiHopf) → (∀ i, IsSemisimpleRing (H i)) →
        (∀ i, Module.Finite k (H i)) →
        (∀ i, ∃ d : Fin N → ℕ, (∀ j, 0 < d j) ∧
          Nonempty (H i ≃ₐ[k] ∀ j, Matrix (Fin (d j)) (Fin (d j)) k)) →
        ∃ i j, i ≠ j ∧ (Q i).IsTwistEquivalent (Q j) :=
  sorry

end TensorCat
