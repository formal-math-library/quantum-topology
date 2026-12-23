import Canon.Topology.Knot.Braid.LawrenceKrammer.Fork
import Canon.Topology.Knot.Braid.Burau.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


noncomputable section

namespace BraidGroup

variable {R : Type*} [CommRing R] {n : ℕ}

abbrev LKBIndex (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

def lkbBasis (R : Type*) [CommRing R] (a b : ℕ) : LKBIndex n →₀ R :=
  if h : a < b ∧ b < n then Finsupp.single ⟨(⟨a, by omega⟩, ⟨b, h.2⟩), h.1⟩ 1 else 0

def lkbImage (q t : R) (k i j : ℕ) : LKBIndex n →₀ R :=
  let e := lkbBasis (n := n) R
  if k + 1 < i ∨ j < k then e i j
  else if k + 1 = i then e (i - 1) j + (1 - q) • e i j
  else if k = i ∧ k + 1 < j then (t * q * (q - 1)) • e i (i + 1) + q • e (i + 1) j
  else if k = i then (t * q ^ 2) • e i j
  else if k + 1 < j then e i j + (t * q ^ (k - i) * (q - 1) ^ 2) • e k (k + 1)
  else if k + 1 = j then e i (j - 1) + (t * q ^ (j - i) * (q - 1)) • e (j - 1) j
  else (1 - q) • e i j + q • e i (j + 1)

def lkbGenerator (q t : R) (k : Fin (n - 1)) : (LKBIndex n →₀ R) →ₗ[R] (LKBIndex n →₀ R) :=
  Finsupp.linearCombination R fun p => lkbImage q t k.val p.1.1.val p.1.2.val

structure LawrenceKrammerBigelowRep (n : ℕ) where
  rep : BraidGroup n →* LinearMap.GeneralLinearGroup LKRing (LKBIndex n →₀ LKRing)
  rep_sigma : ∀ k : Fin (n - 1), (rep (sigma k) : Module.End LKRing (LKBIndex n →₀ LKRing)) =
    lkbGenerator (MonoidAlgebra.of ℤ LKMonomial LKMonomial.q)
      (MonoidAlgebra.of ℤ LKMonomial LKMonomial.t) k

end BraidGroup

end
