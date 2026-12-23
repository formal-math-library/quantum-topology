import Canon.Other.Proofs.QuantumGroup.QuantumInteger
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Colour weights, spin network coefficients and quantum 6j-symbols

The scalars attached to edges, faces and tetrahedra in the Turaev–Viro state sum, as functions of
a unit `q` of a field: the trihedral and tetrahedral coefficients of Kauffman–Lins, and the
weights of the formalism by quantum 6j-symbols.
-/

namespace Canon

open Finset

variable {K : Type*} [Field K] (q : Kˣ)

/-- The weight `(-1)^i [i+1]` of a colour `i`, the bracket of the unknot coloured by `i`.



-/
def colorWeight (i : ℕ) : K := (-1) ^ i * qInt q (i + 1 : ℕ)

/-- The trihedral coefficient `θ(i, j, k)` of an admissible triple of colours,
`(-1)^s [s-k]! [s-i]! [s-j]! [s+1]! / ([i]! [j]! [k]!)` with `s = (i+j+k)/2`.


-/
def thetaCoefficient (i j k : ℕ) : K :=
  (-1) ^ ((i + j + k) / 2) *
      (qFactorial q ((i + j - k) / 2) * qFactorial q ((j + k - i) / 2) *
        qFactorial q ((k + i - j) / 2) * qFactorial q ((i + j + k) / 2 + 1)) /
    (qFactorial q i * qFactorial q j * qFactorial q k)

/-- The triangle weight `|i, j, k| = (-1)^s [s-k]! [s-i]! [s-j]! / [s+1]!`, `s = (i+j+k)/2`, of
the formalism of quantum 6j-symbols.


-/
def triangleWeight (i j k : ℕ) : K :=
  (-1) ^ ((i + j + k) / 2) *
      (qFactorial q ((i + j - k) / 2) * qFactorial q ((j + k - i) / 2) *
        qFactorial q ((k + i - j) / 2)) /
    qFactorial q ((i + j + k) / 2 + 1)

/-- The four face sums `T₁, …, T₄` of six colours `i, j, k, l, m, n` on a tetrahedron, the faces
being `(i,j,k)`, `(i,m,n)`, `(j,l,n)` and `(k,l,m)`. -/
def faceSums (i j k l m n : ℕ) : Fin 4 → ℕ :=
  ![(i + j + k) / 2, (i + m + n) / 2, (j + l + n) / 2, (k + l + m) / 2]

/-- The three quadrilateral sums `Q₁, Q₂, Q₃` of six colours on a tetrahedron, each omitting one
pair of opposite edges `(k, n)`, `(j, m)`, `(i, l)`. -/
def quadSums (i j k l m n : ℕ) : Fin 3 → ℕ :=
  ![(i + j + l + m) / 2, (i + k + l + n) / 2, (j + k + m + n) / 2]

/-- The quantum 6j-symbol of an admissible six-tuple `(i, j, k, l, m, n)`, normalised as the sum
`∑ (-1)^z [z+1]! / (∏ [z-Tₐ]! ∏ [Q_b-z]!)` over `max Tₐ ≤ z ≤ min Q_b`.


-/
def quantumSixJ (i j k l m n : ℕ) : K :=
  ∑ z ∈ Finset.Icc (univ.sup (faceSums i j k l m n))
      (univ.inf' univ_nonempty (quadSums i j k l m n)),
    (-1) ^ z * qFactorial q (z + 1) /
      ((∏ a, qFactorial q (z - faceSums i j k l m n a)) *
        ∏ b, qFactorial q (quadSums i j k l m n b - z))

/-- The tetrahedral coefficient of an admissible six-tuple:
`∏ [Q_b - Tₐ]! / ([i]! [j]! [k]! [l]! [m]! [n]!)` times the sum over `z`.



-/
def tetrahedralCoefficient (i j k l m n : ℕ) : K :=
  (∏ b, ∏ a, qFactorial q (quadSums i j k l m n b - faceSums i j k l m n a)) /
      (qFactorial q i * qFactorial q j * qFactorial q k *
        qFactorial q l * qFactorial q m * qFactorial q n) *
    quantumSixJ q i j k l m n

/-- `θ` as a symmetric expression in its three colours. -/
theorem thetaCoefficient_eq_prod (g : Fin 3 → ℕ) :
    thetaCoefficient q (g 0) (g 1) (g 2) =
      (-1) ^ ((∑ l, g l) / 2) *
          ((∏ l, qFactorial q ((∑ l, g l) / 2 - g l)) * qFactorial q ((∑ l, g l) / 2 + 1)) /
        ∏ l, qFactorial q (g l) := by
  have h₀ : (g 0 + g 1 - g 2) / 2 = (g 0 + g 1 + g 2) / 2 - g 2 := by omega
  have h₁ : (g 1 + g 2 - g 0) / 2 = (g 0 + g 1 + g 2) / 2 - g 0 := by omega
  have h₂ : (g 2 + g 0 - g 1) / 2 = (g 0 + g 1 + g 2) / 2 - g 1 := by omega
  simp only [thetaCoefficient, Fin.sum_univ_three, Fin.prod_univ_three, h₀, h₁, h₂]
  ring

/-- The triangle weight as a symmetric expression in its three colours. -/
theorem triangleWeight_eq_prod (g : Fin 3 → ℕ) :
    triangleWeight q (g 0) (g 1) (g 2) =
      (-1) ^ ((∑ l, g l) / 2) * (∏ l, qFactorial q ((∑ l, g l) / 2 - g l)) /
        qFactorial q ((∑ l, g l) / 2 + 1) := by
  have h₀ : (g 0 + g 1 - g 2) / 2 = (g 0 + g 1 + g 2) / 2 - g 2 := by omega
  have h₁ : (g 1 + g 2 - g 0) / 2 = (g 0 + g 1 + g 2) / 2 - g 0 := by omega
  have h₂ : (g 2 + g 0 - g 1) / 2 = (g 0 + g 1 + g 2) / 2 - g 1 := by omega
  simp only [triangleWeight, Fin.sum_univ_three, Fin.prod_univ_three, h₀, h₁, h₂]
  ring

theorem thetaCoefficient_comp_perm (g : Fin 3 → ℕ) (π : Equiv.Perm (Fin 3)) :
    thetaCoefficient q (g (π 0)) (g (π 1)) (g (π 2)) =
      thetaCoefficient q (g 0) (g 1) (g 2) := by
  have h := thetaCoefficient_eq_prod q (fun l => g (π l))
  rw [Equiv.sum_comp π g, Equiv.prod_comp π (fun l => qFactorial q ((∑ l, g l) / 2 - g l)),
    Equiv.prod_comp π (fun l => qFactorial q (g l))] at h
  rw [h, thetaCoefficient_eq_prod]

theorem triangleWeight_comp_perm (g : Fin 3 → ℕ) (π : Equiv.Perm (Fin 3)) :
    triangleWeight q (g (π 0)) (g (π 1)) (g (π 2)) = triangleWeight q (g 0) (g 1) (g 2) := by
  have h := triangleWeight_eq_prod q (fun l => g (π l))
  rw [Equiv.sum_comp π g,
    Equiv.prod_comp π (fun l => qFactorial q ((∑ l, g l) / 2 - g l))] at h
  rw [h, triangleWeight_eq_prod]

end Canon
