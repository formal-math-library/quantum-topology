/-
p-DG nilHecke algebras, their juxtapositions and their polynomial modules.
-/
import Canon.Algebra.PDG.Restrict
import Canon.Algebra.PDG.Tensor
import Canon.RingTheory.NilHecke.Strands
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# p-DG nilHecke algebras

The differential `∂_a` of `NH_n`, the juxtaposition `NH_n ⊗ NH_m → NH_{n+m}` and the polynomial
module with twisting coefficients `α`, each described on generators.

## Main definitions

* `NilHecke.IsNilHeckePDG a A φ`: `A` is `(NH_n, ∂_a)` by way of `φ`.
* `NilHecke.IsJuxtaposition φn φm φnm ι`: `ι` puts diagrams side by side.
* `NilHecke.IsPolynomialModule φ α P e`: `P` is the polynomial module `P_n(α)` by way of `e`.
-/

noncomputable section

open scoped TensorProduct

namespace NilHecke

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {n m : ℕ}

/-- The p-DG algebra `A` is `(NH_n, ∂_a)` by way of `φ`: `φ` respects the degrees, and in it
`∂ x_i = x_i²` and `∂ δ_j = a - (a + 1) x_j δ_j + (a - 1) x_{j+1} δ_j`.

See more: khovanov-qi-approach-categorification-some p.4
Convention: strands are numbered from `0`; by the Leibniz rule the values on generators fix `∂`. -/
structure IsNilHeckePDG (a : k) (A : PDG.Alg k p 2) (φ : StrandAlgebra k n ≃ₐ[k] A.carrier) :
    Prop where
  /-- The degrees are those of dots and crossings. -/
  grading_eq : ∀ d, A.grading d = (strandGrading k n d).map φ.toLinearMap
  /-- The differential squares dots. -/
  d_dot : ∀ i, A.d (φ (dot k i)) = φ (dot k i ^ 2)
  /-- The differential of a crossing. -/
  d_crossing : ∀ j, A.d (φ (crossing k j)) = φ (algebraMap k _ a -
    (a + 1) • (dot k (leftStrand j) * crossing k j) +
    (a - 1) • (dot k (rightStrand j) * crossing k j))

/-- The differential and the grading of `P` are those of the module `P_n(α)` of polynomials by way
of `e`: dots multiply, crossings act by divided differences,
`∂ f = ∑ x_i² ∂f/∂x_i + (∑ α_i x_i) f`, and `f` has twice its polynomial degree less
`n (n - 1)/2`.

See more: khovanov-qi-approach-categorification-some p.30
See more: khovanov-qi-approach-categorification-some p.26
See more: khovanov-qi-approach-categorification-some p.46
Convention: `P_n(α)` of p.26 with the action of `NH_n` of p.30, a p-DG module over `(NH_n, ∂_a)` as on p.46, where `α` is `α⁺`, `i + 1 - n` on strand `i` counted from `0`, or `α⁻`, `-i`; the degrees are shifted by `n (1 - n)/2`. -/
structure IsPolynomialModule {A : PDG.Alg k p 2} (φ : StrandAlgebra k n ≃ₐ[k] A.carrier)
    (α : Fin n → k) (P : PDG.Mod A) (e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k) : Prop where
  /-- Dots multiply. -/
  dot_smul : ∀ i v, e (φ (dot k i) • v) = MvPolynomial.X i * e v
  /-- Crossings act by divided differences. -/
  crossing_smul : ∀ j v,
    (MvPolynomial.X (leftStrand j) - MvPolynomial.X (rightStrand j)) * e (φ (crossing k j) • v) =
      e v - MvPolynomial.rename (Equiv.swap (leftStrand j) (rightStrand j)) (e v)
  /-- The differential. -/
  d_eq : ∀ v, e (P.d v) = MvPolynomial.mkDerivation k (fun i => MvPolynomial.X i ^ 2) (e v) +
    (∑ i, MvPolynomial.C (α i) * MvPolynomial.X i) * e v
  /-- The degrees. -/
  mem_grading : ∀ d v, v ∈ P.grading d ↔ ∀ b ∈ (e v).support,
    2 * (b.sum fun _ r => (r : ℤ)) - (n.choose 2 : ℤ) = d

variable [Fact p.Prime] [CharP k p]

/-- The morphism `ι` from `(NH_n, ∂_a) ⊗ (NH_m, ∂_a)` to `(NH_{n+m}, ∂_a)` puts diagrams side by
side: the generators of the first factor keep their strands and those of the second move `n`
strands to the right.

See more: khovanov-qi-approach-categorification-some p.51 -/
structure IsJuxtaposition {A B C : PDG.Alg k p 2} (φA : StrandAlgebra k n ≃ₐ[k] A.carrier)
    (φB : StrandAlgebra k m ≃ₐ[k] B.carrier) (φC : StrandAlgebra k (n + m) ≃ₐ[k] C.carrier)
    (ι : PDG.AlgHom (PDG.Alg.tensor A B) C) : Prop where
  /-- The three algebras are `(NH_n, ∂_a)`, `(NH_m, ∂_a)` and `(NH_{n+m}, ∂_a)` for one `a`. -/
  exists_param : ∃ a, IsNilHeckePDG a A φA ∧ IsNilHeckePDG a B φB ∧ IsNilHeckePDG a C φC
  /-- Dots of the first factor. -/
  dot_left : ∀ i, ι.toNonUnitalAlgHom (φA (dot k i) ⊗ₜ[k] (1 : B.carrier)) =
    φC (dot k (Fin.castAdd m i))
  /-- Crossings of the first factor. -/
  crossing_left : ∀ j : Fin (n - 1), ∀ j' : Fin (n + m - 1), (j' : ℕ) = j →
    ι.toNonUnitalAlgHom (φA (crossing k j) ⊗ₜ[k] (1 : B.carrier)) = φC (crossing k j')
  /-- Dots of the second factor. -/
  dot_right : ∀ i, ι.toNonUnitalAlgHom ((1 : A.carrier) ⊗ₜ[k] φB (dot k i)) =
    φC (dot k (Fin.natAdd n i))
  /-- Crossings of the second factor. -/
  crossing_right : ∀ j : Fin (m - 1), ∀ j' : Fin (n + m - 1), (j' : ℕ) = n + j →
    ι.toNonUnitalAlgHom ((1 : A.carrier) ⊗ₜ[k] φB (crossing k j)) = φC (crossing k j')
  /-- It is unital. -/
  map_one : ι.toNonUnitalAlgHom 1 = 1

end NilHecke

end
