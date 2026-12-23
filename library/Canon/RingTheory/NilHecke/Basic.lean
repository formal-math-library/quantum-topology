import Canon.GroupTheory.Coxeter.SymmetricGroup.ReducedWord
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Divided differences and the nilCoxeter algebra

Two ingredients of the nilHecke algebras of type `A` are defined here.

* The algebra `NilCoxeterAlgebra K n` has generators `T₀, …, Tₙ₋₁` over `K`, subject to the braid
  relations for `n + 1` strands and to the vanishing of every `Tᵢ²`. Taking `K = ℤ` gives the
  nilCoxeter ring `NC_{n+1}`.
* The operator `MvPolynomial.demazure K i` acts on polynomials in `X₀, …, Xₙ` by the divided
  difference `P ↦ (P - sᵢ P) / (Xᵢ₊₁ - Xᵢ)`, with `sᵢ` the exchange of `Xᵢ` and `Xᵢ₊₁`. Composing
  such operators along a reduced word of a permutation `σ` gives `MvPolynomial.demazureOfPerm K σ`.

That the division is possible holds over any commutative ring, and is shown in
`MvPolynomial.exists_mul_eq_sub_rename_coxeterGen`; uniqueness of the result needs a domain.
-/

noncomputable section

open Equiv MvPolynomial

/-! ### Generators and relations of the nilCoxeter algebra -/

namespace NilCoxeterAlgebra

/-- The defining relations of the nilCoxeter algebra, as pairs of elements of the free algebra on
`T₀, …, Tₙ₋₁`: generators square to zero (`sq`), generators with indices differing by two or more
commute (`comm`), and adjacent generators, `j = i + 1`, satisfy `Tᵢ Tⱼ Tᵢ = Tⱼ Tᵢ Tⱼ` (`braid`).

See more: lauda-categorification-quantum-sl2 p.14
See more: lauda-categorification-quantum-sl2 p.14
Convention: indices start at `0`; each unordered pair of far indices is listed once, as `i + 1 < j`. -/
inductive Rel (R : Type*) [CommSemiring R]
    (n : ℕ) : FreeAlgebra R (Fin n) → FreeAlgebra R (Fin n) → Prop
  /-- Each generator squares to zero. -/
  | sq (a : Fin n) :
      Rel R n (FreeAlgebra.ι R a * FreeAlgebra.ι R a) 0
  /-- Generators whose indices are not adjacent commute. -/
  | comm (a b : Fin n) (far : (a : ℕ) + 1 < b) :
      Rel R n (FreeAlgebra.ι R a * FreeAlgebra.ι R b) (FreeAlgebra.ι R b * FreeAlgebra.ι R a)
  /-- Generators with adjacent indices satisfy the braid relation. -/
  | braid (a b : Fin n) (next : (b : ℕ) = a + 1) :
      Rel R n (FreeAlgebra.ι R a * FreeAlgebra.ι R b * FreeAlgebra.ι R a)
        (FreeAlgebra.ι R b * FreeAlgebra.ι R a * FreeAlgebra.ι R b)

end NilCoxeterAlgebra

/-- The nilCoxeter algebra attached to the symmetric group on `n + 1` letters, with coefficients in
a commutative semiring `K`. It is the quotient of the free algebra on `n` generators by the
relations `NilCoxeterAlgebra.Rel`.

See more: lauda-categorification-quantum-sl2 p.14
See more: lauda-categorification-quantum-sl2 p.14
Convention: the rank `a` of the source is `n + 1`; the integers may be replaced by any commutative semiring of coefficients. -/
abbrev NilCoxeterAlgebra (K : Type*) [CommSemiring K]
    (n : ℕ) := RingQuot (NilCoxeterAlgebra.Rel K n)

/-- The image `Tₐ` in the nilCoxeter algebra of the free generator with index `a`. -/
def NilCoxeterAlgebra.T (K : Type*) [CommSemiring K]
    {n : ℕ} (a : Fin n) : NilCoxeterAlgebra K n :=
  RingQuot.mkAlgHom K (NilCoxeterAlgebra.Rel K n)
    (FreeAlgebra.ι K a)

/-! ### The divided difference operators -/

namespace MvPolynomial

/-- The linear form `Xᵢ₊₁ - Xᵢ` divides `P - sᵢ P`. This is checked on the variables; it then holds
for all polynomials by induction, since `f g - sᵢ(f g) = (f - sᵢ f) g + sᵢ f (g - sᵢ g)`. -/
theorem exists_mul_eq_sub_rename_coxeterGen
    (K : Type*) [CommRing K] {n : ℕ} (a : Fin n) (F : MvPolynomial (Fin (n + 1)) K) :
    ∃ G, (X a.succ - X a.castSucc) * G =
      F - rename (Perm.coxeterGen n a) F := by
  have onVar (j : Fin (n + 1)) : ∃ B : MvPolynomial (Fin (n + 1)) K,
      (X a.succ - X a.castSucc) * B = X j - X (Perm.coxeterGen n a j) := by
    rcases eq_or_ne j a.castSucc with rfl | hl
    · exact ⟨-1, by rw [Perm.coxeterGen, swap_apply_left]; ring⟩
    rcases eq_or_ne j a.succ with rfl | hr
    · exact ⟨1, by rw [Perm.coxeterGen, swap_apply_right]; ring⟩
    · exact ⟨0, by rw [Perm.coxeterGen, swap_apply_of_ne_of_ne hl hr]; ring⟩
  induction F using MvPolynomial.induction_on
  · exact ⟨0, by rw [rename_C, mul_zero, sub_self]⟩
  · rename_i f g hf hg
    obtain ⟨U, hU⟩ := hf
    obtain ⟨V, hV⟩ := hg
    refine ⟨U + V, ?_⟩
    rw [map_add]
    linear_combination hU + hV
  · rename_i f j hf
    obtain ⟨U, hU⟩ := hf
    obtain ⟨B, hB⟩ := onVar j
    refine ⟨U * X j + rename (Perm.coxeterGen n a) f * B, ?_⟩
    rw [map_mul, rename_X]
    linear_combination X j * hU + rename (Perm.coxeterGen n a) f * hB

variable (R : Type*) [CommRing R]
  [IsDomain R] {n : ℕ}

/-- The divided difference `∂ᵢ P = (P - sᵢ P) / (Xᵢ₊₁ - Xᵢ)`, also called the Demazure operator,
as a linear endomorphism over `R` of the polynomials in `X₀, …, Xₙ`, for a domain `R`. Its value
at `P` is the unique polynomial whose product with `Xᵢ₊₁ - Xᵢ` is `P - sᵢ P`.

See more: rouquier-2-kac-moody p.19
See more: rouquier-2-kac-moody p.19
Convention: the variables are numbered from `0` and the integers are replaced by any domain; the extension by the same formula to localisations such as Laurent polynomials is `MvPolynomial.demazureLocalization`. -/
def demazure (a : Fin n) :
    Module.End R (MvPolynomial (Fin (n + 1)) R) :=
  let quo := fun P : MvPolynomial (Fin (n + 1)) R => Classical.epsilon fun Q =>
    (X a.succ - X a.castSucc) * Q = P - rename (Perm.coxeterGen n a) P
  have quo_mul (P : MvPolynomial (Fin (n + 1)) R) :
      (X a.succ - X a.castSucc) * quo P = P - rename (Perm.coxeterGen n a) P :=
    Classical.epsilon_spec (exists_mul_eq_sub_rename_coxeterGen R a P)
  have cancel {P Q : MvPolynomial (Fin (n + 1)) R}
      (e : (X a.succ - X a.castSucc) * P = (X a.succ - X a.castSucc) * Q) : P = Q :=
    mul_left_cancel₀ (sub_ne_zero.mpr (X_injective.ne (Fin.castSucc_lt_succ (i := a)).ne')) e
  { toFun := quo
    map_add' := fun P Q => cancel (by
      rw [quo_mul, mul_add, quo_mul, quo_mul, map_add]; ring)
    map_smul' := fun r P => cancel (by
      rw [RingHom.id_apply, quo_mul, mul_smul_comm, quo_mul, smul_sub, map_smul]) }

/-- The operator attached to a permutation `σ`: if `i₁, …, iₘ` is the chosen reduced word of `σ`,
this is the product `∂_{i₁} ⋯ ∂_{iₘ}`, in which `∂_{iₘ}` is applied first. -/
def demazureOfPerm (σ : Perm (Fin (n + 1))) :
    Module.End R (MvPolynomial (Fin (n + 1)) R) :=
  ((Perm.reducedWord n σ).map (demazure R)).prod

end MvPolynomial
