import Canon.KZ.ReducedEquation
import Canon.NumberTheory.MultipleZeta.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The coefficients of the Knizhnik–Zamolodchikov associator

The Knizhnik–Zamolodchikov associator is a formal power series in two noncommuting variables `A`
and `B`. A word in the two letters is convergent when it is empty or begins with `A` and ends in
`B`. The coefficient of such a word is up to sign a multiple zeta value, and the formula of Le and
Murakami gets the coefficients of all words from these by a linear map, the regularisation, that
kills the other words.

## Main definitions

* `Published2.KZAssociator.IsConvergent w`: the word `w` is convergent.
* `Published2.KZAssociator.zetaIndex w`: the exponents of the multiple zeta value of the word `w`.
* `Published2.KZAssociator.regularise`: the regularisation, a linear map on formal power series.
* `Published2.KZAssociator.regularisedCoeff w v`: the coefficient of the word `v` in the
  regularisation of the word `w`.
* `Published2.KZAssociator.coeff w`: the coefficient of the word `w` in the associator.

The letter `A` is `0` and the letter `B` is `1`.
-/

namespace Published2.KZAssociator

open FreeAlgebra TensorProduct

/-- A word in the letters `A` and `B` is *convergent* when it is the empty word or begins with `A`
and ends in `B`. The other words are called divergent.

See more: cdm-vassiliev-book p.285 -/
def IsConvergent (w : FreeMonoid (Fin 2)) : Prop :=
  w = 1 ∨ ∃ u, w = FreeMonoid.of 0 * u * FreeMonoid.of 1

/-- The *exponents of the multiple zeta value* of a convergent word. A convergent word is a product
`A ^ k₁ B A ^ k₂ B ⋯ A ^ kₙ B` with one factor for each letter `B`, and its exponents are
`kₙ + 1, …, k₂ + 1, k₁ + 1`. For the word `A ^ p₁ B ^ q₁ ⋯ A ^ pₗ B ^ qₗ` with positive `pᵢ` and
`qᵢ` these are `qₗ - 1` ones, then `pₗ + 1`, and so on down to `q₁ - 1` ones and `p₁ + 1`.

See more: cdm-vassiliev-book p.289
Convention: the last exponent belongs to the largest summation index; in a word that is not convergent the letters `A` behind the last `B` are ignored. -/
def zetaIndex (w : FreeMonoid (Fin 2)) : List ℕ :=
  ((w.toList.splitOn 1).dropLast.map fun u => u.length + 1).reverse

/-- The substitution of `A - α` for `A` and of `B - β` for `B`. Here `α` and `β` are two further
variables that commute with each other and with the letters: the variables `0` and `1` of the
commutative polynomials that the free algebra is tensored with. -/
noncomputable def substitute :
    FreeAlgebra ℂ (Fin 2) →ₐ[ℂ] FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ :=
  lift ℂ fun i => ι ℂ i ⊗ₜ 1 - 1 ⊗ₜ MvPolynomial.X i

/-- The linear map that sends `M α ^ p β ^ q` to `B ^ q M A ^ p`: each `β` becomes a letter `B` in
front, and each `α` a letter `A` behind. -/
noncomputable def collect :
    FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ →ₗ[ℂ] FreeAlgebra ℂ (Fin 2) :=
  TensorProduct.lift <| LinearMap.flip <| (MvPolynomial.basisMonomials (Fin 2) ℂ).constr ℂ fun s =>
    LinearMap.mulLeft ℂ (ι ℂ 1 ^ s 1) ∘ₗ LinearMap.mulRight ℂ (ι ℂ 0 ^ s 0)

/-- The value of `collect` at a monomial. -/
theorem collect_tmul_monomial (m : FreeAlgebra ℂ (Fin 2)) (s : Fin 2 →₀ ℕ) :
    collect (m ⊗ₜ MvPolynomial.monomial s 1) = ι ℂ 1 ^ s 1 * (m * ι ℂ 0 ^ s 0) := by
  have h := congrFun (MvPolynomial.coe_basisMonomials (Fin 2) ℂ) s
  rw [collect, TensorProduct.lift.tmul, LinearMap.flip_apply, ← h, Module.Basis.constr_basis]
  rfl

/-- A polynomial in the letters that is homogeneous of degree `d` remains so when `A - α` and
`B - β` are put for the letters and the variables become letters again. -/
theorem collect_substitute_mem (d : ℕ) (a : FreeAlgebra ℂ (Fin 2))
    (ha : a ∈ gradedPart ℂ (Fin 2) d) :
    (collect ∘ₗ substitute.toLinearMap) a ∈ gradedPart ℂ (Fin 2) d := by
  have hι : ∀ i, ι ℂ i ∈ gradedPart ℂ (Fin 2) 1 := fun i => by
    rw [gradedPart, pow_one]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hpow : ∀ i k, ι ℂ i ^ k ∈ gradedPart ℂ (Fin 2) k := fun i k => by
    simpa using SetLike.pow_mem_graded k (hι i)
  let S : ℕ → Submodule ℂ (FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ) := fun d =>
    Submodule.span ℂ {y | ∃ e s, s 1 + (e + s 0) = d ∧
      ∃ m ∈ gradedPart ℂ (Fin 2) e, m ⊗ₜ MvPolynomial.monomial s 1 = y}
  have hS : S d ≤ (gradedPart ℂ (Fin 2) d).comap collect := by
    rw [Submodule.span_le]
    rintro _ ⟨e, s, rfl, m, hm, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, collect_tmul_monomial]
    exact SetLike.mul_mem_graded (hpow 1 _) (SetLike.mul_mem_graded hm (hpow 0 _))
  refine hS ?_
  clear hS
  change substitute a ∈ S d
  have hmul : ∀ i e, S e ≤ (S (e + 1)).comap (LinearMap.mulLeft ℂ (substitute (ι ℂ i))) := by
    intro i e
    rw [Submodule.span_le]
    rintro _ ⟨e, s, rfl, m, hm, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, substitute, lift_ι_apply,
      sub_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      one_mul, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine (S _).sub_mem (Submodule.subset_span ⟨1 + e, s, by ring, _,
      SetLike.mul_mem_graded (hι i) hm, rfl⟩) (Submodule.subset_span ⟨e, _, ?_, m, hm, rfl⟩)
    fin_cases i <;> simp <;> ring
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact (S 0).smul_mem r (Submodule.subset_span ⟨0, 0, rfl, 1, SetLike.GradedOne.one_mem, rfl⟩)
  | add x y e _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mem_mul m hm e x _ hx =>
    rw [map_mul]
    have h : Submodule.span ℂ (Set.range (ι ℂ)) ≤
        (S (e + 1)).comap (LinearMap.mulRight ℂ (substitute x) ∘ₗ substitute.toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hmul i e hx
    exact h hm

/-- The *regularisation* of Le and Murakami: the linear map on the formal power series in `A` and
`B` that puts `A - α` for `A` and `B - β` for `B`, where the variables `α` and `β` commute with each
other and with the letters, and then replaces each monomial `β ^ q M α ^ p` by `B ^ q M A ^ p`. It
is applied to each homogeneous term of a series.

See more: cdm-vassiliev-book p.287 -/
noncomputable def regularise :
    GradedCompletion (gradedPart ℂ (Fin 2)) →ₗ[ℂ] GradedCompletion (gradedPart ℂ (Fin 2)) :=
  GradedCompletion.mapL (collect ∘ₗ substitute.toLinearMap) collect_substitute_mem

/-- The coefficient of the word `v` in the regularisation of the word `w`.

See more: cdm-vassiliev-book p.289 -/
noncomputable def regularisedCoeff (w v : FreeMonoid (Fin 2)) : ℂ :=
  KZ.wordCoeff v (regularise (FreeMonoid.lift KZ.gen w))

open Classical in
/-- The *coefficient of the word* `w` in the Knizhnik–Zamolodchikov associator, by the formula of
Le and Murakami: the sum, over the convergent words `u` with as many letters as `w`, of the
multiple zeta value of `u`, with a sign `-1` for each letter `B` of `u`, times the coefficient of
`w` in the regularisation of `u`.

See more: cdm-vassiliev-book p.291 ; cdm-vassiliev-book p.287 ; le-murakami-ohtsuki p.6
Convention: the associator as a series in two free variables, with no factor `1 / (2 π i)`. -/
noncomputable def coeff (w : FreeMonoid (Fin 2)) : ℂ :=
  ∑ u : Fin w.length → Fin 2 with IsConvergent (FreeMonoid.ofList (List.ofFn u)),
    (-1) ^ (List.ofFn u).count 1 * multipleZeta (zetaIndex (FreeMonoid.ofList (List.ofFn u))) *
      regularisedCoeff (FreeMonoid.ofList (List.ofFn u)) w

end Published2.KZAssociator
