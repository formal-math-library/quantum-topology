import Canon.RingTheory.NilHecke.Idempotent
import Canon.RingTheory.NilHecke.SchubertBasis

noncomputable section

open Equiv MvPolynomial

namespace NilHeckeAlgebra

variable (R : Type*) [CommRing R] [IsDomain R] (n : ℕ)

/-- `∂ᵢ ∂_{w₀} = 0` for every `i`: the longest element has no room to grow.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem divDiff_mul_divDiffOfPerm_longestElement (i : Fin n) :
    divDiff R i * divDiffOfPerm R (Perm.longestElement n) = 0 := by
  have h := (Schubert.leaves R n).mul (Perm.coxeterGen n i) (Perm.longestElement n)
  rw [Schubert.hGen R n i] at h
  rw [h, if_neg]
  rw [Schubert.coxeterLength_coxeterGen n i]
  have := Schubert.coxeterLength_le_longestElement n
    (Perm.coxeterGen n i * Perm.longestElement n)
  omega

/-- `∂_{w₀} f` is a symmetric polynomial for every `f`.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem divDiffOfPerm_longestElement_mem_symmetricSubalgebra
    (f : MvPolynomial (Fin (n + 1)) R) :
    divDiffOfPerm R (Perm.longestElement n) f ∈ symmetricSubalgebra (Fin (n + 1)) R :=
  Schubert.hKer R n _ fun i => by
    rw [← Module.End.mul_apply, divDiff_mul_divDiffOfPerm_longestElement, LinearMap.zero_apply]

/-- `∂_{w₀}(g ∂_{w₀}(f)) = ∂_{w₀}(g) ∂_{w₀}(f)`: `∂_{w₀}(f)` is symmetric, and `∂_{w₀}` is linear
over the symmetric polynomials.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem divDiffOfPerm_longestElement_mul_divDiffOfPerm (g f : MvPolynomial (Fin (n + 1)) R) :
    divDiffOfPerm R (Perm.longestElement n) (g * divDiffOfPerm R (Perm.longestElement n) f) =
      divDiffOfPerm R (Perm.longestElement n) g *
        divDiffOfPerm R (Perm.longestElement n) f := by
  have h := Schubert.hLin R n (Perm.longestElement n)
    ⟨_, divDiffOfPerm_longestElement_mem_symmetricSubalgebra R n f⟩ g
  rw [mul_comm g]
  exact h.trans (mul_comm _ _)

/-- The operator identity `∂_{w₀} g ∂_{w₀} = ∂_{w₀}(g) ∂_{w₀}` on `R[x₀, …, xₙ]` (`g` acting by
multiplication): at `g = x^δ` it is the step `x^δ ∂_{w0}(x^δ) ∂_{w0}` of the printed line.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem divDiffOfPerm_longestElement_mul_mulLeft_mul (g : MvPolynomial (Fin (n + 1)) R) :
    divDiffOfPerm R (Perm.longestElement n) * LinearMap.mulLeft R g *
        divDiffOfPerm R (Perm.longestElement n) =
      LinearMap.mulLeft R (divDiffOfPerm R (Perm.longestElement n) g) *
        divDiffOfPerm R (Perm.longestElement n) :=
  LinearMap.ext fun f => divDiffOfPerm_longestElement_mul_divDiffOfPerm R n g f

/-- The staircase monomial is the ordered product `x₀ⁿ x₁ⁿ⁻¹ ⋯ xₙ⁰` written in
`NilHeckeAlgebra.idempotent`, and the product of the `xᵢ` there acts by multiplication by it.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_stairProd :
    polynomialRep R n (List.ofFn fun k : Fin (n + 1) => x R k ^ (n - (k : ℕ))).prod =
      LinearMap.mulLeft R (Schubert.stair R n) := by
  have hx : ∀ i : Fin (n + 1), polynomialRep R n (x R i) = Algebra.lmul R _ (X i) := by
    intro i
    rw [polynomialRep, x, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
      FreeAlgebra.lift_ι_apply, Sum.elim_inl]
    rfl
  have hs : Schubert.stair R n = (List.ofFn fun k : Fin (n + 1) => X k ^ (n - (k : ℕ))).prod := by
    rw [List.prod_ofFn]
    rfl
  have hl : LinearMap.mulLeft R (Schubert.stair R n) = Algebra.lmul R _ (Schubert.stair R n) := rfl
  rw [hl, hs, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  congr 2
  funext k
  simp only [Function.comp_apply, map_pow, hx]

/-- The product of the `u_j` along the reduced word of `w₀` acts by `∂_{w₀}`.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_longestProd :
    polynomialRep R n ((Perm.reducedWord n (Perm.longestElement n)).map (u R)).prod =
      divDiffOfPerm R (Perm.longestElement n) := by
  have hu : ∀ j : Fin n, polynomialRep R n (u R j) = divDiff R j := by
    intro j
    rw [polynomialRep, u, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
      FreeAlgebra.lift_ι_apply, Sum.elim_inr]
  rw [map_list_prod, List.map_map, divDiffOfPerm]
  congr 2
  funext j
  exact hu j

/-- The operator of `x^δ ∂_{w₀}` on `R[x₀, …, xₙ]`: `∂_{w₀}` first, then multiplication by the
staircase `x^δ = x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1}`.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_idempotent :
    polynomialRep R n (idempotent R n) =
      LinearMap.mulLeft R (Schubert.stair R n) * divDiffOfPerm R (Perm.longestElement n) := by
  rw [idempotent, map_mul, polynomialRep_stairProd, polynomialRep_longestProd]

/-- The operator of `ψ(e) = ∂_{w₀} x^δ` on `R[x₀, …, xₙ]`: multiplication by `x^δ` first, then
`∂_{w₀}`.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_reflectedIdempotent :
    polynomialRep R n (reflectedIdempotent R n) =
      divDiffOfPerm R (Perm.longestElement n) * LinearMap.mulLeft R (Schubert.stair R n) := by
  rw [reflectedIdempotent, map_mul, polynomialRep_stairProd, polynomialRep_longestProd]

/-- The printed reason, for every `a = n + 1`: `x^δ ∂_{w₀}` acts idempotently on polynomials,
since `∂_{w₀}(x^δ) = S_1 = 1`.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem isIdempotentElem_polynomialRep_idempotent :
    IsIdempotentElem (polynomialRep R n (idempotent R n)) := by
  have htop : divDiffOfPerm R (Perm.longestElement n) (Schubert.stair R n) = 1 :=
    (Schubert.leaves R n).top
  rw [IsIdempotentElem, polynomialRep_idempotent]
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, LinearMap.mulLeft_apply]
  rw [divDiffOfPerm_longestElement_mul_divDiffOfPerm, htop, one_mul]

/-- `ψ(e) = ∂_{w₀} x^δ` acts idempotently on polynomials, for every `a = n + 1`.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem isIdempotentElem_polynomialRep_reflectedIdempotent :
    IsIdempotentElem (polynomialRep R n (reflectedIdempotent R n)) := by
  have htop : divDiffOfPerm R (Perm.longestElement n) (Schubert.stair R n) = 1 :=
    (Schubert.leaves R n).top
  rw [IsIdempotentElem, polynomialRep_reflectedIdempotent]
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, LinearMap.mulLeft_apply]
  rw [divDiffOfPerm_longestElement_mul_divDiffOfPerm, htop, one_mul]

/-- `x^δ ∂_{w₀}` is idempotent in `NH_{n+1}` itself, provided the polynomial representation is
faithful.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
See more: Lauda, A categorification of quantum sl(2), Proposition 3.5, pdf p. 17.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem isIdempotentElem_idempotent_of_injective
    (h : Function.Injective (polynomialRep R n)) : IsIdempotentElem (idempotent R n) :=
  h (by rw [map_mul]; exact isIdempotentElem_polynomialRep_idempotent R n)

/-- See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
See more: Lauda, A categorification of quantum sl(2), Proposition 3.5, pdf p. 17.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem isIdempotentElem_reflectedIdempotent_of_injective
    (h : Function.Injective (polynomialRep R n)) : IsIdempotentElem (reflectedIdempotent R n) :=
  h (by rw [map_mul]; exact isIdempotentElem_polynomialRep_reflectedIdempotent R n)

end NilHeckeAlgebra
