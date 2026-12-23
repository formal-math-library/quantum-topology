import Canon.Lemmas.Skein.Algebra
import Canon.Skein.SolidTorusPolynomial
import Canon.Skein.SolidTorusStacking

/-!
# Tests for the core of the solid torus and the identification of its skein module with `R[X]`

`Skein.solidTorusPolynomialEquiv R A hε` is the linear equivalence from the Kauffman bracket
skein module of the solid torus `(S¹ × ℝ) × ℝ` onto `R[X]` which takes the class of `i` parallel
copies of the core, the framed knot with band `(S¹ × 0) × [0, ε]`, to `X ^ i`.  The tests check:

* the framed links: one copy is the core, a framed knot whose band is exactly
  `(S¹ × 0) × [0, ε]`; two copies are the bands over the outer thirds of `[0, ε]`; `i` copies
  are the bands over `i` explicit segments of `[0, ε]`; no copies are the empty link;
* the values: the class of `i` parallel copies of the core goes to `X ^ i`, the class of the
  empty link to `1` and the class of the core to `X`, and no other linear map has these values;
* the classes of the parallel copies are a basis of the skein module, carried to the monomials;
* the identification does not depend on `ε`, and it is the isomorphism of algebras
  `Skein.annulusPolynomialEquiv` as a linear map, the class of `i` parallel copies being the
  `i`-th power of the class of the core; so stacking of framed links goes to the product;
* the source's case, the Laurent polynomials over the integers with `0 < ε < 1`;
* what fails: the class of the core is not a multiple of the class of the empty link; the
  identification followed by the substitution of `X + 1` for `X` is another equivalence; so is
  the equivalence which takes `i` parallel copies to the Chebyshev polynomial `S_i`.
-/

namespace Skein

open scoped Manifold ContDiff LaurentPolynomial
open Set Function Polynomial

variable (R : Type*) [CommRing R] (A : Rˣ)

/-! ### The parallel copies of the core -/

/-- The class of `i` parallel copies of the core is the `i`-th power, for the stacking product,
of the class `α` of the core circle of the annulus. -/
theorem mk_solidTorusCoreCopies {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    SkeinModule.mk (thickenedOrientation annulusOrientation) R A (solidTorusCoreCopies hε i) =
      annulusCoreClass R A ^ i :=
  mk_eq_annulus_core_pow_of_coe_eq R A (contDiff_heightScale ε) (deriv_heightScale_pos hε) i rfl

/-! ### The identification and the parallel copies -/

/-- The defining property: the class of `i` parallel copies of the core goes to `X ^ i`, for
every `i ≥ 0`. -/
theorem solidTorusPolynomialEquiv_mk_copies {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    solidTorusPolynomialEquiv R A hε
        (SkeinModule.mk (thickenedOrientation annulusOrientation) R A
          (solidTorusCoreCopies hε i)) = X ^ i :=
  Exists.choose_spec (ExistsUnique.exists (existsUnique_linearEquiv_mk_solidTorus_copies R A hε
    (L := fun i => solidTorusCoreCopies hε i) fun _ => rfl)) i

/-- The core.  One copy of the core is a framed knot of the solid torus whose underlying set is
exactly the annulus `(S¹ × 0) × [0, ε]`, and its class goes to `X`. -/
theorem solidTorusPolynomialEquiv_mk_core {ε : ℝ} (hε : 0 < ε) :
    ((solidTorusCoreCopies hε 1 :
          FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)) :
        Set ((Circle × ℝ) × ℝ)) = (range fun a : Circle => (a, (0 : ℝ))) ×ˢ Icc 0 ε ∧
      solidTorusPolynomialEquiv R A hε
          (SkeinModule.mk (thickenedOrientation annulusOrientation) R A
            (solidTorusCoreCopies hε 1)) = X := by
  refine ⟨?_, ?_⟩
  · change (range fun a : Circle => (a, (0 : ℝ))) ×ˢ
      ((fun t : ℝ => ε * (t + 1) / 2) '' parallelStrip 1) = _
    rw [image_heightScale_parallelStrip_one hε]
  · rw [solidTorusPolynomialEquiv_mk_copies R A hε, pow_one]

/-- The class of every framed knot of the solid torus whose underlying set is the annulus
`(S¹ × 0) × [0, ε]` goes to `X`. -/
theorem solidTorusPolynomialEquiv_mk_of_coe_eq {ε : ℝ} (hε : 0 < ε)
    {K : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)}
    (hK : (K : Set ((Circle × ℝ) × ℝ)) = (range fun a : Circle => (a, (0 : ℝ))) ×ˢ Icc 0 ε) :
    solidTorusPolynomialEquiv R A hε
      (SkeinModule.mk (thickenedOrientation annulusOrientation) R A K) = X := by
  have h : K = solidTorusCoreCopies hε 1 :=
    FramedLink.ext (hK.trans (solidTorusPolynomialEquiv_mk_core R A hε).1.symm)
  rw [h]
  exact (solidTorusPolynomialEquiv_mk_core R A hε).2

/-- Two parallel copies of the core are the framed link whose underlying set is the two annuli
over the outer thirds `[0, ε / 3]` and `[2 ε / 3, ε]` of `[0, ε]`, and its class goes to
`X ^ 2`. -/
theorem solidTorusPolynomialEquiv_mk_two_copies {ε : ℝ} (hε : 0 < ε) :
    ((solidTorusCoreCopies hε 2 :
          FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)) :
        Set ((Circle × ℝ) × ℝ)) =
        (range fun a : Circle => (a, (0 : ℝ))) ×ˢ (Icc 0 (ε / 3) ∪ Icc (2 * ε / 3) ε) ∧
      solidTorusPolynomialEquiv R A hε
          (SkeinModule.mk (thickenedOrientation annulusOrientation) R A
            (solidTorusCoreCopies hε 2)) = X ^ 2 := by
  refine ⟨?_, solidTorusPolynomialEquiv_mk_copies R A hε 2⟩
  change (range fun a : Circle => (a, (0 : ℝ))) ×ˢ
    ((fun t : ℝ => ε * (t + 1) / 2) '' parallelStrip 2) = _
  rw [image_heightScale_parallelStrip_two hε]

/-- Any number of parallel copies: the `i` parallel copies of the core are the framed link whose
underlying set is the `i` annuli over the segments
`[2 j ε / (2 i - 1), (2 j + 1) ε / (2 i - 1)]`, `j = 0, …, i - 1`, of `[0, ε]`, and its class
goes to `X ^ i`. -/
theorem solidTorusPolynomialEquiv_mk_copies_segments {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    ((solidTorusCoreCopies hε i :
          FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)) :
        Set ((Circle × ℝ) × ℝ)) =
        (range fun a : Circle => (a, (0 : ℝ))) ×ˢ
          ⋃ j : Fin i, Icc (2 * ((j : ℕ) : ℝ) * ε / (2 * (i : ℝ) - 1))
            ((2 * ((j : ℕ) : ℝ) + 1) * ε / (2 * (i : ℝ) - 1)) ∧
      solidTorusPolynomialEquiv R A hε
          (SkeinModule.mk (thickenedOrientation annulusOrientation) R A
            (solidTorusCoreCopies hε i)) = X ^ i := by
  refine ⟨?_, solidTorusPolynomialEquiv_mk_copies R A hε i⟩
  change (range fun a : Circle => (a, (0 : ℝ))) ×ˢ
    ((fun t : ℝ => ε * (t + 1) / 2) '' parallelStrip i) = _
  rw [image_heightScale_parallelStrip hε]

/-- No copies: the link of no copies of the core is the empty link, and the class of the empty
link goes to `1`. -/
theorem solidTorusPolynomialEquiv_mk_empty {ε : ℝ} (hε : 0 < ε) :
    solidTorusCoreCopies hε 0 = ∅ ∧
      solidTorusPolynomialEquiv R A hε
        (SkeinModule.mk (thickenedOrientation annulusOrientation) R A ∅) = 1 := by
  have h0 : solidTorusCoreCopies hε 0 = ∅ := by
    refine FramedLink.ext ?_
    change (range fun a : Circle => (a, (0 : ℝ))) ×ˢ
      ((fun t : ℝ => ε * (t + 1) / 2) '' parallelStrip 0) = (∅ : Set ((Circle × ℝ) × ℝ))
    rw [parallelStrip_zero, image_empty, prod_empty]
  refine ⟨h0, ?_⟩
  rw [← h0, solidTorusPolynomialEquiv_mk_copies R A hε, pow_zero]

/-- Only one linear map has these values: a linear map from the skein module of the solid torus
to `R[X]` takes the class of `i` parallel copies of the core to `X ^ i` for every `i ≥ 0`
exactly if it is the identification. -/
theorem forall_mk_copies_eq_iff {ε : ℝ} (hε : 0 < ε)
    (f : SkeinModule (thickenedOrientation annulusOrientation) R A →ₗ[R] R[X]) :
    (∀ i : ℕ, f (SkeinModule.mk (thickenedOrientation annulusOrientation) R A
        (solidTorusCoreCopies hε i)) = X ^ i) ↔
      f = (solidTorusPolynomialEquiv R A hε).toLinearMap := by
  constructor
  · intro hf
    obtain ⟨b, hb⟩ := exists_basis_annulus_core_pow R A
    refine b.ext fun i => ?_
    have hi : b i = SkeinModule.mk (thickenedOrientation annulusOrientation) R A
        (solidTorusCoreCopies hε i) := by
      rw [hb, mk_solidTorusCoreCopies R A hε i]
      rfl
    rw [hi, hf, LinearEquiv.coe_coe, solidTorusPolynomialEquiv_mk_copies R A hε]
  · rintro rfl i
    exact solidTorusPolynomialEquiv_mk_copies R A hε i

/-- The classes of the parallel copies of the core are a basis: there is a basis of the skein
module of the solid torus whose `i`-th vector is the class of `i` parallel copies of the core,
and the identification carries it to the basis of the monomials of `R[X]`. -/
theorem exists_basis_mk_copies {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Module.Basis ℕ R (SkeinModule (thickenedOrientation annulusOrientation) R A),
      (∀ i : ℕ, b i = SkeinModule.mk (thickenedOrientation annulusOrientation) R A
        (solidTorusCoreCopies hε i)) ∧
      b.map (solidTorusPolynomialEquiv R A hε) = basisMonomials R := by
  refine ⟨(basisMonomials R).map (solidTorusPolynomialEquiv R A hε).symm, fun i => ?_, ?_⟩
  · rw [Module.Basis.map_apply, LinearEquiv.symm_apply_eq,
      solidTorusPolynomialEquiv_mk_copies R A hε, coe_basisMonomials, X_pow_eq_monomial]
  · refine Module.Basis.eq_of_apply_eq fun i => ?_
    rw [Module.Basis.map_apply, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

/-! ### The identification and the stacking product -/

/-- The inverse of the identification takes `X ^ i` to the class of `i` parallel copies of the
core, which is the `i`-th power, for the stacking product, of the class `α` of the core circle
of the annulus (`Skein.annulusCoreClass`). -/
theorem solidTorusPolynomialEquiv_symm_X_pow {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    (solidTorusPolynomialEquiv R A hε).symm (X ^ i) =
        SkeinModule.mk (thickenedOrientation annulusOrientation) R A
          (solidTorusCoreCopies hε i) ∧
      (solidTorusPolynomialEquiv R A hε).symm (X ^ i) = annulusCoreClass R A ^ i := by
  have h : (solidTorusPolynomialEquiv R A hε).symm (X ^ i) =
      SkeinModule.mk (thickenedOrientation annulusOrientation) R A
        (solidTorusCoreCopies hε i) := by
    rw [LinearEquiv.symm_apply_eq, solidTorusPolynomialEquiv_mk_copies R A hε]
  exact ⟨h, h.trans (mk_solidTorusCoreCopies R A hε i)⟩

/-! ### The source's case, and what, as we formalise it in Lean, fails -/

/-- The source's case: over the Laurent polynomials `ℤ[A, A⁻¹]` with their indeterminate as the
unit, and for `0 < ε < 1`, the identification takes the class of `i` parallel copies of the core
to `X ^ i` for every `i ≥ 0`, and it is the only linear map which does. -/
theorem solidTorusPolynomialEquiv_laurent :
    ∃ u : ℤ[T;T⁻¹]ˣ, (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 ∧
      ∀ (ε : ℝ) (h0 : 0 < ε), ε < 1 →
        (∀ i : ℕ, solidTorusPolynomialEquiv ℤ[T;T⁻¹] u h0
          (SkeinModule.mk (thickenedOrientation annulusOrientation) ℤ[T;T⁻¹] u
            (solidTorusCoreCopies h0 i)) = X ^ i) ∧
        ∀ f : SkeinModule (thickenedOrientation annulusOrientation) ℤ[T;T⁻¹] u →ₗ[ℤ[T;T⁻¹]]
            ℤ[T;T⁻¹][X],
          (∀ i : ℕ, f (SkeinModule.mk (thickenedOrientation annulusOrientation) ℤ[T;T⁻¹] u
            (solidTorusCoreCopies h0 i)) = X ^ i) →
          f = (solidTorusPolynomialEquiv ℤ[T;T⁻¹] u h0).toLinearMap :=
  ⟨(LaurentPolynomial.isUnit_T (R := ℤ) 1).unit, IsUnit.unit_spec _, fun _ h0 _ =>
    ⟨fun i => solidTorusPolynomialEquiv_mk_copies _ _ h0 i,
      fun f hf => (forall_mk_copies_eq_iff _ _ h0 f).1 hf⟩⟩

/-- The class of the core is not a multiple of the class of the empty link, over a non-trivial
ring: the image `X` of the class of the core is not a constant polynomial. -/
theorem solidTorusPolynomialEquiv_mk_core_ne [Nontrivial R] {ε : ℝ} (hε : 0 < ε) (c : R) :
    solidTorusPolynomialEquiv R A hε
        (SkeinModule.mk (thickenedOrientation annulusOrientation) R A
          (solidTorusCoreCopies hε 1)) ≠
      solidTorusPolynomialEquiv R A hε
        (c • SkeinModule.mk (thickenedOrientation annulusOrientation) R A ∅) := by
  rw [(solidTorusPolynomialEquiv_mk_core R A hε).2, map_smul,
    (solidTorusPolynomialEquiv_mk_empty R A hε).2, smul_eq_C_mul, mul_one]
  intro h
  have h2 := congrArg Polynomial.natDegree h
  rw [natDegree_X, natDegree_C] at h2
  exact one_ne_zero h2

/-- A linear equivalence onto `R[X]` which is not the identification, over a non-trivial ring:
the identification followed by the substitution of `X + 1` for `X` takes the class of the core
to `X + 1`, not to `X`. -/
theorem solidTorusPolynomialEquiv_trans_ne [Nontrivial R] {ε : ℝ} (hε : 0 < ε) :
    (solidTorusPolynomialEquiv R A hε).trans (algEquivAevalXAddC (1 : R)).toLinearEquiv ≠
      solidTorusPolynomialEquiv R A hε := by
  intro h
  have h1 := LinearEquiv.congr_fun h ((solidTorusPolynomialEquiv R A hε).symm X)
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h1
  change aeval (X + C (1 : R)) (X : R[X]) = X at h1
  rw [aeval_X] at h1
  have h2 := congrArg (fun p : R[X] => p.coeff 0) h1
  simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add] at h2
  exact one_ne_zero h2

/-- Another basis gives another equivalence.  Over a non-trivial ring there is a linear
equivalence onto `R[X]` which takes the class of `i` parallel copies of the core to the
Chebyshev polynomial `S_i` for every `i ≥ 0`.  It agrees with the identification on the classes
of the empty link and of the core, which go to `S_0 = 1` and `S_1 = X`, but it takes the class
of two parallel copies to `X ^ 2 - 1`, and so it is not the identification. -/
theorem exists_linearEquiv_mk_copies_chebyshev_ne [Nontrivial R] {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : SkeinModule (thickenedOrientation annulusOrientation) R A ≃ₗ[R] R[X],
      (∀ i : ℕ, Ψ (SkeinModule.mk (thickenedOrientation annulusOrientation) R A
        (solidTorusCoreCopies hε i)) = Chebyshev.S R i) ∧
      Ψ (SkeinModule.mk (thickenedOrientation annulusOrientation) R A
        (solidTorusCoreCopies hε 2)) = X ^ 2 - 1 ∧
      Ψ ≠ solidTorusPolynomialEquiv R A hε := by
  obtain ⟨b, hb⟩ := Chebyshev.exists_basis_S R
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_linearEquiv_mk_copies R A (contDiff_heightScale ε)
    (deriv_heightScale_pos hε) (L := fun i => solidTorusCoreCopies hε i) (fun _ => rfl) b
  have h2 : Ψ (SkeinModule.mk (thickenedOrientation annulusOrientation) R A
      (solidTorusCoreCopies hε 2)) = X ^ 2 - 1 := by
    rw [hΨ 2, hb, Nat.cast_ofNat, Chebyshev.S_two]
  refine ⟨Ψ, fun i => by rw [hΨ i, hb], h2, fun h => ?_⟩
  rw [h, solidTorusPolynomialEquiv_mk_copies R A hε] at h2
  have h3 := congrArg (fun p : R[X] => p.coeff 0) h2
  simp only [coeff_sub, coeff_X_pow, coeff_one_zero] at h3
  norm_num at h3

end Skein
