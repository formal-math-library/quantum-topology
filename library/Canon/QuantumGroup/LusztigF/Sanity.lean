/-
Tests for Lusztig's algebra f as the quotient of the free algebra by the radical of the form.
-/
import Canon.QuantumGroup.LusztigF
import Canon.QuantumGroup.LusztigAlgebra.Sanity
import Canon.QuantumGroup.LusztigF.SanityLink

/-!
# Tests for Lusztig's algebra `f`

* The quotient: every element of `f` is a class, and the class of `x` is zero exactly when
  `(x, y) = 0` for all `y`; the form passes to `f` and is nondegenerate there. The `θ_i`
  generate `f`, and `f` is the algebra `QuantumGroup.LusztigAlgebraB`. The radical is also the
  radical of the form built from the twisted coproduct.
* What the radical contains: `θ_i θ_j - θ_j θ_i` for `i · j = 0`, the quantum Serre relation of
  type `A₂`, the relation of the long root of type `B₂` taken at `q²`, and in general the
  quantum Serre relations; in finite type `f` is the negative part of the quantum group, so
  that the radical is the ideal of the quantum Serre relations.
* What it does not contain: `f` is not zero, no power of a `θ_i` is zero, no `θ_i` is a scalar,
  in type `A₂` the two generators do not commute, and in type `B₂` the relation of the long
  root taken at `q` fails.
-/

namespace QuantumGroup.LusztigFSanity

open LusztigF FreeAlgebra

section General

variable {I : Type*} (C : CartanDatum I)

/-- Property. The form of the source: every element of `f` is the class of an element of the
free algebra `'f`, and the class of `x` is zero exactly when `x` is in the radical of Lusztig's
form, that is `(x, y) = 0` for all `y` in `'f`. -/
theorem mk_surjective_and_eq_zero_iff :
    Function.Surjective (mk C) ∧
      ∀ x : FreeAlgebra (RatFunc ℚ) I, mk C x = 0 ↔ ∀ y, LusztigFree.form C x y = 0 :=
  ⟨LusztigAlgebraSanity.mk_surjective C, LusztigAlgebraSanity.mk_eq_zero_iff C⟩

/-- Property. The algebra is `QuantumGroup.LusztigAlgebraB C`, with the same generators. -/
theorem exists_algEquiv_lusztigAlgebraB :
    ∃ e : LusztigF C ≃ₐ[RatFunc ℚ] LusztigAlgebraB C,
      ∀ i, e (theta C i) = LusztigAlgebraB.theta C i :=
  ⟨AlgEquiv.refl, fun _ => rfl⟩

/-- Property. The radical is that of the form built from the twisted coproduct `r`: for a
bilinear form `β` on `ℤ[I]` with the values `i · j` of the Cartan datum on the basis and for `q`
the indeterminate, the class of `x` in `f` is zero exactly when `x` is in the radical of
`QuantumGroup.lusztigBilinForm β q`. -/
theorem mk_eq_zero_iff_mem_lusztigRadical [DecidableEq I] (β : LinearMap.BilinForm ℤ (I →₀ ℤ))
    (hβ : ∀ i j, β (Finsupp.single i 1) (Finsupp.single j 1) = C.pairing i j)
    (x : FreeAlgebra (RatFunc ℚ) I) :
    mk C x = 0 ↔ x ∈ lusztigRadical β (Units.mk0 RatFunc.X RatFunc.X_ne_zero) :=
  Ideal.Quotient.eq_zero_iff_mem.trans (mem_lusztigRadical_iff_mem_formRadical C β hβ x).symm

/-- Property. Lusztig's form passes to `f`, and there it is nondegenerate: an element of `f`
orthogonal to all of `f` is zero. -/
theorem exists_form :
    ∃ B : LusztigF C →ₗ[RatFunc ℚ] LusztigF C →ₗ[RatFunc ℚ] RatFunc ℚ,
      (∀ x y, B (mk C x) (mk C y) = LusztigFree.form C x y) ∧
        ∀ x, (∀ y, B x y = 0) → x = 0 :=
  ⟨LusztigAlgebraB.form C, LusztigAlgebraSanity.form_mk C,
    fun _ h => LusztigAlgebraSanity.eq_zero_of_form_eq_zero C h⟩

/-- Property. The classes `θ_i` generate `f` as an algebra over `ℚ(q)`. -/
theorem adjoin_range_theta : Algebra.adjoin (RatFunc ℚ) (Set.range (theta C)) = ⊤ :=
  LusztigAlgebraSanity.adjoin_range_theta C

/-- Property. Generators with `i · j = 0` commute in `f`: the element `θ_i θ_j - θ_j θ_i` is in
the radical. -/
theorem theta_mul_theta_comm {i j : I} (h : C.pairing i j = 0) :
    theta C i * theta C j = theta C j * theta C i :=
  LusztigAlgebraSanity.theta_mul_theta_comm C h

/-- Property. The quantum Serre relation for `i · i = 2 d` and `i · j = -d`:
`(q_i + q_i⁻¹) θ_i θ_j θ_i - θ_i² θ_j - θ_j θ_i² = 0` in `f`, with `q_i = q ^ d`. -/
theorem theta_serre_of_pairing {i j : I} (d : ℕ) (hd : 0 < d) (hi : C.pairing i i = 2 * d)
    (hij : C.pairing i j = -d) :
    ((RatFunc.X : RatFunc ℚ) ^ d + (RatFunc.X ^ d)⁻¹) • (theta C i * theta C j * theta C i) -
      theta C i * theta C i * theta C j - theta C j * theta C i * theta C i = 0 :=
  LusztigAlgebraSanity.theta_serre_of_pairing C d hd hi hij

/-- Property. The quantum Serre relations hold in `f` for every Cartan datum and every pair
`i ≠ j`: `∑ₗ (-1)ˡ [1 - a_ij choose l]_(q_i) θ_i^(1 - a_ij - l) θ_j θ_i^l = 0`, with
`q_i = q ^ (d i)`. -/
theorem qSerre_theta_eq_zero {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (theta C i) (theta C j) = 0 :=
  LusztigAlgebraSanity.qSerre_theta_eq_zero C hij

/-- Value. No power of a generator is zero in `f`. -/
theorem theta_pow_ne_zero (i : I) (n : ℕ) : theta C i ^ n ≠ 0 :=
  LusztigAlgebraSanity.theta_pow_ne_zero C i n

/-- Value. No generator is a scalar. -/
theorem theta_ne_smul_one (i : I) (a : RatFunc ℚ) : theta C i ≠ a • (1 : LusztigF C) :=
  LusztigAlgebraSanity.theta_ne_smul_one C i a

/-- Value. Different generators are different elements of `f`. -/
theorem theta_ne_theta {i j : I} (h : j ≠ i) : theta C j ≠ theta C i :=
  LusztigAlgebraSanity.theta_ne_theta C h

end General

/-- Example. In type `A₁` the algebra `f` is not zero. -/
theorem typeA_one_one_ne_zero : (1 : LusztigF (CartanDatum.typeA 1)) ≠ 0 :=
  LusztigAlgebraSanity.typeA_one_one_ne_zero

/-- Example. In type `A₂` the quantum Serre relation
`θ₁² θ₂ - (q + q⁻¹) θ₁ θ₂ θ₁ + θ₂ θ₁² = 0` holds in `f`: the algebra `f` is a proper quotient
of the free algebra. -/
theorem typeA_two_serre :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 -
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0) +
      theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 *
        theta (CartanDatum.typeA 2) 0 = 0 :=
  LusztigAlgebraSanity.typeA_two_serre

/-- Non-example. In type `A₂` the generators do not commute: `θ₁ θ₂ ≠ θ₂ θ₁`. -/
theorem typeA_two_theta_mul_theta_ne :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 ≠
      theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 :=
  LusztigAlgebraSanity.typeA_two_theta_mul_theta_ne

/-- Example. In type `A₃` the first and the third generator commute. -/
theorem typeA_three_theta_mul_theta_comm :
    theta (CartanDatum.typeA 3) 0 * theta (CartanDatum.typeA 3) 2 =
      theta (CartanDatum.typeA 3) 2 * theta (CartanDatum.typeA 3) 0 :=
  LusztigAlgebraSanity.typeA_three_theta_mul_theta_comm

/-- Example. In type `B₂` the quantum Serre relation of the long root is taken at `q₂ = q²`:
`(q² + q⁻²) θ₂ θ₁ θ₂ - θ₂² θ₁ - θ₁ θ₂² = 0` in `f`. -/
theorem typeB2_serre_long :
    ((RatFunc.X : RatFunc ℚ) ^ 2 + (RatFunc.X ^ 2)⁻¹) •
        (theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1) -
      theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 -
      theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 1 = 0 :=
  LusztigAlgebraSanity.typeB2_serre_long

/-- Non-example. In type `B₂` the expression of the quantum Serre relation of the long root
with `q + q⁻¹` in place of `q² + q⁻²` is not zero in `f`. -/
theorem typeB2_serre_long_ne_zero :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1) -
      theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 0 -
      theta CartanDatum.typeB2 0 * theta CartanDatum.typeB2 1 * theta CartanDatum.typeB2 1 ≠ 0 :=
  LusztigAlgebraSanity.typeB2_serre_long_ne_zero

/-- Property. In finite type `f` is the negative part of the quantum group: for a Cartan datum
of finite type there is an isomorphism of algebras from `f` onto the subalgebra `U⁻` of
`U_q(𝔤)` over `ℚ(q)` generated by the `F_i`, for the root lattice datum, that sends `θ_i` to
`F_i`; so the radical is the ideal generated by the quantum Serre relations. -/
theorem exists_algEquiv_negPart {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) :
    ∃ e : LusztigF C ≃ₐ[RatFunc ℚ]
        Uq.negPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C),
      ∀ i : I, (e (theta C i) : Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          (RootDatum.rootLattice C)) =
        Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) i :=
  LusztigAlgebraSanity.exists_algEquiv_negPart hC

end QuantumGroup.LusztigFSanity
