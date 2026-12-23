/-
Tests for the R-symbols of a braided linear monoidal category.
-/
import Canon.TensorCat.RSymbol
import Canon.Lemmas.TensorCat.PointedLinear
import Canon.Lemmas.TensorCat.PointedSymmetric
import Canon.Lemmas.FusionMat.Dagger
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests for R-symbols

* Values: in the pointed category of a bicharacter `b` the R-symbol of the lines of degrees
  `x`, `y` multiplies a splitting vertex by `b(x, y)`; on the lines graded by `ℤ/3` over `ℤ/7`
  with braiding `2^(xy)` the R-symbol of two lines of degree `1` is `2`; on the super vector
  spaces the R-symbol of two odd lines is `-1`, the sign of the exchange of two fermions, so
  that an R-symbol is not an identity map in disguise; on modules over a commutative ring
  the R-symbol exchanges the two tensor factors.
* Values beyond lines: for two particles `τ` of the Fibonacci theory over `ℂ` the R-symbols
  of the channels `1` and `τ` are `e^{-4πi/5}` and `e^{3πi/5}`.
* Properties: the R-symbol is the composite with the crossing and is bijective; two
  exchanges give the double braiding, and the identity in a symmetric category; the
  R-symbols are natural in the two legs and in the incoming leg; the R-symbol of `a` with a
  tensor product `b ⊗ d` is built from those of `a` with `b` and with `d` (the hexagon); the
  R-symbol with the unit object is given by the unit isomorphisms.
* The inverse and unitarity: the inverse of the R-symbol is the composition with the inverse
  crossing; the two R-symbols of the Fibonacci theory are phases, of absolute value `1`.
-/

namespace TensorCat

namespace RSymbolSanity

open CategoryTheory MonoidalCategory Pointed

universe w v u

/-! ### Properties -/

section General

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The R-symbol sends a splitting vertex to its composite with the crossing. -/
theorem rSymbol_apply (a b c : C) (ψ : c ⟶ a ⊗ b) :
    rSymbol k a b c ψ = ψ ≫ (β_ a b).hom :=
  rfl

/-- The R-symbol is bijective: the composite with the inverse crossing is its inverse. -/
theorem rSymbol_bijective (a b c : C) : Function.Bijective (rSymbol k a b c) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun φ => φ ≫ (β_ a b).inv, fun ψ => ?_, fun φ => ?_⟩
  · show (ψ ≫ (β_ a b).hom) ≫ (β_ a b).inv = ψ
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · show (φ ≫ (β_ a b).inv) ≫ (β_ a b).hom = φ
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Two exchanges compose a splitting vertex with the double braiding. -/
theorem rSymbol_rSymbol (a b c : C) (ψ : c ⟶ a ⊗ b) :
    rSymbol k b a c (rSymbol k a b c ψ) = ψ ≫ (β_ a b).hom ≫ (β_ b a).hom := by
  rw [rSymbol_apply, rSymbol_apply, Category.assoc]

/-- The R-symbols are natural in the two legs. -/
theorem rSymbol_comp_tensorHom {a a' b b' : C} (c : C) (ψ : c ⟶ a ⊗ b) (f : a ⟶ a')
    (g : b ⟶ b') :
    rSymbol k a' b' c (ψ ≫ (f ⊗ₘ g)) = rSymbol k a b c ψ ≫ (g ⊗ₘ f) := by
  rw [rSymbol_apply, rSymbol_apply, Category.assoc, Category.assoc,
    BraidedCategory.braiding_naturality]

/-- The R-symbols are natural in the incoming leg. -/
theorem rSymbol_comp {c c' : C} (a b : C) (χ : c' ⟶ c) (ψ : c ⟶ a ⊗ b) :
    rSymbol k a b c' (χ ≫ ψ) = χ ≫ rSymbol k a b c ψ :=
  Category.assoc _ _ _

/-- The hexagon: the R-symbol of `a` with `b ⊗ d` exchanges `a` first with `b` and then with
`d`. -/
theorem rSymbol_tensor (a b d c : C) (ψ : c ⟶ a ⊗ (b ⊗ d)) :
    rSymbol k a (b ⊗ d) c ψ =
      ψ ≫ (α_ a b d).inv ≫ (β_ a b).hom ▷ d ≫ (α_ b a d).hom ≫ b ◁ (β_ a d).hom ≫
        (α_ b d a).inv := by
  rw [rSymbol_apply, BraidedCategory.braiding_tensor_right_hom]

/-- The R-symbol with the unit object is given by the unit isomorphisms. -/
theorem rSymbol_unit (a c : C) (ψ : c ⟶ a ⊗ 𝟙_ C) :
    rSymbol k a (𝟙_ C) c ψ = ψ ≫ (ρ_ a).hom ≫ (λ_ a).inv := by
  rw [rSymbol_apply, braiding_tensorUnit_right]

end General

section Symmetric

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric category two exchanges give back the splitting vertex. -/
theorem rSymbol_rSymbol_of_symmetric (a b c : C) (ψ : c ⟶ a ⊗ b) :
    rSymbol k b a c (rSymbol k a b c ψ) = ψ := by
  rw [rSymbol_rSymbol, SymmetricCategory.symmetry, Category.comp_id]

end Symmetric

/-! ### Values -/

section Pointed

/-- In the pointed category of a bicharacter `b`, the R-symbol of the lines of degrees `x` and
`y` multiplies the scalar of a splitting vertex by `b(x, y)`. -/
theorem scalar_rSymbol {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} (x y z : Pointed b) (ψ : z ⟶ x ⊗ y) :
    scalar (rSymbol R x y z ψ) = scalar ψ * b.toFun x.deg y.deg :=
  rfl

/-- On the lines graded by `ℤ/3` over `ℤ/7` with braiding `2^(xy)`, the R-symbol of two lines
of degree `1`, on the splitting vertex with scalar `1` of the line of degree `2`, is `2`. -/
theorem scalar_rSymbol_bicharThree :
    scalar (rSymbol (ZMod 7) (⟨1⟩ : Pointed bicharThree) ⟨1⟩ ⟨2⟩ (ofScalar 1 rfl)) = 2 := by
  rw [scalar_rSymbol]
  decide

/-- On the super vector spaces the R-symbol of two odd lines, on the splitting vertex with
scalar `1` of the even line, is `-1`: exchanging two fermions gives a sign. -/
theorem scalar_rSymbol_signTwo :
    scalar (rSymbol ℚ (⟨1⟩ : Pointed signTwo) ⟨1⟩ ⟨0⟩ (ofScalar 1 rfl)) = -1 := by
  rw [scalar_rSymbol, scalar_ofScalar, one_mul]
  exact signTwo_one_one

end Pointed

section Modules

/-- On modules over a commutative ring the R-symbol exchanges the two tensor factors. -/
theorem rSymbol_moduleCat_apply {R : Type u} [CommRing R] (V W U : ModuleCat.{u} R)
    (ψ : U ⟶ V ⊗ W) (u : U) :
    (rSymbol R V W U ψ).hom u = TensorProduct.comm R V W (ψ.hom u) :=
  rfl

end Modules

section Fibonacci

open FSymbol FSymbol.Fibonacci FSymbol.Fibonacci.Fib

/-- The R-symbols of two particles `τ` of the Fibonacci theory over the complex numbers, with
the labels `1` and `τ` and `τ ⊗ τ = 1 ⊕ τ`: with `ζ = e^{πi/5}`, the R-symbol of the vacuum
channel is multiplication by `R_1^{ττ} = ζ⁶ = e^{-4πi/5}` and that of the channel `τ` is
multiplication by `R_τ^{ττ} = ζ³ = e^{3πi/5}`.  Both splitting spaces are non-zero and the
two scalars differ, so the exchange of two particles `τ` is not a scalar. -/
theorem rSymbol_fibonacci :
    (∀ ψ : obj complexDatum 0 ⟶ obj complexDatum 1 ⊗ obj complexDatum 1,
      rSymbol ℂ (obj complexDatum 1) (obj complexDatum 1) (obj complexDatum 0) ψ =
        Complex.exp (Real.pi * Complex.I / 5) ^ 6 • ψ) ∧
    (∀ ψ : obj complexDatum 1 ⟶ obj complexDatum 1 ⊗ obj complexDatum 1,
      rSymbol ℂ (obj complexDatum 1) (obj complexDatum 1) (obj complexDatum 1) ψ =
        Complex.exp (Real.pi * Complex.I / 5) ^ 3 • ψ) ∧
    (∃ ψ : obj complexDatum 0 ⟶ obj complexDatum 1 ⊗ obj complexDatum 1, ψ ≠ 0) ∧
    (∃ ψ : obj complexDatum 1 ⟶ obj complexDatum 1 ⊗ obj complexDatum 1, ψ ≠ 0) ∧
    Complex.exp (Real.pi * Complex.I / 5) ^ 6 ≠ Complex.exp (Real.pi * Complex.I / 5) ^ 3 := by
  have hv : ∀ u : Fin 2, (realization complexDatum).v 1 1 u ≫
      (β_ ((realization complexDatum).X 1) ((realization complexDatum).X 1)).hom =
        FSymbol.Fibonacci.rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 u •
          (realization complexDatum).v 1 1 u := fun u =>
    FusionMat.vec_braidHom (k := ℂ) symmFusion (FSymbol.Fibonacci.rSymbol (zeta ^ 6) (zeta ^ 3))
      1 1 u
  have h0 : FSymbol.Fibonacci.rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 0 = zeta ^ 6 := by
    simp [FSymbol.Fibonacci.rSymbol, fusion]
  have h1 : FSymbol.Fibonacci.rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 1 = zeta ^ 3 := by
    simp [FSymbol.Fibonacci.rSymbol, fusion]
  have hne : ∀ u : Fin 2, fusion 1 1 u → (realization complexDatum).v 1 1 u ≠ 0 := by
    intro u hu h
    have h4 := (realization complexDatum).coeff_id u
    rw [← (realization complexDatum).v_w 1 1 u hu, h, Limits.zero_comp,
      (realization complexDatum).coeff_zero] at h4
    exact zero_ne_one h4
  have key : ∀ (u : Fin 2) (ψ : (realization complexDatum).X u ⟶
      (realization complexDatum).X 1 ⊗ (realization complexDatum).X 1),
      ψ ≫ (β_ ((realization complexDatum).X 1) ((realization complexDatum).X 1)).hom =
        FSymbol.Fibonacci.rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 u • ψ := by
    intro u ψ
    have hψ := (realization complexDatum).eq_coeff_smul_v (s := 1) (t := 1) (v := u) ψ
    rw [hψ, Linear.smul_comp, hv u, smul_comm]
  refine ⟨fun ψ => ?_, fun ψ => ?_, ⟨_, hne 0 (by decide)⟩, ⟨_, hne 1 (by decide)⟩, ?_⟩
  · exact (key 0 ψ).trans (by rw [h0]; rfl)
  · exact (key 1 ψ).trans (by rw [h1]; rfl)
  · change zeta ^ 6 ≠ zeta ^ 3
    intro h
    have h5 := zeta_pow_five
    have h3 : zeta ^ 3 * (zeta ^ 3 - 1) = 0 := by
      have : zeta ^ 3 * (zeta ^ 3 - 1) = zeta ^ 6 - zeta ^ 3 := by ring
      rw [this, h, sub_self]
    have hz : zeta ≠ 0 := fun h0 => by rw [h0] at h5; norm_num at h5
    have h31 : zeta ^ 3 = 1 := by
      rcases mul_eq_zero.1 h3 with h' | h'
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h') hz
      · exact sub_eq_zero.1 h'
    have h2 : zeta ^ 2 = -1 := by
      have : zeta ^ 5 = zeta ^ 3 * zeta ^ 2 := by ring
      rw [this, h31, one_mul] at h5
      exact h5
    have h1' : zeta = -1 := by
      have : zeta ^ 3 = zeta ^ 2 * zeta := by ring
      rw [this, h2] at h31
      linear_combination -h31
    exact zeta_ne_neg_one h1'

end Fibonacci

/-! ### The inverse and unitarity -/

section Inverse

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The inverse. The composite of the R-symbol of a splitting vertex with the inverse of the
crossing is the vertex: the inverse of `R_c^{ab}` is the composition with `R_{ab}⁻¹`. -/
theorem rSymbol_comp_braiding_inv (a b c : C) (ψ : c ⟶ a ⊗ b) :
    rSymbol k a b c ψ ≫ (β_ a b).inv = ψ := by
  rw [rSymbol_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Inverse

section Unitarity

open FSymbol FSymbol.Fibonacci FSymbol.Fibonacci.Fib

/-- Unitarity. Each of the two R-symbols of two particles `τ` of the Fibonacci theory is the
multiplication by a phase, a complex number of absolute value `1`: its inverse is its
conjugate, as for a braiding element whose inverse is its adjoint. -/
theorem exists_norm_eq_one_rSymbol_fibonacci (u : Fin 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ : obj complexDatum u ⟶ obj complexDatum 1 ⊗ obj complexDatum 1,
      rSymbol ℂ (obj complexDatum 1) (obj complexDatum 1) (obj complexDatum u) ψ = c • ψ := by
  have hn : ‖Complex.exp (Real.pi * Complex.I / 5)‖ = 1 := by
    have h : (Real.pi : ℂ) * Complex.I / 5 = ((Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  fin_cases u
  · exact ⟨_, by rw [norm_pow, hn, one_pow], rSymbol_fibonacci.1⟩
  · exact ⟨_, by rw [norm_pow, hn, one_pow], rSymbol_fibonacci.2.1⟩

end Unitarity

section FibonacciChannel

open FSymbol FSymbol.Fibonacci FSymbol.Fibonacci.Fib

/-- The channel `τ` of two particles `τ` of the Fibonacci theory has a splitting vertex that
is not zero, on which the R-symbol is multiplication by `e^{3πi/5}` and not by the scalar
`e^{-4πi/5}` of the vacuum channel: the exchange of two particles `τ` is not a scalar. -/
theorem exists_rSymbol_fibonacci_ne :
    ∃ ψ : obj complexDatum 1 ⟶ obj complexDatum 1 ⊗ obj complexDatum 1, ψ ≠ 0 ∧
      rSymbol ℂ (obj complexDatum 1) (obj complexDatum 1) (obj complexDatum 1) ψ =
        Complex.exp (Real.pi * Complex.I / 5) ^ 3 • ψ ∧
      rSymbol ℂ (obj complexDatum 1) (obj complexDatum 1) (obj complexDatum 1) ψ ≠
        Complex.exp (Real.pi * Complex.I / 5) ^ 6 • ψ := by
  obtain ⟨-, h1, -, ⟨ψ, hψ⟩, hne⟩ := rSymbol_fibonacci
  refine ⟨ψ, hψ, h1 ψ, fun h => ?_⟩
  have h0 : (Complex.exp (Real.pi * Complex.I / 5) ^ 3 -
      Complex.exp (Real.pi * Complex.I / 5) ^ 6) • ψ = 0 := by
    rw [sub_smul, ← h1 ψ, h, sub_self]
  rcases smul_eq_zero.1 h0 with h' | h'
  · exact hne (sub_eq_zero.1 h').symm
  · exact hψ h'

end FibonacciChannel

end RSymbolSanity

end TensorCat
