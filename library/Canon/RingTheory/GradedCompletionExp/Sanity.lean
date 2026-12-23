import Canon.RingTheory.GradedCompletionExp
import Canon.RingTheory.PowerSeries.FormalLog
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Tests for the exponential and the logarithm in a graded completion

Values: the terms of degree at most `2` of `exp x` and `log g`, the exponential of a homogeneous
element `a` of degree `1` is `∑ a ^ d / d!`, and `exp 0 = 1`, `log 1 = 0`. Properties: the
addition formula for commuting elements, `log (exp x) = x` and `exp (log g) = g`, compatibility
with maps of completions, the first terms of the Baker–Campbell–Hausdorff series; in a graded
bialgebra the exponential matches the primitive elements with the group-like ones. Links with
Mathlib: the series are `PowerSeries.exp ℚ` and `PowerSeries.log ℚ`, and in the power series
ring over the rational numbers `exp X` and `log (1 + X)` are these series. Link within the
library: in that ring the logarithm is `PowerSeries.formalLog`. Examples in the
completion of the algebra of noncommutative polynomials: for two different variables the
addition formula fails, and `exp x` is not `1 + x`.
-/

namespace GradedCompletion.ExpSanity

open PowerSeries

section Exp

variable {R A B : Type*} [CommSemiring R] [Algebra ℚ R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]
  {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

/-- Value. The exponential begins with `1`. -/
theorem component_zero_exp (x : GradedCompletion 𝒜) : component 𝒜 0 (exp x) = 1 :=
  GradedCompletion.component_zero_exp x

/-- Value. The term of degree `1` of `exp x` is that of `x`. -/
theorem component_one_exp (x : GradedCompletion 𝒜) : component 𝒜 1 (exp x) = component 𝒜 1 x :=
  GradedCompletion.component_one_exp x

/-- Value. The term of degree `2` of `exp x` is that of `x + x ^ 2 / 2`. -/
theorem component_two_exp (x : GradedCompletion 𝒜) (hx : component 𝒜 0 x = 0) :
    component 𝒜 2 (exp x) =
      component 𝒜 2 x + algebraMap ℚ R 2⁻¹ • (component 𝒜 1 x * component 𝒜 1 x) :=
  GradedCompletion.component_two_exp hx

/-- Value. The exponential of `0` is `1`. -/
theorem exp_zero : exp (0 : GradedCompletion 𝒜) = 1 :=
  GradedCompletion.exp_zero

/-- Value. The exponential of a homogeneous element `a` of degree `1` is the series of the
`a ^ d / d!`. -/
theorem component_exp_ofHomogeneous_one (a : 𝒜 1) (d : ℕ) :
    component 𝒜 d (exp (ofHomogeneous 𝒜 1 a)) =
      algebraMap ℚ R ((d.factorial : ℚ)⁻¹) • (a : A) ^ d :=
  GradedCompletion.component_exp_ofHomogeneous_one a d

/-- Property. The addition formula holds for commuting elements without terms of degree `0`. -/
theorem exp_add (x y : GradedCompletion 𝒜) (hx : component 𝒜 0 x = 0)
    (hy : component 𝒜 0 y = 0) (h : Commute x y) : exp (x + y) = exp x * exp y :=
  GradedCompletion.exp_add hx hy h

/-- Property. The exponential of `n • x` is the `n`-th power of the exponential of `x`. -/
theorem exp_nsmul (x : GradedCompletion 𝒜) (hx : component 𝒜 0 x = 0) (n : ℕ) :
    exp (n • x) = exp x ^ n :=
  GradedCompletion.exp_nsmul hx n

/-- Property. The exponentials of commuting elements commute. -/
theorem commute_exp (x y : GradedCompletion 𝒜) (hx : component 𝒜 0 x = 0)
    (hy : component 𝒜 0 y = 0) (h : Commute x y) : Commute (exp x) (exp y) :=
  GradedCompletion.commute_exp hx hy h

/-- Property. The exponential commutes with the maps induced on completions. -/
theorem map_exp (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) (x : GradedCompletion 𝒜) :
    map φ hφ (exp x) = exp (map φ hφ x) :=
  GradedCompletion.map_exp φ hφ x

/-- Link with Mathlib. The coefficients of the series that defines `exp` are those of Mathlib's
formal exponential series. -/
theorem coeff_exp_eq_sum_coeff_exp (x : GradedCompletion 𝒜) (d : ℕ) :
    coeff d ((exp x : GradedCompletion 𝒜) : PowerSeries A) =
      ∑ n ∈ Finset.range (d + 1),
        algebraMap ℚ R (coeff n (PowerSeries.exp ℚ)) • coeff d ((x : PowerSeries A) ^ n) :=
  GradedCompletion.coeff_exp_eq_sum_coeff_exp x d

end Exp

section Log

variable {R A B : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]
  {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

/-- Value. The logarithm has no term of degree `0`. -/
theorem component_zero_log (g : GradedCompletion 𝒜) : component 𝒜 0 (log g) = 0 :=
  GradedCompletion.component_zero_log g

/-- Value. The term of degree `1` of `log g` is that of `g`. -/
theorem component_one_log (g : GradedCompletion 𝒜) : component 𝒜 1 (log g) = component 𝒜 1 g :=
  GradedCompletion.component_one_log g

/-- Value. The term of degree `2` of `log g` is that of `(g - 1) - (g - 1) ^ 2 / 2`. -/
theorem component_two_log (g : GradedCompletion 𝒜) (hg : component 𝒜 0 g = 1) :
    component 𝒜 2 (log g) =
      component 𝒜 2 g - algebraMap ℚ R 2⁻¹ • (component 𝒜 1 g * component 𝒜 1 g) :=
  GradedCompletion.component_two_log hg

/-- Value. The logarithm of `1` is `0`. -/
theorem log_one : log (1 : GradedCompletion 𝒜) = 0 :=
  GradedCompletion.log_one

/-- Property. The logarithm undoes the exponential. -/
theorem log_exp (x : GradedCompletion 𝒜) (hx : component 𝒜 0 x = 0) : log (exp x) = x :=
  GradedCompletion.log_exp hx

/-- Property. The exponential undoes the logarithm. -/
theorem exp_log (g : GradedCompletion 𝒜) (hg : component 𝒜 0 g = 1) : exp (log g) = g :=
  GradedCompletion.exp_log hg

/-- Property. The exponential is injective on the elements without a term of degree `0`. -/
theorem exp_injective (x y : GradedCompletion 𝒜) (hx : component 𝒜 0 x = 0)
    (hy : component 𝒜 0 y = 0) (h : exp x = exp y) : x = y := by
  rw [← GradedCompletion.log_exp hx, h, GradedCompletion.log_exp hy]

/-- Property. Every element with term of degree `0` equal to `1` is the exponential of exactly
one element without a term of degree `0`. -/
theorem existsUnique_exp_eq (g : GradedCompletion 𝒜) (hg : component 𝒜 0 g = 1) :
    ∃! x : GradedCompletion 𝒜, component 𝒜 0 x = 0 ∧ exp x = g :=
  ⟨log g, ⟨GradedCompletion.component_zero_log g, GradedCompletion.exp_log hg⟩, fun y hy => by
    rw [← hy.2, GradedCompletion.log_exp hy.1]⟩

/-- Property. The exponentials of `x` and `-x` are inverse to each other. -/
theorem exp_mul_exp_neg (x : GradedCompletion 𝒜) (hx : component 𝒜 0 x = 0) :
    exp x * exp (-x) = 1 :=
  GradedCompletion.exp_mul_exp_neg hx

/-- Property. The logarithm of a product of commuting elements is the sum of the logarithms. -/
theorem log_mul (g h : GradedCompletion 𝒜) (hg : component 𝒜 0 g = 1)
    (hh : component 𝒜 0 h = 1) (hc : Commute g h) : log (g * h) = log g + log h :=
  GradedCompletion.log_mul hg hh hc

/-- Property. The logarithm commutes with the maps induced on completions. -/
theorem map_log (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) (g : GradedCompletion 𝒜) :
    map φ hφ (log g) = log (map φ hφ g) :=
  GradedCompletion.map_log φ hφ g

/-- Value. The Baker–Campbell–Hausdorff series `log (exp x * exp y)` begins with
`x + y + (x * y - y * x) / 2`: its term of degree `2`. -/
theorem component_two_log_exp_mul_exp (x y : GradedCompletion 𝒜) (hx : component 𝒜 0 x = 0)
    (hy : component 𝒜 0 y = 0) :
    component 𝒜 2 (log (exp x * exp y)) =
      component 𝒜 2 x + component 𝒜 2 y +
        algebraMap ℚ R 2⁻¹ • (component 𝒜 1 x * component 𝒜 1 y -
          component 𝒜 1 y * component 𝒜 1 x) :=
  GradedCompletion.component_two_log_exp_mul_exp hx hy

/-- Link with Mathlib. The coefficients of the series that defines `log` are those of Mathlib's
formal series of `log (1 + X)`. -/
theorem coeff_log_eq_sum_coeff_log (g : GradedCompletion 𝒜) (d : ℕ) :
    coeff d ((log g : GradedCompletion 𝒜) : PowerSeries A) =
      ∑ n ∈ Finset.range (d + 1), algebraMap ℚ R (coeff n (PowerSeries.log ℚ)) •
        coeff d (((g : PowerSeries A) - 1) ^ n) :=
  GradedCompletion.coeff_log_eq_sum_coeff_log g d

end Log

section Coproduct

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [Ring H] [Bialgebra R H]
  {ℋ : ℕ → Submodule R H} [SetLike.GradedMonoid ℋ]
  {𝒯 : ℕ → Submodule R (H ⊗[R] H)} [SetLike.GradedMonoid 𝒯]

omit [Algebra ℚ R] in
/-- The images of two elements of the completion under `a ↦ a ⊗ 1` and `b ↦ 1 ⊗ b` commute. -/
theorem commute_map_includeLeft_includeRight
    (hl : ∀ d, ∀ a ∈ ℋ d, (includeLeft : H →ₐ[R] H ⊗[R] H) a ∈ 𝒯 d)
    (hr : ∀ d, ∀ a ∈ ℋ d, (includeRight : H →ₐ[R] H ⊗[R] H) a ∈ 𝒯 d)
    (x y : GradedCompletion ℋ) : Commute (map _ hl x) (map _ hr y) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_mul, component_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, component_map, component_map]
  simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- Property. In the completion of a graded bialgebra `H` the exponential matches the primitive
elements with the group-like ones: an element `x` without a term of degree `0` satisfies
`δ x = x ⊗ 1 + 1 ⊗ x` exactly when `g = exp x` satisfies `δ g = g ⊗ g`. -/
theorem comul_exp_eq_iff (hδ : ∀ d, ∀ a ∈ ℋ d, Bialgebra.comulAlgHom R H a ∈ 𝒯 d)
    (hl : ∀ d, ∀ a ∈ ℋ d, (includeLeft : H →ₐ[R] H ⊗[R] H) a ∈ 𝒯 d)
    (hr : ∀ d, ∀ a ∈ ℋ d, (includeRight : H →ₐ[R] H ⊗[R] H) a ∈ 𝒯 d)
    (x : GradedCompletion ℋ) (hx : component ℋ 0 x = 0) :
    map _ hδ (exp x) = map _ hl (exp x) * map _ hr (exp x) ↔
      map _ hδ x = map _ hl x + map _ hr x := by
  have h0 {φ : H →ₐ[R] H ⊗[R] H} (hφ : ∀ d, ∀ a ∈ ℋ d, φ a ∈ 𝒯 d) :
      component 𝒯 0 (map φ hφ x) = 0 := by
    rw [component_map, hx, map_zero]
  rw [GradedCompletion.map_exp, GradedCompletion.map_exp, GradedCompletion.map_exp,
    ← GradedCompletion.exp_add (h0 hl) (h0 hr) (commute_map_includeLeft_includeRight hl hr x x)]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [← GradedCompletion.log_exp (h0 hδ), h, GradedCompletion.log_exp]
  rw [map_add, h0, h0, add_zero]

end Coproduct

section PowerSeriesRing

/-- Every power series over the rational numbers lies in the graded completion of `ℚ` along the
family of the powers of the unit ideal: this completion is the power series ring `ℚ⟦X⟧`. -/
theorem mem_rat (f : PowerSeries ℚ) :
    f ∈ GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i := by
  intro d
  have h : (⊤ : Submodule ℚ ℚ) ^ d = ⊤ := by
    rw [← Ideal.one_eq_top, one_pow]
  show coeff d f ∈ (⊤ : Submodule ℚ ℚ) ^ d
  rw [h]
  exact Submodule.mem_top

/-- Link with Mathlib. In the power series ring over the rational numbers, the exponential of the
variable is Mathlib's formal exponential series. -/
theorem coe_exp_X :
    ((exp (⟨X, mem_rat X⟩ : GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i) :
      GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i) : PowerSeries ℚ) =
        PowerSeries.exp ℚ := by
  rw [coe_exp]
  exact evalSeries_X_rat _

/-- Link with Mathlib. In the power series ring over the rational numbers, the logarithm of
`1 + X` is Mathlib's formal series of `log (1 + X)`. -/
theorem coe_log_one_add_X :
    ((log (⟨1 + X, mem_rat (1 + X)⟩ : GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i) :
      GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i) : PowerSeries ℚ) =
        PowerSeries.log ℚ := by
  rw [coe_log]
  show evalSeries ℚ ((1 + X : PowerSeries ℚ) - 1) (PowerSeries.log ℚ) = _
  rw [add_sub_cancel_left]
  exact evalSeries_X_rat _

/-- Link within the library. In the power series ring over the rational numbers, the graded
completion of `ℚ` along the powers of the unit ideal, the logarithm of the graded completion is
the formal logarithm of power series, `PowerSeries.formalLog`: the two definitions give the same
series, for every series `f`. -/
theorem coe_log_eq_formalLog (f : PowerSeries ℚ) :
    ((log (⟨f, mem_rat f⟩ : GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i) :
      GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i) : PowerSeries ℚ) =
        PowerSeries.formalLog f := by
  ext m
  simp [PowerSeries.formalLog, GradedCompletion.log, coeff_mk]

end PowerSeriesRing

section FreeAlgebra

variable {X : Type*}

/-- A variable is a noncommutative polynomial homogeneous of degree `1`. -/
theorem ι_mem_gradedPart (a : X) : FreeAlgebra.ι ℚ a ∈ FreeAlgebra.gradedPart ℚ X 1 := by
  rw [FreeAlgebra.gradedPart, pow_one]
  exact Submodule.subset_span ⟨a, rfl⟩

/-- Example. In the completion of the algebra of noncommutative polynomials, the exponential of
a variable `a` is the series of the `a ^ d / d!`. -/
theorem component_exp_ι (a : X) (d : ℕ) :
    component (FreeAlgebra.gradedPart ℚ X) d
        (exp (ofHomogeneous (FreeAlgebra.gradedPart ℚ X) 1
          ⟨FreeAlgebra.ι ℚ a, ι_mem_gradedPart a⟩)) =
      (d.factorial : ℚ)⁻¹ • FreeAlgebra.ι ℚ a ^ d :=
  GradedCompletion.component_exp_ofHomogeneous_one _ d

/-- Non-example. For two different variables `a` and `b` the addition formula fails: the product
of the exponentials of `a` and `b` is not the exponential of `a + b`. -/
theorem exp_mul_exp_ne_exp_add (a b : X) (hab : a ≠ b) :
    exp (ofHomogeneous (FreeAlgebra.gradedPart ℚ X) 1 ⟨FreeAlgebra.ι ℚ a, ι_mem_gradedPart a⟩) *
        exp (ofHomogeneous (FreeAlgebra.gradedPart ℚ X) 1
          ⟨FreeAlgebra.ι ℚ b, ι_mem_gradedPart b⟩) ≠
      exp (ofHomogeneous (FreeAlgebra.gradedPart ℚ X) 1 ⟨FreeAlgebra.ι ℚ a, ι_mem_gradedPart a⟩ +
        ofHomogeneous (FreeAlgebra.gradedPart ℚ X) 1 ⟨FreeAlgebra.ι ℚ b, ι_mem_gradedPart b⟩) := by
  intro h
  have h1 := commute_component_one_of_exp_mul_exp
    (by rw [component_ofHomogeneous, if_neg zero_ne_one])
    (by rw [component_ofHomogeneous, if_neg zero_ne_one]) h
  rw [component_ofHomogeneous_self, component_ofHomogeneous_self] at h1
  exact FreeAlgebra.ι_mul_ι_ne hab h1

/-- Non-example. The exponential of a variable `a` is not `1 + a`: the terms of degree `2`
differ. -/
theorem exp_ne_one_add (a : X) :
    exp (ofHomogeneous (FreeAlgebra.gradedPart ℚ X) 1 ⟨FreeAlgebra.ι ℚ a, ι_mem_gradedPart a⟩) ≠
      1 + ofHomogeneous (FreeAlgebra.gradedPart ℚ X) 1 ⟨FreeAlgebra.ι ℚ a, ι_mem_gradedPart a⟩ := by
  intro h
  have h2 := congrArg (component (FreeAlgebra.gradedPart ℚ X) 2) h
  rw [component_exp_ι, map_add, component_one, if_neg (by norm_num), component_ofHomogeneous,
    if_neg (by norm_num), add_zero] at h2
  have h3 := congrArg (FreeAlgebra.lift ℚ fun _ : X => (1 : ℚ)) h2
  rw [map_smul, map_pow, FreeAlgebra.lift_ι_apply, map_zero] at h3
  norm_num at h3

end FreeAlgebra

end GradedCompletion.ExpSanity
