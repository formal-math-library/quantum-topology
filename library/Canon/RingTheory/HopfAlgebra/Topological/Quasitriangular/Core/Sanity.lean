import Canon.RingTheory.HopfAlgebra.Topological.Quasitriangular.Core
import Canon.Lemmas.RingTheory.HopfAlgebra.Topological.CompletedLaws
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Tests for the product of the `h`-adic completion of a `k⟦h⟧`-algebra

The file tests `CompletedTensorProduct.completedMul A`, the product `Â × Â → Â` of the `h`-adic
completion `Â` of an algebra `A` over `k⟦h⟧`. The completion map `A → Â` is `AdicCompletion.of`,
and "the image of `a`" below is its value at `a`.

* Characterisation: the product of the images of `a` and `b` is the image of `a b`, and the
  product is the only `k⟦h⟧`-bilinear map with these values.
* Continuity: the product lies in `hⁿ Â` as soon as one factor does; it is computed level by
  level on representatives, `x y ≡ a b` modulo `hⁿ` when `x ≡ a` and `y ≡ b`.
* Properties: the product is associative, the image of `1` is a two-sided unit, and the product
  is commutative when `A` is.
* Link: for `A = k⟦h⟧` it is the multiplication of the ring `AdicCompletion (h) k⟦h⟧` of Mathlib.
* Values: for `A = H ⊗ H` the product of the images of `a ⊗ b` and `c ⊗ d` is the image of
  `a c ⊗ b d`; in the completion of the `2 × 2` matrices over `k⟦h⟧` the products of the matrix
  units `E₁₂`, `E₂₁` in the two orders are the images of `E₁₁` and of `E₂₂`, which are different;
  in the completion of `k⟦h⟧[x]` the image of `1 - h x` has a two-sided inverse, which it does
  not have in `k⟦h⟧[x]`.
-/

namespace CompletedTensorProduct.CompletedMulSanity

universe u

open TensorProduct CompletedTensorProduct

variable {k : Type u} [Field k]

section General

variable (A : Type*) [Ring A] [Algebra (PowerSeries k) A]

/-! ### The characterisation -/

/-- The product restricts to the product of `A`: the product of the images of `a` and `b` in the
completion is the image of `a b`. -/
theorem completedMul_of (a b : A) :
    completedMul A (AdicCompletion.of _ A a) (AdicCompletion.of _ A b) =
      AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) A (a * b) := by
  rw [completedMul, TensorProduct.curry_apply, LinearMap.comp_apply, tensor_of_tmul_of, map_of,
    LinearMap.mul'_apply]

/-- Two linear maps from the completion of `A` into a separated module are equal at every point
when they are equal at the images of the elements of `A`. -/
theorem apply_eq_of_forall_of {N : Type*} [AddCommGroup N] [Module (PowerSeries k) N]
    [IsHausdorff (Ideal.span {(PowerSeries.X : PowerSeries k)}) N]
    {f g : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A →ₗ[PowerSeries k] N}
    (h : ∀ a : A, f (AdicCompletion.of _ A a) = g (AdicCompletion.of _ A a))
    (x : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A) : f x = g x :=
  LinearMap.congr_fun
    (AdicCompletion.linearMap_ext_of (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))
      h) x

/-- The completion of `A` is complete and separated for the `h`-adic topology. -/
theorem isAdicComplete_completion :
    IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries k)})
      (AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A) :=
  AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))

/-- Uniqueness: a `k⟦h⟧`-bilinear map `Â × Â → Â` that sends the images of `a` and `b` to the
image of `a b`, for all `a`, `b` in `A`, is the product of the completion. -/
theorem completedMul_unique
    (B : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A →ₗ[PowerSeries k]
      AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A →ₗ[PowerSeries k]
        AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A)
    (h : ∀ a b : A, B (AdicCompletion.of _ A a) (AdicCompletion.of _ A b) =
      AdicCompletion.of _ A (a * b)) : B = completedMul A := by
  have := isAdicComplete_completion (k := k) A
  have h₁ : ∀ (a : A) (y : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A),
      B (AdicCompletion.of _ A a) y = completedMul A (AdicCompletion.of _ A a) y :=
    fun a => apply_eq_of_forall_of A fun b => by rw [h, completedMul_of]
  exact LinearMap.ext fun x => LinearMap.ext fun y =>
    apply_eq_of_forall_of A (f := B.flip y) (g := (completedMul A).flip y) (fun a => h₁ a y) x

/-! ### Continuity -/

/-- The product is `h`-adically continuous in each argument: it lies in `hⁿ Â` as soon as one of
the two factors does. -/
theorem completedMul_mem_pow (n : ℕ)
    (x y : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A)
    (h : x ∈ (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ : Submodule (PowerSeries k)
        (AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A)) ∨
      y ∈ (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ : Submodule (PowerSeries k)
        (AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A))) :
    completedMul A x y ∈ (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ :
      Submodule (PowerSeries k)
        (AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A)) := by
  have key : ∀ (f : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A →ₗ[
        PowerSeries k] AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A)
      (z : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A),
      z ∈ (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ : Submodule (PowerSeries k)
        (AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A)) →
      f z ∈ (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ : Submodule (PowerSeries k)
        (AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A)) := fun f z hz => by
    have hmem := Submodule.mem_map_of_mem (f := f) hz
    rw [Submodule.map_smul''] at hmem
    exact Submodule.smul_mono le_rfl le_top hmem
  rcases h with h | h
  · exact key ((completedMul A).flip y) x h
  · exact key (completedMul A x) y h

/-- The product is computed on representatives, level by level: if `x` and `y` are congruent to
the images of `a` and `b` modulo `hⁿ`, then their product is congruent to the image of `a b`
modulo `hⁿ`. -/
theorem eval_completedMul (n : ℕ)
    (x y : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A) (a b : A)
    (hx : AdicCompletion.eval _ A n x = Submodule.Quotient.mk a)
    (hy : AdicCompletion.eval _ A n y = Submodule.Quotient.mk b) :
    AdicCompletion.eval _ A n (completedMul A x y) = Submodule.Quotient.mk (a * b) := by
  have hfg : (Ideal.span {(PowerSeries.X : PowerSeries k)}).FG := Submodule.fg_span_singleton _
  have hx' : x - AdicCompletion.of _ A a ∈ (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ :
      Submodule (PowerSeries k) (AdicCompletion _ A)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, hx,
      AdicCompletion.eval_of, Submodule.mkQ_apply, sub_self]
  have hy' : y - AdicCompletion.of _ A b ∈ (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ :
      Submodule (PowerSeries k) (AdicCompletion _ A)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, hy,
      AdicCompletion.eval_of, Submodule.mkQ_apply, sub_self]
  have e : completedMul A x y - AdicCompletion.of _ A (a * b) =
      completedMul A (x - AdicCompletion.of _ A a) y +
        completedMul A (AdicCompletion.of _ A a) (y - AdicCompletion.of _ A b) := by
    rw [map_sub, LinearMap.sub_apply, map_sub, completedMul_of]
    abel
  have h := add_mem (completedMul_mem_pow A n _ y (Or.inl hx'))
    (completedMul_mem_pow A n (AdicCompletion.of _ A a) _ (Or.inr hy'))
  rw [← e, AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub,
    AdicCompletion.eval_of, Submodule.mkQ_apply, sub_eq_zero] at h
  exact h

/-! ### Associativity and the unit -/

/-- The product of the completion is associative. -/
theorem completedMul_assoc
    (x y z : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A) :
    completedMul A (completedMul A x y) z = completedMul A x (completedMul A y z) := by
  have := isAdicComplete_completion (k := k) A
  have h₁ : ∀ (a b : A) (z : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A),
      completedMul A (completedMul A (AdicCompletion.of _ A a) (AdicCompletion.of _ A b)) z =
        completedMul A (AdicCompletion.of _ A a) (completedMul A (AdicCompletion.of _ A b) z) :=
    fun a b => apply_eq_of_forall_of A
      (f := completedMul A (completedMul A (AdicCompletion.of _ A a) (AdicCompletion.of _ A b)))
      (g := completedMul A (AdicCompletion.of _ A a) ∘ₗ completedMul A (AdicCompletion.of _ A b))
      fun c => by
        rw [LinearMap.comp_apply, completedMul_of, completedMul_of, completedMul_of,
          completedMul_of, mul_assoc]
  have h₂ : ∀ (a : A) (y z : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A),
      completedMul A (completedMul A (AdicCompletion.of _ A a) y) z =
        completedMul A (AdicCompletion.of _ A a) (completedMul A y z) :=
    fun a y z => apply_eq_of_forall_of A
      (f := (completedMul A).flip z ∘ₗ completedMul A (AdicCompletion.of _ A a))
      (g := completedMul A (AdicCompletion.of _ A a) ∘ₗ (completedMul A).flip z)
      (fun b => h₁ a b z) y
  exact apply_eq_of_forall_of A (f := (completedMul A).flip z ∘ₗ (completedMul A).flip y)
    (g := (completedMul A).flip (completedMul A y z)) (fun a => h₂ a y z) x

/-- The image of `1` is a left unit for the product of the completion. -/
theorem completedMul_one_left
    (x : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A) :
    completedMul A (AdicCompletion.of _ A 1) x = x :=
  have := isAdicComplete_completion (k := k) A
  apply_eq_of_forall_of A (f := completedMul A (AdicCompletion.of _ A 1)) (g := LinearMap.id)
    (fun a => by rw [completedMul_of, one_mul, LinearMap.id_apply]) x

/-- The image of `1` is a right unit for the product of the completion. -/
theorem completedMul_one_right
    (x : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A) :
    completedMul A x (AdicCompletion.of _ A 1) = x :=
  have := isAdicComplete_completion (k := k) A
  apply_eq_of_forall_of A (f := (completedMul A).flip (AdicCompletion.of _ A 1))
    (g := LinearMap.id)
    (fun a => by rw [LinearMap.flip_apply, completedMul_of, mul_one, LinearMap.id_apply]) x

end General

/-! ### Commutative algebras and the ring of Mathlib -/

section Commutative

/-- When `A` is commutative, so is the product of its completion. -/
theorem completedMul_comm (A : Type*) [CommRing A] [Algebra (PowerSeries k) A]
    (x y : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A) :
    completedMul A x y = completedMul A y x := by
  have := isAdicComplete_completion (k := k) A
  have h₁ : ∀ (a : A) (y : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) A),
      completedMul A (AdicCompletion.of _ A a) y = completedMul A y (AdicCompletion.of _ A a) :=
    fun a => apply_eq_of_forall_of A (f := completedMul A (AdicCompletion.of _ A a))
      (g := (completedMul A).flip (AdicCompletion.of _ A a))
      fun b => by rw [LinearMap.flip_apply, completedMul_of, completedMul_of, mul_comm]
  exact apply_eq_of_forall_of A (f := (completedMul A).flip y) (g := completedMul A y)
    (fun a => h₁ a y) x

/-- Link with Mathlib: for `A = k⟦h⟧` the product of the completion is the multiplication of the
commutative ring `AdicCompletion (h) k⟦h⟧`. -/
theorem completedMul_powerSeries
    (x y : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) (PowerSeries k)) :
    completedMul (PowerSeries k) x y = x * y := by
  have := isAdicComplete_completion (k := k) (PowerSeries k)
  have h₁ : ∀ (a : PowerSeries k)
      (y : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) (PowerSeries k)),
      completedMul (PowerSeries k) (AdicCompletion.of _ _ a) y = AdicCompletion.of _ _ a * y :=
    fun a => apply_eq_of_forall_of (PowerSeries k)
      (f := completedMul (PowerSeries k) (AdicCompletion.of _ _ a))
      (g := LinearMap.mul (PowerSeries k) _ (AdicCompletion.of _ _ a))
      fun b => by
        rw [completedMul_of, LinearMap.mul_apply']
        exact map_mul (algebraMap (PowerSeries k) (AdicCompletion _ (PowerSeries k))) a b
  exact apply_eq_of_forall_of (PowerSeries k) (f := (completedMul (PowerSeries k)).flip y)
    (g := (LinearMap.mul (PowerSeries k) _).flip y) (fun a => h₁ a y) x

end Commutative

/-! ### Values -/

section TensorSquare

variable (H : Type*) [Ring H] [Algebra (PowerSeries k) H]

/-- The source's use: for `A = H ⊗ H` the product of the images of two pure tensors in `H ⊗̂ H`
is the image of the factorwise product, `(a ⊗ b) (c ⊗ d) = a c ⊗ b d`. -/
theorem completedMul_tmul (a b c d : H) :
    completedMul (H ⊗[PowerSeries k] H) (AdicCompletion.of _ _ (a ⊗ₜ b))
        (AdicCompletion.of _ _ (c ⊗ₜ d)) =
      AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) (H ⊗[PowerSeries k] H)
        ((a * c) ⊗ₜ (b * d)) := by
  rw [completedMul_of, Algebra.TensorProduct.tmul_mul_tmul]

end TensorSquare

section Matrices

/-- The order of the factors: in the completion of the `2 × 2` matrices over `k⟦h⟧` the product
of the images of the matrix units `E₁₂` and `E₂₁` is the image of `E₁₁`, the product in the
other order is the image of `E₂₂`, and these two images are different. -/
theorem completedMul_matrix_single :
    completedMul (k := k) (Matrix (Fin 2) (Fin 2) (PowerSeries k))
        (AdicCompletion.of _ _ (Matrix.single 0 1 1))
        (AdicCompletion.of _ _ (Matrix.single 1 0 1)) =
      AdicCompletion.of _ _ (Matrix.single 0 0 1) ∧
    completedMul (k := k) (Matrix (Fin 2) (Fin 2) (PowerSeries k))
        (AdicCompletion.of _ _ (Matrix.single 1 0 1))
        (AdicCompletion.of _ _ (Matrix.single 0 1 1)) =
      AdicCompletion.of _ _ (Matrix.single 1 1 1) ∧
    AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)})
        (Matrix (Fin 2) (Fin 2) (PowerSeries k)) (Matrix.single 0 0 1) ≠
      AdicCompletion.of _ _ (Matrix.single 1 1 1) := by
  have e₁ : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) (PowerSeries k)) *
      Matrix.single 1 0 1 = Matrix.single 0 0 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have e₂ : (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) (PowerSeries k)) *
      Matrix.single 0 1 1 = Matrix.single 1 1 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  rw [completedMul_of, completedMul_of, e₁, e₂]
  refine ⟨rfl, rfl, fun h => ?_⟩
  let φ : Matrix (Fin 2) (Fin 2) (PowerSeries k) →ₗ[PowerSeries k] PowerSeries k :=
    LinearMap.proj 0 ∘ₗ LinearMap.proj 0
  have h₁ := congrArg (CompletedTensorProduct.map φ) h
  rw [map_of, map_of] at h₁
  have h₂ : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) (PowerSeries k)) 0 0 =
      (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) (PowerSeries k)) 0 0 :=
    AdicCompletion.of_injective _ _ h₁
  simp at h₂

end Matrices

section GeometricSeries

open Polynomial

/-- A product outside the image of the algebra: in the completion of the polynomial algebra
`k⟦h⟧[x]` the image of `1 - h x` has a two-sided inverse for the product, the sum of the series
`∑ hⁿ xⁿ`, although `1 - h x` is not invertible in `k⟦h⟧[x]`. -/
theorem exists_completedMul_one_sub_eq_one :
    (∃ s : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) (PowerSeries k)[X],
      completedMul (PowerSeries k)[X]
          (AdicCompletion.of _ _ (1 - C (PowerSeries.X : PowerSeries k) * X)) s =
        AdicCompletion.of _ _ 1 ∧
      completedMul (PowerSeries k)[X] s
          (AdicCompletion.of _ _ (1 - C (PowerSeries.X : PowerSeries k) * X)) =
        AdicCompletion.of _ _ 1) ∧
    ¬ IsUnit (1 - C (PowerSeries.X : PowerSeries k) * X : (PowerSeries k)[X]) := by
  have hpow : ∀ n : ℕ, (C (PowerSeries.X : PowerSeries k) * X) ^ n ∈
      (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ :
        Submodule (PowerSeries k) (PowerSeries k)[X]) := fun n => by
    rw [mul_pow, ← C_pow, ← smul_eq_C_mul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) trivial
  let f : ℕ → (PowerSeries k)[X] := fun n =>
    ∑ j ∈ Finset.range n, (C (PowerSeries.X : PowerSeries k) * X) ^ j
  have hf : ∀ n, f n ≡ f (n + 1) [SMOD (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ :
      Submodule (PowerSeries k) (PowerSeries k)[X])] := fun n => by
    rw [SModEq.sub_mem, ← neg_mem_iff, neg_sub]
    show f (n + 1) - f n ∈ _
    simp only [f, Finset.sum_range_succ, add_sub_cancel_left]
    exact hpow n
  let s := AdicCompletion.mk (Ideal.span {(PowerSeries.X : PowerSeries k)}) (PowerSeries k)[X]
    (AdicCompletion.AdicCauchySequence.mk _ _ f hf)
  have hs : ∀ n, AdicCompletion.eval _ _ n s = Submodule.Quotient.mk (f n) := fun n => rfl
  have hev : ∀ n, AdicCompletion.eval (Ideal.span {(PowerSeries.X : PowerSeries k)}) _ n
      (AdicCompletion.of _ _ (1 - C (PowerSeries.X : PowerSeries k) * X)) =
      Submodule.Quotient.mk (1 - C (PowerSeries.X : PowerSeries k) * X) := fun n => rfl
  have hone : ∀ (z : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)})
      (PowerSeries k)[X]),
      (∀ n, AdicCompletion.eval _ _ n z = Submodule.Quotient.mk
        (1 - (C (PowerSeries.X : PowerSeries k) * X) ^ n)) → z = AdicCompletion.of _ _ 1 :=
    fun z hz => by
      ext n
      rw [← AdicCompletion.eval_apply, hz n, ← AdicCompletion.eval_apply, AdicCompletion.eval_of,
        Submodule.mkQ_apply, Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff]
      exact hpow n
  refine ⟨⟨s, hone _ fun n => ?_, hone _ fun n => ?_⟩, fun hu => ?_⟩
  · rw [eval_completedMul _ n _ _ _ _ (hev n) (hs n), mul_neg_geom_sum]
  · rw [eval_completedMul _ n _ _ _ _ (hs n) (hev n), geom_sum_mul_neg]
  · obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 hu
    have h1 := congrArg (fun p => coeff p 1) hr
    simp only [coeff_C_succ, coeff_sub, coeff_one, one_ne_zero, if_false, coeff_C_mul,
      coeff_X_one, mul_one, zero_sub] at h1
    exact PowerSeries.X_ne_zero (neg_eq_zero.1 h1.symm)

end GeometricSeries

end CompletedTensorProduct.CompletedMulSanity
