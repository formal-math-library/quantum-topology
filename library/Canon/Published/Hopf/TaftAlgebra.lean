/-
The Taft Hopf algebras, their characters and their integrals.
-/
import Canon.Lemmas.Algebra.QOscillatorChebyshev
import Canon.Lemmas.QuantumGroup.AntipodeAxioms
import Canon.RepresentationTheory.QuantumGroup.Forms
import Mathlib.Algebra.Category.HopfAlgCat.Basic

/-!
# The Taft Hopf algebras

Let `ζ` be a primitive `n`-th root of unity in a field `k`, `n ≥ 1`. The Taft algebra is generated
by `g` and `x` with the relations `gⁿ = 1`, `xⁿ = 0` and `g x = ζ x g`. It is a Hopf algebra in which
`g` is group-like and `x` is skew-primitive; its dimension is `n²`.

## Main definitions

* `Published.Taft.taftHopfAlgebra`: the Taft Hopf algebra, an object of Mathlib's category of Hopf
  algebras over `k`.
* `Published.Taft.g`, `Published.Taft.x`: its generators.
* `Published.Taft.lift`: the universal property of the underlying algebra.
* `Published.Taft.comul`, `Published.Taft.counit`, `Published.Taft.antipode`: the
  coproduct, the counit and the antipode as algebra maps.
* `Published.Taft.character`: the characters of the Taft algebra.
* `Published.Taft.leftIntegral`, `Published.Taft.rightIntegral`: a left and a right
  integral.
-/

open MulOpposite TensorProduct

namespace Published.Taft

universe u

variable {k : Type u} [Field k]

section algebra

variable (ζ : k) (n : ℕ)

/-- The group-like generator `g` of the Taft algebra. -/
noncomputable def g : TaftAlgebra k ζ n :=
  RingQuot.mkAlgHom k _ (FreeAlgebra.ι k .g)

/-- The skew-primitive generator `x` of the Taft algebra. -/
noncomputable def x : TaftAlgebra k ζ n :=
  RingQuot.mkAlgHom k _ (FreeAlgebra.ι k .x)

/-- The relation `gⁿ = 1`. -/
theorem g_pow : g ζ n ^ n = 1 := by
  rw [g, ← map_pow, RingQuot.mkAlgHom_rel k TaftAlgebra.Rel.g_pow, map_one]

/-- The relation `xⁿ = 0`. -/
theorem x_pow : x ζ n ^ n = 0 := by
  rw [x, ← map_pow, RingQuot.mkAlgHom_rel k TaftAlgebra.Rel.x_pow, map_zero]

/-- The relation `g x = ζ x g`. -/
theorem g_mul_x : g ζ n * x ζ n = ζ • (x ζ n * g ζ n) := by
  rw [g, x, ← map_mul, RingQuot.mkAlgHom_rel k TaftAlgebra.Rel.g_x, map_smul, map_mul]

end algebra

variable {ζ : k} {n : ℕ}

section lift

variable {A : Type*} [Semiring A] [Algebra k A]

/-- The universal property of the Taft algebra: elements `G` and `X` of an algebra with `Gⁿ = 1`,
`Xⁿ = 0` and `G X = ζ X G` are the images of `g` and `x` under an algebra map. -/
noncomputable def lift (G X : A) (hG : G ^ n = 1) (hX : X ^ n = 0) (hGX : G * X = ζ • (X * G)) :
    TaftAlgebra k ζ n →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun | .g => G | .x => X, by
    rintro _ _ ⟨⟩ <;> simp [hG, hX, hGX]⟩

/-- The map of the universal property on `g`. -/
@[simp]
theorem lift_g {G X : A} (hG : G ^ n = 1) (hX : X ^ n = 0) (hGX : G * X = ζ • (X * G)) :
    lift G X hG hX hGX (g ζ n) = G := by
  simp [lift, g]

/-- The map of the universal property on `x`. -/
@[simp]
theorem lift_x {G X : A} (hG : G ^ n = 1) (hX : X ^ n = 0) (hGX : G * X = ζ • (X * G)) :
    lift G X hG hX hGX (x ζ n) = X := by
  simp [lift, x]

/-- Two algebra maps on the Taft algebra that agree on `g` and `x` are equal. -/
theorem algHom_ext {φ ψ : TaftAlgebra k ζ n →ₐ[k] A} (hg : φ (g ζ n) = ψ (g ζ n))
    (hx : φ (x ζ n) = ψ (x ζ n)) : φ = ψ := by
  refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext ?_))
  rintro (_ | _)
  exacts [hg, hx]

end lift

/-- A property that holds for scalars and for the generators, and passes to sums and products,
holds for the whole Taft algebra. -/
theorem induction_on {P : TaftAlgebra k ζ n → Prop} (a : TaftAlgebra k ζ n)
    (algebraMap : ∀ c, P (algebraMap k _ c)) (g : P (g ζ n)) (x : P (x ζ n))
    (add : ∀ a b, P a → P b → P (a + b)) (mul : ∀ a b, P a → P b → P (a * b)) : P a := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  induction a using FreeAlgebra.induction with
  | grade0 c => simpa using algebraMap c
  | grade1 y => cases y; exacts [g, x]
  | mul a b ha hb => simpa using mul _ _ ha hb
  | add a b ha hb => simpa using add _ _ ha hb

variable [NeZero n]

/-- The element `gⁿ⁻¹` is a right inverse of `g`. -/
theorem g_mul_g_pow : g ζ n * g ζ n ^ (n - 1) = 1 := by
  rw [← pow_succ', Nat.sub_one_add_one (NeZero.ne n), g_pow]

/-- The element `gⁿ⁻¹` is a left inverse of `g`. -/
theorem g_pow_mul_g : g ζ n ^ (n - 1) * g ζ n = 1 := by
  rw [← pow_succ, Nat.sub_one_add_one (NeZero.ne n), g_pow]

/-- The inverse of `g` passes `x`. -/
theorem x_mul_g_pow : x ζ n * g ζ n ^ (n - 1) = ζ • (g ζ n ^ (n - 1) * x ζ n) := by
  calc x ζ n * g ζ n ^ (n - 1)
      = g ζ n ^ (n - 1) * (g ζ n * x ζ n) * g ζ n ^ (n - 1) := by
        rw [← mul_assoc, g_pow_mul_g, one_mul]
    _ = _ := by
        rw [g_mul_x, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, g_mul_g_pow, mul_one]

/-- The product `g⁻¹ x` is nilpotent. -/
theorem g_pow_mul_x_pow : (g ζ n ^ (n - 1) * x ζ n) ^ n = 0 := by
  have h (m : ℕ) : ∃ c : k, (g ζ n ^ (n - 1) * x ζ n) ^ m =
      c • ((g ζ n ^ (n - 1)) ^ m * x ζ n ^ m) := by
    induction m with
    | zero => exact ⟨1, by simp⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      have h := QOscillator.mul_pow_of_mul_eq_smul (x_mul_g_pow (ζ := ζ) (n := n)) m
      exact ⟨c * ζ ^ m, by rw [pow_succ', hc, mul_smul_comm, mul_assoc, ← mul_assoc (x ζ n), h,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, ← pow_succ', ← mul_assoc, ← pow_succ']⟩
  obtain ⟨c, hc⟩ := h n
  rw [hc, x_pow, mul_zero, smul_zero]

/-- The coproduct of the Taft algebra, as an algebra map: `Δ g = g ⊗ g` and
`Δ x = x ⊗ 1 + g ⊗ x`. -/
noncomputable def comul (hζ : IsPrimitiveRoot ζ n) :
    TaftAlgebra k ζ n →ₐ[k] TaftAlgebra k ζ n ⊗[k] TaftAlgebra k ζ n :=
  lift (g ζ n ⊗ₜ g ζ n) (x ζ n ⊗ₜ 1 + g ζ n ⊗ₜ x ζ n)
    (by rw [Algebra.TensorProduct.tmul_pow, g_pow, Algebra.TensorProduct.one_def])
    (by
      refine (QOscillator.add_pow_of_isPrimitiveRoot
        (B := TaftAlgebra k ζ n ⊗[k] TaftAlgebra k ζ n) ?_ hζ (NeZero.pos n)).trans ?_
      · simp [Algebra.TensorProduct.tmul_mul_tmul, g_mul_x, smul_tmul']
      · simp [Algebra.TensorProduct.tmul_pow, x_pow])
    (by simp [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, g_mul_x, smul_tmul'])

/-- The counit of the Taft algebra, as an algebra map: `ε g = 1` and `ε x = 0`. -/
noncomputable def counit : TaftAlgebra k ζ n →ₐ[k] k :=
  lift 1 0 (one_pow n) (zero_pow (NeZero.ne n)) (by simp)

/-- The antipode of the Taft algebra, as an algebra map to the opposite algebra: `S g = g⁻¹` and
`S x = -g⁻¹ x`, where `g⁻¹ = gⁿ⁻¹`. -/
noncomputable def antipode : TaftAlgebra k ζ n →ₐ[k] (TaftAlgebra k ζ n)ᵐᵒᵖ :=
  lift (op (g ζ n ^ (n - 1))) (op (-(g ζ n ^ (n - 1) * x ζ n)))
    (by rw [← op_pow, ← pow_mul, mul_comm, pow_mul, g_pow, one_pow, op_one])
    (by rw [← op_pow, neg_pow (g ζ n ^ (n - 1) * x ζ n), g_pow_mul_x_pow, mul_zero, op_zero])
    (by
      rw [← op_mul, ← op_mul, ← op_smul, neg_mul (g ζ n ^ (n - 1) * x ζ n), mul_assoc, x_mul_g_pow,
        mul_neg (g ζ n ^ (n - 1)), smul_neg, mul_smul_comm])

section maps

variable (hζ : IsPrimitiveRoot ζ n)

/-- The coproduct of `g`. -/
@[simp]
theorem comul_g : comul hζ (g ζ n) = g ζ n ⊗ₜ g ζ n := lift_g ..

/-- The coproduct of `x`. -/
@[simp]
theorem comul_x : comul hζ (x ζ n) = x ζ n ⊗ₜ 1 + g ζ n ⊗ₜ x ζ n := lift_x ..

/-- The counit of `g`. -/
@[simp]
theorem counit_g : counit (g ζ n) = 1 := lift_g ..

/-- The counit of `x`. -/
@[simp]
theorem counit_x : counit (x ζ n) = 0 := lift_x ..

/-- The antipode of `g`. -/
@[simp]
theorem antipode_g : antipode (g ζ n) = op (g ζ n ^ (n - 1)) := lift_g ..

/-- The antipode of `x`. -/
@[simp]
theorem antipode_x : antipode (x ζ n) = op (-(g ζ n ^ (n - 1) * x ζ n)) := lift_x ..

/-- The first antipode axiom. -/
theorem mul_rTensor_comul (a : TaftAlgebra k ζ n) :
    LinearMap.mul' k _ ((QuantumGroup.unopLinearMap antipode).rTensor _ (comul hζ a)) =
      algebraMap k _ (counit a) := by
  induction a using induction_on with
  | algebraMap c => simp [Algebra.TensorProduct.algebraMap_apply]
  | g => simp [g_pow_mul_g]
  | x => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => exact QuantumGroup.mul_rTensor_comul_mul _ _ _ ha hb

/-- The second antipode axiom. -/
theorem mul_lTensor_comul (a : TaftAlgebra k ζ n) :
    LinearMap.mul' k _ ((QuantumGroup.unopLinearMap antipode).lTensor _ (comul hζ a)) =
      algebraMap k _ (counit a) := by
  induction a using induction_on with
  | algebraMap c => simp [Algebra.TensorProduct.algebraMap_apply]
  | g => simp [g_mul_g_pow]
  | x => simp [mul_neg (g ζ n), ← mul_assoc, g_mul_g_pow]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => exact QuantumGroup.mul_lTensor_comul_mul _ _ _ ha hb

/-- The coproduct and the counit make the Taft algebra a bialgebra. -/
noncomputable abbrev bialgebra : Bialgebra k (TaftAlgebra k ζ n) :=
  .ofAlgHom (comul hζ) counit
    (algHom_ext (by simp) (by simp [tmul_add, add_tmul, add_assoc, Algebra.TensorProduct.one_def]))
    (algHom_ext (by simp) (by simp))
    (algHom_ext (by simp) (by simp))

/-- The antipode makes the Taft algebra a Hopf algebra. -/
noncomputable abbrev hopfAlgebra : HopfAlgebra k (TaftAlgebra k ζ n) where
  __ := bialgebra hζ
  antipode := QuantumGroup.unopLinearMap antipode
  mul_antipode_rTensor_comul := LinearMap.ext (mul_rTensor_comul hζ)
  mul_antipode_lTensor_comul := LinearMap.ext (mul_lTensor_comul hζ)

end maps

/-- The *Taft Hopf algebra* of a primitive `n`-th root of unity `ζ` in a field `k`: the algebra
generated by `g` and `x` with the relations `gⁿ = 1`, `xⁿ = 0` and `g x = ζ x g`, with the coproduct
`Δ g = g ⊗ g`, `Δ x = x ⊗ 1 + g ⊗ x`, the counit `ε g = 1`, `ε x = 0` and the antipode `S g = g⁻¹`,
`S x = -g⁻¹ x`.

See more: etingof-ostrik-finite-tensor-categories p.27
See more: qi-hopfological-algebra p.5
Convention: the coproduct of `x` is `x ⊗ 1 + g ⊗ x`, as in the cited works; other authors take `x ⊗ g + 1 ⊗ x`. -/
noncomputable def taftHopfAlgebra {ζ : k} {n : ℕ} [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    HopfAlgCat.{u} k :=
  letI := hopfAlgebra hζ
  .of k (TaftAlgebra k ζ n)

/-- The *character* `χ` of the Taft algebra with `χ g = c` and `χ x = 0`, for an `n`-th root of
unity `c` in the field `k`, as an algebra map to `k`.

See more: standard textbooks -/
noncomputable def character {ζ : k} {n : ℕ} [NeZero n] (c : k) (hc : c ^ n = 1) :
    TaftAlgebra k ζ n →ₐ[k] k :=
  lift c 0 hc (zero_pow (NeZero.ne n)) (by simp)

variable (ζ : k) (n : ℕ)

/-- The left integral `(1 + g + ⋯ + gⁿ⁻¹) xⁿ⁻¹` in the Taft algebra.

See more: egno-tensor-categories p.144 -/
noncomputable def leftIntegral : TaftAlgebra k ζ n :=
  (∑ i ∈ Finset.range n, g ζ n ^ i) * x ζ n ^ (n - 1)

/-- The right integral `xⁿ⁻¹ (1 + g + ⋯ + gⁿ⁻¹)` in the Taft algebra.

See more: egno-tensor-categories p.144 -/
noncomputable def rightIntegral : TaftAlgebra k ζ n :=
  x ζ n ^ (n - 1) * ∑ i ∈ Finset.range n, g ζ n ^ i

end Published.Taft
