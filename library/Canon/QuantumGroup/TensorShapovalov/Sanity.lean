/-
Tests for the factor-wise q-Shapovalov form on a tensor product of integrable modules.
-/
import Canon.QuantumGroup.TensorShapovalov
import Canon.Lemmas.FurtherNotions.TensorBar.FactorwiseForm
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.TensorPure
import Canon.Lemmas.QuantumGroup.ShapovalovNondegenerate
import Canon.Lemmas.QuantumGroup.TensorShapovalovIntegral
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.TorusRep
import Canon.Lemmas.Crystal.WeightLatticeSl2

/-!
# Tests for `IntegrableModule.piTensorShapovalov`

The factor-wise q-Shapovalov form `IntegrableModule.piTensorShapovalov W lam hlam` of
`V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)` is the form `IntegrableModule.Carrier.piTensorShapovalov C n` of the spaces
of the modules, for `n m i = ⟨h_i, λ_m⟩` (`lattice_piTensorShapovalov_eq`).  The tests of the
first sections are stated for every family `lam` of exponents; the last section states the main
ones for a weight lattice `W` and dominant weights `λ_m = lam m`.

In the first sections, `V(λ_m) = IntegrableModule.RootForm C (lam m)` with highest weight vector
`v_m`, and `⟨ , ⟩ = IntegrableModule.Carrier.shapovalov C (lam m)` on each factor, antilinear in
its first variable.

* There is exactly one form, antilinear in the first variable and linear in the second, with
  the values `⟨⨂ x_m, ⨂ y_m⟩ = ∏ ⟨x_m, y_m⟩` on pure tensors, and it is the factor-wise
  q-Shapovalov form; the zero form does not have these values.
* The form is antilinear in the first variable and linear in the second; it takes the value `1`
  at the tensor product of the highest weight vectors, `q⁻¹` after multiplying the first
  variable by `q`, and `q` after multiplying the second variable by `q`; so it is not symmetric.
* The form `IntegrableModule.Carrier.piTensorShapovalovFlip` is the form with its two variables
  exchanged, `(x, y) ↦ ⟨y, x⟩`; it takes the value `q` at `(q • ⨂ v_m, ⨂ v_m)`.
* On tensors of the vectors `F_{i_1} ⋯ F_{i_r} v_m`, which span the factors, the form is
  symmetric, and it is the only form, antilinear in the first variable and linear in the second,
  with its values on these tensors.
* For one factor the form is the q-Shapovalov form of the factor, and not that form with its
  arguments exchanged: they differ at `(q • v, v)`.  For no factor it takes the value `1` at the
  empty tensor.
* An operator on one factor of the first variable moves to the second variable as its adjoint
  for the q-Shapovalov form of that factor: `F_i ↦ q_i⁻¹ K_i E_i`, `E_i ↦ q_i⁻¹ K_i⁻¹ F_i`,
  `K_i ↦ K_i⁻¹` on the `k`-th factor; `K_i ⊗ ⋯ ⊗ K_i ↦ K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`.
* One more factor: `⟨x ⊗ a, y ⊗ b⟩ = ⟨x, y⟩ ⟨a, b⟩` for `x`, `y` in the tensor product of the
  first factors and `a`, `b` in the last one.
* Values: with `F_i` applied to the `k`-th factor of `⨂ v_m` the form takes the value
  `1 + q_i² + ⋯ + q_i^(2 (lam k i - 1))`; applied to two different factors it gives orthogonal
  vectors.  For `𝔰𝔩₂` and `V(1) ⊗ V(1)`: `⟨F v ⊗ v, F v ⊗ v⟩ = 1` and `⟨F v ⊗ v, v ⊗ F v⟩ = 0`;
  for `V(2) ⊗ V(1)`: `⟨F v ⊗ v, F v ⊗ v⟩ = 1 + q²`.  At `q = 1` the first value specializes to
  `lam k i = ⟨h_i, λ_k⟩`.
* Nondegeneracy: for every Cartan datum and all dominant weights `λ_1, …, λ_ℓ` the form is
  nondegenerate on `V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)`, in both variables.
* The form is `⟨x, y⟩ = (y, bar x)` for the product of the polarizations and the tensor product
  of the bar involutions of the factors.
* On the integral form `V_{λ₁}^ℤ ⊗ ⋯ ⊗ V_{λ_ℓ}^ℤ` of the tensor product the form takes values
  in `ℤ[q, q⁻¹]`.
* For a weight lattice `W` and dominant weights `λ_m`: the values on pure tensors, and the form
  is the only one with these values; the value `1` at the tensor product of the highest weight
  vectors; antilinearity in the first variable; nondegeneracy; values in `ℤ[q, q⁻¹]` on the
  integral form; the generator `F_i` of the quantum group with torus `P*`, acting on one factor,
  has the adjoint `q_i⁻¹ K_i E_i` on that factor; on `V(2) ⊗ V(1)` for `𝔰𝔩₂` with the weight
  lattice `ℤ`, `⟨F v ⊗ v, F v ⊗ v⟩ = 1 + q²`.
* For a weight lattice the form together with the quasi-R-matrix `Θ`, with `E_i`, `F_i` acting
  through the coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`: the form `(x, y) ↦ ⟨Θ x, y⟩`
  satisfies `⟨Θ (u x), y⟩ = ⟨Θ x, τ(u) y⟩` for the source's antiautomorphism `τ` and `u = F_i`,
  `E_i`, `K_i`. The factor-wise form and the form `(x, y) ↦ ⟨x, Θ y⟩` do not: on two factors, with
  `a = v ⊗ v` and `b = F_i v ⊗ v`, the values `⟨F_i a, b⟩` and `⟨a, τ(F_i) b⟩` differ, and so do
  `⟨F_i a, Θ b⟩` and `⟨a, Θ τ(F_i) b⟩`.
-/

namespace QuantumGroup.TensorShapovalovSanity

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-! ### Existence and uniqueness -/

/-- Exactly one form, antilinear in the first variable and linear in the second, has the values
of the factor-wise q-Shapovalov form on pure tensors. -/
theorem existsUnique_piTensorShapovalov :
    ∃! B : (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ] RatFunc ℚ,
      ∀ x y : ∀ m, IntegrableModule.RootForm C (lam m),
        B (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
          ∏ m, IntegrableModule.Carrier.shapovalov C (lam m) (x m) (y m) :=
  IntegrableModule.RootForm.existsUnique_piTensorShapovalov C lam

/-- The value on pure tensors: `⟨⨂ x_m, ⨂ y_m⟩ = ∏ ⟨x_m, y_m⟩`. -/
theorem piTensorShapovalov_tprod (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    IntegrableModule.Carrier.piTensorShapovalov C lam (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m)
        =
      ∏ m, IntegrableModule.Carrier.shapovalov C (lam m) (x m) (y m) :=
  IntegrableModule.RootForm.piTensorShapovalov_tprod C lam x y

/-- A form with these values on pure tensors is the factor-wise q-Shapovalov form. -/
theorem eq_piTensorShapovalov_of_tprod
    {B : (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ] RatFunc ℚ}
    (h : ∀ x y : ∀ m, IntegrableModule.RootForm C (lam m),
      B (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
        ∏ m, IntegrableModule.Carrier.shapovalov C (lam m) (x m) (y m)) :
    B = IntegrableModule.Carrier.piTensorShapovalov C lam :=
  IntegrableModule.RootForm.eq_piTensorShapovalov C lam h

/-- The form takes the value `1` at the tensor product of the highest weight vectors. -/
theorem piTensorShapovalov_vector :
    IntegrableModule.Carrier.piTensorShapovalov C lam
      (⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m))
      (⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m)) = 1 :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_vector C lam

/-- The factor-wise q-Shapovalov form is not zero. -/
theorem piTensorShapovalov_ne_zero : IntegrableModule.Carrier.piTensorShapovalov C lam ≠ 0 := by
  intro h
  have h1 := piTensorShapovalov_vector C lam
  rw [h, LinearMap.zero_apply, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-! ### Sesquilinearity and the highest weight vector -/

/-- The form is antilinear in the first variable: `⟨a • x, y⟩ = bar a * ⟨x, y⟩`. -/
theorem piTensorShapovalov_smul_left (a : RatFunc ℚ)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    IntegrableModule.Carrier.piTensorShapovalov C lam (a • x) y =
      ratFuncBar a * IntegrableModule.Carrier.piTensorShapovalov C lam x y :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_smul_right C lam a y x

/-- The form is linear in the second variable: `⟨x, a • y⟩ = a * ⟨x, y⟩`. -/
theorem piTensorShapovalov_smul_right (a : RatFunc ℚ)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    IntegrableModule.Carrier.piTensorShapovalov C lam x (a • y) =
      a * IntegrableModule.Carrier.piTensorShapovalov C lam x y :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_smul_left C lam a y x

/-- `⟨q • ⨂ v_m, ⨂ v_m⟩ = q⁻¹`. -/
theorem piTensorShapovalov_X_smul_vector_left :
    IntegrableModule.Carrier.piTensorShapovalov C lam
      ((RatFunc.X : RatFunc ℚ) • ⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m))
      (⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m)) = (RatFunc.X : RatFunc ℚ)⁻¹ :=
          by
  rw [piTensorShapovalov_smul_left, piTensorShapovalov_vector, mul_one, ratFuncBar_X]

/-- `⟨⨂ v_m, q • ⨂ v_m⟩ = q`. -/
theorem piTensorShapovalov_X_smul_vector_right :
    IntegrableModule.Carrier.piTensorShapovalov C lam
      (⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m))
      ((RatFunc.X : RatFunc ℚ) • ⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m)) =
      (RatFunc.X : RatFunc ℚ) := by
  rw [piTensorShapovalov_smul_right, piTensorShapovalov_vector, mul_one]

/-- The form is not symmetric: `⟨q • ⨂ v_m, ⨂ v_m⟩ = q⁻¹` and `⟨⨂ v_m, q • ⨂ v_m⟩ = q`
differ. -/
theorem piTensorShapovalov_X_smul_vector_left_ne_right :
    IntegrableModule.Carrier.piTensorShapovalov C lam
        ((RatFunc.X : RatFunc ℚ) • ⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m))
        (⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m)) ≠
      IntegrableModule.Carrier.piTensorShapovalov C lam
        (⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m))
        ((RatFunc.X : RatFunc ℚ) • ⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m)) :=
            by
  rw [piTensorShapovalov_X_smul_vector_left, piTensorShapovalov_X_smul_vector_right]
  intro h
  have h2 := ratFunc_X_zpow_injective (a₁ := -1) (a₂ := 1) (by simpa using h)
  exact absurd h2 (by decide)

/-! ### The form with its variables exchanged -/

/-- The form `IntegrableModule.Carrier.piTensorShapovalovFlip` is the factor-wise q-Shapovalov form
with its two variables
exchanged: `(x, y) ↦ ⟨y, x⟩`. -/
theorem piTensorShapovalovFlip_apply (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam
    m)) :
    IntegrableModule.Carrier.piTensorShapovalovFlip C lam x y =
      IntegrableModule.Carrier.piTensorShapovalov C lam y x :=
  rfl

/-- The form with its variables exchanged is not the factor-wise q-Shapovalov form: at
`(q • ⨂ v_m, ⨂ v_m)` it takes the value `q`, and the factor-wise form the value `q⁻¹`. -/
theorem piTensorShapovalovFlip_X_smul_vector_left :
    IntegrableModule.Carrier.piTensorShapovalovFlip C lam
      ((RatFunc.X : RatFunc ℚ) • ⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m))
      (⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m)) = (RatFunc.X : RatFunc ℚ) :=
  piTensorShapovalov_X_smul_vector_right C lam

/-! ### The monomial vectors -/

/-- The vector `F_{w_1} ⋯ F_{w_r} v_λ` is the vector `θ_w v_λ` of the word `w`. -/
theorem foldr_opF_vector (n : I → ℕ) (w : List I) :
    w.foldr (fun i x => IntegrableModule.opF C n i x) (IntegrableModule.RootForm.vector C n) =
      IntegrableModule.RootForm.wordVector C n w := by
  induction w with
  | nil => rw [List.foldr_nil, IntegrableModule.RootForm.wordVector_nil]
  | cons i w ih => rw [List.foldr_cons, ih, IntegrableModule.RootForm.wordVector_cons]

/-- On tensors of the vectors `F_{i_1} ⋯ F_{i_r} v_m` the form is symmetric:
`⟨⨂ F_(w m) v_m, ⨂ F_(w' m) v_m⟩ = ⟨⨂ F_(w' m) v_m, ⨂ F_(w m) v_m⟩` for all words `w m`, `w' m`
in the simple roots. -/
theorem piTensorShapovalov_tprod_foldr_opF_symm (w w' : Fin l → List I) :
    IntegrableModule.Carrier.piTensorShapovalov C lam
        (⨂ₜ[RatFunc ℚ] m, (w m).foldr (fun i x => IntegrableModule.opF C (lam m) i x)
          (IntegrableModule.RootForm.vector C (lam m)))
        (⨂ₜ[RatFunc ℚ] m, (w' m).foldr (fun i x => IntegrableModule.opF C (lam m) i x)
          (IntegrableModule.RootForm.vector C (lam m))) =
      IntegrableModule.Carrier.piTensorShapovalov C lam
        (⨂ₜ[RatFunc ℚ] m, (w' m).foldr (fun i x => IntegrableModule.opF C (lam m) i x)
          (IntegrableModule.RootForm.vector C (lam m)))
        (⨂ₜ[RatFunc ℚ] m, (w m).foldr (fun i x => IntegrableModule.opF C (lam m) i x)
          (IntegrableModule.RootForm.vector C (lam m))) := by
  rw [IntegrableModule.RootForm.piTensorShapovalov_tprod,
      IntegrableModule.RootForm.piTensorShapovalov_tprod]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [foldr_opF_vector, foldr_opF_vector, IntegrableModule.RootForm.shapovalov_apply,
    IntegrableModule.RootForm.shapovalov_apply, IntegrableModule.RootForm.bar_wordVector,
    IntegrableModule.RootForm.bar_wordVector, IntegrableModule.RootForm.polarization_symm]

/-- The factor-wise q-Shapovalov form is the only form, antilinear in the first variable and
linear in the second, whose value on tensors of the vectors `F_{i_1} ⋯ F_{i_r} v_m` is the
product of the q-Shapovalov forms of the factors.  These tensors span the tensor product. -/
theorem eq_piTensorShapovalov_of_tprod_foldr_opF
    {B : (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ] RatFunc ℚ}
    (h : ∀ w w' : Fin l → List I,
      B (⨂ₜ[RatFunc ℚ] m, (w m).foldr (fun i x => IntegrableModule.opF C (lam m) i x)
            (IntegrableModule.RootForm.vector C (lam m)))
          (⨂ₜ[RatFunc ℚ] m, (w' m).foldr (fun i x => IntegrableModule.opF C (lam m) i x)
            (IntegrableModule.RootForm.vector C (lam m))) =
        ∏ m, IntegrableModule.Carrier.shapovalov C (lam m)
          ((w m).foldr (fun i x => IntegrableModule.opF C (lam m) i x)
            (IntegrableModule.RootForm.vector C (lam m)))
          ((w' m).foldr (fun i x => IntegrableModule.opF C (lam m) i x)
            (IntegrableModule.RootForm.vector C (lam m)))) :
    B = IntegrableModule.Carrier.piTensorShapovalov C lam := by
  have hspan : Submodule.span (RatFunc ℚ) (Set.range fun w : Fin l → List I =>
      ⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.wordVector C (lam m) (w m)) = ⊤ :=
    PiTensorProduct.span_range_tprod_of_span (fun m => IntegrableModule.RootForm.wordVector C (lam
        m))
      fun m => by
        rw [← Finsupp.range_linearCombination]
        exact LinearMap.range_eq_top.mpr (IntegrableModule.RootForm.wordMap_surjective C (lam m))
  refine LinearMap.ext_on hspan ?_
  rintro _ ⟨w, rfl⟩
  refine LinearMap.ext_on hspan ?_
  rintro _ ⟨w', rfl⟩
  have h1 := h w w'
  have h2 := IntegrableModule.RootForm.piTensorShapovalov_tprod C lam
    (fun m => (w m).foldr (fun i x => IntegrableModule.opF C (lam m) i x)
      (IntegrableModule.RootForm.vector C (lam m)))
    (fun m => (w' m).foldr (fun i x => IntegrableModule.opF C (lam m) i x)
      (IntegrableModule.RootForm.vector C (lam m)))
  simp only [foldr_opF_vector] at h1 h2
  rw [h1, h2]

/-! ### One factor, no factor -/

/-- For one factor the form is the q-Shapovalov form of the factor. -/
theorem piTensorShapovalov_one (lam : Fin 1 → I → ℕ) (x y : ∀ m, IntegrableModule.RootForm C (lam
    m)) :
    IntegrableModule.Carrier.piTensorShapovalov C lam (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m)
        =
      IntegrableModule.Carrier.shapovalov C (lam 0) (x 0) (y 0) := by
  rw [IntegrableModule.RootForm.piTensorShapovalov_tprod, Fin.prod_univ_one]

/-- For one factor the form is not the q-Shapovalov form of the factor with its arguments
exchanged: at `(q • v, v)` the first takes the value `q⁻¹` and the second `q`. -/
theorem piTensorShapovalov_one_ne_shapovalov_flip (lam : Fin 1 → I → ℕ) :
    IntegrableModule.Carrier.piTensorShapovalov C lam
        (⨂ₜ[RatFunc ℚ] m, (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.vector C (lam m))
        (⨂ₜ[RatFunc ℚ] m, IntegrableModule.RootForm.vector C (lam m)) ≠
      IntegrableModule.Carrier.shapovalov C (lam 0) (IntegrableModule.RootForm.vector C (lam 0))
        ((RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.vector C (lam 0)) := by
  rw [IntegrableModule.RootForm.piTensorShapovalov_tprod, Fin.prod_univ_one,
    IntegrableModule.RootForm.shapovalov_smul_right, IntegrableModule.RootForm.shapovalov_smul_left,
    IntegrableModule.RootForm.shapovalov_vector, mul_one, mul_one, ratFuncBar_X]
  intro h
  have h2 := ratFunc_X_zpow_injective (a₁ := -1) (a₂ := 1) (by simpa using h)
  exact absurd h2 (by decide)

/-- For no factor the form takes the value `1` at the empty tensor. -/
theorem piTensorShapovalov_zero (lam : Fin 0 → I → ℕ) (x y : ∀ m, IntegrableModule.RootForm C (lam
    m)) :
    IntegrableModule.Carrier.piTensorShapovalov C lam (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m)
        =
      1 := by
  rw [IntegrableModule.RootForm.piTensorShapovalov_tprod, Finset.univ_eq_empty, Finset.prod_empty]

/-! ### Operators on one factor -/

/-- `F_i` on the `k`-th factor of the first variable is `q_i⁻¹ K_i E_i` on the `k`-th factor of
the second variable. -/
theorem piTensorShapovalov_update_opF (k : Fin l) (i : I)
    (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    IntegrableModule.Carrier.piTensorShapovalov C lam
        (⨂ₜ[RatFunc ℚ] m, Function.update x k (IntegrableModule.opF C (lam k) i (x k)) m)
        (⨂ₜ[RatFunc ℚ] m, y m) =
      IntegrableModule.Carrier.piTensorShapovalov C lam (⨂ₜ[RatFunc ℚ] m, x m)
        (⨂ₜ[RatFunc ℚ] m, Function.update y k
          (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
            IntegrableModule.opK C (lam k) i (IntegrableModule.opE C (lam k) i (y k))) m) :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_update_opF C lam k i y x

/-- `E_i` on the `k`-th factor of the first variable is `q_i⁻¹ K_i⁻¹ F_i` on the `k`-th factor
of the second variable. -/
theorem piTensorShapovalov_update_opE (k : Fin l) (i : I)
    (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    IntegrableModule.Carrier.piTensorShapovalov C lam
        (⨂ₜ[RatFunc ℚ] m, Function.update x k (IntegrableModule.opE C (lam k) i (x k)) m)
        (⨂ₜ[RatFunc ℚ] m, y m) =
      IntegrableModule.Carrier.piTensorShapovalov C lam (⨂ₜ[RatFunc ℚ] m, x m)
        (⨂ₜ[RatFunc ℚ] m, Function.update y k
          (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
            IntegrableModule.opKInv C (lam k) i (IntegrableModule.opF C (lam k) i (y k))) m) :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_update_opE C lam k i y x

/-- `K_i` on the `k`-th factor of the first variable is `K_i⁻¹` on the `k`-th factor of the
second variable. -/
theorem piTensorShapovalov_update_opK (k : Fin l) (i : I)
    (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    IntegrableModule.Carrier.piTensorShapovalov C lam
        (⨂ₜ[RatFunc ℚ] m, Function.update x k (IntegrableModule.opK C (lam k) i (x k)) m)
        (⨂ₜ[RatFunc ℚ] m, y m) =
      IntegrableModule.Carrier.piTensorShapovalov C lam (⨂ₜ[RatFunc ℚ] m, x m)
        (⨂ₜ[RatFunc ℚ] m, Function.update y k
          (IntegrableModule.opKInv C (lam k) i (y k)) m) :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_update_opK C lam k i y x

/-- An operator `A` on the `k`-th factor with adjoint `A'` for the q-Shapovalov form of that
factor: `⟨(1 ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ 1) x, y⟩ = ⟨x, (1 ⊗ ⋯ ⊗ A' ⊗ ⋯ ⊗ 1) y⟩`, on all tensors. -/
theorem piTensorShapovalov_map_update (k : Fin l)
    (A A' : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam k)))
    (hA : ∀ u w, IntegrableModule.Carrier.shapovalov C (lam k) (A u) w =
      IntegrableModule.Carrier.shapovalov C (lam k) u (A' w))
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    IntegrableModule.Carrier.piTensorShapovalov C lam
        (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) k A) x) y =
      IntegrableModule.Carrier.piTensorShapovalov C lam x
        (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) k A') y) :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_map_update C lam k A A' hA y x

/-- `⟨(K_i ⊗ ⋯ ⊗ K_i) x, y⟩ = ⟨x, (K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹) y⟩`. -/
theorem piTensorShapovalov_map_opK (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    IntegrableModule.Carrier.piTensorShapovalov C lam
        (PiTensorProduct.map (fun m => IntegrableModule.opK C (lam m) i) x) y =
      IntegrableModule.Carrier.piTensorShapovalov C lam x
        (PiTensorProduct.map (fun m => IntegrableModule.opKInv C (lam m) i) y) :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_map_opK C lam i y x

/-! ### One more factor -/

/-- The form on `l + 1` factors is the product of the form on the first `l` factors and the
q-Shapovalov form of the last factor: `⟨x ⊗ a, y ⊗ b⟩ = ⟨x, y⟩ ⟨a, b⟩`. -/
theorem piTensorShapovalov_snocTensor {l : ℕ} (lam : Fin (l + 1) → I → ℕ)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (a b : IntegrableModule.RootForm C (lam (Fin.last l))) :
    IntegrableModule.Carrier.piTensorShapovalov C lam
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x a)
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) y b) =
      IntegrableModule.Carrier.piTensorShapovalov C (fun m : Fin l => lam m.castSucc) x y *
        IntegrableModule.Carrier.shapovalov C (lam (Fin.last l)) a b :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_snocTensor C lam y x b a

/-! ### Values -/

/-- With `F_i` applied to the `k`-th factor of `⨂ v_m`, the form takes the value
`1 + q_i² + ⋯ + q_i^(2 (lam k i - 1))`. -/
theorem piTensorShapovalov_update_opF_vector (k : Fin l) (i : I) :
    IntegrableModule.Carrier.piTensorShapovalov C lam
        (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => IntegrableModule.RootForm.vector C (lam m)) k
          (IntegrableModule.opF C (lam k) i (IntegrableModule.RootForm.vector C (lam k))) m)
        (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => IntegrableModule.RootForm.vector C (lam m)) k
          (IntegrableModule.opF C (lam k) i (IntegrableModule.RootForm.vector C (lam k))) m) =
      ∑ j ∈ Finset.range (lam k i), ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * j) :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_update_opF_vector C lam k i

/-- The specialization at `q = 1`: with `F_i` applied to the `k`-th factor of `⨂ v_m`, the value
`1 + q_i² + ⋯ + q_i^(2 (lam k i - 1))` becomes `lam k i = ⟨h_i, λ_k⟩`, the value of the factor-wise
Shapovalov form of the enveloping algebra. -/
theorem piTensorShapovalov_update_opF_vector_eval_one (k : Fin l) (i : I) :
    RatFunc.eval (RingHom.id ℚ) 1
        (IntegrableModule.Carrier.piTensorShapovalov C lam
          (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => IntegrableModule.RootForm.vector C (lam m)) k
            (IntegrableModule.opF C (lam k) i (IntegrableModule.RootForm.vector C (lam k))) m)
          (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => IntegrableModule.RootForm.vector C (lam m)) k
            (IntegrableModule.opF C (lam k) i (IntegrableModule.RootForm.vector C (lam k))) m)) =
      lam k i := by
  have h : ∑ j ∈ Finset.range (lam k i), ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * j) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (∑ j ∈ Finset.range (lam k i), ((Polynomial.X : Polynomial ℚ) ^ C.d i) ^ (2 * j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_pow, map_pow, RatFunc.algebraMap_X]
  rw [piTensorShapovalov_update_opF_vector, h, RatFunc.eval_algebraMap,
    Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval₂_finsetSum]
  simp

/-- The vectors obtained from `⨂ v_m` by `F_i` on the `k`-th factor and by `F_j` on another
factor are orthogonal. -/
theorem piTensorShapovalov_update_opF_vector_of_ne {k k' : Fin l} (h : k ≠ k') (i j : I) :
    IntegrableModule.Carrier.piTensorShapovalov C lam
        (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => IntegrableModule.RootForm.vector C (lam m)) k
          (IntegrableModule.opF C (lam k) i (IntegrableModule.RootForm.vector C (lam k))) m)
        (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => IntegrableModule.RootForm.vector C (lam m)) k'
          (IntegrableModule.opF C (lam k') j (IntegrableModule.RootForm.vector C (lam k'))) m) = 0
              :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_update_opF_vector_of_ne C lam h.symm j i

/-- On `V(1) ⊗ V(1)` for `𝔰𝔩₂`: `⟨F v ⊗ v, F v ⊗ v⟩ = 1`. -/
theorem piTensorShapovalov_sl2_one_one :
    IntegrableModule.Carrier.piTensorShapovalov (CartanDatum.typeA 1) (fun (_ : Fin 2) _ => 1)
        (⨂ₜ[RatFunc ℚ] m, Function.update
          (fun m => IntegrableModule.RootForm.vector (CartanDatum.typeA 1) ((fun (_ : Fin 2) _ => 1)
              m)) 0
          (IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 1) 0
            (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 1))) m)
        (⨂ₜ[RatFunc ℚ] m, Function.update
          (fun m => IntegrableModule.RootForm.vector (CartanDatum.typeA 1) ((fun (_ : Fin 2) _ => 1)
              m)) 0
          (IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 1) 0
            (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 1))) m) = 1 := by
  rw [piTensorShapovalov_update_opF_vector]
  simp

/-- On `V(1) ⊗ V(1)` for `𝔰𝔩₂`: `⟨F v ⊗ v, v ⊗ F v⟩ = 0`. -/
theorem piTensorShapovalov_sl2_one_one_mixed :
    IntegrableModule.Carrier.piTensorShapovalov (CartanDatum.typeA 1) (fun (_ : Fin 2) _ => 1)
        (⨂ₜ[RatFunc ℚ] m, Function.update
          (fun m => IntegrableModule.RootForm.vector (CartanDatum.typeA 1) ((fun (_ : Fin 2) _ => 1)
              m)) 0
          (IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 1) 0
            (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 1))) m)
        (⨂ₜ[RatFunc ℚ] m, Function.update
          (fun m => IntegrableModule.RootForm.vector (CartanDatum.typeA 1) ((fun (_ : Fin 2) _ => 1)
              m)) 1
          (IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 1) 0
            (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 1))) m) = 0 :=
  piTensorShapovalov_update_opF_vector_of_ne (CartanDatum.typeA 1)
    (fun (_ : Fin 2) _ => 1) (by decide) 0 0

/-- On `V(2) ⊗ V(1)` for `𝔰𝔩₂`: `⟨F v ⊗ v, F v ⊗ v⟩ = 1 + q²`. -/
theorem piTensorShapovalov_sl2_two_one :
    IntegrableModule.Carrier.piTensorShapovalov (CartanDatum.typeA 1) (fun (m : Fin 2) _ => 2 - (m :
        ℕ))
        (⨂ₜ[RatFunc ℚ] m, Function.update
          (fun m => IntegrableModule.RootForm.vector (CartanDatum.typeA 1)
            ((fun (m : Fin 2) _ => 2 - (m : ℕ)) m)) 0
          (IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 2) 0
            (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 2))) m)
        (⨂ₜ[RatFunc ℚ] m, Function.update
          (fun m => IntegrableModule.RootForm.vector (CartanDatum.typeA 1)
            ((fun (m : Fin 2) _ => 2 - (m : ℕ)) m)) 0
          (IntegrableModule.opF (CartanDatum.typeA 1) (fun _ => 2) 0
            (IntegrableModule.RootForm.vector (CartanDatum.typeA 1) (fun _ => 2))) m) =
      1 + (RatFunc.X : RatFunc ℚ) ^ 2 := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have h := piTensorShapovalov_update_opF_vector (CartanDatum.typeA 1)
    (fun (m : Fin 2) _ => 2 - (m : ℕ)) 0 0
  rw [hd] at h
  simpa [Finset.sum_range_succ] using h

/-! ### Nondegeneracy -/

/-- The form is nondegenerate in the first variable, for every Cartan datum and all dominant
weights: a tensor `x` with `⟨x, y⟩ = 0` for all `y` is zero. -/
theorem eq_zero_of_piTensorShapovalov_left_eq_zero
    {x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)}
    (h : ∀ y, IntegrableModule.Carrier.piTensorShapovalov C lam x y = 0) : x = 0 :=
  (IntegrableModule.RootForm.piTensorShapovalovFlip_nondegenerate C lam).2 x h

/-- The form is nondegenerate in the second variable: a tensor `y` with `⟨x, y⟩ = 0` for all
`x` is zero. -/
theorem eq_zero_of_piTensorShapovalov_right_eq_zero
    {y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)}
    (h : ∀ x, IntegrableModule.Carrier.piTensorShapovalov C lam x y = 0) : y = 0 :=
  (IntegrableModule.RootForm.piTensorShapovalovFlip_nondegenerate C lam).1 y h

/-- The form is nondegenerate in Mathlib's sense of `LinearMap.Nondegenerate`. -/
theorem piTensorShapovalov_nondegenerate :
    (IntegrableModule.Carrier.piTensorShapovalov C lam).Nondegenerate :=
  ⟨fun _ h => eq_zero_of_piTensorShapovalov_left_eq_zero C lam h,
    fun _ h => eq_zero_of_piTensorShapovalov_right_eq_zero C lam h⟩

/-! ### The polarization -/

/-- The factor-wise form is `⟨x, y⟩ = (y, bar x)`, for the product of the polarizations and the
tensor product of the bar involutions of the factors. -/
theorem piTensorShapovalov_eq_polarization_bar
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    IntegrableModule.Carrier.piTensorShapovalov C lam x y =
      IntegrableModule.RootForm.piTensorPolarization C lam y (IntegrableModule.RootForm.piTensorBar
          C lam x) :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_apply C lam y x

/-! ### The integral form -/

/-- On the integral form `V_{λ₁}^ℤ ⊗ ⋯ ⊗ V_{λ_ℓ}^ℤ` of the tensor product, spanned over
`ℤ[q, q⁻¹]` by the pure tensors of vectors of Lusztig's integral forms of the factors, the
factor-wise q-Shapovalov form takes values in `ℤ[q, q⁻¹]`: it restricts to a form on this
lattice with values in its ring. -/
theorem piTensorShapovalov_mem_laurentSubalgebra
    {x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)}
    (hx : x ∈ IntegrableModule.Carrier.piTensorIntegralForm C lam)
    (hy : y ∈ IntegrableModule.Carrier.piTensorIntegralForm C lam) :
    IntegrableModule.Carrier.piTensorShapovalov C lam x y ∈ laurentSubalgebra ℤ ℚ :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_mem_laurentSubalgebra C lam hy hx

/-! ### The form of `V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)` for a weight lattice -/

section Lattice

variable {C} {P : Type*} [AddCommGroup P] (W : WeightLattice C P) {l : ℕ} (lam : Fin l → P)
  (hlam : ∀ m, W.IsDominant (lam m))

/-- The value on pure tensors of `V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)`: the product of the q-Shapovalov forms of
the factors. -/
theorem lattice_piTensorShapovalov_tprod (x y : ∀ m, IntegrableModule W (lam m) (hlam m)) :
    IntegrableModule.piTensorShapovalov W lam hlam (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
      ∏ m, IntegrableModule.shapovalov W (lam m) (hlam m) (x m) (y m) :=
  IntegrableModule.RootForm.piTensorShapovalov_tprod C
    (fun m => IntegrableModule.labels W (lam m)) x y

/-- A form on `V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)`, antilinear in the first variable and linear in the second,
with these values on pure tensors is the factor-wise q-Shapovalov form. -/
theorem lattice_eq_piTensorShapovalov
    {B : (⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) →ₗ[RatFunc ℚ] RatFunc ℚ}
    (h : ∀ x y : ∀ m, IntegrableModule W (lam m) (hlam m),
      B (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
        ∏ m, IntegrableModule.shapovalov W (lam m) (hlam m) (x m) (y m)) :
    B = IntegrableModule.piTensorShapovalov W lam hlam :=
  IntegrableModule.RootForm.eq_piTensorShapovalov C (fun m => IntegrableModule.labels W (lam m)) h

/-- The form takes the value `1` at the tensor product of the highest weight vectors. -/
theorem lattice_piTensorShapovalov_vector :
    IntegrableModule.piTensorShapovalov W lam hlam
      (⨂ₜ[RatFunc ℚ] m, IntegrableModule.vector W (lam m) (hlam m))
      (⨂ₜ[RatFunc ℚ] m, IntegrableModule.vector W (lam m) (hlam m)) = 1 :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_vector C
    fun m => IntegrableModule.labels W (lam m)

/-- The form is antilinear in the first variable and linear in the second:
`⟨a x, b y⟩ = bar a * b * ⟨x, y⟩`. -/
theorem lattice_piTensorShapovalov_smul_smul (a b : RatFunc ℚ)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) :
    IntegrableModule.piTensorShapovalov W lam hlam (a • x) (b • y) =
      ratFuncBar a * b * IntegrableModule.piTensorShapovalov W lam hlam x y := by
  rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The factor-wise q-Shapovalov form of `V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)` is nondegenerate. -/
theorem lattice_piTensorShapovalov_nondegenerate :
    (IntegrableModule.piTensorShapovalov W lam hlam).Nondegenerate :=
  QuantumGroup.TensorShapovalovSanity.piTensorShapovalov_nondegenerate C
    fun m => IntegrableModule.labels W (lam m)

/-- The generator `F_i` of the quantum group with torus `P*`, acting on the factor `k` only, has
the adjoint `q_i⁻¹ K_i E_i` acting on that factor: the form is not compatible with the action
through the coproduct, but with the action on each factor. -/
theorem lattice_piTensorShapovalov_update_F_smul (k : Fin l) (i : I)
    (x y : ∀ m, IntegrableModule W (lam m) (hlam m)) :
    IntegrableModule.piTensorShapovalov W lam hlam
        (⨂ₜ[RatFunc ℚ] m, Function.update x k
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
            x k) m)
        (⨂ₜ[RatFunc ℚ] m, y m) =
      IntegrableModule.piTensorShapovalov W lam hlam (⨂ₜ[RatFunc ℚ] m, x m)
        (⨂ₜ[RatFunc ℚ] m, Function.update y k
          ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
            (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
                (W.torusDatum.root i) *
              Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
                i)) • y k) m) := by
  rw [IntegrableModule.uq_F_smul_eq_opF, IntegrableModule.uq_tau_F_smul_eq]
  exact QuantumGroup.TensorShapovalovSanity.piTensorShapovalov_update_opF C
    (fun m => IntegrableModule.labels W (lam m)) k i x y

/-- On the integral form `V_{λ₁}^ℤ ⊗ ⋯ ⊗ V_{λ_ℓ}^ℤ` of `V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)` the factor-wise
q-Shapovalov form takes values in `ℤ[q, q⁻¹]`. -/
theorem lattice_piTensorShapovalov_mem_laurentSubalgebra
    {x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ IntegrableModule.piTensorIntegralForm W lam hlam)
    (hy : y ∈ IntegrableModule.piTensorIntegralForm W lam hlam) :
    IntegrableModule.piTensorShapovalov W lam hlam x y ∈ laurentSubalgebra ℤ ℚ :=
  IntegrableModule.RootForm.piTensorShapovalovFlip_mem_laurentSubalgebra C
    (fun m => IntegrableModule.labels W (lam m)) hy hx

/-- The form depends on the weights only through the numbers `⟨h_i, λ_m⟩`: it is the form
`IntegrableModule.Carrier.piTensorShapovalov` of the spaces of the factors, to which the tests
above on `IntegrableModule.Carrier.piTensorShapovalov C lam` apply. -/
theorem lattice_piTensorShapovalov_eq :
    IntegrableModule.piTensorShapovalov W lam hlam =
      IntegrableModule.Carrier.piTensorShapovalov C fun m i => (W.coroot i (lam m)).toNat :=
  rfl

/-! ### The quasi-R-matrix -/

section QuasiR

open IntegrableModule FurtherNotions.TensorBar

/-- With the quasi-R-matrix `Θ` on the first variable the factor-wise form gives the form
`(x, y) ↦ ⟨Θ x, y⟩`, in which `F_i` moves to the second variable as `τ(F_i) = q_i⁻¹ K_i E_i` for the
antiautomorphism `τ` of the source.  Here `E_i` and `F_i` act through the coproduct
`F_i ⊗ K_i + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, and `K_i` by `K_i ⊗ ⋯ ⊗ K_i`. -/
theorem lattice_piTensorShapovalov_quasiR_actF (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (quasiR W lam hlam (actF W lam hlam i x)) y =
      piTensorShapovalov W lam hlam (quasiR W lam hlam x)
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • actK W lam hlam i (actE W lam hlam i y)) :=
  piTensorShapovalov_quasiR_actF W lam hlam i x y

/-- In the same form `E_i` moves to the second variable as `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`. -/
theorem lattice_piTensorShapovalov_quasiR_actE (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (quasiR W lam hlam (actE W lam hlam i x)) y =
      piTensorShapovalov W lam hlam (quasiR W lam hlam x)
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • actKInv W lam hlam i (actF W lam hlam i y)) :=
  piTensorShapovalov_quasiR_actE W lam hlam i x y

/-- In the same form `K_i` moves to the second variable as `τ(K_i) = K_i⁻¹`. -/
theorem lattice_piTensorShapovalov_quasiR_actK (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (quasiR W lam hlam (actK W lam hlam i x)) y =
      piTensorShapovalov W lam hlam (quasiR W lam hlam x) (actKInv W lam hlam i y) :=
  piTensorShapovalov_quasiR_actK W lam hlam i x y

/-- Without the quasi-R-matrix this fails: on two factors `⟨F_i a, b⟩` and `⟨a, τ(F_i) b⟩` differ
for `a = v ⊗ v` and `b = F_i v ⊗ v`, if `F_i` kills neither highest weight vector. -/
theorem lattice_piTensorShapovalov_actF_ne (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (i : I) (h0 : 0 < W.coroot i (lam 0)) (h1 : 0 < W.coroot i (lam 1))
    (a b : ⨂[RatFunc ℚ] m : Fin 2, IntegrableModule W (lam m) (hlam m))
    (ha : a = ⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m))
    (hb : b = ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 0
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
        vector W (lam 0) (hlam 0)) m) :
    piTensorShapovalov W lam hlam (actF W lam hlam i a) b ≠
      piTensorShapovalov W lam hlam a (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        actK W lam hlam i (actE W lam hlam i b)) :=
  piTensorShapovalov_actF_ne W lam hlam i h0 h1 a b ha hb

/-- With the quasi-R-matrix on the second variable it fails too: `⟨F_i a, Θ b⟩` and
`⟨a, Θ τ(F_i) b⟩` differ for the same `a` and `b`. -/
theorem lattice_piTensorShapovalov_actF_quasiR_ne (lam : Fin 2 → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : I) (h0 : 0 < W.coroot i (lam 0))
    (h1 : 0 < W.coroot i (lam 1))
    (a b : ⨂[RatFunc ℚ] m : Fin 2, IntegrableModule W (lam m) (hlam m))
    (ha : a = ⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m))
    (hb : b = ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 0
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
        vector W (lam 0) (hlam 0)) m) :
    piTensorShapovalov W lam hlam (actF W lam hlam i a) (quasiR W lam hlam b) ≠
      piTensorShapovalov W lam hlam a (quasiR W lam hlam
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • actK W lam hlam i (actE W lam hlam i b))) :=
  piTensorShapovalov_actF_quasiR_ne W lam hlam i h0 h1 a b ha hb

end QuasiR

end Lattice

/-- The weights `2` and `1` of the weight lattice `ℤ` of `𝔰𝔩₂` are dominant. -/
theorem sl2_isDominant_two_one (m : Fin 2) : WeightLattice.sl2.IsDominant (![2, 1] m : ℤ) :=
  fun _ => by
    show (0 : ℤ) ≤ ![2, 1] m
    fin_cases m <;> simp

/-- On `V(2) ⊗ V(1)` for `𝔰𝔩₂` and its weight lattice `ℤ`: `⟨F v ⊗ v, F v ⊗ v⟩ = 1 + q²`, with
`F` acting on the first factor. -/
theorem lattice_piTensorShapovalov_sl2_two_one :
    IntegrableModule.piTensorShapovalov WeightLattice.sl2 ![2, 1] sl2_isDominant_two_one
        (⨂ₜ[RatFunc ℚ] m, Function.update
          (fun m => IntegrableModule.vector WeightLattice.sl2 (![2, 1] m)
            (sl2_isDominant_two_one m)) 0
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              WeightLattice.sl2.torusDatum 0 •
            IntegrableModule.vector WeightLattice.sl2 (![2, 1] 0) (sl2_isDominant_two_one 0)) m)
        (⨂ₜ[RatFunc ℚ] m, Function.update
          (fun m => IntegrableModule.vector WeightLattice.sl2 (![2, 1] m)
            (sl2_isDominant_two_one m)) 0
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              WeightLattice.sl2.torusDatum 0 •
            IntegrableModule.vector WeightLattice.sl2 (![2, 1] 0) (sl2_isDominant_two_one 0)) m) =
      1 + (RatFunc.X : RatFunc ℚ) ^ 2 := by
  rw [lattice_piTensorShapovalov_tprod, Fin.prod_univ_two, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), IntegrableModule.uq_F_smul_eq_opF]
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have h1 := IntegrableModule.RootForm.shapovalov_opF_vector (CartanDatum.typeA 1)
    (IntegrableModule.labels WeightLattice.sl2 (![2, 1] (0 : Fin 2))) 0
  have h2 := IntegrableModule.RootForm.shapovalov_vector (CartanDatum.typeA 1)
    (IntegrableModule.labels WeightLattice.sl2 (![2, 1] (1 : Fin 2)))
  have hc : IntegrableModule.labels WeightLattice.sl2 (![2, 1] (0 : Fin 2)) 0 = 2 := rfl
  rw [hc, hd] at h1
  refine (congrArg₂ (· * ·) h1 h2).trans ?_
  simp [Finset.sum_range_succ]

end QuantumGroup.TensorShapovalovSanity
