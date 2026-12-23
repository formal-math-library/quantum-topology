/-
The q-Shapovalov form of the integrable highest weight modules of a quantum group.
-/
import Canon.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.IntegrableOperator
import Canon.Lemmas.FurtherTheory.Shapovalov.Restriction

/-!
# The q-Shapovalov form of `V(λ)`

Let `W` be a weight lattice of a Cartan datum `C`, let `lam` be a dominant weight and let
`V(lam) = QuantumGroup.IntegrableModule W lam hlam` be the integrable highest weight module of the
quantum group over `ℚ(q)`, with highest weight vector `v_λ`.  Its space is the quotient of the
negative part by the left ideal of the `θ_i ^ (n i + 1)`, where `n i = ⟨h_i, lam⟩`, and on this
space the generators act by the operators `E_i = opE C n i`, `F_i = opF C n i`, `K_i = opK C n i`
(the element `q ^ (d_i h_i)` of the torus) and `K_i⁻¹ = opKInv C n i`; here `q_i = q ^ d i`.

The q-Shapovalov form is the form `⟨ , ⟩` on `V(lam)`, antilinear in the first variable for the
involution `q ↦ q⁻¹` of `ℚ(q)` and linear in the second, with `⟨v_λ, v_λ⟩ = 1` and
`⟨u x, y⟩ = ⟨x, τ(u) y⟩`, where `τ` is the antilinear antiautomorphism of the quantum group with
`τ(F_i) = q_i⁻¹ K_i E_i`, `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`, `τ(K_i) = K_i⁻¹`.  There is exactly one such
form: the form `(x, y) ↦ (bar x, y)`, for the polarization `( , )` and the bar involution of
`V(lam)`, has these properties, and they determine a form on the vectors
`F_{i_1} ⋯ F_{i_r} v_λ`, which span `V(lam)`.

The form restricts to the integral form `V_λ^ℤ = QuantumGroup.IntegrableModule.integralForm W lam _`
of `V(lam)` over `ℤ[q, q⁻¹]`, where its values lie in `ℤ[q, q⁻¹]`.  Since `V_λ^ℤ` spans `V(lam)`
over `ℚ(q)`, the form on `V(lam)` and its restriction to `V_λ^ℤ` determine each other.

## Main definitions

* `QuantumGroup.IntegrableModule.Carrier.IsShapovalov C n B`: the form `B` on the space with
  `⟨h_i, λ⟩ = n i` has these properties.
* `QuantumGroup.IntegrableModule.shapovalov W lam hlam`: the q-Shapovalov form of `V(lam)`.

## Main results

* `QuantumGroup.IntegrableModule.existsUnique_isShapovalov`: exactly one form on `V(lam)` has
  these properties, and it restricts to `V_λ^ℤ`.
-/

namespace QuantumGroup

namespace IntegrableModule.Carrier

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The defining properties of the q-Shapovalov form, for a form `B` on `V(λ)` that is antilinear
in the first variable, for the involution `q ↦ q⁻¹` of `ℚ(q)`, and linear in the second:
`B (v_λ, v_λ) = 1` and, with `q_i = q ^ d i`,
`B (F_i x, y) = B (x, q_i⁻¹ K_i E_i y)`, `B (E_i x, y) = B (x, q_i⁻¹ K_i⁻¹ F_i y)` and
`B (K_i x, y) = B (x, K_i⁻¹ y)`. -/
def IsShapovalov :
    (Carrier C n →ₛₗ[ratFuncBar] Carrier C n →ₗ[RatFunc ℚ] RatFunc ℚ) → Prop :=
  fun B => B (vector C n) (vector C n) = 1 ∧
    (∀ i x y, B (opF C n i x) y =
      B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opK C n i (opE C n i y))) ∧
    (∀ i x y, B (opE C n i x) y =
      B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opKInv C n i (opF C n i y))) ∧
    ∀ i x y, B (opK C n i x) y = B x (opKInv C n i y)

/-- Exactly one form on the space of `V(λ)` has the defining properties of the q-Shapovalov form,
and its values on the integral form over `ℤ[q, q⁻¹]` lie in `ℤ[q, q⁻¹]`: the form
`(x, y) ↦ (bar x, y)` built from the polarization and the bar involution of `V(λ)` has the
properties, and a form that has them is this one. -/
theorem existsUnique_isShapovalov :
    ∃ B, IsShapovalov C n B ∧
      (∀ x ∈ RootForm.integralForm C n, ∀ y ∈ RootForm.integralForm C n,
        B x y ∈ laurentSubalgebra ℤ ℚ) ∧
      ∀ B', IsShapovalov C n B' → B' = B :=
  ⟨RootForm.barPolarization C n,
    ⟨RootForm.barPolarization_vector C n, RootForm.barPolarization_opF C n,
      RootForm.barPolarization_opE C n, RootForm.barPolarization_opK C n⟩,
    fun _ hx _ hy => FurtherTheory.barPolarization_mem_laurentSubalgebra C n hx hy,
    fun B h => RootForm.eq_barPolarization C n B h.1 h.2.1 h.2.2.1⟩

/-- The form on the space of `V(λ)` with `⟨h_i, λ⟩ = n i` that has the defining properties
`IsShapovalov C n` of the q-Shapovalov form; exactly one form has them
(`existsUnique_isShapovalov`). -/
noncomputable def shapovalov :
    Carrier C n →ₛₗ[ratFuncBar] Carrier C n →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (existsUnique_isShapovalov C n).choose

end IntegrableModule.Carrier

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : P) (hlam : W.IsDominant lam)

/-- Exactly one form on `V(lam)`, antilinear in the first variable and linear in the second, has
the defining properties of the q-Shapovalov form.  It restricts to a form
`V_λ^ℤ × V_λ^ℤ → ℤ[q, q⁻¹]` on the integral form `V_λ^ℤ` of `V(lam)`. -/
theorem existsUnique_isShapovalov :
    ∃ B : IntegrableModule W lam hlam →ₛₗ[ratFuncBar]
        IntegrableModule W lam hlam →ₗ[RatFunc ℚ] RatFunc ℚ,
      Carrier.IsShapovalov C (labels W lam) B ∧
      (∀ x ∈ integralForm W lam hlam, ∀ y ∈ integralForm W lam hlam,
        B x y ∈ laurentSubalgebra ℤ ℚ) ∧
      ∀ B', Carrier.IsShapovalov C (labels W lam) B' → B' = B :=
  Carrier.existsUnique_isShapovalov C (labels W lam)

/-- The q-Shapovalov form `⟨ , ⟩` of the integrable highest weight module `V(lam)` of a quantum
group, for a weight lattice `W` and a dominant weight `lam`, with values in `ℚ(q)`: the form,
antilinear in the first variable for the involution `q ↦ q⁻¹` and linear in the second, with
`⟨v_λ, v_λ⟩ = 1` for the highest weight vector `v_λ` and `⟨u x, y⟩ = ⟨x, τ(u) y⟩` for the
generators `u`, where `τ(F_i) = q_i⁻¹ K_i E_i`, `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`, `τ(K_i) = K_i⁻¹`,
`K_i = q ^ (d_i h_i)` and `q_i = q ^ d i`.  Exactly one form has these properties, and it
restricts to a form `V_λ^ℤ × V_λ^ℤ → ℤ[q, q⁻¹]` on the integral form `V_λ^ℤ` of `V(lam)`, which
spans `V(lam)` over `ℚ(q)` (`existsUnique_isShapovalov`).

See more: webster-knot-invariants-higher-rep p.27
Convention: the form is semilinear in the first variable for `q ↦ q⁻¹` and linear in the second; it is taken on `V(lam)` over `ℚ(q)`, which the integral form `V_λ^ℤ` spans, and restricts to `V_λ^ℤ`; the torus enters through the `K_i = q ^ (d_i h_i)`, and `τ(q ^ h) = q ^ (-h)` follows for all `h`. -/
noncomputable def shapovalov :
    IntegrableModule W lam hlam →ₛₗ[ratFuncBar] IntegrableModule W lam hlam →ₗ[RatFunc ℚ]
      RatFunc ℚ :=
  (existsUnique_isShapovalov W lam hlam).choose

end IntegrableModule

end QuantumGroup
