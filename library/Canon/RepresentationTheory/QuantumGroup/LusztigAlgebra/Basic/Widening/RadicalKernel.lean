import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Basic.Widening.FurtherChecks

noncomputable section

namespace QuantumGroup

open scoped TensorProduct

open FreeAlgebra

section Radical

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Kˣ)

/-- Membership in the radical: `x ∈ I` iff `(x, y) = 0` for every `y`.
Catalogue: qt-def-lusztig-s-algebra-f-quotient-by-the-radical-of-the-bilinear. -/
theorem mem_lusztigRadical_iff (x : FreeAlgebra K I) :
    x ∈ lusztigRadical β q ↔ ∀ y, lusztigBilinForm β q x y = 0 := by
  rw [lusztigRadical, LinearMap.mem_ker, LinearMap.ext_iff]
  simp only [LinearMap.zero_apply]

/-- Helper lemma: for `x` in the radical, the form `(x₁ ⊗ x₂, y₁ ⊗ y₂) = (x₁, y₁)(x₂, y₂)` on
`′f ⊗ ′f` vanishes on `x ⊗ a`, for every `a`. -/
theorem lusztigBilinForm_tmul_tmul_left_eq_zero {x : FreeAlgebra K I}
    (hx : x ∈ lusztigRadical β q) (a : FreeAlgebra K I)
    (t : FreeAlgebra K I ⊗[K] FreeAlgebra K I) :
    LinearMap.BilinForm.tmul (lusztigBilinForm β q) (lusztigBilinForm β q) (x ⊗ₜ a) t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | tmul c d =>
    rw [LinearMap.BilinForm.tensorDistrib_tmul, (mem_lusztigRadical_iff β q x).1 hx c, smul_zero]
  | add s t hs ht => rw [map_add, hs, ht, add_zero]

/-- Helper lemma: for `x` in the radical, the form `(x₁ ⊗ x₂, y₁ ⊗ y₂) = (x₁, y₁)(x₂, y₂)` on
`′f ⊗ ′f` vanishes on `a ⊗ x`, for every `a`. -/
theorem lusztigBilinForm_tmul_tmul_right_eq_zero {x : FreeAlgebra K I}
    (hx : x ∈ lusztigRadical β q) (a : FreeAlgebra K I)
    (t : FreeAlgebra K I ⊗[K] FreeAlgebra K I) :
    LinearMap.BilinForm.tmul (lusztigBilinForm β q) (lusztigBilinForm β q) (a ⊗ₜ x) t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | tmul c d =>
    rw [LinearMap.BilinForm.tensorDistrib_tmul, (mem_lusztigRadical_iff β q x).1 hx d, zero_smul]
  | add s t hs ht => rw [map_add, hs, ht, add_zero]

/-- For symmetric `β` the radical of Lusztig's form is a left ideal: `x ∈ I → a x ∈ I`.
See more: Khovanov–Lauda I, §3.1, unnumbered (recalled from [34, §1]).
Catalogue: qt-def-lusztig-s-algebra-f-quotient-by-the-radical-of-the-bilinear. -/
theorem mul_mem_lusztigRadical_left (hβ : β.IsSymm) (a : FreeAlgebra K I) {x : FreeAlgebra K I}
    (hx : x ∈ lusztigRadical β q) : a * x ∈ lusztigRadical β q := by
  rw [mem_lusztigRadical_iff]
  intro y
  rw [lusztigBilinForm_mul_left β q hβ]
  exact lusztigBilinForm_tmul_tmul_right_eq_zero β q hx a _

/-- For symmetric `β` the radical of Lusztig's form is a right ideal: `x ∈ I → x a ∈ I`.
See more: Khovanov–Lauda I, §3.1, unnumbered (recalled from [34, §1]).
Catalogue: qt-def-lusztig-s-algebra-f-quotient-by-the-radical-of-the-bilinear. -/
theorem mul_mem_lusztigRadical_right (hβ : β.IsSymm) (a : FreeAlgebra K I) {x : FreeAlgebra K I}
    (hx : x ∈ lusztigRadical β q) : x * a ∈ lusztigRadical β q := by
  rw [mem_lusztigRadical_iff]
  intro y
  rw [lusztigBilinForm_mul_left β q hβ]
  exact lusztigBilinForm_tmul_tmul_left_eq_zero β q hx a _

end Radical

end QuantumGroup
