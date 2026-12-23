import Canon.RingTheory.Frobenius.Separable

universe u v t

namespace FrobeniusSeparable.Agreement

open TensorProduct

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]

/-- In `Canon.RingTheory.Frobenius.Separable`: for `e = ∑ xᵢ ⊗ yᵢ`, `e` is `A`-central
(`Algebra.TensorProduct.IsBimoduleCentral`) iff `∑ (w xᵢ) ⊗ yᵢ = ∑ xᵢ ⊗ (yᵢ w)` for every
`w ∈ A`: the `A`-central clause of Schommer-Pries's Definition 3.61, read off the defining
`(w ⊗ 1) e = e (1 ⊗ w)` by multiplying out in `A ⊗[k] A`.
Catalogue: qt-def-frobenius-algebra-3. -/
theorem isBimoduleCentral_sum_tmul_iff {ι : Type t} (s : Finset ι) (x y : ι → A) :
    Algebra.TensorProduct.IsBimoduleCentral (∑ i ∈ s, x i ⊗ₜ[k] y i) ↔
      ∀ w : A, ∑ i ∈ s, (w * x i) ⊗ₜ[k] y i = ∑ i ∈ s, x i ⊗ₜ[k] (y i * w) := by
  unfold Algebra.TensorProduct.IsBimoduleCentral
  simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]

end FrobeniusSeparable.Agreement
