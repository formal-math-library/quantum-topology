/-
The trivial Frobenius algebra, and the direct sum of two Frobenius algebras.
-/
import Canon.RingTheory.Frobenius.Separable

/-!
# The trivial Frobenius algebra, and direct sums of Frobenius algebras

A Frobenius algebra over a commutative ring `k` is an algebra `A` with a functional `A → k`, its
counit, and an element of `A ⊗ A`, its copairing.  This file has the simplest example, the ring
`k` itself, and the direct sum of two Frobenius algebras.

## Main definitions

* `Published2.FrobeniusAlgebra.ground k`: the ring `k` as a Frobenius algebra over itself.
* `Published2.FrobeniusAlgebra.directSum F G`: the direct sum of two Frobenius algebras.
-/

open scoped TensorProduct

namespace Published2.FrobeniusAlgebra

/-- The **trivial Frobenius algebra**: the commutative ring `k` as a Frobenius algebra over itself.
The counit is the identity of `k` and the copairing is `1 ⊗ 1`.

See more: crs-orbifolds-reshetikhin-turaev p.69
See more: standard textbooks -/
noncomputable def ground (k : Type*) [CommRing k] : Algebra.FrobeniusStructure k k where
  counit := LinearMap.id
  copairing := 1 ⊗ₜ[k] 1
  isBimoduleCentral w := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      one_mul, ← mul_one w, ← smul_eq_mul, TensorProduct.smul_tmul]
  lid_rTensor_copairing := by simp
  rid_lTensor_copairing := by simp

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- A linear map `i` from an algebra `A` to an algebra `B` that identifies `A` with a factor of `B`,
with the projection `r`, sends `A`-central elements to `B`-central elements. -/
private theorem isBimoduleCentral_map (i : A →ₗ[k] B) (r : B → A)
    (hl : ∀ b a, b * i a = i (r b * a)) (hr : ∀ b a, i a * b = i (a * r b)) {x : A ⊗[k] A}
    (hx : Algebra.TensorProduct.IsBimoduleCentral x) :
    Algebra.TensorProduct.IsBimoduleCentral (TensorProduct.map i i x) := by
  intro w
  have h₁ : ∀ y : A ⊗[k] A, (w ⊗ₜ[k] (1 : B)) * TensorProduct.map i i y =
      TensorProduct.map i i ((r w ⊗ₜ[k] (1 : A)) * y) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, hl]
    | add y z hy hz => simp only [map_add, mul_add, hy, hz]
  have h₂ : ∀ y : A ⊗[k] A, TensorProduct.map i i y * ((1 : B) ⊗ₜ[k] w) =
      TensorProduct.map i i (y * ((1 : A) ⊗ₜ[k] r w)) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, hr]
    | add y z hy hz => simp only [map_add, add_mul, hy, hz]
  rw [h₁, h₂, hx]

private theorem lid_rTensor_map (i : A →ₗ[k] B) (h : B →ₗ[k] k) (x : A ⊗[k] A) :
    TensorProduct.lid k B (h.rTensor B (TensorProduct.map i i x)) =
      i (TensorProduct.lid k A ((h ∘ₗ i).rTensor A x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add y z hy hz => simp only [map_add, hy, hz]

private theorem rid_lTensor_map (i : A →ₗ[k] B) (h : B →ₗ[k] k) (x : A ⊗[k] A) :
    TensorProduct.rid k B (h.lTensor B (TensorProduct.map i i x)) =
      i (TensorProduct.rid k A ((h ∘ₗ i).lTensor A x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The **direct sum** of two Frobenius algebras `(A, f, e)` and `(B, g, e')`: the product algebra
`A × B`, with the counit `(a, b) ↦ f a + g b` and with the copairing `e + e'`, where `A ⊗ A` and
`B ⊗ B` are regarded as parts of `(A × B) ⊗ (A × B)`.

See more: sawin-direct-sum-indecomposable-tqft p.4; sawin-direct-sum-indecomposable-tqft p.6; entries p.5261 -/
noncomputable def directSum (F : Algebra.FrobeniusStructure k A)
    (G : Algebra.FrobeniusStructure k B) : Algebra.FrobeniusStructure k (A × B) where
  counit := F.counit.coprod G.counit
  copairing := TensorProduct.map (LinearMap.inl k A B) (LinearMap.inl k A B) F.copairing +
    TensorProduct.map (LinearMap.inr k A B) (LinearMap.inr k A B) G.copairing
  isBimoduleCentral w := by
    rw [mul_add, add_mul,
      isBimoduleCentral_map (LinearMap.inl k A B) Prod.fst (fun b a => by ext <;> simp)
        (fun b a => by ext <;> simp) F.isBimoduleCentral w,
      isBimoduleCentral_map (LinearMap.inr k A B) Prod.snd (fun b a => by ext <;> simp)
        (fun b a => by ext <;> simp) G.isBimoduleCentral w]
  lid_rTensor_copairing := by
    rw [map_add, map_add, lid_rTensor_map, lid_rTensor_map, LinearMap.coprod_inl,
      LinearMap.coprod_inr, F.lid_rTensor_copairing, G.lid_rTensor_copairing]
    ext <;> simp
  rid_lTensor_copairing := by
    rw [map_add, map_add, rid_lTensor_map, rid_lTensor_map, LinearMap.coprod_inl,
      LinearMap.coprod_inr, F.rid_lTensor_copairing, G.rid_lTensor_copairing]
    ext <;> simp

end Published2.FrobeniusAlgebra
