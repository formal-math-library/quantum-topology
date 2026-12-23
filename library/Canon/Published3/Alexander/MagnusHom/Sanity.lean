/-
Tests for the Magnus homomorphism.
-/
import Canon.Published3.Alexander.MagnusHom
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Tests for the Magnus homomorphism

* A generator goes to its basis vector and its image, and this determines the homomorphism.
* The product of two values shows the rule of Fox for the derivatives of a product.
* For the homomorphism to the free abelian group the commutator of two generators has the row
  `(1 - b, a - 1)`, so it is not in the kernel.
* The commutators of elements of the kernel of `f` are in the kernel.
-/

namespace Published3.MagnusHomSanity

open FreeGroup (of)

variable {α G : Type*} [Group G]

/-- The action is multiplication from the left. -/
theorem groupRingAction_apply (g : G) (v : α → MonoidAlgebra ℤ G) (j : α) :
    (groupRingAction α G g (Multiplicative.ofAdd v)).toAdd j = MonoidAlgebra.of ℤ G g * v j :=
  rfl

variable [DecidableEq α]

/-- The image in `G` is the second component. -/
theorem magnusHom_right (f : FreeGroup α →* G) (w : FreeGroup α) : (magnusHom f w).right = f w :=
  rfl

/-- A generator goes to its basis vector and its image. -/
theorem magnusHom_of (f : FreeGroup α →* G) (j : α) :
    magnusHom f (of j) = ⟨Multiplicative.ofAdd (Pi.single j 1), f (of j)⟩ := by
  rw [← Alexander.foxRow_of f j]
  rfl

/-- **The rule of Fox**: `∂(u v) = ∂u + u ∂v`. -/
theorem magnusHom_left_mul (f : FreeGroup α →* G) (u v : FreeGroup α) (j : α) :
    (magnusHom f (u * v)).left.toAdd j =
      (magnusHom f u).left.toAdd j +
        MonoidAlgebra.of ℤ G (f u) * (magnusHom f v).left.toAdd j := by
  rw [map_mul]
  rfl

/-- **The Magnus homomorphism is determined** by its values on the generators. -/
theorem eq_magnusHom (f : FreeGroup α →* G)
    (h : FreeGroup α →* Multiplicative (α → MonoidAlgebra ℤ G) ⋊[groupRingAction α G] G)
    (hh : ∀ j, h (of j) = ⟨Multiplicative.ofAdd (Pi.single j 1), f (of j)⟩) : h = magnusHom f :=
  FreeGroup.ext_hom _ _ fun j => by rw [hh, magnusHom_of]

/-- On an element of the kernel of `f` only the row of derivatives is left, and the rows of a
product of such elements add up, so that their commutators are in the kernel. -/
theorem magnusHom_commutator (f : FreeGroup α →* G) {u v : FreeGroup α} (hu : f u = 1)
    (hv : f v = 1) : magnusHom f (u * v * u⁻¹ * v⁻¹) = 1 := by
  have h : ∀ w, f w = 1 → magnusHom f w = SemidirectProduct.inl (magnusHom f w).left := fun w hw =>
    SemidirectProduct.ext rfl hw
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, h u hu, h v hv, ← map_mul,
    mul_comm (magnusHom f u).left, map_mul]
  group

/-- Over the trivial group the row of derivatives counts the generators in a word. -/
theorem magnusHom_trivial :
    (magnusHom (1 : FreeGroup (Fin 2) →* Unit) (of 0 * of 1 * of 0)).left.toAdd = ![2, 1] := by
  change Alexander.foxRow _ _ = _
  simp only [Alexander.foxRow_mul, Alexander.foxRow_of, MonoidHom.one_apply, map_one, one_smul]
  ext1 j
  fin_cases j
  · simp
    norm_num
  · simp

/-- **The commutator of two generators**, over the free abelian group: its row of derivatives is
`(1 - b, a - 1)`. -/
theorem magnusHom_abelian :
    (magnusHom (Abelianization.of : FreeGroup (Fin 2) →* _)
      (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹)).left.toAdd =
      ![1 - MonoidAlgebra.of ℤ _ (Abelianization.of (of 1)),
        MonoidAlgebra.of ℤ _ (Abelianization.of (of 0)) - 1] := by
  change Alexander.foxRow _ _ = _
  have h : ∀ w : FreeGroup (Fin 2), MonoidAlgebra.of ℤ _ (Abelianization.of w) *
      MonoidAlgebra.of ℤ _ (Abelianization.of w)⁻¹ = 1 := fun w => by
    rw [← map_mul, mul_inv_cancel, map_one]
  simp only [Alexander.foxRow_mul, Alexander.foxRow_inv, Alexander.foxRow_of, map_mul, map_inv]
  have h0 := h (of 0)
  have h1 := h (of 1)
  generalize MonoidAlgebra.of ℤ _ (Abelianization.of (of (0 : Fin 2))) = a at h0 ⊢
  generalize MonoidAlgebra.of ℤ _ (Abelianization.of (of (0 : Fin 2)))⁻¹ = a' at h0 ⊢
  generalize MonoidAlgebra.of ℤ _ (Abelianization.of (of (1 : Fin 2))) = b at h1 ⊢
  generalize MonoidAlgebra.of ℤ _ (Abelianization.of (of (1 : Fin 2)))⁻¹ = b' at h1 ⊢
  ext1 j
  fin_cases j
  · simp
    linear_combination (-b) * h0
  · simp
    linear_combination (-(b * b')) * h0 - h1

end Published3.MagnusHomSanity
