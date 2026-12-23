import Canon.Other.Proofs.Algebra.PositiveBasis
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Positivity of a basis from sums of basis vectors

A basis of a ring is positive when every product of two of its vectors is a sum of its vectors.
-/

namespace Canon

variable {κ A : Type*}

/-- A combination with non-negative integers of vectors of a basis has non-negative
coefficients. -/
lemma repr_nonneg_of_mem_closure [AddCommGroup A] [Module ℤ A] (b : Module.Basis κ ℤ A) {x : A}
    (hx : x ∈ AddSubmonoid.closure (Set.range b)) (k : κ) : 0 ≤ b.repr x k := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    classical
    rw [b.repr_self, Finsupp.single_apply]
    split <;> norm_num
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, Finsupp.add_apply]; exact add_nonneg hy hz

/-- A basis is positive when the products of two of its vectors are sums of its vectors. -/
lemma isPositiveBasis_of_mul_mem_closure [CommRing A] (b : Module.Basis κ ℤ A)
    (h : ∀ i j, b i * b j ∈ AddSubmonoid.closure (Set.range b)) : IsPositiveBasis b :=
  fun i j => repr_nonneg_of_mem_closure b (h i j)

end Canon
