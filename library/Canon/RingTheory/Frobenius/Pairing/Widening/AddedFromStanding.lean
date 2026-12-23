import Canon.RingTheory.Frobenius.Pairing.Sanity

open TensorProduct

namespace AddedB

/-- The ground field with its multiplication as `µ` and the identity as `η` is a `k`-algebra.
Catalogue: qt-def-associative-unital-algebra. -/
theorem Algebra.self_mul'_linearMap (k : Type*) [Field k] :
    (∀ a b : k, LinearMap.mul' k k (a ⊗ₜ b) = a * b) ∧ Algebra.linearMap k k = LinearMap.id :=
  ⟨(_root_.Algebra.self_mul'_linearMap k).1, (_root_.Algebra.self_mul'_linearMap k).2.1⟩

end AddedB
