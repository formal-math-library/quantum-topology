import Canon.Published2.PrincipalPart

/-!
# The new part of a level of a tower

A level `M n` of a Markov tower is the direct sum of two ideals: the old part, which the last Jones
projection generates and which repeats earlier levels, and the new part. The simple summands of the
new part are the vertices of depth `n` of the principal graph. So the new part tells how the graph
begins: as long as the graph is a path, it is a line, spanned by one minimal projection, and at a
triple point it is spanned by two orthogonal ones.

## Main definition

* `Published2.PrincipalPart.newPart M e n`: the new part of the level `n`.
-/

namespace Published2.PrincipalPart

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The **new part** of the level `n` of a tower `M` with Jones projections `e 1, e 2, …`: the ideal
of `M n` that complements the old part. It consists of the elements of `M n` whose products with the
old part are zero. For `n ≤ 1` it is all of `M n`.

See more: chen-standard-lambda-lattices p.57 -/
def newPart (M : ℕ → StarSubalgebra ℂ 𝔄) (e : ℕ → 𝔄) (n : ℕ) : Submodule ℂ 𝔄 where
  carrier := {y | y ∈ M n ∧ ∀ x ∈ oldPart M e n, x * y = 0 ∧ y * x = 0}
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun x hx => by
    rw [mul_add, add_mul, (ha.2 x hx).1, (ha.2 x hx).2, (hb.2 x hx).1, (hb.2 x hx).2, add_zero]
    exact ⟨rfl, rfl⟩⟩
  zero_mem' := ⟨zero_mem _, fun x _ => ⟨mul_zero x, zero_mul x⟩⟩
  smul_mem' c a ha := ⟨(M n).smul_mem ha.1 c, fun x hx => by
    rw [mul_smul_comm, smul_mul_assoc, (ha.2 x hx).1, (ha.2 x hx).2, smul_zero]
    exact ⟨rfl, rfl⟩⟩

end Published2.PrincipalPart
