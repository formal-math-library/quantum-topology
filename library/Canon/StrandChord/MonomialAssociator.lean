/-
The associator element of two non-associative monomials.
-/
import Canon.Lemmas.StrandChord.MonomialFamily

/-!
# The associator element of two non-associative monomials

Two ways `u`, `v` of bracketing a product of `n` factors are joined by steps that move one pair
of brackets, `a (b c) → (a b) c`.  To each step belongs a copy of the Knizhnik–Zamolodchikov
associator, cabled on the strands of `a`, `b` and `c`, in the completed algebra of horizontal
chord diagrams on `n` strands, and the product of these copies along a chain of steps from `u`
to `v` does not depend on the chain.  This product is the associator element `Φ(u, v)`; the
elements `Φ(u, v)` are fixed by three properties.

## Main definitions

* `StrandChord.monomialAssociator n u v`: the associator element `Φ(u, v)` of two monomials of
  degree `n`.
-/

namespace StrandChord

namespace monomialAssociator

open CompletedHorizontalAlgebra

/-- The properties that fix the associator elements.  A family `Ψ` of elements `Ψ n u v` of the
completed algebras of horizontal chord diagrams on `n` strands, for the pairs of monomials `u`,
`v`, has them when

* `Ψ(u, v) = 1` for monomials of a degree below `3`;
* `Ψ(w₁ (w₂ w₃), (w₁ w₂) w₃) = Δ_{n₁,n₂,n₃}(Φ_KZ)`, the cabled Knizhnik–Zamolodchikov
  associator, where `n₁`, `n₂`, `n₃` are the degrees of `w₁`, `w₂`, `w₃`;
* `Ψ(w u, w v) = 1_m ⊗ Ψ(u, v)` and `Ψ(u w, v w) = Ψ(u, v) ⊗ 1_m`, where `m` is the degree of
  `w`;
* `Ψ(u, v) = Ψ(u, w) * Ψ(w, v)` for monomials of one degree;
* the value is `1` when `u` or `v` is not of degree `n`, a normalisation. -/
def IsFamily
    (Ψ : (n : ℕ) → FreeMagma Unit → FreeMagma Unit → CompletedHorizontalAlgebra ℂ (Fin n)) :
    Prop :=
  (∀ (n : ℕ) (u v : FreeMagma Unit), n < 3 → u.length = n → v.length = n → Ψ n u v = 1) ∧
  (∀ (n : ℕ) (w₁ w₂ w₃ : FreeMagma Unit), w₁.length + w₂.length + w₃.length = n →
    Ψ n (w₁ * (w₂ * w₃)) (w₁ * w₂ * w₃) =
      cabling ℂ n w₁.length w₂.length w₃.length horizontalKZAssociator) ∧
  (∀ (n : ℕ) (w u v : FreeMagma Unit), u.length = n → v.length = n →
    Ψ (w.length + n) (w * u) (w * v) = placeLast ℂ w.length n (Ψ n u v)) ∧
  (∀ (n : ℕ) (u v w : FreeMagma Unit), u.length = n → v.length = n →
    Ψ (n + w.length) (u * w) (v * w) = placeFirst ℂ n w.length (Ψ n u v)) ∧
  (∀ (n : ℕ) (u v w : FreeMagma Unit), u.length = n → v.length = n → w.length = n →
    Ψ n u v = Ψ n u w * Ψ n w v) ∧
  ∀ (n : ℕ) (u v : FreeMagma Unit), ¬(u.length = n ∧ v.length = n) → Ψ n u v = 1

/-- There is a family with the properties that fix the associator elements: the products of
cabled Knizhnik–Zamolodchikov associators along chains of steps `a (b c) → (a b) c`. -/
theorem exists_isFamily : ∃ Ψ, IsFamily Ψ :=
  ⟨MonomialCoherence.family,
    fun _ _ _ hn hu hv => MonomialCoherence.family_of_lt_three hn hu hv,
    fun _ w₁ w₂ w₃ hn => MonomialCoherence.family_mul_mul w₁ w₂ w₃ hn,
    fun _ w u v hu hv => MonomialCoherence.family_mul_left w u v hu hv,
    fun _ u v w hu hv => MonomialCoherence.family_mul_right u v w hu hv,
    fun _ _ _ _ hu hv hw => MonomialCoherence.family_trans hu hv hw,
    fun _ _ _ h => MonomialCoherence.family_of_not h⟩

end monomialAssociator

/-- The **associator element** `Φ(u, v) = monomialAssociator n u v` of two non-associative
monomials `u`, `v` of degree `n` in one variable `x`: an element of the completed algebra
`Âbh(n)` of horizontal chord diagrams on `n` strands, with complex coefficients.  The monomials
are the elements of the free magma on one generator, and the degree of a monomial is its
length.  The elements `Φ(u, v)` are `1` for `n < 3`, and they are the elements fixed by the
following three properties.

* For monomials `w₁`, `w₂`, `w₃` of degrees `n₁`, `n₂`, `n₃`, the element
  `Φ(w₁ (w₂ w₃), (w₁ w₂) w₃)` is `Δ_{n₁,n₂,n₃}(Φ_KZ)`: the Knizhnik–Zamolodchikov associator
  `Φ_KZ`, an element of `Âbh(3)`, with its three strands replaced by `n₁`, `n₂` and `n₃` strands.
* For a monomial `w` of degree `m`, `Φ(w u, w v) = 1_m ⊗ Φ(u, v)` and
  `Φ(u w, v w) = Φ(u, v) ⊗ 1_m`: the element `Φ(u, v)` placed on the last `n`, respectively the
  first `n`, of `m + n` strands.
* For monomials `u`, `v`, `w` of one degree, `Φ(u, v) = Φ(u, w) * Φ(w, v)`.

The family of all these elements is the family with the properties
`monomialAssociator.IsFamily`, which exists and is the only one.

See more: cdm-vassiliev-book p.300
See more: cdm-vassiliev-book p.298
See more: cdm-vassiliev-book p.300
Convention: one family has the three properties and no other, so nothing is chosen; they are asked in every degree, and agree below degree 3 with the value 1; off the monomials of degree `n` the value is 1; strands are numbered from 0, the factors of a monomial taking them from left to right. -/
noncomputable def monomialAssociator :
    (n : ℕ) → FreeMagma Unit → FreeMagma Unit → CompletedHorizontalAlgebra ℂ (Fin n) :=
  Classical.choose monomialAssociator.exists_isFamily

end StrandChord
