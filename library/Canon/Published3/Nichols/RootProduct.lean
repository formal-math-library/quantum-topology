/-
The product over the roots of a word in the Hilbert series of a Nichols algebra.
-/
import Canon.Published3.Hopf.WeylReflection
import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# The Hilbert series of a Nichols algebra as a product over roots

A braiding of diagonal type has a root `s₁ ⋯ sₘ₋₁ (αₘ)` for each letter of a word of simple
reflections, where each reflection belongs to the braiding that the letters before it have
reflected.  The Nichols algebra has a generator for each positive root, and the powers of this
generator below its height belong to a basis.  So the Hilbert series is a product of geometric sums.

## Main definitions

* `Published3.DiagonalBraiding.wordRoots q w`: the roots of the letters of the word `w`.
* `Published3.DiagonalBraiding.rootHeight q β`: the height of the root `β`.
* `Published3.DiagonalBraiding.rootProduct q w`: the product of the geometric sums.
-/

namespace Published3.DiagonalBraiding

variable {I k : Type*} [Field k] [DecidableEq I] [Fintype I]

/-- The **roots of a word** `i₁ i₂ ⋯ iₗ` for a braiding of diagonal type: the list of the vectors
`αᵢ₁`, `s₁ αᵢ₂`, `s₁ s₂ αᵢ₃`, … of `ℤ^I`.  The reflection `s₁` is that of the braiding at `i₁`, and
`s₂` is that of the reflected braiding at `i₂`, and so on.

See more: standard notion (I. Heckenberger, The Weyl groupoid of a Nichols algebra of diagonal type) -/
noncomputable def wordRoots : (I → I → kˣ) → List I → List (I → ℤ)
  | _, [] => []
  | q, i :: w => Pi.single i 1 :: (wordRoots (reflect q i) w).map (reflection q i)

/-- The **height** of a root `β` of a braiding of diagonal type: the least `N > 0` such that `1 + c
+ ⋯ + c ^ (N - 1) = 0`, where `c` is the value of the bicharacter at `β` and `β`.  If `c` is a root
of unity and not `1`, this is its order.

See more: standard notion (V. Kharchenko, A quantum analogue of the Poincaré–Birkhoff–Witt theorem)
Convention: `0` if there is no such `N`, where the source has the height infinity. -/
noncomputable def rootHeight (q : I → I → kˣ) (β : I → ℤ) : ℕ :=
  sInf {N | 0 < N ∧ ∑ m ∈ Finset.range N, (bicharacter q β β : k) ^ m = 0}

/-- The **product over the roots** of a word of the geometric sums `1 + t^β + ⋯ + t^((N - 1) β)`,
where `N` is the height of the root `β`.  For a longest reduced word this is the Hilbert series of
the Nichols algebra, with its grading by `ℤ^I`.

See more: standard notion (I. Heckenberger, The Weyl groupoid of a Nichols algebra of diagonal type)
Convention: the roots of the word have finite heights; otherwise the product is zero. -/
noncomputable def rootProduct (q : I → I → kˣ) (w : List I) : AddMonoidAlgebra ℤ (I → ℤ) :=
  ((wordRoots q w).map fun β =>
    ∑ m ∈ Finset.range (rootHeight q β), AddMonoidAlgebra.single (m • β) 1).prod

end Published3.DiagonalBraiding
