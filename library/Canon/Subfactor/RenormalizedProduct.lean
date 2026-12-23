import Canon.Subfactor.RenormalizedProjection

/-!
# The products `v_k` of the renormalised Jones projections

Let `T`, `e`, `tr` be the Jones tower of an inclusion `N ⊆ M` of factors of type II₁ of finite
index, and let `E i = δ • e i` be its renormalised Jones projections. The descending products
`v_k = E k * E (k - 1) * ⋯ * E 1` are the elements of the tower through which Jones identifies the
relative tensor powers of `M` over `N` with the levels of the tower, and through which he defines
the rotation.

## Main definitions

* `Subfactor.renormalizedProduct h k`: the element `v_k = E k * E (k - 1) * ⋯ * E 1` of the level
  `T (k + 1)` of the Jones tower `h`.
-/

namespace Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The element `v_k = E k * E (k - 1) * ⋯ * E 2 * E 1` of a Jones tower `T`, `e`, `tr` of
`N ⊆ M`: the product, in descending order of the indices, of the renormalised Jones projections
`E i = δ • e i`, as an element of the level `T (k + 1)`. It is given by recursion: `v_0 = 1`,
and `v_(k + 1)` is `E (k + 1)` times `v_k`, the latter regarded in the next level.

See more: standard textbooks
See more: jones-planar-algebras-i p.83
Convention: the level `T (k + 1)` is Jones's `M_k`; at `k = 0`, where the source defines no element, the value is the empty product `1`. -/
noncomputable def renormalizedProduct (h : IsJonesTower N M T e tr) : (k : ℕ) → T (k + 1)
  | 0 => 1
  | k + 1 => renormalizedProjection h (k + 1) *
      StarSubalgebra.inclusion (h.level_le_succ (k + 1)) (renormalizedProduct h k)

end Subfactor
