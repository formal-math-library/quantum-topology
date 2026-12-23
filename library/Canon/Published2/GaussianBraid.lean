/-
The Gaussian representations of the braid groups.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.BraidRep.QuadraticSum

/-!
# The Gaussian representations of the braid groups

Let `m` be a positive integer and `q` a complex root of unity, of order `m` if `m` is odd and of
order `2m` if `m` is even.  Let `u₁, …, uₙ₋₁` be elements of a complex algebra with `uᵢ ^ m = 1`,
such that `uᵢ uᵢ₊₁ = q² uᵢ₊₁ uᵢ` and `uᵢ` commutes with `uⱼ` for `|i - j| > 1`.  Jones and
Goldschmidt found that the quadratic sums `m ^ (-1/2) ∑ⱼ q ^ (j ^ 2) uᵢ ^ j` then satisfy the
relations of the generators of the braid group.  For `m = 2` this is, up to a scalar factor, the
representation of the Ising anyon; for odd primes `m` it is the representation through the Burau
matrices at `t = -1` and the Weil representation of the symplectic group, whose link invariants are
called metaplectic.

## Main definitions

* `Published2.GaussianBraid.representation`: the Gaussian representation of the braid group.
-/

namespace Published2.GaussianBraid

variable {A : Type*} [Ring A] [Algebra ℂ A] {m n : ℕ} [NeZero m] {q : ℂ}

/-- The image of a generator of the braid group, the invertible element
`m ^ (-1/2) ∑ⱼ q ^ (j ^ 2) u ^ j` with `j` from `0` to `m - 1`.  Its inverse has `q⁻¹` for `q`. -/
noncomputable def generatorImage (hq : IsPrimitiveRoot q (if Even m then 2 * m else m)) {u : A}
    (hu : u ^ m = 1) : Aˣ where
  val := ((√m : ℝ) : ℂ)⁻¹ • BraidRep.quadraticSum m q u
  inv := ((√m : ℝ) : ℂ)⁻¹ • BraidRep.quadraticSum m q⁻¹ u
  val_inv := BraidRep.smul_quadraticSum_mul_inv hq hu
  inv_val := (BraidRep.smul_quadraticSum_commute (Commute.refl u) _ _ _ _).eq.trans
    (BraidRep.smul_quadraticSum_mul_inv hq hu)

/-- **The Gaussian representation of the braid group** on `n` strands.  For a root of unity `q`, of
order `m` if `m` is odd and of order `2m` if `m` is even, and elements `uᵢ` of a complex algebra
with `uᵢ ^ m = 1`, `uᵢ uᵢ₊₁ = q² uᵢ₊₁ uᵢ` and `uᵢ uⱼ = uⱼ uᵢ` for `|i - j| > 1`, it sends the `i`-th
generator of the braid group to `m ^ (-1/2) ∑ⱼ q ^ (j ^ 2) uᵢ ^ j`, with `j` from `0` to `m - 1`.

See more: standard textbooks -/
noncomputable def representation (hq : IsPrimitiveRoot q (if Even m then 2 * m else m))
    {u : Fin (n - 1) → A} (hu : ∀ i, u i ^ m = 1)
    (hnext : ∀ i j, i.val + 1 = j.val → u i * u j = q ^ 2 • (u j * u i))
    (hfar : ∀ i j, i.val + 2 ≤ j.val → u i * u j = u j * u i) : Braid.BraidGroup n →* Aˣ :=
  Braid.BraidGroup.lift (fun i => generatorImage hq (hu i))
    (fun i j h => Units.ext (BraidRep.smul_quadraticSum_commute (hfar i j h) _ _ _ _).eq)
    (fun i j h => Units.ext (BraidRep.smul_quadraticSum_braid _ hq (hu i) (hu j) (hnext i j h)))

end Published2.GaussianBraid
