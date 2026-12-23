/-
The change of a framing of a manifold by a map to the general linear group.
-/
import Canon.Manifold.Framing

/-!
# The change of a framing

A framing of a manifold of dimension `n` turns every other framing into a map of the manifold to
the group `GL(n, ℝ)`.  In the other direction a framing `τ` and a map `g` to this group give the
framing `τ · g` whose frame at a point `x` is the frame `τ x` changed by the matrix `g x`.

## Main definition

* `Published3.changeFraming τ g`: the framing `τ · g`.
-/

open scoped Manifold

namespace Published3

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **change of the framing** `τ` by the map `g` of the manifold to the group `GL(n, ℝ)` of the
linear automorphisms of `ℝⁿ`: the family `τ · g` of frames with `(τ · g) x = τ x ∘ g x`.  A frame
is given by the linear isomorphism `ℝⁿ ≃ T_x M` which takes the standard basis to it, so the
`i`-th vector of the new frame at `x` is the combination of the vectors of `τ x` with the entries
of the `i`-th column of the matrix of `g x` as coefficients.

See more: kuperberg-noninvolutory-hopf p.5
Convention: the source passes from the two framings `τ` and `τ · g` to the map `g`, a map to the rotations up to homotopy; here the map itself is used, and it may have any invertible matrices as values. -/
noncomputable def changeFraming (τ : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x)
    (g : M → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (x : M) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x :=
  (g x).trans (τ x)

end Published3
