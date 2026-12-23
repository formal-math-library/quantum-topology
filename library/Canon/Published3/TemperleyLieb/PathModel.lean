import Canon.JonesRep.PathModel

/-!
# The path model of the Temperley–Lieb algebra

In the path model a planar diagram acts on the walks on a line graph. A pair of walks labels the
regions of the diagram by vertices, every local maximum and every local minimum contributes a
coefficient that depends on the labels on its two sides, and the matrix entry is their product. This
file gives the matrices of the Temperley–Lieb generators for arbitrary coefficients.

## Main definition

* `Published3.PathModel.generator cup cap r n ℓ i`: the matrix of the generator `E_i`.
-/

namespace Published3.PathModel

/-- The matrix of the Temperley–Lieb generator `E i` in the path model with the coefficients `cup`
and `cap`, in the basis of the walks of `n` steps from `1` to `ℓ` on the line graph with the
vertices `1, …, r - 1`. Its entry at the walks `p` and `q` is zero unless they agree away from the
position `i + 1` and `q` visits one vertex `z` at both positions `i` and `i + 2`. In that case it is
`cup z x * cap z y`, where `x` and `y` are the vertices of `p` and `q` at the position `i + 1`: the
strands of `E i` have a minimum with `x` above it and `z` below it, and a maximum with `z` above it
and `y` below it.

See more: aharonov-jones-landau p.11
Convention: the source's `a_z` and `b_z` are `cap z (z + 1)` and `cap z (z - 1)`, its `c_z` and `d_z` are `cup z (z + 1)` and `cup z (z - 1)`; strands are numbered from `0`, so that `generator cup cap r n ℓ i` is the source's `τ(E_{i+1})`, restricted to the walks that end at `ℓ`. -/
def generator {K : Type*} [MulZeroClass K] (cup cap : ℕ → ℕ → K) (r n ℓ : ℕ) (i : Fin (n - 1)) :
    Matrix (JonesRep.Path r n ℓ) (JonesRep.Path r n ℓ) K := fun p q =>
  if (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) ∧ q.vertex i = q.vertex (i + 2) then
    cup (q.vertex i) (p.vertex (i + 1)) * cap (q.vertex i) (q.vertex (i + 1))
  else 0

end Published3.PathModel
