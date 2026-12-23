/-
The sequence of mutations that realises the involution of decorated flags on a triangle, after
Goncharov and Shen.
-/
import Canon.Cluster.TriangulationQuiver

/-!
# The involution of an `m`-triangulated triangle

The involution `∗` of configurations of three decorated flags is a cluster transformation of the
quiver of the `m`-triangulation of a triangle: mutations at its inner vertices, followed by a
permutation of the vertices.

## Main definitions

* `Published3.TriangleInvolution.row m s`: the mutations `ℰ_i` in a row of inner vertices.
* `Published3.TriangleInvolution.stage m s`: the mutations `𝒮_i = ℰ_1 ∘ ⋯ ∘ ℰ_i`.
* `Published3.TriangleInvolution.mutations m`: the mutations `𝒞 = 𝒮_{m-2} ∘ ⋯ ∘ 𝒮_1`.
* `Published3.TriangleInvolution.permutation m`: the permutation `σ` of the vertices.
-/

namespace Published3.TriangleInvolution

open Cluster

/-- The mutations `ℰ_i` of a row of inner vertices, for `i = s + 1` and `1 ≤ i ≤ m - 2`: at the
vertices `(i, b, 1)`, `(i - 1, b, 2)`, …, `(1, b, i)` with `b = m - i - 1`, in this order.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.85
Convention: a sequence of mutations is the list of its vertices, the first one first, so it is the reverse of the composite as it is printed; rows are numbered from 0. -/
def row (m : ℕ) (s : Fin (m - 2)) : List (TriangleVertex m) :=
  (List.finRange ((s : ℕ) + 1)).map fun t : Fin ((s : ℕ) + 1) =>
    .of (s + 1 - t) (m - 2 - s) (t + 1) (by have := s.isLt; have := t.isLt; omega)

/-- The mutations `𝒮_i = ℰ_1 ∘ ℰ_2 ∘ ⋯ ∘ ℰ_i`, for `i = s + 1` and `1 ≤ i ≤ m - 2`: the row `i`
first, then the row `i - 1`, and so on up to the row `1`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.85
Convention: a sequence of mutations is the list of its vertices, the first one first; stages are numbered from 0. -/
def stage (m : ℕ) (s : Fin (m - 2)) : List (TriangleVertex m) :=
  (List.finRange ((s : ℕ) + 1)).reverse.flatMap fun r => row m (r.castLE s.isLt)

/-- The mutations `𝒞 = 𝒮_{m-2} ∘ ⋯ ∘ 𝒮_2 ∘ 𝒮_1` at the inner vertices of an `m`-triangulated
triangle: the stages `1, …, m - 2` in this order.  Followed by the permutation `σ` they give the
involution `∗` of the triangle.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.86
See more: goncharov-shen-donaldson-thomas-trasnsformations p.85
Convention: a sequence of mutations is the list of its vertices, the first one first; the order of the stages is that of the caption of the figure, the displayed formula, as we read it, differing in its second factor. -/
def mutations (m : ℕ) : List (TriangleVertex m) :=
  (List.finRange (m - 2)).flatMap (stage m)

/-- The map `σ` on the vertices of an `m`-triangulated triangle: `(0, b, c) ↦ (0, c, b)`,
`(a, b, 0) ↦ (b, a, 0)`, and `(a, b, c) ↦ (c, b, a)` for all other vertices. -/
def sigma {m : ℕ} (p : TriangleVertex m) : TriangleVertex m :=
  if p.x = 0 then .of p.x p.z p.y ⟨by have := p.sum_eq; omega, p.x_lt, p.z_lt, p.y_lt⟩
  else if p.z = 0 then .of p.y p.x p.z ⟨by have := p.sum_eq; omega, p.y_lt, p.x_lt, p.z_lt⟩
  else .of p.z p.y p.x ⟨by have := p.sum_eq; omega, p.z_lt, p.y_lt, p.x_lt⟩

/-- The map `σ` is an involution. -/
theorem sigma_sigma {m : ℕ} (p : TriangleVertex m) : sigma (sigma p) = p := by
  have hx := p.x_lt
  have hy := p.y_lt
  have hz := p.z_lt
  have hs := p.sum_eq
  unfold sigma
  ext <;> split_ifs <;> simp_all

/-- The **permutation** `σ` of the vertices of an `m`-triangulated triangle that follows the
mutations: it reverses each side, `(0, b, c) ↦ (0, c, b)`, `(a, b, 0) ↦ (b, a, 0)` and
`(a, 0, c) ↦ (c, 0, a)`, and it sends the inner vertex `(a, b, c)` to `(c, b, a)`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.85 -/
def permutation (m : ℕ) : Equiv.Perm (TriangleVertex m) :=
  Function.Involutive.toPerm sigma sigma_sigma

end Published3.TriangleInvolution
