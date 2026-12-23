/-
The cluster chart of the punctured disc with two marked points and the images of the generators
of the quantum group in its quantum torus (Schrader and Shapiro).
-/
import Canon.Cluster.TriangulationQuiver
import Canon.Lemmas.Skein.QuantumTorus
import Canon.QuantumGroup.ClusterRealisation.DiscVertex

/-!
# The quantum torus `D_n` and the Schrader–Shapiro formulas

The disc with one puncture `p` and two marked points `x₁` (top) and `x₂` (bottom) on its boundary
has an ideal triangulation by the triangles `L = p x₂ x₁` and `R = p x₁ x₂`, glued along their two
sides at `p`.  Amalgamation of their quivers for `m = n + 1` gives the `D_n`-quiver, a chart of
framed `PGL_(n+1)` local systems on the disc.  With the vertices written as `(s, (x, y, z))` for
a triangle `s` and a point with `y > 0`, the frozen vertices are those with `x = 0`.

## Main definitions

* `QuantumGroup.ClusterRealisation.discMatrix n`: the doubled exchange matrix of the quiver.
* `QuantumGroup.ClusterRealisation.DiscTorus k v n`: its quantum torus, with `q = v ^ 2`.
* `QuantumGroup.ClusterRealisation.pathVertex`: the labels `V_(i, r)` and `Λ_(i, r)`.
* `QuantumGroup.ClusterRealisation.pathImage`: the sum along a path.
* `QuantumGroup.ClusterRealisation.imageK`, `imageK'`: the images of the generators `K i`, `K' i`;
  `imageE`, `imageF`: those of `E i`, `F i`, `√(-1)` times the path sums.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein

/-- The vertex of the `D_n`-quiver at the vertex `p` of the triangle `s`.  The side `AC` of each
triangle is glued to the side `AB` of the other, puncture to puncture: `(x, 0, z)` in one
triangle is `(x, z, 0)` in the other.

The corners are `(A, B, C) = (p, x₂, x₁)` in the left triangle and `(p, x₁, x₂)` in the right
one, `p` the puncture, both clockwise, `x₁` drawn at the top. -/
def discLabel (n : ℕ) (s : Bool) (p : TriangleVertex (n + 1)) : DiscVertex n :=
  if h : 0 < p.y then ⟨s, p, by omega⟩
  else ⟨!s, .of p.x p.z p.y ⟨by have := p.sum_eq; omega, p.x_lt, p.z_lt, p.y_lt⟩,
    by have := p.sum_eq; have := p.x_lt; dsimp only; omega⟩

/-- The doubled exchange matrix of the `D_n`-quiver: the amalgamation of the quivers of the two
`(n + 1)`-triangulated triangles of the punctured disc.

See more: schrader-shapiro-cluster-realization-u p.12
Convention: the corners are `(p, x₂, x₁)` left and `(p, x₁, x₂)` right, clockwise, `x₁` at the top; doubled, and indexed by `X u X w = q ^ (2 ε u w) X w X u`, as `Cluster.triangleMatrix`. -/
def discMatrix (n : ℕ) : Matrix (DiscVertex n) (DiscVertex n) ℤ :=
  amalgamate (fun a : TriangleVertex (n + 1) × Bool => discLabel n a.2 a.1)
    (Matrix.blockDiagonal fun _ : Bool => triangleMatrix (n + 1))

/-- The quantum torus `D_n` of the punctured disc: the Laurent polynomials in `X u`, `u` a
vertex of the `D_n`-quiver, with `X u X w = q ^ (2 ε u w) X w X u` for `q = v ^ 2`. The monomial
of an exponent `a` in Weyl order is `Skein.QuantumTorus.e v _ a`.

See more: schrader-shapiro-cluster-realization-u p.5; schrader-shapiro-cluster-realization-u p.12
Convention: over a commutative ring `k` with a unit `v`, the square root of `q`; the source has `ℂ(q)`. -/
abbrev DiscTorus (k : Type*) [CommRing k] (v : kˣ) (n : ℕ) : Type _ :=
  QuantumTorus k v (quiverForm (discMatrix n))

/-- The monomial `X^a` of the quantum torus `D_n` in Weyl order: its product with that of `b` is
`v ^ ω a b` times that of `a + b`, for the form `ω` of `discMatrix n`.

See more: schrader-shapiro-cluster-realization-u p.5 -/
noncomputable def DiscTorus.monomial {k : Type*} [CommRing k] (v : kˣ) {n : ℕ}
    (a : DiscVertex n → ℤ) : DiscTorus k v n :=
  QuantumTorus.e v _ a

/-- The vertex number `l` of the `V_i`-path (`s = false`) or of the `Λ_i`-path (`s = true`), with
`i` counted from `0`: it is `V_(i', r)`, resp. `Λ_(i', r)`, for `i' = i + 1` and `r = l - i'`,
`l = 0, …, 2 i'`.  The `V`-path runs from the left boundary parallel to the side `AC` of the left
triangle to the glued side, then in the right triangle to the right boundary; the `Λ`-path is
its rotation by a half turn, which exchanges the triangles.

See more: schrader-shapiro-cluster-realization-u p.12 -/
def pathVertex {n : ℕ} (s : Bool) (i : Fin n) (l : Fin (2 * (i : ℕ) + 3)) : DiscVertex n :=
  if h : (l : ℕ) ≤ i + 1 then
    ⟨s, .of l (n - i) (i + 1 - l) (by have := i.isLt; omega),
      by have := i.isLt; dsimp only; omega⟩
  else
    ⟨!s, .of (2 * i + 2 - l) (l - (i + 1)) (n - i) (by have := i.isLt; have := l.isLt; omega),
      by dsimp only; omega⟩

/-- The exponent of the product of the first `j` vertices of a path. -/
def pathExponent {n : ℕ} (s : Bool) (i : Fin n) (j : ℕ) : DiscVertex n → ℤ :=
  ∑ l : Fin (2 * (i : ℕ) + 3) with l.val < j, Pi.single (pathVertex s i l) 1

variable {k : Type*} [Field k] (v : kˣ) {n : ℕ}

/-- The sum along a path: for `s = false` it is `∑ q ^ (i' + r) V_(i', -i') ⋯ V_(i', r)` over
`r = -i', …, i' - 1`, `i' = i + 1`, each summand the Weyl ordered monomial of its product, and for
`s = true` the same with `Λ` in the place of `V`.  This is the sum in the formula for the image of
`E_(i')`, resp. `F_(θ i')`, on p.13, where `√(-1)` stands in front of it: the element that the
source identifies with the cluster `X`-variable at `V_(i', -i')`, resp. `Λ_(i', -i')`, after the
mutations at the vertices `r = i' - 1, …, 1 - i'` of the path, `q = v ^ 2`.

See more: schrader-shapiro-cluster-realization-u p.13
Convention: the cluster `X`-variable of the page's remark; the images of p.13 are `√(-1)` times it, and such scalars are written where they occur. By Weyl ordering the monomial with the exponent of `V_(i', -i') ⋯ V_(i', r)` is `q ^ (i' + r)` times that ordered product. -/
noncomputable def pathImage (s : Bool) (i : Fin n) : DiscTorus k v n :=
  ∑ j ∈ Finset.Icc 1 (2 * (i : ℕ) + 2), QuantumTorus.e v _ (pathExponent s i j)

/-- The image of `E i`, written `Ê_(i')` on p.13: `√(-1)` times the sum along the `V`-path of `i`.

See more: schrader-shapiro-cluster-realization-u p.13
Convention: `I` is the `√(-1)` of the page, either square root of `-1` in `k`; the source has `k = ℂ(q)`. As there, `E i` satisfies `[E i, F i] = (q - q⁻¹) (K i - K' i)`. -/
noncomputable def imageE (I : {I : k // I * I = -1}) (i : Fin n) : DiscTorus k v n :=
  (I : k) • pathImage v false i

/-- The image of `F i`: `√(-1)` times the sum along the `Λ`-path of `θ i`, so that `F (θ i)` goes
to the sum along the `Λ`-path of `i`, with this factor.

See more: schrader-shapiro-cluster-realization-u p.13
Convention: `I` is the `√(-1)` of the page, the same as in `imageE`. -/
noncomputable def imageF (I : {I : k // I * I = -1}) (i : Fin n) : DiscTorus k v n :=
  (I : k) • pathImage v true i.rev

/-- The exponent of the image of `K i`: the whole `V`-path of `i`. -/
def exponentK (i : Fin n) : DiscVertex n → ℤ :=
  pathExponent false i (2 * (i : ℕ) + 3)

/-- The exponent of the image of `K' i`: the whole `Λ`-path of `θ i`. -/
def exponentK' (i : Fin n) : DiscVertex n → ℤ :=
  pathExponent true i.rev (2 * (i.rev : ℕ) + 3)

/-- The image of `K i`: `q ^ (2 i') V_(i', -i') ⋯ V_(i', i')`, `i' = i + 1`, which is the Weyl
ordered monomial of the whole `V`-path.

See more: schrader-shapiro-cluster-realization-u p.13 -/
noncomputable def imageK (i : Fin n) : DiscTorus k v n :=
  QuantumTorus.e v _ (exponentK i)

/-- The image of `K' i`: `q ^ (2 j') Λ_(j', -j') ⋯ Λ_(j', j')`, `j' = θ(i + 1)`, which is the
Weyl ordered monomial of the whole `Λ`-path.

See more: schrader-shapiro-cluster-realization-u p.13 -/
noncomputable def imageK' (i : Fin n) : DiscTorus k v n :=
  QuantumTorus.e v _ (exponentK' i)

end QuantumGroup.ClusterRealisation
