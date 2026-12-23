/-
Minors of frames of affine flags, and positive triples and configurations of affine flags.
-/
import Canon.Skein.Teichmuller.Higher.Coordinates
import Canon.Skein.Teichmuller.Higher.Positive

/-!
# Minors and positivity of affine flags

An affine flag of `K^m` is given by a frame `x₁, …, x_m`, of which only the exterior products
`x₁ ∧ ⋯ ∧ x_a` matter.  The determinants of the first vectors of two, three or four frames are
functions of configurations of affine flags.  An ideal triangulation of a polygon gives a chart of
the space of configurations of affine flags at the vertices of the polygon: its coordinates are the
functions of the two flags at each edge and of the three flags at each triangle.  A configuration is
positive when its coordinates in such a chart are.

## Main definitions

* `Published2.AffineFlags.quadMinor X Y Z T a b c d`: the function `Δ_{a,b,c,d}` of four flags.
* `Published2.AffineFlags.IsSemifield P`: the set `P` is a semifield in a field.
* `Published2.AffineFlags.IsPositiveTriple hP ε X Y Z`: three affine flags are positive.
* `Published2.AffineFlags.IsPositiveConfiguration hP ε X`: a configuration of affine flags at the
  vertices of a polygon is positive.
-/

namespace Published2.AffineFlags

open HigherTeichmuller

variable {K : Type*} [Field K] {m : ℕ}

/-- The function **`Δ_{a,b,c,d}(X, Y, Z, T)`** of four affine flags of `K^m`, given by the frames
`X = (x₁, …, x_m)` and so on: for `a + b + c + d = m` the determinant of
`x₁, …, x_a, y₁, …, y_b, z₁, …, z_c, t₁, …, t_d`.

See more: fock-goncharov-moduli-local-systems p.158
Convention: the volume form is the determinant; for other sums `a + b + c + d` the value is 0. -/
noncomputable def quadMinor (X Y Z T : Fin m → Fin m → K) (a b c d : ℕ) : K :=
  wedgeMinor ![X, Y, Z, T] ![a, b, c, d]

/-- The set `P` is a **semifield in the field** `K`: it contains `1` and not `0`, and sums, products
and inverses of its elements lie in it. -/
def IsSemifield (P : Set K) : Prop :=
  1 ∈ P ∧ 0 ∉ P ∧ (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P ∧ x * y ∈ P) ∧ ∀ x ∈ P, x⁻¹ ∈ P

/-- Three affine flags of `K^m`, given by frames `X`, `Y` and `Z`, are **positive** when all of
their coordinates are: for all `a + b + c = m` the value
`Δ_{a,b,c}(X, Y, Z) = ω(x₁, …, x_a, y₁, …, y_b, z₁, …, z_c)` of the volume form `ω = det / ε` lies
in the semifield `P` of the positive elements of `K`.

See more: fock-goncharov-moduli-local-systems p.137
See more: fock-goncharov-moduli-local-systems p.132
See more: fock-goncharov-moduli-local-systems p.127
Convention: the points of the positive atlas of the coordinates `Δ` with values in `P`, for the real numbers those greater than zero; the volume form is any multiple of the determinant; the triples with one nonzero entry are included, and say that the frames are positive bases. -/
def IsPositiveTriple {P : Set K} (_hP : IsSemifield P) (ε : K) (X Y Z : Fin m → Fin m → K) : Prop :=
  ∀ a b c : ℕ, a + b + c = m → wedgeMinor ![X, Y, Z] ![a, b, c] / ε ∈ P

/-- A configuration of `n` affine flags of `K^m`, given by frames `X 0, …, X (n - 1)` at the
vertices of a polygon in their order, is **positive** when it is a positive point of the space of
configurations of `n` affine flags: in the chart of some ideal triangulation `T` of the polygon all
of its coordinates lie in the semifield `P` of the positive elements of `K`.  The coordinates of the
chart are the values `Δ_{a,b}(X i, X j)` of the volume form `det / ε` for the edges `(i, j)` of `T`,
and `Δ_{a,b,c}(X i, X j, X k)` for its triangles `(i, j, k)`.

See more: fock-goncharov-moduli-local-systems p.128
See more: fock-goncharov-moduli-local-systems p.137
See more: fock-goncharov-moduli-local-systems p.16
Convention: the group is `SL_m` and the charts are those of the coordinates `Δ`; `P` is a semifield in `K`, as the real numbers greater than zero, and then the choice of `T` does not matter; the flags stand in a row: a twisted cyclic configuration is read from a starting point; fewer than two flags have no coordinates and are positive. -/
def IsPositiveConfiguration {n : ℕ} {P : Set K} (hP : IsSemifield P) (ε : K)
    (X : Fin n → Fin m → Fin m → K) : Prop :=
  ∃ T : Set (Fin n × Fin n), IsPolygonTriangulation T ∧
    (∀ i j, (i, j) ∈ T → ∀ a b : ℕ, a + b = m → wedgeMinor ![X i, X j] ![a, b] / ε ∈ P) ∧
      ∀ i j k, (i, j) ∈ T → (j, k) ∈ T → (i, k) ∈ T → IsPositiveTriple hP ε (X i) (X j) (X k)

end Published2.AffineFlags
