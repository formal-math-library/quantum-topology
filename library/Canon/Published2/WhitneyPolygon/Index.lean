/-
The Maslov index and the multiplicities of Whitney polygons in a symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Published2.WhitneyPolygon.Basic

/-!
# Index and multiplicities of Whitney polygons

Let `S` be a Riemann surface and `c_0, …, c_m` families of `d` curves on it, with their tori
`T_0, …, T_m` in the symmetric product `Sym^d(S)`.  A class of Whitney polygons between these tori
has a multiplicity at every point of the surface off the curves, and a Maslov index.

## Main definitions

* `Published2.IsPolygonMultiplicity p φ n`: the class `φ` of Whitney polygons has multiplicity `n`
  at the point `p` of the surface.
* `Published2.HasPolygonIndex q P c x y u μ`: the Whitney polygon `u` has the Maslov index `μ`, in
  a model of the symmetric product with quotient map `q`.
* `Published2.IsPolygonIndex c φ μ`: the class `φ` of Whitney polygons has the Maslov index `μ`.
-/

open HeegaardFloer

namespace Published2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d m : ℕ}

/-- The integer `μ` is the *Maslov index* of the Whitney polygon `u` with `m + 1` sides, in a model
`X` of the symmetric product of the Riemann surface `S` with quotient map `q`, for the families
`c_0, …, c_m` of `d` curves whose tori carry the sides.

Trivialise the tangent bundle of `X` along `u`.  The tangent spaces of the tori along the sides
become paths of totally real subspaces of `ℂ^d`.  Going around the circle counterclockwise, close
them up to a loop by turning clockwise, at every vertex and in each of the `d` factors, from the
tangent line of the curve of the side before the vertex to that of the side after it.  The index is
`d` plus the number of half turns of this loop.  In a formula: let `ϑ_j` be twice the argument of
the determinant of a real basis of the tangent spaces along the side of index `j`, and let `Θ_i`,
for `i = 1, …, m`, be the sum of the counterclockwise angles in `(0, π)` from the lines of
`c_{i-1}` to those of `c_i` at `x_i`, and `Θ` that from the lines of `c_0` to those of `c_m` at `y`;
then `2π μ = ∑_j Δϑ_j + 2 (Θ - ∑_i Θ_i)`, with `Δϑ_j` the counterclockwise increase of `ϑ_j`.

See more: hedden-ni-khovanov-module-detection p.13 ; ozsvath-szabo-branched-double-covers p.21
Convention: the index for fixed vertices, so `m - 2` less than the expected dimension if the vertices may move and `m ≥ 2` (p. 21 of the second source names that dimension the index); it makes a convex polygon in the plane with `m + 1` sides have index `2 - m`; a relation, as for disks. -/
def HasPolygonIndex {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (q : (Fin d → S) → X) (P : PolygonVertices m) (c : Fin (m + 1) → Fin d → Set S)
    (x : Fin m → X) (y : X) (u : C(Metric.closedBall (0 : ℂ) 1, X)) (μ : ℤ) : Prop :=
  ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (ϑ : Fin (m + 1) → ℝ → ℝ) (Θ : Fin m → ℝ) (Θy : ℝ),
    IsTrivialization u Ψ ∧
    (∀ j, IsBoundaryAngle q (c j) u Ψ (P.angle j.succ) (P.angle j.castSucc) (ϑ j)) ∧
    (∀ i, IsCornerAngle q (c i.castSucc) (c i.succ) (x i) (Θ i)) ∧
    IsCornerAngle q (c 0) (c (Fin.last m)) y Θy ∧
    2 * Real.pi * μ =
      ∑ j, (ϑ j (P.angle j.castSucc) - ϑ j (P.angle j.succ)) + 2 * (Θy - ∑ i, Θ i)

section Classes

variable [RiemannSurface S] [Nonempty S] {P : PolygonVertices m}

/-- The integer `n` is the *multiplicity* `n_p(φ)` of the class `φ` of Whitney polygons in
`Sym^d(S)` at the point `p` of the surface, its intersection number with `{p} × Sym^{d-1}(S)`: some
representative of the class is transverse to this divisor, meets it only over the open disk, and
has intersection number `n` with it.

See more: ozsvath-szabo-branched-double-covers p.21
Convention: a relation between a class and an integer; for a point off all the curves the number does not depend on the representative, which is not part of the definition. -/
def IsPolygonMultiplicity {T : Fin (m + 1) → Set (SymmetricProductSpace S d)}
    {x : Fin m → SymmetricProductSpace S d} {y : SymmetricProductSpace S d} (p : S)
    (φ : PolygonClass P T x y) (n : ℤ) : Prop :=
  ∃ (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (h : IsWhitneyPolygon P T x y u),
    Quot.mk _ ⟨u, h⟩ = φ ∧ HasMultiplicity SymmetricProductSpace.mk p u n

/-- The integer `μ` is the *Maslov index* `μ(φ)` of the class `φ` of Whitney polygons in `Sym^d(S)`
between the tori of the families `c_0, …, c_m` of curves: it is the Maslov index
(`Published2.HasPolygonIndex`) of some representative of the class.

See more: hedden-ni-khovanov-module-detection p.13 ; ozsvath-szabo-branched-double-covers p.21
Convention: for fixed vertices, as in the first source, where the polygons counted by the higher products have index `2 - m`; a relation, as for disks and triangles. -/
def IsPolygonIndex (c : Fin (m + 1) → Fin d → Set S) {x : Fin m → SymmetricProductSpace S d}
    {y : SymmetricProductSpace S d} (φ : PolygonClass P (fun j => torus (c j)) x y) (μ : ℤ) :
    Prop :=
  ∃ (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (h : IsWhitneyPolygon P (fun j => torus (c j)) x y u),
    Quot.mk _ ⟨u, h⟩ = φ ∧ HasPolygonIndex SymmetricProductSpace.mk P c x y u μ

end Classes

end Published2
