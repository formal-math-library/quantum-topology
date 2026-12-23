/-
Rigid holomorphic polygons and their counts with the powers of variables that record how often they
pass the basepoints.
-/
import Canon.Published2.WhitneyPolygon.Index
import Canon.Published2.WhitneyPolygon.Moduli

/-!
# Weighted counts of holomorphic polygons

Let `c_0, …, c_m` be families of `d` curves on a Riemann surface `S` with basepoints `w_1, …, w_k`.
The maps between the complexes over `F₂[U_1, …, U_k]` of pairs of these families count the
holomorphic polygons whose moduli space has the expected dimension zero.  Such a polygon contributes
with the monomial `U_1^{n_1} ⋯ U_k^{n_k}`, where `n_i` is its multiplicity at `w_i`.

## Main definitions

* `Published2.PolygonCounts.IsExponent w φ n`: the numbers `n` are the multiplicities of the class
  `φ` of Whitney polygons at the basepoints.
* `Published2.PolygonCounts.weight w U φ`: the weight `U_1^{n_1} ⋯ U_k^{n_k}` of the class.
* `Published2.PolygonCounts.rigidPolygons P c J x y`: the rigid holomorphic polygons that connect
  the points `x_1, …, x_m` and `y`.
* `Published2.PolygonCounts.count P c w U J x y`: their weighted count.
-/

open HeegaardFloer Metric

open scoped Manifold

noncomputable section

namespace Published2.PolygonCounts

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k m : ℕ} {R : Type*} [CommSemiring R]

section Weights

variable {P : PolygonVertices m} {T : Fin (m + 1) → Set (SymmetricProductSpace S d)}
  {x : Fin m → SymmetricProductSpace S d} {y : SymmetricProductSpace S d}

/-- The vector `n` of natural numbers is the *exponent* of the class `φ` of Whitney polygons at the
basepoints `w`: its entry `n i` is the multiplicity of `φ` at `w i`, and the only one.

See more: ozsvath-szabo-branched-double-covers p.21 ; ozsvath-szabo-holomorphic-disks p.68
Convention: for `k` basepoints, where the sources have one; classes with a negative multiplicity at a basepoint, which contain no holomorphic polygon, have no exponent. -/
def IsExponent (w : Fin k → S) (φ : PolygonClass P T x y) (n : Fin k →₀ ℕ) : Prop :=
  ∀ i μ, IsPolygonMultiplicity (w i) φ μ ↔ μ = n i

open Classical in
/-- The *weight* `U_1^{n_1} ⋯ U_k^{n_k}` of a class `φ` of Whitney polygons, where `n_i` is the
multiplicity of `φ` at the basepoint `w_i`.

See more: ozsvath-szabo-holomorphic-disks p.68 ; manolescu-ozsvath-sarkar-combinatorial p.7
Convention: for polygons with any number of sides, where the sources have triangles and disks; `U_i` any elements of a commutative ring, so that zeros select the classes that avoid the basepoints; a class without exponent has weight zero. -/
def weight (w : Fin k → S) (U : Fin k → R) (φ : PolygonClass P T x y) : R :=
  if h : ∃ n, IsExponent w φ n then ∏ i, U i ^ h.choose i else 0

end Weights

variable (P : PolygonVertices m) (c : Fin (m + 1) → Fin d → Set S)

/-- The set of the *rigid holomorphic polygons* for the families `c_0, …, c_m` of curves that
connect the points `x_1, …, x_m` and `y`.  Its members are the points of the moduli spaces `M_J(φ)`
of the classes `φ` of Maslov index `2 - m`, for which the expected dimension of the moduli space is
zero.  Rigid triangles have index zero, and rigid rectangles have index minus one.

See more: ozsvath-szabo-branched-double-covers p.21 ; ozsvath-szabo-knot-floer-integer-surgeries p.23
Convention: the index is that for fixed vertices, so the dimension, which is the index of the first source, is `m - 2` more; for `m ≥ 2`, as there, since the translations of a disk are not divided out; a member is a class, a position of the vertices and a map. -/
def rigidPolygons
    (J : PolygonVertices m → ℂ → ∀ p : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    (x : Fin m → SymmetricProductSpace S d) (y : SymmetricProductSpace S d) :
    Set (PolygonClass P (fun j => torus (c j)) x y ×
      PolygonVertices m × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :=
  {q | (∀ μ, IsPolygonIndex c q.1 μ ↔ μ = 2 - m) ∧ q.2 ∈ polygonModuli 𝓘(ℝ, Fin d → ℂ) J q.1}

/-- The *weighted count of rigid polygons* that connect the points `x_1, …, x_m` and `y`: the sum,
over the classes `φ` of Whitney polygons, of `#M_J(φ) · U_1^{n_1} ⋯ U_k^{n_k}`, the number modulo
two of the rigid holomorphic polygons in the class times the weight of the class.  It is the
coefficient of `y` in the value of the polygon map at `x_1 ⊗ ⋯ ⊗ x_m`.

See more: ozsvath-szabo-branched-double-covers p.21 ; ozsvath-szabo-holomorphic-disks p.68
Convention: the `U_i` are any elements of a commutative algebra over the field with two elements; zeros give the first source's count of polygons that avoid the basepoints; infinite moduli spaces and sums with infinitely many nonzero terms, which admissible generic data exclude, count as zero. -/
def count [Algebra (ZMod 2) R] (w : Fin k → S) (U : Fin k → R)
    (J : PolygonVertices m → ℂ → ∀ p : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    (x : Fin m → SymmetricProductSpace S d) (y : SymmetricProductSpace S d) : R :=
  ∑ᶠ φ, ({q | (φ, q) ∈ rigidPolygons P c J x y}.ncard : ZMod 2) • weight w U φ

end Published2.PolygonCounts
