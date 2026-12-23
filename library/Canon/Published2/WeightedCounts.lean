/-
Counts of holomorphic disks and triangles with the powers of variables that record how often
they pass the basepoints.
-/
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.TriangleMap

/-!
# Weighted counts of disks and triangles

In the complex over `F₂[U_1, …, U_k]` of a diagram with basepoints `w_1, …, w_k` a holomorphic disk
or triangle contributes with the monomial `U_1^{n_1} ⋯ U_k^{n_k}`, where `n_i` is its multiplicity
at `w_i`.  Here the `U_i` are any elements of a commutative algebra over the field with two
elements: variables give the complex over polynomials, and zeros give the hat complex.

## Main definitions

* `Published2.WeightedCounts.discWeight`, `Published2.WeightedCounts.discCount`: the weight of a
  class of Whitney disks, and the coefficients of the differential.
* `Published2.WeightedCounts.IsTriangleExponent`, `Published2.WeightedCounts.triangleWeight`: the
  exponents and the weight of a class of Whitney triangles.
* `Published2.WeightedCounts.triangleCount`, `Published2.WeightedCounts.triangleMap`: the weighted
  count of rigid triangles and the map of two complexes to a third.
-/

open scoped Manifold ContDiff TensorProduct
open HeegaardFloer FloerAnalysis

noncomputable section

namespace Published2.WeightedCounts

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} {R : Type*} [CommSemiring R]

section Disks

variable (a b : Fin d → Set S) (w : Fin k → S) (U : Fin k → R)

open Classical in
/-- The *weight* `U_1^{n_1} ⋯ U_k^{n_k}` of a class `φ` of Whitney disks between the tori of `a`
and `b`, where `n_i` is the multiplicity of `φ` at the basepoint `w_i`.

See more: manolescu-ozsvath-sarkar-combinatorial p.7
Convention: `U_i` any elements of a commutative ring, on p.7 the variables of a polynomial ring; a class that has at some basepoint no multiplicity, two of them or a negative one has weight zero, as it gives no term of the differential. -/
def discWeight {x y : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x y) : R :=
  if h : ∃ n : Fin k → ℕ, ∀ i m, IsClassMultiplicity a b (w i) φ m ↔ m = n i then
    ∏ i, U i ^ h.choose i
  else 0

/-- The *weighted count of holomorphic disks* from `x` to `y`: the sum, over the classes `φ` of
Whitney disks of Maslov index one, of `#(M_J(φ) / ℝ) · U_1^{n_1} ⋯ U_k^{n_k}`, the number of
holomorphic disks in the class up to translation, modulo two, times the weight of the class.  It is
the coefficient of `y` in the differential of `x`.

See more: manolescu-ozsvath-sarkar-combinatorial p.7
Convention: `U_i` any elements of a commutative algebra over the field with two elements, on p.7 the variables of a polynomial ring; an infinite moduli space counts as zero, and so does a sum with infinitely many terms that are not zero, which admissible diagrams and generic paths exclude. -/
def discCount [Algebra (ZMod 2) R]
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : SymmetricProductSpace S d) : R :=
  ∑ᶠ (φ : WhitneyClass (torus a) (torus b) x y) (_ : ∀ μ, IsMaslovIndex a b φ μ ↔ μ = 1),
    ((unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).ncard : ZMod 2) •
      discWeight a b w U φ

end Disks

section Triangles

/-- The vector `n` of natural numbers is the *exponent* of the class `ψ` of Whitney triangles at
the basepoints `w`: its entry `n i` is the multiplicity of `ψ` at `w i`, and the only one.

See more: ozsvath-szabo-holomorphic-disks p.61 ; ozsvath-szabo-holomorphic-disks p.68
Convention: for `k` basepoints, where the source has one; classes with a negative multiplicity at a basepoint, which contain no holomorphic triangle, have no exponent. -/
def IsTriangleExponent {Tα Tβ Tγ : Set (SymmetricProductSpace S d)}
    {x y v : SymmetricProductSpace S d} (w : Fin k → S) (ψ : TriangleClass Tα Tβ Tγ x y v)
    (n : Fin k →₀ ℕ) : Prop :=
  ∀ i m, IsTriangleMultiplicity (w i) ψ m ↔ m = n i

open Classical in
/-- The *weight* `U_1^{n_1} ⋯ U_k^{n_k}` of a class `ψ` of Whitney triangles, where `n_i` is the
multiplicity of `ψ` at the basepoint `w_i`.

See more: ozsvath-szabo-holomorphic-disks p.68 ; manolescu-ozsvath-sarkar-combinatorial p.7
Convention: `U_i` any elements of a commutative ring; on p.68 there is one basepoint, and multiplication by `U` lowers the number `i` of a generator `[x, i]` by one; a class without exponent has weight zero. -/
def triangleWeight {Tα Tβ Tγ : Set (SymmetricProductSpace S d)} {x y v : SymmetricProductSpace S d}
    (w : Fin k → S) (U : Fin k → R) (ψ : TriangleClass Tα Tβ Tγ x y v) : R :=
  if h : ∃ n, IsTriangleExponent w ψ n then ∏ i, U i ^ h.choose i else 0

variable [Algebra (ZMod 2) R] (a b c : Fin d → Set S) (w : Fin k → S) (U : Fin k → R)
  (J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The *weighted count of rigid triangles* connecting `x`, `y` and `v`: the sum, over the classes
`ψ` of Whitney triangles of Maslov index zero, of `#M_J(ψ) · U_1^{n_1} ⋯ U_k^{n_k}`, the number of
holomorphic triangles in the class modulo two times the weight of the class.

See more: ozsvath-szabo-holomorphic-disks p.68 ; manolescu-ozsvath-khovanov-knot-floer p.12
Convention: `U_i` any elements of a commutative algebra over the field with two elements; mod 2 and over all `Spin^c` structures at once; an infinite moduli space or a sum with infinitely many terms that are not zero counts as zero, which admissible diagrams and generic families exclude. -/
def triangleCount (x y v : SymmetricProductSpace S d) : R :=
  ∑ᶠ (ψ : TriangleClass (torus a) (torus b) (torus c) x y v)
    (_ : ∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0),
    ((triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).ncard : ZMod 2) • triangleWeight w U ψ

/-- The *triangle map* with the powers of the `U_i`: it sends the tensor product of a point `x` of
`T_a ∩ T_b` and a point `y` of `T_b ∩ T_c` to the sum, over the points `v` of `T_a ∩ T_c`, of the
weighted count of the rigid triangles connecting `x`, `y`, `v`, times `v`.

See more: ozsvath-szabo-holomorphic-disks p.68 ; manolescu-ozsvath-khovanov-knot-floer p.12
Convention: coefficients in any commutative algebra over the field with two elements: the polynomial ring with `U_i` its variables for the minus complexes, `U_i = 0` for the hat complexes; all `Spin^c` structures at once; the complexes are the free modules on the generators. -/
def triangleMap :
    (↥(torus a ∩ torus b) →₀ R) ⊗[R] (↥(torus b ∩ torus c) →₀ R) →ₗ[R]
      (↥(torus a ∩ torus c) →₀ R) :=
  (Finsupp.linearCombination R fun p : ↥(torus a ∩ torus b) × ↥(torus b ∩ torus c) =>
      ∑ᶠ v : ↥(torus a ∩ torus c), Finsupp.single v (triangleCount a b c w U J p.1 p.2 v)).comp
    (finsuppTensorFinsupp' R _ _).toLinearMap

end Triangles

end Published2.WeightedCounts
