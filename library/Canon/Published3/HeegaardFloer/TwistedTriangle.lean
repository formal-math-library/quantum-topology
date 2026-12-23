/-
Counts of holomorphic triangles with twisted coefficients and the maps that they give.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.FloerAnalysis.Triangle

/-!
# Triangle maps with twisted coefficients

Let `(α, β, γ, z)` be a pointed Heegaard triple and `w` a second point off the circles.  A
holomorphic triangle is weighted with a power of `t`, whose exponent is the difference of its
multiplicities at `w` and at `z`.  When the two points lie on either side of one circle this is the
multiplicity with which the boundary of the triangle passes the circle between them.  The weighted
counts give maps between Floer complexes whose coefficients are twisted in the same way.

## Main definitions

* `Published3.twistedTriangleCount t a b c z w J x y v n`: the weighted count of the rigid triangles
  with corners `x`, `y`, `v`.
* `Published3.twistedTriangleMap t a b c z w J θ L`: the map `F(· ⊗ θ)`.
-/

open scoped Manifold

noncomputable section

namespace Published3

open FloerAnalysis HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {R : Type*} [CommRing R] [Algebra (ZMod 2) R]

/-- The **count of holomorphic triangles with twisted coefficients**: the sum of
`#M(ψ) * t ^ (n_w(ψ) - n_z(ψ))` over the homotopy classes `ψ` of Whitney triangles connecting `x`,
`y` and `v` that have Maslov index zero and multiplicity `n` at the basepoint `z`.  For fixed `y`
these numbers are the matrix, from the generators `x` to the generators `v`, of the map that counts
triangles with the corner `y`.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.31 ; ozsvath-szabo-knot-floer-rational-surgeries p.44 ; ozsvath-szabo-knot-floer-integer-surgeries p.21
Convention: triangles are counted modulo 2, the coefficients of p.44, p.31 has signs; `t` is any unit of an algebra over `ZMod 2`, in the sources `T` in the group ring of `ℤ/m`; `m_p(ψ)` is `n_w(ψ) - n_z(ψ)`, as p.31 has it for discs; infinitely many triangles in a class, or classes with triangles, give zero. -/
def twistedTriangleCount (t : Rˣ) (a b c : Fin d → Set S) (z w : S)
    (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y v : SymmetricProductSpace S d) (n : ℤ) : R :=
  ∑ᶠ p ∈ {p : TriangleClass (torus a) (torus b) (torus c) x y v × ℤ |
      (∀ μ, IsTriangleIndex a b c p.1 μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity z p.1 m ↔ m = n) ∧
      ∀ m, IsTriangleMultiplicity w p.1 m ↔ m = n + p.2},
    ((triangleModuli 𝓘(ℝ, Fin d → ℂ) J p.1).ncard : ZMod 2) • ((t ^ p.2 : Rˣ) : R)

/-- The **triangle map with twisted coefficients** `F(· ⊗ θ)` for an element `θ` of the complex of
the pair `(b, c)`, in the intended use a cycle: it sends `[x, i]` to the sum of
`e * #M(ψ) * t ^ (n_w(ψ) - n_z(ψ)) • [v, i + k - n_z(ψ)]` over the terms `e • [y, k]` of `θ`, the
generators `v` of the pair `(a, c)` and the classes `ψ` of Whitney triangles connecting `x`, `y` and
`v` that have Maslov index zero.  The levels, here `i` and `i + k - n_z(ψ)`, are those in `L`.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.31 ; ozsvath-szabo-knot-floer-rational-surgeries p.44 ; ozsvath-szabo-knot-floer-integer-surgeries p.21
Convention: triangles are counted modulo 2, the coefficients of p.44, p.31 has signs; `t` is any unit of an algebra over `ZMod 2`, in the sources `T` in the group ring of `ℤ/m`, to which the untwisted coefficients of `(a, b)` are extended; there `θ` is a generator and `L` the levels from zero up. -/
def twistedTriangleMap (t : Rˣ) (a b c : Fin d → Set S) (z w : S)
    (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (θ : ↥(torus b ∩ torus c) × ↥(Set.Iic (0 : ℤ)) →₀ R) (L : Set ℤ) :
    (↥(torus a ∩ torus b) × L →₀ R) →ₗ[R] (↥(torus a ∩ torus c) × L →₀ R) :=
  levelMap (fun x v n => θ.sum fun q e =>
    e * twistedTriangleCount t a b c z w J x.1 q.1.1 v.1 (n + (q.2 : ℤ))) L

end Published3

end
