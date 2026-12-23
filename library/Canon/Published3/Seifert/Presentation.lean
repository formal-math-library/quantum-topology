/-
Oriented 3-manifolds put together from a circle bundle over a sphere with holes and solid tori.
-/
import Canon.Manifold.Orientation.LocalSign
import Canon.Manifold3.SeifertManifold

/-!
# Presentations of Seifert manifolds over the sphere

The Seifert manifold `M(0, 0; α₁/β₁, …, α_k/β_k)` is made from the product of the circle and a
sphere with `k` holes by gluing a solid torus to each boundary torus.  A presentation of an oriented
3-manifold keeps the pieces and the integer matrices of the gluing maps.

## Main definitions

* `Published3.SeifertPresentation o α β`: a decomposition of the oriented 3-manifold `(M, o)` into a
  circle bundle and solid tori with the slopes `α_i/β_i`.
-/

open scoped Manifold

namespace Published3

open Manifold3

/-- A **presentation of an oriented 3-manifold as a Seifert manifold over the sphere**, with the
slopes `α_i/β_i`.  The manifold `M`, oriented by `o`, is the union of two kinds of pieces, which
meet in tori only: the product of a sphere with `n + 2` holes, the annulus with `n` holes, and the
circle, whose circles are the fibres; and a solid torus `D² × S¹` for each of the boundary tori.
The boundary of the `i`-th solid torus is glued by a linear map: with `u` along the boundary circle
of the base and `t` along the fibre, its meridian runs `β_i` times along `u` and `α_i` times along
`t`, and its longitude runs `b_i` times along `u` and `a_i` times along `t`, where
`α_i b_i - β_i a_i = 1`.  The inclusion of the circle bundle preserves orientation, the base being
oriented as a subset of the plane and the bundle as base times fibre.  By the sign of the
determinant so do the inclusions of the solid tori.

For `n = 1` the base is a pair of pants and there are three solid tori.  If `β_i` is not `0`, then
the core of the `i`-th solid torus is a fibre of multiplicity `|β_i|`.

See more: clay-rolfsen-ordered-groups p.74 ; budney-jsj-knot-complements p.8
See more: ozsvath-szabo-knot-floer-rational-surgeries p.52
Convention: closed manifolds over the sphere only, with at least two solid tori; α_i counts fibres and β_i sections, as in the notation M(0, 0; α₁/β₁, …), and β_i = 0 is allowed; the integers a_i, b_i, the choice of a longitude, are part of the data. -/
structure SeifertPresentation {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) {n : ℕ} (α β : Fin (n + 2) → ℤ) where
  /-- The inclusion of the circle bundle over the sphere with holes. -/
  bundle : holedAnnulus n × Circle → M
  /-- The inclusions of the solid tori. -/
  tube : Fin (n + 2) → Metric.closedBall (0 : ℂ) 1 × Circle → M
  /-- The number of times that a longitude runs along the fibre. -/
  a : Fin (n + 2) → ℤ
  /-- The number of times that a longitude runs along the boundary circle of the base. -/
  b : Fin (n + 2) → ℤ
  det_eq_one : ∀ i, α i * b i - β i * a i = 1
  isDehnFillingGluing : IsDehnFillingGluing bundle tube (boundaryTorus n)
    fun i u => (boundaryCircle n i (u ^ β i), u ^ α i)
  tube_boundary : ∀ (i : Fin (n + 2)) (u w : Circle),
    tube i (⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, w) =
      bundle (boundaryCircle n i (u ^ β i * w ^ b i), u ^ α i * w ^ a i)
  isPositive : ∃ f : EuclideanSpace ℝ (Fin 3) → M,
    (∀ y h, f y = bundle (⟨⟨y 0, y 1⟩, h⟩, Circle.exp (y 2))) ∧
      ∀ y, ⟨y 0, y 1⟩ ∈ interior (holedAnnulus n) → o.HasLocalSign f y 1

end Published3
