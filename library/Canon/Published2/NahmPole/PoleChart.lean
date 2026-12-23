/-
Boundary charts in which fields have a Nahm pole.
-/
import Canon.Gauge.NahmPole

/-!
# Charts at a Nahm pole

Let `(A, Φ)` be fields on an oriented Riemannian four-manifold with boundary, a connection and a
one-form with values in the adjoint bundle on its interior.  The Nahm pole boundary condition
(`KapustinWitten.IsNahmPole`) is a condition near each boundary point, in a chart, a gauge and a
coframe suited to it.  This file names the charts in which it holds.

## Main definition

* `Published2.NahmPole.IsPoleChart g o t F ε φ`: the chart `φ` carries a gauge and a coframe in
  which the fields satisfy the boundary condition with exponent `ε`.
-/

namespace Published2.NahmPole

open Set Filter KapustinWitten
open scoped Manifold ContDiff Bundle Matrix Topology

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- The chart `φ` of the four-manifold with boundary is a **pole chart** of exponent `ε` for the
fields `(A, Φ)` and the images `t₁, t₂, t₃` of a standard basis of `su(2)`: it is an oriented
product chart, and in some smooth gauge and some oriented orthonormal coframe `e` of the boundary
the fields satisfy in it the Nahm pole boundary condition with exponent `ε`.  That is,
`A = O(y^{ε-1})` and `Φ = y⁻¹ ∑ tₐ eᵃ + O(y^{ε-1})`, and the parts in the centraliser of
`t₁, t₂, t₃` of the tangential components of `A` and of the normal component of `Φ` tend to zero at
the boundary.

See more: mazzeo-witten-nahm-pole-boundary p.4
See more: mazzeo-witten-nahm-pole-boundary p.18
Convention: all as in `KapustinWitten.IsNahmPole`, which asks for such a chart around each boundary point, with one exponent `ε > 0` for all; the relations of `t₁, t₂, t₃` and the lower bound for `ε` are conditions on `t` and `ε`, and stand there. -/
def IsPoleChart (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (t : Fin 3 → 𝔸) (F : Fields P) (ε : ℝ)
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) : Prop :=
  IsOrientedChart o φ ∧ IsProductChart g φ ∧
    ∃ (i : P.ι) (u v : Coord → 𝔸) (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (C : ℝ),
      φ.source ⊆ P.baseSet i ∧
      -- the gauge `u`, with inverse `v`
      (ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ) ∧
        ∀ z ∈ domain φ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1) ∧
      -- the coframe
      ((∀ a b, ContDiffOn ℝ ∞ (fun x => e x a b) (Fin.init '' domain φ)) ∧
        ∀ z ∈ domain φ, 0 < (e (Fin.init z)).det ∧ (e (Fin.init z))ᵀ * e (Fin.init z) =
          (gram g φ z).submatrix Fin.castSucc Fin.castSucc) ∧
      -- the pole
      (∀ z ∈ domain φ, 0 < z 3 → ∀ μ : Fin 4,
        ‖v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1)‖ ≤
          C * z 3 ^ (ε - 1) ∧
        ‖v z * F.higgsIn φ i z μ * u z -
            (z 3)⁻¹ • (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • t a) 0 : Fin 4 → 𝔸) μ‖ ≤
          C * z 3 ^ (ε - 1)) ∧
      -- the parts in the centraliser of the triple
      ∀ ℓ : 𝔸 →L[ℝ] ℝ,
        (∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0) →
        ∀ z₀ ∈ domain φ, z₀ 3 = 0 →
          (∀ a : Fin 3, Tendsto (fun z => ℓ (v z * F.connectionIn φ i z a.castSucc * u z +
              v z * fderiv ℝ u z (Pi.single a.castSucc 1)))
            (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)) ∧
          Tendsto (fun z => ℓ (v z * F.higgsIn φ i z 3 * u z))
            (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)

end Published2.NahmPole
