import Canon.Geometry.Manifold.FlatConnection.TwistFlowQuantization


noncomputable section

open Set
open scoped Manifold ContDiff Real Quaternion

local notation "E²" => EuclideanSpace ℝ (Fin 2)

local notation "rotℍ " q => (ContinuousLinearMap.mul ℝ ℍ[ℝ] q ∘L
  ContinuousLinearMap.flip (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (star q))

namespace Complex

def upperRootsOfNegOne (n : ℕ) : Set ℂ :=
  {ζ | ζ ^ (2 * n + 1) = -1 ∧ ζ ≠ -1 ∧ 0 < ζ.im}

end Complex

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E² S] [IsManifold (𝓡 2) ∞ S]

namespace TwistingAlgebra

structure Trace {H : Type*} [AddCommGroup H] {A : Type*} [AddCommGroup A] [Module ℂ A]
    (gen : H → A) where
  toLinearMap : A →ₗ[ℂ] ℂ
  apply_gen : ∀ γ, toLinearMap (gen γ) =
    Set.indicator ((zsmulAddGroupHom (α := H) 2).range : Set H) 1 γ

end TwistingAlgebra

namespace FlatConnection

structure CurveCollar (o : HQFT.ManifoldOrientation (𝓡 2) S) where
  toFun : Circle × ℝ → S
  contMDiff : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ toFun
  injOn : InjOn toFun (univ ×ˢ Icc 0 1)
  positive : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
    let dt := (show ℝ →L[ℝ] E² from
      mfderiv 𝓘(ℝ) (𝓡 2) (fun u : ℝ => toFun (t * Circle.exp u, s)) 0) 1
    let ds := (show ℝ →L[ℝ] E² from mfderiv 𝓘(ℝ) (𝓡 2) (fun r : ℝ => toFun (t, s + r)) 0) 1
    0 < ((o.sign (toFun (t, s)) : ℤ) : ℝ) * (dt 0 * ds 1 - dt 1 * ds 0)

structure BumpProfile where
  toFun : ℝ → ℝ
  contDiff : ContDiff ℝ ∞ toFun
  support_subset : Function.support toFun ⊆ Icc 0 1
  integral_eq_one : ∫ x, toFun x = 1

variable {o : HQFT.ManifoldOrientation (𝓡 2) S}

open Classical in
def curveGauge (Φ : CurveCollar o) (ϕ : BumpProfile) (x : S) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  if h : ∃ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, Φ.toFun p = x then
    let u := ∫ r in (0 : ℝ)..(Classical.choose h).2, ϕ.toFun r
    rotℍ ((Complex.exp (π * u * Complex.I) : ℂ) : ℍ[ℝ])
  else ContinuousLinearMap.id ℝ ℍ[ℝ]

end FlatConnection
