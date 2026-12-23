import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.TQFT.Frobenius.Induced

/-!
# Standard Morse functions and level products on surface bordisms

The vocabulary in which bordisms of one-manifolds are cut into elementary pieces without flows:
Morse functions that are the collar coordinate near both ends and a signed sum of squares near
each critical point, and products of a range of regular levels with a fixed one-manifold.

Throughout, a frame of a positive tangent vector of a level followed by one along which the
function increases is positive: in the incoming collar the function is `t`, in the outgoing one
it is `1 - t`, and the outgoing collar reverses orientation.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

variable {X Y : ClosedOrientedManifold 1}

/-- The plane `ℝ × ℝ` with the orientation in which the first axis followed by the second is
positive. -/
def planeOrientation : ManifoldOrientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ) :=
  ManifoldOrientation.real.prod ManifoldOrientation.real

/-- An adapted Morse function in standard position: the collar coordinate near the incoming end,
one minus it near the outgoing end, and near each critical point, in positively oriented
coordinates centred there, its value plus a signed sum of squares. -/
structure IsStandardMorse (W : Bordism X Y) (f : W.carrier → ℝ) : Prop where
  /-- The function is an adapted Morse function. -/
  adapted : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary
  /-- Near the incoming end it is the collar coordinate. -/
  eq_inCollar (x : X.carrier) :
    (fun p ↦ f (W.inCollar p)) =ᶠ[𝓝 (x, 0)] fun p ↦ Manifold.halfLineCoord p.2
  /-- Near the outgoing end it is one minus the collar coordinate. -/
  eq_outCollar (y : Y.carrier) :
    (fun p ↦ f (W.outCollar p)) =ᶠ[𝓝 (y, 0)] fun p ↦ 1 - Manifold.halfLineCoord p.2
  /-- Near a critical point it is a signed sum of squares in positive coordinates. -/
  quadratic {z : W.carrier} (hz : IsCriticalPoint (collarModel 1) f z) :
    ∃ (r : ℝ) (φ : ℝ × ℝ → W.carrier) (σ τ : ℝ), 0 < r ∧ (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      φ (0, 0) = z ∧ InjOn φ (Metric.ball 0 r) ∧
      IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ φ (Metric.ball 0 r) ∧
      (∀ q ∈ Metric.ball (0 : ℝ × ℝ) r, PreservesOrientation
        (differential (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) φ q).toLinearMap
        (planeOrientation.orient q) (W.orientation.orient (φ q))) ∧
      ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r, f (φ q) = f z + σ * q.1 ^ 2 + τ * q.2 ^ 2

/-- A product structure on the levels between `a` and `b`: a map `L × ℝ → W` which over `(a, b)`
is an orientation preserving local diffeomorphism and a bijection onto the points with values in
`(a, b)`, the second coordinate being the value. -/
structure LevelProduct (W : Bordism X Y) (f : W.carrier → ℝ) (L : ClosedOrientedManifold 1)
    (a b : ℝ) where
  /-- The map. -/
  toFun : L.carrier × ℝ → W.carrier
  /-- The second coordinate is the value. -/
  apply_toFun : ∀ p ∈ (univ : Set L.carrier) ×ˢ Ioo a b, f (toFun p) = p.2
  /-- Over the interval it is a bijection onto the points with values there. -/
  bijOn : BijOn toFun ((univ : Set L.carrier) ×ˢ Ioo a b) (f ⁻¹' Ioo a b)
  /-- Over the interval it is a local diffeomorphism. -/
  isLocalDiffeomorphOn :
    IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ toFun
      ((univ : Set L.carrier) ×ˢ Ioo a b)
  /-- Over the interval it preserves orientation, the level first. -/
  preservesOrientation : ∀ p ∈ (univ : Set L.carrier) ×ˢ Ioo a b, PreservesOrientation
    (differential ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) toFun p).toLinearMap
    ((L.orientation.prod ManifoldOrientation.real).orient p) (W.orientation.orient (toFun p))

/-- The tensor powers of the circle in the category of bordisms, a new circle joining on the
right. -/
@[reducible]
def circlePower : ℕ → Bord 1
  | 0 => ⟨ClosedOrientedManifold.empty 1⟩
  | n + 1 => ⟨(circlePower n).manifold.disjointUnion circle⟩

end Canon.TQFT
