import Canon.AlgebraicGeometry.AffineGrassmannian.LoopRotation

namespace RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.LoopRotation

/-- The `ℤ`-point `(τ₁, τ₂) = (2, 3)` of `X = 𝔸²` over the point `6 ∈ 𝔸¹`: the family
`X_S = X ×_{𝔸¹} S` at `S = 𝔸¹`, `π = id` (drinfeld-gaitsgory-braden, §2.1.4, eq. (2.4)). -/
def hyperbolaPoint : _root_.AlgebraicGeometry.HyperbolaFamily ℤ (id : ℤ → ℤ) where
  τ₁ := 2
  τ₂ := 3
  s := 6
  eq := rfl

/-- The point lies off the zero fibre: `π(s) = 6 ≠ 0`. -/
theorem hyperbolaPoint_s_ne_zero : hyperbolaPoint.s ≠ 0 := by decide

/-- `-1 ∈ 𝔾_m(ℤ)` moves `hyperbolaPoint` to `(-2, -3)`: the action on it is non-trivial. -/
theorem neg_one_smul_hyperbolaPoint : (-1 : ℤˣ) • hyperbolaPoint ≠ hyperbolaPoint := by
  intro h
  have h1 := congrArg _root_.AlgebraicGeometry.HyperbolaFamily.τ₁ h
  change ((-1 : ℤˣ) : ℤ) * 2 = 2 at h1
  norm_num at h1

end RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.LoopRotation

