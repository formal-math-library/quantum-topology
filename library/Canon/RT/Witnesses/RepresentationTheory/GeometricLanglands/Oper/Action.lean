import Canon.RepresentationTheory.GeometricLanglands.Oper.Action
import Canon.RepresentationTheory.GeometricLanglands.Oper.Action.Sanity
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Data.ZMod.Basic

noncomputable section

open scoped LaurentSeries PowerSeries Polynomial

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.Action

open AlgebraicGeometry AlgebraicGeometry.CoordinateLoopAction

/-- `μ₂`, written multiplicatively. -/
abbrev Mu2 : Type := Multiplicative (ZMod 2)

/-- `M^(ℚ)` over the affine-line chart `ℚ[x]` for `G = 𝔾_m`: the trivial torsor
`X^(ℚ) × 𝔾_m(ℚ((t)))`, with `Aut O(ℚ) ⋉ 𝔾_m(ℚ((t)))` acting by
`(g, φ)·(α, h) = (φ ∘ α, g·φ(h))`. -/
def gmLineLoopAction : CoordinateLoopAction ℚ ℚ[X] (LaurentPolynomial ℚ) ℚ :=
  trivialTorsor ℚ ℚ[X] (LaurentPolynomial ℚ) ℚ

/-- Every formal coordinate on the affine line lies under a point of `gmLineLoopAction`. -/
theorem gmLineLoopAction_coord_surjective : Function.Surjective gmLineLoopAction.coord :=
  trivialTorsor_coord_surjective

/-- The projection `Aut O(ℚ) × μ₂ → Aut O(ℚ)`, with kernel `μ₂`. -/
def mu2Proj : LaurentSeries.coordAut ℚ × Mu2 →* LaurentSeries.coordAut ℚ :=
  MonoidHom.fst _ _

/-- The action of `Aut O(ℚ) × μ₂` on the trivial 2-sheeted cover `X^(ℚ) × μ₂ → X^(ℚ)` on the
affine-line chart, with `(φ, ε)·(α, δ) = (φ ∘ α, εδ)`. -/
instance mu2Cover :
    MulAction (LaurentSeries.coordAut ℚ × Mu2) (formalCoordinates ℚ ℚ[X] ℚ × Mu2) where
  smul := fun σ x => (coordAutSMul ℚ ℚ[X] ℚ σ.1 x.1, σ.2 * x.2)
  one_smul := fun x => Prod.ext (coordAutSMul_one x.1) (one_mul x.2)
  mul_smul := fun σ τ x => Prod.ext (coordAutSMul_mul σ.1 τ.1 x.1) (mul_assoc _ _ _)

/-- The projection of the trivial cover to `X^(ℚ)` is equivariant through `mu2Proj`. -/
theorem mu2Cover_proj_smul (σ : LaurentSeries.coordAut ℚ × Mu2)
    (x : formalCoordinates ℚ ℚ[X] ℚ × Mu2) (b : ℚ[X]) :
    HahnSeries.ofPowerSeries ℤ ℚ ((σ • x).1.1 b) =
      (mu2Proj σ : ℚ⸨X⸩ ≃ₐ[ℚ] ℚ⸨X⸩) (HahnSeries.ofPowerSeries ℤ ℚ (x.1.1 b)) :=
  ofPowerSeries_coordAutSMul σ.1 x.1 b

/-- The fibres of the trivial cover are the orbits of `μ₂ = ker π`. -/
theorem mu2Cover_proj_eq_iff (x y : formalCoordinates ℚ ℚ[X] ℚ × Mu2) :
    x.1 = y.1 ↔ ∃ σ : LaurentSeries.coordAut ℚ × Mu2, mu2Proj σ = 1 ∧ σ • y = x := by
  constructor
  · intro h
    refine ⟨(1, x.2 * y.2⁻¹), rfl, Prod.ext ?_ ?_⟩
    · exact (coordAutSMul_one y.1).trans h.symm
    · exact inv_mul_cancel_right x.2 y.2
  · rintro ⟨σ, hσ, rfl⟩
    change coordAutSMul ℚ ℚ[X] ℚ σ.1 y.1 = y.1
    have : σ.1 = 1 := hσ
    rw [this]
    exact coordAutSMul_one y.1

/-- `mu2Cover` is 2-sheeted: the fibre over each formal coordinate is a copy of `μ₂`. -/
def mu2Cover_fibre (α : formalCoordinates ℚ ℚ[X] ℚ) :
    {x : formalCoordinates ℚ ℚ[X] ℚ × Mu2 // x.1 = α} ≃ Mu2 where
  toFun x := x.1.2
  invFun ε := ⟨(α, ε), rfl⟩
  left_inv := by
    rintro ⟨⟨β, ε⟩, h⟩
    obtain rfl : β = α := h
    rfl
  right_inv _ := rfl

/-- Each fibre of `mu2Cover` has exactly two points. -/
theorem mu2Cover_fibre_card (α : formalCoordinates ℚ ℚ[X] ℚ) :
    Nat.card {x : formalCoordinates ℚ ℚ[X] ℚ × Mu2 // x.1 = α} = 2 := by
  rw [Nat.card_congr (mu2Cover_fibre α)]
  simp [Mu2]

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.Action

