import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Skein.Curves
import Canon.Other.Proofs.Skein.LoopClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.ZMod.IntUnitsPower

/-!
# Spin structures on surfaces and curves

A spin structure on a connected oriented surface is a double cover of its unit tangent bundle
that is nontrivial on each fibre. We describe it by its monodromy, a homomorphism to `ℤˣ = {±1}`
from the fundamental group of the space of nonzero tangent vectors, which takes the place of the
unit tangent bundle and needs no metric. Both spaces are connected, so the group at one base
vector sees the whole surface, and `H¹(F; ℤ/2)` is the group of homomorphisms `π₁(F) → {±1}`.
On a connected curve, oriented by the base vector, it is any double cover of the space of
positively oriented vectors, which is the component of the base vector.
-/

noncomputable section

open scoped Manifold ContDiff Real

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- The space of nonzero tangent vectors, a subspace of the tangent bundle.

-/
abbrev NonzeroTangent : Type _ := {v : TangentBundle I F // v.2 ≠ 0}

/-- The projection of a nonzero tangent vector to its foot. -/
def NonzeroTangent.proj : C(NonzeroTangent I F, F) :=
  ⟨fun v => v.1.proj, (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val⟩

variable {I F}

theorem cos_smul_add_sin_smul_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {v w : V}
    (hw : LinearIndependent ℝ ![v, w]) (θ : ℝ) : Real.cos θ • v + Real.sin θ • w ≠ 0 := fun h => by
  obtain ⟨hc, hs⟩ := LinearIndependent.pair_iff.1 hw _ _ h
  simpa [hc, hs] using Real.cos_sq_add_sin_sq θ

/-- The loop in the fibre through `v` that turns once in the plane of `v` and an independent
vector `w`. -/
def NonzeroTangent.fibreLoop (v : NonzeroTangent I F) (w : TangentSpace I v.1.proj)
    (hw : LinearIndependent ℝ ![v.1.2, w]) (t : ℝ) : NonzeroTangent I F :=
  ⟨⟨v.1.proj, Real.cos (2 * π * t) • v.1.2 + Real.sin (2 * π * t) • w⟩,
    by simp [cos_smul_add_sin_smul_ne_zero hw]⟩

variable [FiniteDimensional ℝ E]

/-- A spin structure on a connected orientable surface, or on a connected curve oriented by the
vector `v₀`, up to isotopy: the monodromy at `v₀` of a double cover of the nonzero tangent vectors
in the component of `v₀`. It is a homomorphism from their fundamental group to `{±1}`, and on a
surface it is `-1` on a loop turning once in the fibre.
Manifolds are connected as the surfaces of Bonahon and Wong are; on several components one takes a
structure on each.


-/
structure SpinStructure (v₀ : NonzeroTangent I F) where
  /-- The manifold is a surface or a curve. -/
  finrank_le_two : Module.finrank ℝ E ≤ 2
  /-- The manifold is orientable. -/
  isSmoothlyOrientable : IsSmoothlyOrientable I F
  /-- The manifold is connected. -/
  pathConnected : PathConnectedSpace F
  /-- The monodromy. -/
  sign : FundamentalGroup (NonzeroTangent I F) v₀ →* ℤˣ
  /-- The monodromy around the fibre is `-1`; in a fibre of dimension one nothing turns. -/
  sign_fibre : ∀ (w : TangentSpace I v₀.1.proj) (hw : LinearIndependent ℝ ![v₀.1.2, w])
    (g : FundamentalGroup (NonzeroTangent I F) v₀),
    LoopRepresents (v₀.fibreLoop w hw) g → sign g = -1

omit [FiniteDimensional ℝ E] in
theorem NonzeroTangent.map_proj_eq_one {v₀ : NonzeroTangent I F} {w : TangentSpace I v₀.1.proj}
    {hw : LinearIndependent ℝ ![v₀.1.2, w]} {g : FundamentalGroup (NonzeroTangent I F) v₀}
    (hg : LoopRepresents (v₀.fibreLoop w hw) g) :
    FundamentalGroup.map (NonzeroTangent.proj I F) v₀ g = 1 := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := hg
  have hrefl : ℓ.map (NonzeroTangent.proj I F).continuous = Path.refl _ :=
    Path.ext (funext fun t =>
      ((congrArg (fun u : NonzeroTangent I F => u.1.proj) (hℓ t)).trans rfl :))
  have key : Path.Homotopic (((p.trans ℓ).trans p.symm).map (NonzeroTangent.proj I F).continuous)
      (Path.refl _) := by
    rw [Path.map_trans, Path.map_trans, hrefl, ← Path.map_symm]
    exact (((Path.Homotopic.trans_refl _).hcomp (Path.Homotopic.refl _)).trans
      (Path.Homotopic.trans_symm _))
  exact Quotient.sound key

/-- The action of a class in `H¹(F; ℤ/2)` on the spin structures of a connected manifold: the class
is a homomorphism `π₁(F) → {±1}`, and the monodromy is multiplied by its pullback.


-/
def SpinStructure.twist {v₀ : NonzeroTangent I F} (σ : SpinStructure v₀)
    (α : FundamentalGroup F (NonzeroTangent.proj I F v₀) →* ℤˣ) : SpinStructure v₀ where
  finrank_le_two := σ.finrank_le_two
  isSmoothlyOrientable := σ.isSmoothlyOrientable
  pathConnected := σ.pathConnected
  sign := σ.sign * α.comp (FundamentalGroup.map (NonzeroTangent.proj I F) v₀)
  sign_fibre w hw g hg := by
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, σ.sign_fibre w hw g hg,
      NonzeroTangent.map_proj_eq_one hg, map_one, mul_one]

omit [FiniteDimensional ℝ E] in
/-- The lift of a simple closed curve to the nonzero tangent vectors by its velocity: at each
parameter, the velocity as a vector with foot on the curve.

-/
def SimpleClosedCurve.velocityLift (γ : SimpleClosedCurve I F) (t : ℝ) : NonzeroTangent I F :=
  ⟨⟨γ t, γ.velocity t⟩, by simp [SimpleClosedCurve.velocity, γ.immersion t]⟩

end Canon
