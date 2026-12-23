/-
The action of the morphisms of marked surfaces on the powers of the ghost theory.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections.GhostVacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.PushLagrangian
import Canon.Lemmas.FurtherNotions.Ghost.NeighbourFrames

/-!
# Powers of the ghost theory

The vacua modular functor twists the vacua by a fractional power of the line of ghost vacua.  A
Lagrangian subgroup gives this line a preferred frame, up to a sign, so the power has a frame as
well, and a morphism of marked surfaces acts on it by a number.  The number needs a logarithm of the
change of frame between two Lagrangian subgroups.

## Main definitions

* `FarTopology.ConformalBlocks.IsFrameLogarithm c Λ`: the function `Λ` gives these logarithms on the
  pointed curve `c`; `FarTopology.ConformalBlocks.frameLogarithm c` is this function.
* `FarTopology.ConformalBlocks.ghostFactor α f c`: the number by which the morphism `f` acts on the
  power `α` of the ghost theory.
-/

noncomputable section

open AlgebraicTopology BordismB FurtherNotions

namespace FarTopology.ConformalBlocks

variable {S T : MarkedSurface} {m : ℕ}

/-- The Lagrangian subgroups of the first cohomology of a marked surface. -/
abbrev LagrangianSubgroup (S : MarkedSurface) : Type _ :=
  {A : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1) // S.surface.IsCupLagrangian A}

/-- The function `Λ` gives the **logarithms of the changes of frame** of the ghost vacua of the
pointed curve `c`.  If the Lagrangian subgroups `A` and `B` meet in corank `k`, the preferred
frame of `A` is `i ^ k * exp (Λ A B)` times that of `B`, up to a sign, and the imaginary part of
`Λ A B` is at most `k π / 2`.  The logarithms of three subgroups compose with Wall's index.
Exactly one function has these properties.

See more: andersen-ueno-rt-from-cft p.3
See more: Andersen, Ueno (2007), Geometric construction of modular functors from conformal field theory, Sections 5 to 8
Convention: `Λ A B` is the logarithm after `k` quarter turns, as `log det (τ / i)` is that of `det τ`; the source takes the powers over Teichmüller space, here their branch is fixed at each curve. -/
def IsFrameLogarithm (c : PointedCurve S m)
    (Λ : LagrangianSubgroup S → LagrangianSubgroup S → ℂ) : Prop :=
  (∀ (A B : LagrangianSubgroup S) (k : ℕ),
    Module.finrank ℤ ↥(A.1 ⊓ B.1) + k = Module.finrank ℤ A.1 →
      |(Λ A B).im| ≤ k * (Real.pi / 2) ∧
      ∀ e e', Ghost.IsPreferredFrame c A.1 e → Ghost.IsPreferredFrame c B.1 e' →
        e = (Complex.I ^ k * Complex.exp (Λ A B)) • e' ∨
          e = -(Complex.I ^ k * Complex.exp (Λ A B)) • e') ∧
  ∀ A B D : LagrangianSubgroup S, Λ A B + Λ B D = Λ A D + Real.pi * Complex.I / 2 *
    S.wallIndex A.1 B.1 D.1 (A.2.apply_eq_zero S.isCupPairing_cupForm)
      (B.2.apply_eq_zero S.isCupPairing_cupForm) (D.2.apply_eq_zero S.isCupPairing_cupForm)

/-- The frame exponents of the Lagrangian subgroups, which are read off matrices of periods, are
logarithms of the changes of frame. -/
theorem isFrameLogarithm_of_isFrameExponent (c : PointedCurve S m)
    {Λ : LagrangianSubgroup S → LagrangianSubgroup S → ℂ}
    (h : letI := c.complexStructure.chartedSpace
      ∀ A B, IsFrameExponent S.surface A.1 B.1 (Λ A B)) : IsFrameLogarithm c Λ := by
  refine ⟨fun A B k hk =>
    ⟨(Ghost.abs_im_le_of_finrank_inf c.complexStructure (h A B) hk).1, fun e e' he he' =>
      he.eq_exp_smul (h A B) hk he'⟩, fun A B D => ?_⟩
  linear_combination IsFrameExponent.add_sub c.complexStructure
    (A.2.apply_eq_zero S.isCupPairing_cupForm) (B.2.apply_eq_zero S.isCupPairing_cupForm)
    (D.2.apply_eq_zero S.isCupPairing_cupForm) A.2 B.2 D.2 (h A B) (h B D) (h A D)

/-- **The logarithms of the changes of frame** exist and are unique. -/
theorem existsUnique_isFrameLogarithm (c : PointedCurve S m) : ∃! Λ, IsFrameLogarithm c Λ := by
  obtain ⟨x, hx⟩ := Ghost.exists_exponents c.complexStructure
  have hL := isFrameLogarithm_of_isFrameExponent c hx
  refine ⟨x, hL, fun Λ h => funext fun A => funext fun B => ?_⟩
  have hnext {D E : LagrangianSubgroup S}
      (hDE : Module.finrank ℤ ↥(D.1 ⊓ E.1) + 1 = Module.finrank ℤ D.1) : Λ D E = x D E := by
    obtain ⟨e, he⟩ := Ghost.exists_isPreferredFrame c D.2
    obtain ⟨e', he'⟩ := Ghost.exists_isPreferredFrame c E.2
    have h1 := (Ghost.abs_im_le_of_finrank_inf c.complexStructure (hx D E) hDE).2 one_ne_zero
    have h2 := (h.1 D E 1 hDE).1
    have h3 := he.sq_eq (hx D E) hDE he' ((h.1 D E 1 hDE).2 e e' he he')
    rw [Nat.cast_one, one_mul] at h1 h2
    rw [mul_pow, mul_pow] at h3
    exact Ghost.eq_of_exp_sq h2 h1
      (mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 1 Complex.I_ne_zero)) h3)
  refine A.2.neighbour_induction (P := fun D => ∀ hD, Λ A ⟨D, hD⟩ = x A ⟨D, hD⟩) (fun _ => ?_)
    (fun D E hD hE hDE hAD _ => ?_) B.2 B.2
  · linear_combination h.2 A A A - hL.2 A A A
  · linear_combination hL.2 A ⟨D, hD⟩ ⟨E, hE⟩ - h.2 A ⟨D, hD⟩ ⟨E, hE⟩ +
      hnext (D := ⟨D, hD⟩) (E := ⟨E, hE⟩) hDE + hAD hD

/-- The **logarithm of the change of frame** from the Lagrangian subgroup `A` to `B`. -/
def frameLogarithm (c : PointedCurve S m) : LagrangianSubgroup S → LagrangianSubgroup S → ℂ :=
  (existsUnique_isFrameLogarithm c).choose

/-- The number by which a morphism acts on the power `α` of the ghost theory, in the preferred
frames of its vacua: for `f = (φ, s)` from `(Σ₁, L₁)` to `(Σ₂, L₂)`, at the pointed curve `c` on
`Σ₂`, it is `exp (α (Λ - π i s / 2))`, where `Λ` is the logarithm of the change of frame from
`φ_* L₁` to `L₂`.  On fourth powers this is the push-forward; the integer `s` lifts it to every
power, as the logarithms compose with Wall's index like the integers of morphisms. -/
def ghostFactor (α : ℂ) (f : S.Morphism T) (c : PointedCurve T m) : ℂ :=
  Complex.exp (α * (frameLogarithm c
    ⟨MarkedSurface.Morphism.push f.isotopyClass S.lagrangian,
      isCupLagrangian_push _ S.isIntegralLagrangian⟩
    ⟨T.lagrangian, T.isIntegralLagrangian⟩ - Real.pi * Complex.I / 2 * f.weight))

end FarTopology.ConformalBlocks

end
