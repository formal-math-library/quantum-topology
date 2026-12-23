/-
Tests of the action of the morphisms of marked surfaces on the powers of the ghost theory.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor.GhostFactor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Curves
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.DiagonalPeriods
import Canon.Lemmas.FurtherNotions.Ghost.FrameLogarithmPath
import Canon.Lemmas.FurtherNotions.Ghost.MorphismFactor
import Canon.Lemmas.FurtherNotions.Ghost.TorusFrames

/-!
# Tests of the powers of the ghost theory

The first power is the ghost theory itself: a morphism carries the preferred frame of the first
surface to its first power times that of the second, up to quarter turns.  The powers multiply as
powers do, the actions of two morphisms multiply to that of their composite, and a morphism which
keeps the Lagrangian subgroup acts by its integer alone.  The action is continuous in the curve.

The logarithms of the changes of frame vanish at equal subgroups and change sign with their order.
Between neighbours the change of frame `z` is not real, and the logarithm is half the principal
logarithm of `-z²`.  On a torus with the periods `P` and `2 π i` the logarithm from the second
circle to the first is `log (2 π / P)`, and the logarithms of the two circles and of the diagonal
add up with a defect of `π i / 2`.
-/

noncomputable section

open scoped Manifold ContDiff
open AlgebraicTopology BordismB BordismB.MarkedSurface FurtherNotions FarTopology.PlumbedTorus
  Manifold.FlatTorus

namespace FarTopology.ConformalBlocks.GhostFactorTest

variable {S T U : MarkedSurface} {m : ℕ}

/-! ### Powers -/

/-- **The powers multiply.** -/
theorem ghostFactor_add (α β : ℂ) (f : S.Morphism T) (c : PointedCurve T m) :
    ghostFactor (α + β) f c = ghostFactor α f c * ghostFactor β f c := by
  rw [ghostFactor, ghostFactor, ghostFactor, ← Complex.exp_add, add_mul]

/-- **The first power is the ghost theory.**  The morphism carries the preferred frame of the first
subgroup to its first power times that of the second, up to quarter turns: one for each dimension in
which the subgroups differ and one for each unit of the integer. -/
theorem pushVacuum_eq_smul (f : S.Morphism T) {φ : Morphism.MarkedDiffeo S T}
    (hφ : Quot.mk _ φ = f.isotopyClass) {c : PointedCurve S m} {c' : PointedCurve T m}
    (h : PointedCurve.IsImage φ c c') {e : Module.Dual ℂ (Ghost.Fock (PointIndex S m))}
    {e' : Module.Dual ℂ (Ghost.Fock (PointIndex T m))}
    (he : Ghost.IsPreferredFrame c S.lagrangian e) (he' : Ghost.IsPreferredFrame c' T.lagrangian e')
    {k : ℕ} (hk : Module.finrank ℤ ↥(Morphism.push f.isotopyClass S.lagrangian ⊓ T.lagrangian) + k =
      Module.finrank ℤ (Morphism.push f.isotopyClass S.lagrangian)) :
    Ghost.pushVacuum φ m e = (Complex.I ^ (k + f.weight) * ghostFactor 1 f c') • e' ∨
      Ghost.pushVacuum φ m e = -(Complex.I ^ (k + f.weight) * ghostFactor 1 f c') • e' :=
  he.pushVacuum_eq_smul hφ h he' hk

/-- **The fourth power** is that of the change of the preferred frames, without any choice. -/
theorem pushVacuum_pow_four (f : S.Morphism T) {φ : Morphism.MarkedDiffeo S T}
    (hφ : Quot.mk _ φ = f.isotopyClass) {c : PointedCurve S m} {c' : PointedCurve T m}
    (h : PointedCurve.IsImage φ c c') {e : Module.Dual ℂ (Ghost.Fock (PointIndex S m))}
    {e' : Module.Dual ℂ (Ghost.Fock (PointIndex T m))}
    (he : Ghost.IsPreferredFrame c S.lagrangian e) (he' : Ghost.IsPreferredFrame c' T.lagrangian e')
    (v : Ghost.Fock (PointIndex T m)) :
    Ghost.pushVacuum φ m e v ^ 4 = ghostFactor 4 f c' * e' v ^ 4 :=
  he.pushVacuum_pow_four hφ h he' v

/-- **The actions of two morphisms multiply** to that of their composite. -/
theorem ghostFactor_comp (α : ℂ) (f : S.Morphism T) {g : T.Morphism U}
    {ψ : Morphism.MarkedDiffeo T U} (hψ : Quot.mk _ ψ = g.isotopyClass) {c : PointedCurve T m}
    {c' : PointedCurve U m} (h : PointedCurve.IsImage ψ c c') :
    ghostFactor α (g.comp f) c' = ghostFactor α f c * ghostFactor α g c' :=
  ConformalBlocks.ghostFactor_comp α f hψ h

/-- **A morphism which keeps the Lagrangian subgroup** acts by its integer `s` alone, with the
anomaly `exp (-π i α s / 2)`. -/
theorem ghostFactor_of_push_eq (α : ℂ) {f : S.Morphism T}
    (h : Morphism.push f.isotopyClass S.lagrangian = T.lagrangian) (c : PointedCurve T m) :
    ghostFactor α f c = Complex.exp (-(Real.pi * Complex.I * α * f.weight) / 2) :=
  ConformalBlocks.ghostFactor_of_push_eq α h c

/-- **The action is continuous** along smooth paths of curves. -/
theorem continuous_ghostFactor {c : ℝ → PointedCurve T m} (hc : PointedCurve.IsSmoothPath c)
    (α : ℂ) (f : S.Morphism T) : Continuous fun t => ghostFactor α f (c t) :=
  ConformalBlocks.continuous_ghostFactor hc α f

/-! ### Logarithms -/

variable {c : PointedCurve S m} {A B : LagrangianSubgroup S}

/-- **The frame of a subgroup differs from itself by the logarithm zero.** -/
theorem frameLogarithm_self : frameLogarithm c A A = 0 :=
  ConformalBlocks.frameLogarithm_self c A

/-- **Exchanging the subgroups changes the sign.** -/
theorem frameLogarithm_swap : frameLogarithm c B A = -frameLogarithm c A B := by
  have e := (isFrameLogarithm_frameLogarithm c).2 A B A
  rw [MarkedSurface.wallIndex_self_outer, Int.cast_zero, mul_zero, add_zero,
    frameLogarithm_self] at e
  exact eq_neg_of_add_eq_zero_right e

/-- **Between neighbours** the change of frame `z` is not real, and the logarithm is half the
principal logarithm of `-z²`. -/
theorem frameLogarithm_neighbour (hAB : Module.finrank ℤ ↥(A.1 ⊓ B.1) + 1 = Module.finrank ℤ A.1)
    {e e' : Module.Dual ℂ (Ghost.Fock (PointIndex S m))} (he : Ghost.IsPreferredFrame c A.1 e)
    (he' : Ghost.IsPreferredFrame c B.1 e') {z : ℂ} (hz : e = z • e') :
    frameLogarithm c A B = Complex.log (-z ^ 2) / 2 ∧ z.im ≠ 0 := by
  have hΛ := isFrameExponent_frameLogarithm c A B
  have hsq : -z ^ 2 = Complex.exp (2 * frameLogarithm c A B) := by
    rw [he.sq_eq hΛ hAB he' (Or.inl hz), pow_one, mul_pow, Complex.I_sq,
      neg_one_mul, neg_neg, ← Complex.exp_nat_mul, Nat.cast_ofNat]
  have him := (Ghost.abs_im_le_of_finrank_inf c.complexStructure hΛ hAB).2 one_ne_zero
  rw [Nat.cast_one, one_mul, abs_lt] at him
  have him2 : (2 * frameLogarithm c A B).im = 2 * (frameLogarithm c A B).im := by simp
  have hlog : Complex.log (-z ^ 2) = 2 * frameLogarithm c A B := by
    rw [hsq, Complex.log_exp] <;> rw [him2] <;> linarith
  refine ⟨by rw [hlog]; ring, fun h0 => ?_⟩
  have hreal : -z ^ 2 = ((-(z.re ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.re_add_im z, h0]
    simp
  have hpi : (Complex.log (-z ^ 2)).im = Real.pi := by
    rw [Complex.log_im, hreal, Complex.arg_ofReal_of_neg]
    refine neg_neg_of_pos (sq_pos_of_ne_zero fun hre => ?_)
    rw [show z = 0 from Complex.ext hre h0, zero_pow two_ne_zero, neg_zero] at hsq
    exact Complex.exp_ne_zero _ hsq.symm
  rw [hlog, him2] at hpi
  linarith

/-! ### The torus -/

section Torus

variable {r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))}

/-- **A change of frame on the torus**: a frame exponent `Λ` of two subgroups at a curve gives the
identity with the integer `s` the action `exp (α Λ) exp (-π i α s / 2)`. -/
theorem ghostFactor_torusIdentity (α : ℂ)
    {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L) (hL' : flatTorus.IsCupLagrangian L') (s : ℤ)
    (c : PointedCurve (markedTorus ∅ single_zero_one_ne_zero hL') m) {Λ : ℂ}
    (h : @IsFrameExponent flatTorus c.complexStructure.chartedSpace L L' Λ) :
    ghostFactor α (torusIdentity hL hL' s) c =
      Complex.exp (α * Λ) * Complex.exp (-(Real.pi * Complex.I * α * s) / 2) :=
  ConformalBlocks.ghostFactor_torusIdentity hL hL' s α c h

/-- **From the second circle to the first** the identity of the torus acts by
`(2 π / P) ^ α exp (-π i α s / 2)`. -/
theorem ghostFactor_circles (α : ℂ) (s : ℤ) :
    ghostFactor α (torusIdentity isIntegralLagrangian_flatTorus_span_windingClassTwo
        isIntegralLagrangian_flatTorus_span_windingClassOne s)
        (torusCurve (fun _ => rayOfNeZero ℝ _ single_zero_one_ne_zero) 0) =
      Complex.exp (α * Real.log (2 * Real.pi / period)) *
        Complex.exp (-(Real.pi * Complex.I * α * s) / 2) :=
  ghostFactor_torusIdentity α _ _ s _ ((isFrameExponent_circles _).2 rfl)

/-- The line of the first circle of the torus. -/
abbrev lineOne : LagrangianSubgroup (SphereTorus.markedTorusWith ∅ r') :=
  ⟨_, isIntegralLagrangian_flatTorus_span_windingClassOne⟩

/-- The line of the second circle. -/
abbrev lineTwo : LagrangianSubgroup (SphereTorus.markedTorusWith ∅ r') :=
  ⟨_, isIntegralLagrangian_flatTorus_span_windingClassTwo⟩

/-- The line of the diagonal. -/
abbrev lineDiagonal : LagrangianSubgroup (SphereTorus.markedTorusWith ∅ r') :=
  ⟨_, isCupLagrangian_diagonal⟩

/-- **From the second circle to the first** the logarithm is `log (2 π / P)`. -/
theorem frameLogarithm_circles :
    frameLogarithm (torusCurve r' 0) lineTwo lineOne = Real.log (2 * Real.pi / period) :=
  (isFrameExponent_circles _).1 (isFrameExponent_frameLogarithm (torusCurve r' 0) lineTwo lineOne)

/-- **The two circles and the diagonal** have logarithms which add up with the defect `π i / 2`. -/
theorem frameLogarithm_diagonal :
    frameLogarithm (torusCurve r' 0) lineTwo lineOne +
        frameLogarithm (torusCurve r' 0) lineOne lineDiagonal -
        frameLogarithm (torusCurve r' 0) lineTwo lineDiagonal = Real.pi / 2 * Complex.I := by
  obtain ⟨x, y, z, hx, hy, hz, e⟩ := exists_isFrameExponent_diagonal
  have h := isFrameExponent_frameLogarithm (torusCurve r' 0)
  rw [← e, (h lineTwo lineOne).unique hx, (h lineOne lineDiagonal).unique hy,
    (h lineTwo lineDiagonal).unique hz]

end Torus

end FarTopology.ConformalBlocks.GhostFactorTest

end
