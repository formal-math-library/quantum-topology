import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Deformations of a cusp

The quotient of hyperbolic 3-space by a group of translations `(z, t) ↦ (z + a, t)` is a cusp. Its
complete hyperbolic structure belongs to a family of hyperbolic structures with one complex
parameter, in which the translations become screw motions about a common axis. As the parameter goes
to zero the axis moves off to infinity.

## Main definition

* `Published3.Hyperbolic.cuspDeformation S hS w`: the structure with parameter `w` on the quotient
  `X` of hyperbolic 3-space by a group of translations.
-/

noncomputable section

namespace Published3.Hyperbolic

open _root_.Hyperbolic Complex

/-- The function of the complex number `z` with derivative `exp (w * z)` and value `0` at `0`. -/
def expPrimitive (w z : ℂ) : ℂ := if w = 0 then z else (exp (w * z) - 1) / w

/-- The derivative of `expPrimitive w` is `exp (w * z)`. -/
theorem hasStrictDerivAt_expPrimitive (w z : ℂ) :
    HasStrictDerivAt (expPrimitive w) (exp (w * z)) z := by
  by_cases hw : w = 0
  · have h : expPrimitive w = id := funext fun z => by simp [expPrimitive, hw]
    rw [h, hw, zero_mul, exp_zero]
    exact hasStrictDerivAt_id z
  · have h : expPrimitive w = fun z => (exp (w * z) - 1) / w :=
      funext fun z => by simp [expPrimitive, hw]
    have h1 : HasStrictDerivAt (fun z => exp (w * z) - 1) (exp (w * z) * (w * 1)) z :=
      ((hasStrictDerivAt_id z).const_mul w).cexp.sub_const 1
    have h2 := h1.div_const w
    rw [mul_one, mul_div_cancel_right₀ _ hw] at h2
    exact h ▸ h2

/-- A translation by `a` changes the values of `expPrimitive w` by an affine map. -/
theorem expPrimitive_add (w a z : ℂ) :
    expPrimitive w (a + z) = exp (w * a) * expPrimitive w z + expPrimitive w a := by
  by_cases hw : w = 0
  · simp [expPrimitive, hw, add_comm]
  · simp only [expPrimitive, hw, if_false, mul_add, exp_add]
    field_simp
    ring

/-- The developing map of the deformed cusp with parameter `w`: it sends the point `(z, t)` to
`(f z, |f' z| t)`, where `f z = (exp (w * z) - 1) / w` for `w ≠ 0` and `f z = z` for `w = 0`. -/
def cuspDev (w : ℂ) (p : UpperHalfSpace) : UpperHalfSpace :=
  .mk (expPrimitive w p.z) (‖exp (w * p.z)‖ * p.t)
    (mul_pos (norm_pos_iff.2 (exp_ne_zero _)) p.t_pos)

/-- The developing map of the deformed cusp is a local homeomorphism. -/
theorem isLocalHomeomorph_cuspDev (w : ℂ) : IsLocalHomeomorph (cuspDev w) := by
  have hf : IsLocalHomeomorph fun q : ℂ × ℝ => (expPrimitive w q.1, q.2) := fun q => by
    have h := (hasStrictDerivAt_expPrimitive w q.1).hasStrictFDerivAt_equiv (exp_ne_zero _)
    exact ⟨(h.toOpenPartialHomeomorph _).prod (.refl ℝ),
      ⟨h.mem_toOpenPartialHomeomorph_source, Set.mem_univ _⟩, rfl⟩
  have hn : Continuous fun q : ℂ × ℝ => ‖exp (w * q.1)‖ := by fun_prop
  let e : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun q => (q.1, ‖exp (w * q.1)‖ * q.2)
      invFun := fun q => (q.1, ‖exp (w * q.1)‖⁻¹ * q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := continuous_fst.prodMk (hn.mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        ((hn.inv₀ fun q => norm_ne_zero_iff.2 (exp_ne_zero _)).mul continuous_snd) }
  have h : IsLocalHomeomorph (UpperHalfSpace.coords ∘ cuspDev w) :=
    (hf.comp e.isLocalHomeomorph).comp UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph
  refine h.of_comp UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph ?_
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  exact h.continuous

/-- The holonomy of the deformed cusp with parameter `w` along the translation by `a`: the isometry
`(z, t) ↦ (exp (w * a) * z + f a, |exp (w * a)| t)`, where `f a = (exp (w * a) - 1) / w` for
`w ≠ 0` and `f a = a` for `w = 0`. -/
def cuspHol (w a : ℂ) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  moebius (affineMatrix (w * a) (expPrimitive w a))

/-- The holonomy is compatible with the developing map. -/
theorem cuspDev_shift (w a : ℂ) (p : UpperHalfSpace) :
    cuspDev w (UpperHalfSpace.shift a p) = cuspHol w a (cuspDev w p) := by
  refine UpperHalfSpace.ext ?_ ?_
  · refine Eq.trans ?_ (affineMatrix_smul_z _ _ _).symm
    simp [cuspDev, UpperHalfSpace.shift, add_comm p.z, expPrimitive_add]
  · refine Eq.trans ?_ (affineMatrix_smul_t _ _ _).symm
    simp [cuspDev, UpperHalfSpace.shift, mul_add, exp_add, norm_exp, mul_comm, mul_left_comm]

/-- The holonomies along two translations compose to that along the composite. -/
theorem cuspHol_add (w a b : ℂ) : cuspHol w (a + b) = cuspHol w a * cuspHol w b := by
  rw [cuspHol, cuspHol, cuspHol, ← map_mul, affineMatrix_mul, mul_add, expPrimitive_add]

variable {X : Type*} [TopologicalSpace X]

/-- The deformation with complex parameter `w` of the complete hyperbolic structure on a cusp. The
space `X` is the quotient of hyperbolic 3-space by a group of translations `(z, t) ↦ (z + a, t)`.

For `w ≠ 0` the holonomies of the translations are screw motions about the vertical geodesic over
`-1 / w`, with complex length `w * a` for the translation by `a`. The developing map
`(z, t) ↦ ((exp (w * z) - 1) / w, |exp (w * z)| * t)` wraps hyperbolic 3-space around this geodesic,
without meeting it. For `w = 0` the structure is the complete one, with the identity as developing
map, and for `w → 0` the axis moves off to infinity.

See more: thurston-gt3m-notes p.115 ; thurston-gt3m-notes p.116
Convention: the source deforms the part of the cusp between two horospheres, slightly; here it is the whole quotient of hyperbolic 3-space, for every `w` and a group of any rank; the developing map fixes the points of the vertical geodesic over `0`, and the axis ends at `∞`. -/
def cuspDeformation (S : CompleteStructure X)
    (hS : ∀ γ ∈ S.Γ, ∃ a : ℂ, ∀ p, γ p = UpperHalfSpace.shift a p) (w : ℂ) :
    DevelopingPair S.homeomorph :=
  haveI := S.t2Space_and_secondCountableTopology.1
  haveI := S.t2Space_and_secondCountableTopology.2
  .ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance (cuspDev w)
    { toFun := fun γ => cuspHol w (γ.1 (.mk 0 1 one_pos)).z
      map_one' := by
        simp [cuspHol, expPrimitive, affineMatrix_zero_zero, IsometryEquiv.coe_one]
      map_mul' := fun γ δ => by
        obtain ⟨a, ha⟩ := hS γ γ.2
        obtain ⟨b, hb⟩ := hS δ δ.2
        rw [← cuspHol_add]
        simp [IsometryEquiv.mul_apply, ha, hb, UpperHalfSpace.shift, add_comm] }
    (isLocalHomeomorph_cuspDev w) fun γ p => by
      obtain ⟨a, ha⟩ := hS γ γ.2
      have h0 : (γ.1 (.mk 0 1 one_pos)).z = a := by simp [ha, UpperHalfSpace.shift]
      refine (congrArg (cuspDev w) (ha p)).trans ((cuspDev_shift w a p).trans ?_)
      exact h0 ▸ rfl

end Published3.Hyperbolic
