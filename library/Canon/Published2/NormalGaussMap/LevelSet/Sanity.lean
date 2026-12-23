import Canon.Published2.NormalGaussMap.LevelSet
import Canon.Published2.NormalGaussMap.Sanity

/-!
# Tests for the Gauss map of a level set

For the unit sphere, as a level set of the squared norm, it is the identity, and for a hyperplane it
is constant. Its values are orthogonal to the velocities of the curves in the level set, they point
to the side on which the function is larger, and they span the normal lines of
`Published2.NormalGaussMap.gaussMap`.
-/

namespace Published2.NormalGaussMap.LevelSetSanity

open HigherTangle InnerProductSpace

open scoped ContDiff Gradient Manifold

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {f : V → ℝ}
  {a : ℝ} (h : ∀ x, f x = a → ∇ f x ≠ 0)

private theorem coe_unitNormal (x : f ⁻¹' {a}) :
    (unitNormal f h x : V) = ‖∇ f (x : V)‖⁻¹ • ∇ f (x : V) :=
  rfl

/-- The function increases in the direction of the Gauss map. -/
theorem fderiv_unitNormal_pos (x : f ⁻¹' {a}) : 0 < fderiv ℝ f x (unitNormal f h x : V) := by
  have h₀ := norm_pos_iff.2 (h x x.2)
  rw [← inner_gradient_left, unitNormal, inner_smul_right, real_inner_self_eq_norm_sq]
  positivity

/-- The value at a point is orthogonal to the velocity there of each curve in the level set. -/
theorem inner_unitNormal_velocity {γ : ℝ → V} {v : V} {t : ℝ} (hγ : HasDerivAt γ v t)
    (hf : ∀ s, f (γ s) = a) : inner ℝ (unitNormal f h ⟨γ t, hf t⟩ : V) v = 0 := by
  have hd : DifferentiableAt ℝ f (γ t) := by
    by_contra hd
    exact h _ (hf t) (gradient_eq_zero_of_not_differentiableAt hd)
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt t hγ
  have h₂ : f ∘ γ = fun _ => a := funext hf
  rw [h₂] at h₁
  rw [unitNormal, inner_smul_left, inner_gradient_left, h₁.unique (hasDerivAt_const t a), mul_zero]

/-- For a continuously differentiable function the Gauss map is continuous. -/
theorem continuous_unitNormal (hf : ContDiff ℝ 1 f) : Continuous (unitNormal f h) := by
  have hg : Continuous (∇ f) :=
    (toDual ℝ V).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hg' := hg.comp (continuous_subtype_val (p := (· ∈ f ⁻¹' {a})))
  exact Continuous.subtype_mk
    ((hg'.norm.inv₀ fun x => norm_ne_zero_iff.2 (h x x.2)).smul hg') _

/-- On a hyperplane orthogonal to a unit vector the Gauss map is constant. -/
theorem unitNormal_hyperplane (v : Metric.sphere (0 : V) 1) (a : ℝ) :
    ∃ h : ∀ x, inner ℝ (v : V) x = a → ∇ (fun x => inner ℝ (v : V) x) x ≠ 0,
      ∀ x, unitNormal _ h x = v := by
  have hg (x : V) : ∇ (fun x => inner ℝ (v : V) x) x = v :=
    ext_inner_right ℝ fun w => by
      rw [inner_gradient_left]
      exact congrFun (congrArg DFunLike.coe (innerSL ℝ (v : V)).fderiv) w
  refine ⟨fun x _ => ?_, fun x => Subtype.ext ?_⟩
  · rw [hg]
    exact ne_zero_of_mem_unit_sphere v
  · rw [coe_unitNormal, hg, norm_eq_of_mem_sphere, inv_one, one_smul]

/-- On the unit sphere, as a level set of the squared norm, the Gauss map is the identity. -/
theorem unitNormal_norm_sq : ∃ h : ∀ x : V, ‖x‖ ^ 2 = 1 → ∇ (fun x : V => ‖x‖ ^ 2) x ≠ 0,
    ∀ x, (unitNormal _ h x : V) = x := by
  have hg (x : V) : ∇ (fun y : V => ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv, inner_smul_left]
    simp
  have hn (x : V) (hx : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 hx
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · rw [hg]
    exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.1 ((hn x hx).trans_ne one_ne_zero))
  · rw [coe_unitNormal, hg, norm_smul, hn x x.2, mul_one, smul_smul, Real.norm_two,
      inv_mul_cancel₀ two_ne_zero, one_smul]

/-- For the negative of the function the normal vectors are reversed. -/
theorem unitNormal_neg (h' : ∀ x, (-f) x = -a → ∇ (-f) x ≠ 0) (x : f ⁻¹' {a}) :
    (unitNormal (-f) h' ⟨x, congrArg Neg.neg x.2⟩ : V) = -(unitNormal f h x : V) := by
  have hg : ∇ (-f) (x : V) = -∇ f (x : V) :=
    ext_inner_right ℝ fun v => by
      rw [inner_gradient_left, inner_neg_left, inner_gradient_left, fderiv_neg]
      rfl
  rw [coe_unitNormal, coe_unitNormal, hg, norm_neg, smul_neg]

end

/-- The values span the normal lines of the level set. -/
theorem span_unitNormal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f : V → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ}
    (h : ∀ x, f x = a → ∇ f x ≠ 0)
    (h' : ∀ x ∈ f ⁻¹' {a}, ∃ F : V → Fin 1 → ℝ, IsLocalEquationAt 𝓘(ℝ, V) (f ⁻¹' {a}) x F)
    (x : f ⁻¹' {a}) :
    (gaussMap (StableFraming.self V) h' x).toSubmodule = ℝ ∙ (unitNormal f h x : V) := by
  rw [Sanity.gaussMap_level hf rfl h' x (h x x.2), unitNormal]
  exact (Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 (h x x.2)))) _).symm

end Published2.NormalGaussMap.LevelSetSanity
