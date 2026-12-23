/-
Tests for the lift of the holonomy along an immersed closed curve.
-/
import Canon.Teichmuller.HolonomyLift
import Canon.Teichmuller.Uniformization.Sanity
import Canon.Lemmas.Teichmuller.Moebius
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Tests for the lift of the holonomy

Values: a hyperbolic circle gives `-1`, of trace `-2`, at a constant or a varying speed; the
circle run twice gives `1`; a closed geodesic of length `ℓ` gives a matrix of trace
`exp (ℓ / 2) + exp (-ℓ / 2)`; a horocycle around a cusp gives a matrix of trace `2`.
Properties: the matrix is determined by a regular curve; it carries the starting point to the
end point; a Möbius transformation of the curve conjugates it; the reversed curve gives the
inverse; an increasing change of parameter does not change it; for every developed hyperbolic
structure two lifts of the holonomy along the same closed curve are conjugate, so that the trace
depends on the curve alone; on a uniformised surface the lift is, up to sign, an element of the
Fuchsian group.
Failures: the circle does not give `1`; a curve that is not closed, or not immersed, has no
lift; there is no lift when the projection is not a covering map.
-/

namespace Teichmuller

namespace HolonomyLiftSanity

open UpperHalfPlane
open scoped MatrixGroups

/-! ### The condition in coordinates -/

/-- The Möbius transformation `z ↦ (a z + b) / (c z + d)` of determinant one has the derivative
`1 / (c z + d) ^ 2`: for a curve that is differentiable at time `0`, the condition on the path
of matrices is an equation between the two velocities. -/
theorem isTangentLift_iff (c : ℝ → ℍ) (hd : DifferentiableAt ℝ (fun s => (c s : ℂ)) 0)
    (M : SL(2, ℝ)) :
    IsTangentLift c M ↔ ∃ g : ℝ → SL(2, ℝ), Continuous g ∧ g 0 = 1 ∧ g 1 = M ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, g t • c 0 = c t ∧ ∃ μ : ℝ, 0 < μ ∧
        deriv (fun s => (c s : ℂ)) 0 =
          μ * ((g t 1 0 : ℝ) * (c 0 : ℂ) + (g t 1 1 : ℝ)) ^ 2 * deriv (fun s => (c s : ℂ)) t := by
  unfold IsTangentLift
  simp only [deriv_sl2_smul_eq_iff _ c hd]

/-! ### One-parameter groups -/

/-- The orbit of a point under a one-parameter group `g` of matrices: the direction is followed
by the group itself, so the matrix obtained is `g 1`. -/
theorem isTangentLift_flow (g : ℝ → SL(2, ℝ)) (hc : Continuous g) (hg0 : g 0 = 1)
    (hadd : ∀ t s, g (t + s) = g t * g s) (z : ℍ) :
    IsTangentLift (fun u => g u • z) (g 1) :=
  ⟨g, hc, hg0, rfl, fun t _ => ⟨by simp only [hg0, one_smul], 1, one_pos, by
    rw [deriv_flow_smul g hadd z t]
    simp⟩⟩

/-! ### The circle -/

/-- The point `2 i` of the upper half-plane. -/
noncomputable def twoI : ℍ := ⟨2 * Complex.I, by simp⟩

/-- The hyperbolic circle of centre `i` through the point `2 i`, run once in unit time. -/
noncomputable def circle (t : ℝ) : ℍ := rot (Real.pi * t) • twoI

/-- The points of the circle are at the same hyperbolic distance from the centre `i`. -/
theorem dist_circle (t : ℝ) : dist (circle t) UpperHalfPlane.I = dist twoI UpperHalfPlane.I := by
  calc dist (circle t) UpperHalfPlane.I
      = dist (rot (Real.pi * t) • twoI) (rot (Real.pi * t) • UpperHalfPlane.I) := by
        rw [rot_smul_I]
        rfl
    _ = dist twoI UpperHalfPlane.I := dist_smul _ _ _

/-- The point `2 i` is not the centre of the circle. -/
theorem twoI_ne_I : twoI ≠ UpperHalfPlane.I := by
  intro h
  have h2 := congrArg (fun w : ℍ => (w : ℂ).im) h
  have h3 : ((twoI : ℍ) : ℂ) = 2 * Complex.I := rfl
  simp only [h3, UpperHalfPlane.coe_I] at h2
  norm_num at h2

/-- The circle is closed: it has period `1`. -/
theorem circle_add_one (t : ℝ) : circle (t + 1) = circle t :=
  rot_pi_mul_add_one_smul twoI t

/-- The circle is an immersed curve. -/
theorem circle_regular (t : ℝ) : deriv (fun u => ((circle u : ℍ) : ℂ)) t ≠ 0 :=
  deriv_rot_smul_ne_zero Real.pi Real.pi_ne_zero twoI twoI_ne_I t

/-- The circle is continuously differentiable. -/
theorem contDiff_circle : ContDiff ℝ 1 (fun u => ((circle u : ℍ) : ℂ)) :=
  contDiff_rot_smul Real.pi twoI

/-- Following the direction of the circle once around gives the matrix `-1`: the rotation by
the angle `π t` about the centre carries the starting point and its direction along the circle,
and it ends at the rotation matrix of angle `π`. -/
theorem isTangentLift_circle : IsTangentLift circle (-1) := by
  have h := isTangentLift_flow (fun u => rot (Real.pi * u))
    (continuous_rot.comp (continuous_const.mul continuous_id)) (by simp [rot_zero])
    (fun t s => by rw [mul_add, rot_add]) twoI
  rw [mul_one, rot_pi] at h
  exact h

/-- The source's value: along a circle bounding a disc, the lift of the holonomy is minus the
identity matrix.  Here the surface is the hyperbolic plane itself. -/
theorem isHolonomyLift_circle : IsHolonomyLift (id : ℍ → ℍ) (id : ℍ → ℍ) circle (-1) :=
  ⟨UniformizationSanity.isDevelopment_id, circle_add_one, circle,
    continuous_of_coe _ contDiff_circle.continuous, fun _ => rfl, contDiff_circle, circle_regular,
    isTangentLift_circle⟩

/-! ### The matrix is determined by the curve -/

/-- Along a curve whose velocity does not vanish, the matrix obtained by following the direction
is unique. -/
theorem isTangentLift_unique (c : ℝ → ℍ)
    (hreg : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (fun s => (c s : ℂ)) t ≠ 0) (M M' : SL(2, ℝ))
    (h : IsTangentLift c M) (h' : IsTangentLift c M') : M = M' := by
  have hd : DifferentiableAt ℝ (fun s => (c s : ℂ)) 0 :=
    differentiableAt_of_deriv_ne_zero (hreg 0 (by simp))
  obtain ⟨g, hg, h0, h1, H⟩ := (isTangentLift_iff c hd M).mp h
  obtain ⟨g', hg', h0', h1', H'⟩ := (isTangentLift_iff c hd M').mp h'
  rw [← h1, ← h1']
  exact sl2_path_unique (c 0) c (fun t => deriv (fun s => (c s : ℂ)) t) _ g g' hg hg' h0 h0'
    hreg H H'

/-- The matrix obtained along a curve carries its starting point to its end point. -/
theorem isTangentLift_smul_zero (c : ℝ → ℍ) (M : SL(2, ℝ)) (h : IsTangentLift c M) :
    M • c 0 = c 1 := by
  obtain ⟨g, _, _, h1, H⟩ := h
  rw [← h1]
  exact (H 1 (by simp)).1

/-- On the hyperbolic plane itself a closed immersed curve has exactly one lift of its
holonomy. -/
theorem isHolonomyLift_id_unique (γ : ℝ → ℍ) (M M' : SL(2, ℝ))
    (h : IsHolonomyLift (id : ℍ → ℍ) (id : ℍ → ℍ) γ M)
    (h' : IsHolonomyLift (id : ℍ → ℍ) (id : ℍ → ℍ) γ M') : M = M' := by
  obtain ⟨_, _, c, _, hc, _, hreg, hM⟩ := h
  obtain ⟨_, _, c', _, hc', _, _, hM'⟩ := h'
  have e : c = γ := funext hc
  have e' : c' = γ := funext hc'
  rw [e] at hreg hM
  rw [e'] at hM'
  exact isTangentLift_unique γ (fun t _ => hreg t) M M' hM hM'

/-- On the hyperbolic plane the holonomy itself is trivial: a lift of it is `1` or `-1`. -/
theorem isHolonomyLift_id_eq_one_or_neg_one (γ : ℝ → ℍ) (M : SL(2, ℝ))
    (h : IsHolonomyLift (id : ℍ → ℍ) (id : ℍ → ℍ) γ M) : M = 1 ∨ M = -1 := by
  obtain ⟨_, hper, c, _, hc, hsm, hreg, hM⟩ := h
  have e : c = γ := funext hc
  rw [e] at hreg hM hsm
  have hd0 : DifferentiableAt ℝ (fun s => ((γ s : ℍ) : ℂ)) 0 :=
    (hsm.differentiable (by simp)) 0
  obtain ⟨g, _, _, h1, H⟩ := (isTangentLift_iff γ hd0 M).mp hM
  obtain ⟨hz, μ, hμ, hv⟩ := H 1 (by simp)
  rw [h1] at hz hv
  have hper1 : γ 1 = γ 0 := by simpa using hper 0
  have hfun : (fun s => ((γ s : ℍ) : ℂ)) = fun s => ((γ (s + 1) : ℍ) : ℂ) := by
    funext s
    rw [hper s]
  have hd : deriv (fun s => ((γ s : ℍ) : ℂ)) 1 = deriv (fun s => ((γ s : ℍ) : ℂ)) 0 := by
    have h2 := deriv_comp_add_const (fun s => ((γ s : ℍ) : ℂ)) 1 0
    rw [← hfun, zero_add] at h2
    exact h2.symm
  rw [hd] at hv
  have hne := hreg 0
  have hμne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  refine sl2_eq_one_or_neg_one_of_fix M (γ 0) (by rw [hz, hper1]) (1 / μ) (by positivity) ?_
  have key : (μ : ℂ) * ((M 1 0 : ℝ) * (γ 0 : ℂ) + (M 1 1 : ℝ)) ^ 2 = 1 := by
    have h3 : (1 : ℂ) * deriv (fun s => ((γ s : ℍ) : ℂ)) 0 =
        (μ * ((M 1 0 : ℝ) * (γ 0 : ℂ) + (M 1 1 : ℝ)) ^ 2) *
          deriv (fun s => ((γ s : ℍ) : ℂ)) 0 := by
      rw [one_mul]
      exact hv
    exact (mul_right_cancel₀ hne h3).symm
  push_cast
  field_simp
  linear_combination key

/-- The trace of the lift of the holonomy along the circle is `-2`. -/
theorem trace_circle (M : SL(2, ℝ)) (h : IsHolonomyLift (id : ℍ → ℍ) (id : ℍ → ℍ) circle M) :
    Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ) = -2 := by
  rw [isHolonomyLift_id_unique circle M (-1) h isHolonomyLift_circle]
  simp

/-- The identity matrix is not the lift of the holonomy along the circle, although it has the
same image in `PSL(2, ℝ)` as the lift: the sign is part of the notion. -/
theorem not_isHolonomyLift_circle_one :
    ¬ IsHolonomyLift (id : ℍ → ℍ) (id : ℍ → ℍ) circle 1 := by
  intro h
  have h1 := isHolonomyLift_id_unique circle 1 (-1) h isHolonomyLift_circle
  have h2 := congrArg (fun A : SL(2, ℝ) => A 0 0) h1
  simp at h2
  norm_num at h2

/-! ### The circle run twice -/

/-- The circle of centre `i` through `2 i`, run twice in unit time. -/
noncomputable def doubleCircle (t : ℝ) : ℍ := rot (2 * Real.pi * t) • twoI

/-- Along the circle run twice the lift of the holonomy is the identity matrix: the sign
`(-1) ^ 2`, and not the image in `PSL(2, ℝ)`, is what the notion records. -/
theorem isHolonomyLift_doubleCircle :
    IsHolonomyLift (id : ℍ → ℍ) (id : ℍ → ℍ) doubleCircle 1 := by
  have hadd : ∀ t s : ℝ, rot (2 * Real.pi * (t + s)) = rot (2 * Real.pi * t) *
      rot (2 * Real.pi * s) := fun t s => by rw [mul_add, rot_add]
  refine ⟨UniformizationSanity.isDevelopment_id, fun t => ?_, doubleCircle,
    continuous_of_coe _ (contDiff_rot_smul (n := 1) (2 * Real.pi) twoI).continuous, fun _ => rfl,
    contDiff_rot_smul (2 * Real.pi) twoI, ?_, ?_⟩
  · unfold doubleCircle
    rw [mul_add, mul_one, rot_add, rot_two_pi, mul_one]
  · exact deriv_rot_smul_ne_zero (2 * Real.pi) (by positivity) twoI twoI_ne_I
  · have h := isTangentLift_flow (fun u => rot (2 * Real.pi * u))
      (continuous_rot.comp (continuous_const.mul continuous_id)) (by simp [rot_zero]) hadd twoI
    rw [mul_one, rot_two_pi] at h
    exact h

/-! ### Curves without a lift -/

/-- A curve that is not closed has no lift of the holonomy: here a horizontal line. -/
theorem not_isHolonomyLift_line (M : SL(2, ℝ)) :
    ¬ IsHolonomyLift (id : ℍ → ℍ) (id : ℍ → ℍ) (fun t => trans t • UpperHalfPlane.I) M := by
  rintro ⟨-, hper, -⟩
  have h := congrArg (fun w : ℍ => (w : ℂ)) (hper 0)
  simp only [trans_smul_coe] at h
  have h2 := congrArg Complex.re h
  simp at h2

/-- A constant curve is closed but not immersed: it has no lift of the holonomy. -/
theorem not_isHolonomyLift_const (z : ℍ) (M : SL(2, ℝ)) :
    ¬ IsHolonomyLift (id : ℍ → ℍ) (id : ℍ → ℍ) (fun _ => z) M := by
  rintro ⟨-, -, c, -, hc, -, hreg, -⟩
  have e : c = fun _ => z := funext hc
  rw [e] at hreg
  exact hreg 0 (by simp)

/-- The translation `z ↦ z + i` of the upper half-plane into itself. -/
noncomputable def shift (z : ℍ) : ℍ :=
  ⟨(z : ℂ) + Complex.I, by
    have := z.im_pos
    simp only [Complex.add_im, Complex.I_im, UpperHalfPlane.coe_im]
    linarith⟩

/-- The translation `z ↦ z + i` maps the upper half-plane onto a smaller half-plane: it is not a
covering map of the upper half-plane, so it is not the projection of a developing map, and no
curve has a lift of the holonomy for it. -/
theorem not_isHolonomyLift_shift (γ : ℝ → ℍ) (M : SL(2, ℝ)) :
    ¬ IsHolonomyLift shift (id : ℍ → ℍ) γ M :=
  fun h => UniformizationSanity.not_isDevelopment_shift h.1

/-- Without the immersion hypothesis the direction cannot be followed: for a constant curve
every rotation matrix about the point satisfies the condition on the path, so the matrix is
not determined. -/
theorem isTangentLift_const_rot (φ : ℝ) :
    IsTangentLift (fun _ => UpperHalfPlane.I) (rot φ) :=
  ⟨fun t => rot (φ * t), continuous_rot.comp (continuous_const.mul continuous_id),
    by simp [rot_zero], by simp, fun t _ => ⟨rot_smul_I _, 1, one_pos, by simp⟩⟩

/-! ### Moving and reversing the curve -/

/-- A Möbius transformation `A` applied to the curve conjugates the matrix by `A`. -/
theorem isTangentLift_smul (A : SL(2, ℝ)) (c : ℝ → ℍ)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun s => (c s : ℂ)) t) (M : SL(2, ℝ))
    (h : IsTangentLift c M) : IsTangentLift (fun t => A • c t) (A * M * A⁻¹) := by
  have hd0 := hd 0 (by simp)
  have hd0' : DifferentiableAt ℝ (fun s => ((A • c s : ℍ) : ℂ)) 0 :=
    (hasDerivAt_sl2_smul A c _ 0 hd0.hasDerivAt).differentiableAt
  obtain ⟨g, hg, h0, h1, H⟩ := (isTangentLift_iff c hd0 M).mp h
  refine (isTangentLift_iff _ hd0' _).mpr ⟨fun t => A * g t * A⁻¹,
    (continuous_const.mul hg).mul continuous_const, by simp [h0], by simp [h1], fun t ht => ?_⟩
  obtain ⟨hz, μ, hμ, hv⟩ := H t ht
  refine ⟨?_, μ, hμ, tangent_conj A (g t) c t μ (hd 0 (by simp)) (hd t ht) hz hv⟩
  rw [mul_smul, mul_smul, inv_smul_smul, hz]

/-- The curve run backwards gives the inverse matrix. -/
theorem isTangentLift_reverse (c : ℝ → ℍ) (hd0 : DifferentiableAt ℝ (fun s => (c s : ℂ)) 0)
    (hd1 : DifferentiableAt ℝ (fun s => (c s : ℂ)) 1) (M : SL(2, ℝ)) (h : IsTangentLift c M) :
    IsTangentLift (fun t => c (1 - t)) M⁻¹ := by
  have hd0' : DifferentiableAt ℝ (fun s => ((c (1 - s) : ℍ) : ℂ)) 0 := by
    have h1 : DifferentiableAt ℝ (fun s => (c s : ℂ)) (1 - 0) := by simpa using hd1
    exact h1.comp 0 (by fun_prop)
  obtain ⟨g, hg, h0, h1, H⟩ := (isTangentLift_iff c hd0 M).mp h
  obtain ⟨hz1, μ1, hμ1, hv1⟩ := H 1 (by simp)
  refine (isTangentLift_iff _ hd0' _).mpr ⟨fun t => g (1 - t) * (g 1)⁻¹,
    (hg.comp (continuous_const.sub continuous_id)).mul continuous_const, by simp,
    by simp [h0, h1], fun t ht => ?_⟩
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hzt, μt, hμt, hvt⟩ := H (1 - t) ht'
  obtain ⟨k1, k2⟩ := tangent_reverse c (g 1) (g (1 - t)) t μ1 μt hμ1 hz1 hzt hv1 hvt
  exact ⟨k1, μt / μ1, div_pos hμt hμ1, k2⟩

/-- The matrix does not depend on the speed at which the curve is run: after an increasing
change of parameter `ρ` that fixes `0` and `1`, the same path of matrices, run at the new speed,
follows the direction.  The velocity at time `0` is then carried to a positive multiple of the
velocity at time `t`, in general not to this velocity itself. -/
theorem isTangentLift_comp (c : ℝ → ℍ)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun s => (c s : ℂ)) t)
    (ρ : ℝ → ℝ) (hρ : Differentiable ℝ ρ) (hpos : ∀ t, 0 < deriv ρ t) (h0 : ρ 0 = 0)
    (h1 : ρ 1 = 1) (M : SL(2, ℝ)) (h : IsTangentLift c M) :
    IsTangentLift (fun t => c (ρ t)) M := by
  obtain ⟨g, hg, hg0, hg1, H⟩ := h
  have hmono : Monotone ρ := (strictMono_of_deriv_pos hpos).monotone
  refine ⟨fun t => g (ρ t), hg.comp hρ.continuous, by simp [h0, hg0], by simp [h1, hg1],
    fun t ht => ?_⟩
  have hρt : ρ t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by rw [← h0]; exact hmono ht.1, by rw [← h1]; exact hmono ht.2⟩
  obtain ⟨hz, μ, hμ, hv⟩ := H (ρ t) hρt
  have hp0 := hpos 0
  have hpt := hpos t
  refine ⟨by simpa [h0] using hz, μ * deriv ρ 0 / deriv ρ t, by positivity, ?_⟩
  have hF : HasDerivAt (fun u => ((g (ρ t) • c u : ℍ) : ℂ))
      (deriv (fun u => ((g (ρ t) • c u : ℍ) : ℂ)) 0) (ρ 0) := by
    rw [h0]
    exact (hasDerivAt_sl2_smul (g (ρ t)) c _ 0
      (hd 0 (by simp)).hasDerivAt).differentiableAt.hasDerivAt
  have e1 : deriv (fun s => ((g (ρ t) • c (ρ s) : ℍ) : ℂ)) 0 =
      deriv ρ 0 • deriv (fun u => ((g (ρ t) • c u : ℍ) : ℂ)) 0 :=
    (hF.scomp 0 (hρ 0).hasDerivAt).deriv
  have e2 : deriv (fun s => ((c (ρ s) : ℍ) : ℂ)) t =
      deriv ρ t • deriv (fun u => (c u : ℂ)) (ρ t) :=
    ((hd (ρ t) hρt).hasDerivAt.scomp t (hρ t).hasDerivAt).deriv
  rw [e1, e2, hv]
  have hne : ((deriv ρ t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpt.ne'
  simp only [Complex.real_smul]
  push_cast
  field_simp

/-! ### The holonomy of a uniformised surface -/

section Uniformised

variable {S : Type*} [TopologicalSpace S]

/-- The lift of the holonomy does lift the holonomy: on a surface uniformised by the group `Δ`,
the matrix obtained along a lift `c` of the closed curve `γ` is, up to sign, an element `A` of
`Δ`, the covering transformation that carries `c t` to `c (t + 1)`. -/
theorem exists_deck (Δ : Subgroup SL(2, ℝ)) (p : ℍ → S) (hp : IsUniformization Δ p) (γ : ℝ → S)
    (hper : ∀ t, γ (t + 1) = γ t) (c : ℝ → ℍ) (hc : ∀ t, p (c t) = γ t)
    (hsm : ContDiff ℝ 1 (fun t => (c t : ℂ))) (hreg : ∀ t, deriv (fun s => (c s : ℂ)) t ≠ 0)
    (M : SL(2, ℝ)) (hM : IsTangentLift c M) :
    ∃ A ∈ Δ, (A = M ∨ A = -M) ∧ ∀ t, A • c t = c (t + 1) := by
  obtain ⟨-, -, hloc, hfib⟩ := hp
  have hp01 : p (c 0) = p (c 1) := by
    rw [hc 0, hc 1]
    simpa using (hper 0).symm
  obtain ⟨A, hAΔ, hA0⟩ := (hfib (c 0) (c 1)).mp hp01
  have hAp : ∀ u, p (A • u) = p u := fun u => ((hfib u (A • u)).mpr ⟨A, hAΔ, rfl⟩).symm
  have hcont : Continuous c := continuous_of_coe c hsm.continuous
  have hlift : (fun t => A • c t) = fun t => c (t + 1) :=
    lift_unique p hloc _ _ (hcont.const_smul A)
      (hcont.comp (continuous_id.add continuous_const))
      (fun t => by rw [hAp, hc t, hc (t + 1), hper]) 0 (by simpa using hA0)
  have hd0 : DifferentiableAt ℝ (fun s => (c s : ℂ)) 0 :=
    (hsm.differentiable (by simp)) 0
  have e1 := deriv_sl2_smul A c 0 hd0
  have e2 : deriv (fun s => ((A • c s : ℍ) : ℂ)) 0 = deriv (fun s => (c s : ℂ)) 1 := by
    have e3 : (fun s => ((A • c s : ℍ) : ℂ)) = fun s => ((c (s + 1) : ℍ) : ℂ) := by
      funext s
      exact congrArg _ (congrFun hlift s)
    rw [e3]
    have e4 := deriv_comp_add_const (fun s => (c s : ℂ)) 1 0
    simpa using e4
  obtain ⟨g, -, -, h1, H⟩ := (isTangentLift_iff c hd0 M).mp hM
  obtain ⟨hz, μ, hμ, hv⟩ := H 1 (by simp)
  rw [h1] at hz hv
  have hfix : (M⁻¹ * A) • c 0 = c 0 := by
    rw [mul_smul, hA0, ← hz, inv_smul_smul]
  have hpm : M⁻¹ * A = 1 ∨ M⁻¹ * A = -1 := by
    refine sl2_eq_one_or_neg_one_of_fix _ (c 0) hfix μ hμ ?_
    have hden := sl2_denom_mul M⁻¹ A (c 0)
    have hinv := sl2_denom_inv M (c 0)
    rw [hA0, ← hz] at hden
    have hMne := sl2_denom_ne_zero M (c 0)
    have hAne := sl2_denom_ne_zero A (c 0)
    have e5 : ((M⁻¹ 1 0 : ℝ) : ℂ) * ((M • c 0 : ℍ) : ℂ) + ((M⁻¹ 1 1 : ℝ) : ℂ) =
        (((M 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((M 1 1 : ℝ) : ℂ))⁻¹ :=
      eq_inv_of_mul_eq_one_left hinv
    rw [hden, e5]
    rw [← e2, e1] at hv
    have hne := hreg 0
    generalize ((M 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((M 1 1 : ℝ) : ℂ) = DM at hMne hv ⊢
    generalize ((A 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((A 1 1 : ℝ) : ℂ) = DA at hAne hv ⊢
    generalize deriv (fun s => (c s : ℂ)) 0 = v at hne hv
    have key : (μ : ℂ) * DM ^ 2 = DA ^ 2 := by
      have h3 : DA ^ 2 * v = (μ * DM ^ 2) * v := by
        calc DA ^ 2 * v = DA ^ 2 * (μ * DM ^ 2 * (v / DA ^ 2)) := by rw [← hv]
          _ = (μ * DM ^ 2) * v := by field_simp
      exact (mul_right_cancel₀ hne h3).symm
    field_simp
    linear_combination -key
  refine ⟨A, hAΔ, ?_, fun t => congrFun hlift t⟩
  rcases hpm with h | h
  · left
    have := congrArg (fun x => M * x) h
    simpa using this
  · right
    have := congrArg (fun x => M * x) h
    simpa using this

/-- On a uniformised surface the matrix obtained along a lift `c` of the closed curve `γ` acts
as the covering transformation that carries `c t` to `c (t + 1)`. -/
theorem isTangentLift_deck (Δ : Subgroup SL(2, ℝ)) (p : ℍ → S) (hp : IsUniformization Δ p)
    (γ : ℝ → S) (hper : ∀ t, γ (t + 1) = γ t) (c : ℝ → ℍ) (hc : ∀ t, p (c t) = γ t)
    (hsm : ContDiff ℝ 1 (fun t => (c t : ℂ))) (hreg : ∀ t, deriv (fun s => (c s : ℂ)) t ≠ 0)
    (M : SL(2, ℝ)) (hM : IsTangentLift c M) (t : ℝ) : c (t + 1) = M • c t := by
  obtain ⟨A, -, hAM, hA⟩ := exists_deck Δ p hp γ hper c hc hsm hreg M hM
  rw [← hA t]
  rcases hAM with h | h
  · rw [h]
  · rw [h, neg_smul_eq]

/-- The source's description: the lift of the holonomy along a closed curve of a surface
uniformised by the group `Δ` is a matrix of `Δ` or the opposite of one, so it lifts to
`SL(2, ℝ)` an element of the image of `Δ` in `PSL(2, ℝ)`, the holonomy of the curve. -/
theorem isHolonomyLift_mem (Δ : Subgroup SL(2, ℝ)) (p : ℍ → S) (hp : IsUniformization Δ p)
    (γ : ℝ → S) (M : SL(2, ℝ)) (h : IsHolonomyLift p (id : ℍ → ℍ) γ M) : M ∈ Δ ∨ -M ∈ Δ := by
  obtain ⟨-, hper, c, -, hc, hsm, hreg, hM⟩ := h
  obtain ⟨A, hAΔ, hAM, -⟩ := exists_deck Δ p hp γ hper c hc hsm hreg M hM
  rcases hAM with h | h
  · left
    rwa [← h]
  · right
    rwa [← h]

/-- On a uniformised surface, with the uniformising projection and the identity as developing
map, the development condition holds by itself: the matrix is obtained along a lift of the
curve to the upper half-plane, the universal covering of the surface. -/
theorem isHolonomyLift_iff_of_isUniformization (Δ : Subgroup SL(2, ℝ)) (p : ℍ → S)
    (hp : IsUniformization Δ p) (γ : ℝ → S) (M : SL(2, ℝ)) :
    IsHolonomyLift p (id : ℍ → ℍ) γ M ↔ Function.Periodic γ 1 ∧
      ∃ κ : ℝ → ℍ, Continuous κ ∧ (∀ t, p (κ t) = γ t) ∧ ContDiff ℝ 1 (fun t => (κ t : ℂ)) ∧
        (∀ t, deriv (fun s => (κ s : ℂ)) t ≠ 0) ∧ IsTangentLift κ M :=
  ⟨fun h => h.2, fun h => ⟨UniformizationSanity.isDevelopment_of_isUniformization Δ p hp, h⟩⟩

end Uniformised

/-! ### Independence of the lift of the curve -/

section Development

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- Two lifts of the holonomy along the same closed curve are conjugate: the lift of the curve
to the covering space can be chosen in any way, and the matrix changes by the holonomy of a
covering transformation. -/
theorem isHolonomyLift_conj (π : X → S) (dev : X → ℍ) (γ : ℝ → S) (M M' : SL(2, ℝ))
    (h : IsHolonomyLift π dev γ M) (h' : IsHolonomyLift π dev γ M') :
    ∃ A : SL(2, ℝ), M' = A * M * A⁻¹ := by
  obtain ⟨hdev, -, c, hcont, hc, hsm, -, hM⟩ := h
  obtain ⟨-, -, c', hcont', hc', -, hreg', hM'⟩ := h'
  obtain ⟨φ, A, hφ0, hφπ, hφdev⟩ := hdev.2.2.2 (c 0) (c' 0) (by rw [hc 0, hc' 0])
  have hlift : (fun t => φ (c t)) = c' :=
    hdev.1.eq_of_comp_eq (φ.continuous.comp hcont) hcont'
      (funext fun t => by simp [hφπ, hc, hc']) 0 hφ0
  have hconj := isTangentLift_smul A (fun t => dev (c t))
    (fun t _ => (hsm.differentiable (by simp)) t) M hM
  have e : (fun t => A • dev (c t)) = fun t => dev (c' t) := by
    funext t
    rw [← hlift, hφdev]
  rw [e] at hconj
  exact ⟨A, isTangentLift_unique _ (fun t _ => hreg' t) M' _ hM' hconj⟩

/-- The trace of the lift of the holonomy depends on the closed curve alone. -/
theorem isHolonomyLift_trace_eq (π : X → S) (dev : X → ℍ) (γ : ℝ → S) (M M' : SL(2, ℝ))
    (h : IsHolonomyLift π dev γ M) (h' : IsHolonomyLift π dev γ M') :
    Matrix.trace (M' : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨A, hA⟩ := isHolonomyLift_conj π dev γ M M' h h'
  rw [hA, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
  simp

/-- The closed curve run backwards gives the inverse matrix. -/
theorem isHolonomyLift_reverse (π : X → S) (dev : X → ℍ) (γ : ℝ → S) (M : SL(2, ℝ))
    (h : IsHolonomyLift π dev γ M) : IsHolonomyLift π dev (fun t => γ (-t)) M⁻¹ := by
  obtain ⟨hdev, hper, c, hcont, hc, hsm, hreg, hM⟩ := h
  have hd : Differentiable ℝ (fun t => (dev (c t) : ℂ)) := hsm.differentiable (by simp)
  refine ⟨hdev, fun t => ?_, fun t => c (1 - t), hcont.comp (continuous_const.sub continuous_id),
    fun t => ?_, hsm.comp (contDiff_const.sub contDiff_id), fun t => ?_,
    isTangentLift_reverse _ (hd 0) (hd 1) M hM⟩
  · show γ (-(t + 1)) = γ (-t)
    rw [← hper (-(t + 1))]
    congr 1
    ring
  · show π (c (1 - t)) = γ (-t)
    rw [hc, ← hper (-t)]
    congr 1
    ring
  · have h1 : HasDerivAt (fun s => (dev (c (1 - s)) : ℂ))
        (-(deriv (fun s => (dev (c s) : ℂ)) (1 - t))) t := by
      have h2 := ((hd (1 - t)).hasDerivAt).scomp t ((hasDerivAt_id t).const_sub 1)
      have e : (-1 : ℝ) • deriv (fun s => (dev (c s) : ℂ)) (1 - t) =
          -(deriv (fun s => (dev (c s) : ℂ)) (1 - t)) := by simp
      rw [← e]
      exact h2
    rw [h1.deriv]
    exact neg_ne_zero.mpr (hreg _)

/-- The trace does not depend on the direction in which the closed curve is run. -/
theorem isHolonomyLift_trace_reverse (π : X → S) (dev : X → ℍ) (γ : ℝ → S) (M M' : SL(2, ℝ))
    (h : IsHolonomyLift π dev γ M) (h' : IsHolonomyLift π dev (fun t => γ (-t)) M') :
    Matrix.trace (M' : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [isHolonomyLift_trace_eq π dev _ M⁻¹ M' (isHolonomyLift_reverse π dev γ M h) h',
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two_of,
    Matrix.trace_fin_two, add_comm]

/-- The lift of the holonomy does not depend on the parametrisation of the closed curve: an
increasing change of parameter `ρ` with `ρ 0 = 0` and `ρ (t + 1) = ρ t + 1` gives the same
matrix. -/
theorem isHolonomyLift_comp (π : X → S) (dev : X → ℍ) (γ : ℝ → S) (M : SL(2, ℝ))
    (h : IsHolonomyLift π dev γ M) (ρ : ℝ → ℝ) (hρ : ContDiff ℝ 1 ρ)
    (hpos : ∀ t, 0 < deriv ρ t) (h0 : ρ 0 = 0) (hper : ∀ t, ρ (t + 1) = ρ t + 1) :
    IsHolonomyLift π dev (fun t => γ (ρ t)) M := by
  obtain ⟨hdev, hγ, κ, hcont, hκ, hsm, hreg, hM⟩ := h
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hd : Differentiable ℝ (fun t => (dev (κ t) : ℂ)) := hsm.differentiable (by simp)
  refine ⟨hdev, fun t => ?_, fun t => κ (ρ t), hcont.comp hρ.continuous, fun t => hκ (ρ t),
    hsm.comp hρ, fun t => ?_,
    isTangentLift_comp _ (fun t _ => hd t) ρ hρd hpos h0 (by simpa [h0] using hper 0) M hM⟩
  · show γ (ρ (t + 1)) = γ (ρ t)
    rw [hper, hγ]
  · have e : deriv (fun s => (dev (κ (ρ s)) : ℂ)) t =
        deriv ρ t • deriv (fun u => (dev (κ u) : ℂ)) (ρ t) :=
      ((hd (ρ t)).hasDerivAt.scomp t (hρd t).hasDerivAt).deriv
    rw [e]
    exact smul_ne_zero (hpos t).ne' (hreg _)

end Development

/-! ### The circle at a varying speed -/

/-- A change of parameter of varying speed: `t + sin (2 π t) / (4 π)`. -/
noncomputable def wobble (t : ℝ) : ℝ := t + Real.sin (2 * Real.pi * t) / (4 * Real.pi)

/-- The speed of the change of parameter is `1 + cos (2 π t) / 2`: it is `3 / 2` at time `0`
and `1 / 2` at time `1 / 2`. -/
theorem hasDerivAt_wobble (t : ℝ) :
    HasDerivAt wobble (1 + Real.cos (2 * Real.pi * t) / 2) t := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h1).div_const (4 * Real.pi)
  have h3 := (hasDerivAt_id t).add h2
  have e : 1 + Real.cos (2 * Real.pi * t) * (2 * Real.pi) / (4 * Real.pi) =
      1 + Real.cos (2 * Real.pi * t) / 2 := by
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [← e]
  exact h3

/-- The circle run once at a varying speed, three times faster at time `0` than at time
`1 / 2`, still gives the matrix `-1`: no Möbius transformation carries the velocity at time `0`
to the velocity at time `1 / 2`, only to a positive multiple of it. -/
theorem isHolonomyLift_circle_wobble :
    IsHolonomyLift (id : ℍ → ℍ) (id : ℍ → ℍ) (fun t => circle (wobble t)) (-1) := by
  have hderiv : deriv wobble = fun t => 1 + Real.cos (2 * Real.pi * t) / 2 :=
    funext fun t => (hasDerivAt_wobble t).deriv
  refine isHolonomyLift_comp _ _ _ _ isHolonomyLift_circle wobble ?_ (fun t => ?_) ?_
    (fun t => ?_)
  · unfold wobble
    fun_prop
  · rw [hderiv]
    have := Real.neg_one_le_cos (2 * Real.pi * t)
    linarith
  · simp [wobble]
  · unfold wobble
    rw [mul_add, mul_one, Real.sin_add_two_pi]
    ring

/-! ### Closed orbits in quotients of the upper half-plane -/

/-- The orbit of a point under a one-parameter group `g` closes up in the quotient of the upper
half-plane by the group generated by `g 1`, when this group moves no point to a nearby point,
and `g 1` is a lift of the holonomy along it. -/
theorem isHolonomyLift_flow (g : ℝ → SL(2, ℝ)) (hc : Continuous g) (hg0 : g 0 = 1)
    (hadd : ∀ t s, g (t + s) = g t * g s) (M : SL(2, ℝ)) (hM : g 1 = M)
    (hw : ∀ z : ℍ, ∃ U ∈ nhds z, ∀ k : Subgroup.zpowers M, ∀ u ∈ U, k • u ∈ U → k • u = u)
    (z : ℍ) (v : ℂ)
    (h : HasDerivAt (fun u => ((g u • z : ℍ) : ℂ)) v 0) (hv : v ≠ 0)
    (hsm : ContDiff ℝ 1 (fun u => ((g u • z : ℍ) : ℂ))) :
    IsHolonomyLift (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers M) ℍ)) (id : ℍ → ℍ)
      (fun t => Quotient.mk _ (g t • z)) M := by
  subst hM
  refine ⟨UniformizationSanity.isDevelopment_of_isUniformization _ _
      (UniformizationSanity.isUniformization_quotient _ hw),
    fun t => ?_, fun t => g t • z, continuous_of_coe _ hsm.continuous, fun t => rfl, hsm,
    deriv_flow_ne_zero g hg0 hadd z v h hv, isTangentLift_flow g hc hg0 hadd z⟩
  apply Quotient.sound
  refine ⟨⟨g 1, Subgroup.mem_zpowers _⟩, ?_⟩
  change g 1 • g t • z = g (t + 1) • z
  rw [← mul_smul, ← hadd, add_comm]

/-- A closed geodesic: in the quotient of the upper half-plane by the dilation `z ↦ exp ℓ * z`,
the image of the vertical half-line through `i` is a closed curve, and the lift of the holonomy
along it is the diagonal matrix with entries `exp (ℓ / 2)` and `exp (-ℓ / 2)`. -/
theorem isHolonomyLift_geodesic (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    IsHolonomyLift (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (dil (ℓ / 2))) ℍ))
      (id : ℍ → ℍ) (fun t => Quotient.mk _ (dil (ℓ / 2 * t) • UpperHalfPlane.I))
      (dil (ℓ / 2)) := by
  refine isHolonomyLift_flow (fun u => dil (ℓ / 2 * u))
    (continuous_dil.comp (continuous_const.mul continuous_id)) (by simp [dil_zero])
    (fun t s => by rw [mul_add, dil_add]) _ (by simp)
    (dil_wandering (ℓ / 2) (div_ne_zero hℓ two_ne_zero)) UpperHalfPlane.I _
    (hasDerivAt_dil_smul_zero (ℓ / 2) UpperHalfPlane.I) ?_ (contDiff_dil_smul (ℓ / 2) _)
  have h2 : ((ℓ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_ne_zero hℓ two_ne_zero)
  exact mul_ne_zero (mul_ne_zero two_ne_zero h2) (by simp)

/-- The trace along the closed geodesic is `exp (ℓ / 2) + exp (-ℓ / 2)`; it is positive, and
`ℓ` is recovered as the logarithm of the ratio of the two eigenvalues. -/
theorem trace_dil (s : ℝ) :
    Matrix.trace (dil s : Matrix (Fin 2) (Fin 2) ℝ) = Real.exp s + Real.exp (-s) := by
  simp [dil_apply, Matrix.trace_fin_two]

/-- The number `ℓ` is the length of the closed geodesic: the dilation moves the point `i` by
the hyperbolic distance `|ℓ|`. -/
theorem dist_dil (ℓ : ℝ) :
    dist (dil (ℓ / 2) • UpperHalfPlane.I) UpperHalfPlane.I = |ℓ| := by
  have hco : ((dil (ℓ / 2) • UpperHalfPlane.I : ℍ) : ℂ) = (Real.exp ℓ : ℂ) * Complex.I := by
    rw [dil_smul_coe, UpperHalfPlane.coe_I]
    congr 3
    ring
  have hre : (dil (ℓ / 2) • UpperHalfPlane.I : ℍ).re = (UpperHalfPlane.I : ℍ).re := by
    change ((dil (ℓ / 2) • UpperHalfPlane.I : ℍ) : ℂ).re = ((UpperHalfPlane.I : ℍ) : ℂ).re
    rw [hco]
    simp
  have him : (dil (ℓ / 2) • UpperHalfPlane.I : ℍ).im = Real.exp ℓ := by
    change ((dil (ℓ / 2) • UpperHalfPlane.I : ℍ) : ℂ).im = Real.exp ℓ
    rw [hco, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re]
    ring
  rw [UpperHalfPlane.dist_of_re_eq hre, him]
  simp

/-- A horocycle around a cusp: in the quotient of the upper half-plane by the translation
`z ↦ z + 1`, the image of the horizontal line through `i` is a closed curve, and the lift of the
holonomy along it is the unipotent matrix with upper right entry `1`. -/
theorem isHolonomyLift_horocycle :
    IsHolonomyLift (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (trans 1)) ℍ))
      (id : ℍ → ℍ) (fun t => Quotient.mk _ (trans t • UpperHalfPlane.I)) (trans 1) := by
  have h := isHolonomyLift_flow (fun u => trans (1 * u))
    (continuous_trans.comp (continuous_const.mul continuous_id)) (by simp [trans_zero])
    (fun t s => by rw [mul_add, trans_add]) (trans 1) (by simp) trans_wandering
    UpperHalfPlane.I _
    (hasDerivAt_trans_smul_zero 1 UpperHalfPlane.I) (by simp) (contDiff_trans_smul 1 _)
  simpa using h

/-- The trace along a horocycle around a cusp is `2`, not `-2`. -/
theorem trace_trans (b : ℝ) : Matrix.trace (trans b : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  simp [trans_apply, Matrix.trace_fin_two]
  norm_num

end HolonomyLiftSanity

end Teichmuller
