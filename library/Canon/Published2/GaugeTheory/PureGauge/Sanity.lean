/-
Tests for pure gauge connections.
-/
import Canon.Published2.GaugeTheory.PureGauge
import Canon.Gauge.GaugeEquivalence.Sanity
import Canon.Gauge.LieGaugeTransform.Sanity
import Canon.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Gauge.TorsionExistence.RayTransport
import Canon.Lemmas.Gauge.VectorSpace

/-!
# Tests for pure gauge connections

The form `g⁻¹ dg`.  It is the connection to which the gauge transformation `g` carries the trivial
one.  For the Lie group of the invertible elements of a complete algebra it is the pull-back by `g`
of the left Maurer–Cartan form, and the gauge transform of the connection zero in the sense of
`LieGroup.gaugeTransform`.  It is zero for constant maps, does not change when `g` is multiplied by
a constant on the left, and changes by the rule `(g h)⁻¹ d(g h) = h⁻¹ (g⁻¹ dg) h + h⁻¹ dh` for a
product.  The exponential `t ↦ exp (t X)` has the form `X dt`, and an example on the plane shows on
which side the inverse stands.

Pure gauge on an open set.  On a vector space a flat `U(n)`-connection is pure gauge near each
point.  The connection `x X dy` on the plane, with curvature `X dx ∧ dy`, is pure gauge on no
non-empty open set.  On a connected open set two maps for the same connection differ by a constant
factor on the left, and on the whole manifold they are the gauge transformations that carry the
trivial connection to it.
-/

namespace Published2.GaugeTheory.PureGaugeSanity

open Gauge Gauge.GaugeEquivalenceSanity Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-! ### The form -/

/-- Value. On a tangent vector `v` the form is `g⁻¹ dg v`: multiplied by `g` it is the derivative
of `g` along `v`. -/
theorem mul_pureGauge_apply {g : M → 𝔸} {x : M} (hg : IsUnit (g x)) (v : TangentSpace I x) :
    g x * pureGauge I g x ![v] = mvfderiv I g x v := by
  show g x * (Ring.inverse (g x) * mvfderiv I g x v) = _
  rw [← mul_assoc, Ring.mul_inverse_cancel _ hg, one_mul]

omit [NormedAlgebra ℝ 𝔸] in
/-- On a vector space the derivative of a function is the usual one. -/
theorem mvfderiv_vectorSpace_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E → V) (x v : E) : mvfderiv 𝓘(ℝ, E) f x v = fderiv ℝ f x v := by
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x v = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- Property. The form `g⁻¹ dg` is the connection to which the gauge transformation `g` carries the
trivial connection. -/
theorem carries_trivial_iff [IsManifold I ∞ M] (g : GaugeTransformation I M G)
    (A : Connection I M G) :
    g.Carries (Connection.trivial I M G) A ↔ A.toFun = pureGauge I g.toFun := by
  have h0 : ∀ (x : M) (v : TangentSpace I x), Connection.trivial I M G x ![v] = 0 := fun _ _ => rfl
  constructor
  · intro h
    funext x
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [hw]
    refine (h x (w 0)).trans ?_
    rw [h0, mul_zero, zero_mul, zero_add]
    rfl
  · intro h x v
    rw [h0, mul_zero, zero_mul, zero_add, h]
    rfl

/-- Property. For the Lie group of the invertible elements of a complete algebra the form is the
pull-back by `g` of the left Maurer–Cartan form. -/
theorem pureGauge_eq_leftMaurerCartan [CompleteSpace 𝔸] {g : M → 𝔸ˣ} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x) (v : TangentSpace I x) :
    pureGauge I (fun y => (g y : 𝔸)) x ![v] =
      LieGroup.leftMaurerCartan 𝓘(ℝ, 𝔸) (g x) ![mfderiv I 𝓘(ℝ, 𝔸) g x v] := by
  have h1 := (Units.mfderiv_mul_left_apply (𝕜 := ℝ) (g x)⁻¹ (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v)).trans
    (congrArg (fun r : 𝔸 => (((g x)⁻¹ : 𝔸ˣ) : 𝔸) * r) (Units.mfderiv_val_comp_apply hg v))
  have h2 : pureGauge I (fun y => (g y : 𝔸)) x ![v] =
      (((g x)⁻¹ : 𝔸ˣ) : 𝔸) * mvfderiv I (fun y => (g y : 𝔸)) x v := by
    rw [← Ring.inverse_unit]
    rfl
  exact h2.trans h1.symm

/-- Property. For the Lie group of the invertible elements of a complete algebra the form is the
gauge transform of the connection zero by `g`. -/
theorem pureGauge_eq_gaugeTransform [IsManifold I ∞ M] [CompleteSpace 𝔸]
    (g : C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸ˣ⟯) (x : M) (v : TangentSpace I x) :
    pureGauge I (fun y => (g y : 𝔸)) x ![v] = LieGroup.gaugeTransform 𝓘(ℝ, 𝔸) I 0 g x v := by
  refine Eq.trans ?_
    (LieGroup.GaugeTransformSanity.gaugeTransform_units_apply (fun _ => 0) g x v).symm
  have h2 : pureGauge I (fun y => (g y : 𝔸)) x ![v] =
      (((g x)⁻¹ : 𝔸ˣ) : 𝔸) * mvfderiv I (fun y => (g y : 𝔸)) x v := by
    rw [← Ring.inverse_unit]
    rfl
  rw [h2]
  simp only [zero_apply, mul_zero, zero_mul, zero_add]
  rfl

/-- The derivative of a product of two functions with values in the algebra. -/
theorem mvfderiv_mul_apply {g h : M → 𝔸} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x)
    (hh : MDifferentiableAt I 𝓘(ℝ, 𝔸) h x) (v : TangentSpace I x) :
    mvfderiv I (fun y => g y * h y) x v = g x * mvfderiv I h x v + mvfderiv I g x v * h x := by
  have h1 := hg.hasMFDerivAt.mul' hh.hasMFDerivAt
  have h2 : mfderiv I 𝓘(ℝ, 𝔸) (fun y => g y * h y) x = _ := h1.mfderiv
  show NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) (fun y => g y * h y) x v) = _
  rw [h2]
  rfl

/-- Property. The form of a product of two maps:
`(g h)⁻¹ d(g h) = h⁻¹ (g⁻¹ dg) h + h⁻¹ dh`. -/
theorem pureGauge_mul {g h : M → 𝔸} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x)
    (hh : MDifferentiableAt I 𝓘(ℝ, 𝔸) h x) (hgu : IsUnit (g x)) (hhu : IsUnit (h x))
    (v : TangentSpace I x) :
    pureGauge I (fun y => g y * h y) x ![v] =
      Ring.inverse (h x) * pureGauge I g x ![v] * h x + pureGauge I h x ![v] := by
  have h1 := mul_pureGauge_apply (I := I) (g := fun y => g y * h y) (hgu.mul hhu) v
  rw [mvfderiv_mul_apply hg hh, ← mul_pureGauge_apply hgu, ← mul_pureGauge_apply hhu] at h1
  refine (hgu.mul hhu).mul_left_cancel (h1.trans ?_)
  have h2 : h x * Ring.inverse (h x) = 1 := Ring.mul_inverse_cancel _ hhu
  calc g x * (h x * pureGauge I h x ![v]) + g x * pureGauge I g x ![v] * h x
      = g x * (h x * Ring.inverse (h x)) * pureGauge I g x ![v] * h x +
        g x * h x * pureGauge I h x ![v] := by rw [h2]; noncomm_ring
    _ = _ := by noncomm_ring

/-- Property. The form of a constant map is zero, and a constant factor on the left does not change
the form of a map. -/
theorem pureGauge_const_mul (a : 𝔸ˣ) {g : M → 𝔸} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x)
    (hgu : IsUnit (g x)) (v : TangentSpace I x) :
    pureGauge I (fun _ : M => (a : 𝔸)) x ![v] = 0 ∧
      pureGauge I (fun y => a * g y) x ![v] = pureGauge I g x ![v] := by
  have h0 : pureGauge I (fun _ : M => (a : 𝔸)) x ![v] = 0 := by
    show Ring.inverse (a : 𝔸) * mvfderiv I (fun _ : M => (a : 𝔸)) x v = 0
    rw [mvfderiv_const, zero_apply, mul_zero]
  refine ⟨h0, ?_⟩
  rw [pureGauge_mul mdifferentiableAt_const hg a.isUnit hgu, h0, mul_zero, zero_mul, zero_add]

/-- Example. The one-parameter group `t ↦ exp (t X)` has the form `X dt`. -/
theorem pureGauge_exp [CompleteSpace 𝔸] (X : 𝔸) (t v : ℝ) :
    pureGauge 𝓘(ℝ, ℝ) (fun s : ℝ => NormedSpace.exp (s • X)) t ![v] = v • X := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hu : IsUnit (NormedSpace.exp (t • X)) := NormedSpace.isUnit_exp (t • X)
  refine hu.mul_left_cancel ((mul_pureGauge_apply (I := 𝓘(ℝ, ℝ))
    (g := fun s : ℝ => NormedSpace.exp (s • X)) hu v).trans ?_)
  have hd : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) (NormedSpace.exp (t • X) * X) t :=
    hasDerivAt_exp_smul_const X t
  rw [mvfderiv_vectorSpace_apply, hd.hasFDerivAt.fderiv]
  show v • (NormedSpace.exp (t • X) * X) = _
  rw [mul_smul_comm]

/-- Example. For `P`, `Q` with `P P = 0`, `Q Q = 0` and `Q P = 0` the map
`(x, y) ↦ (1 + x P) (1 + y Q)` on the plane has the form `(P + y P Q) dx + Q dy`; the form
`dg g⁻¹`, with the inverse on the other side, would be `P dx + (Q + x P Q) dy`. -/
theorem pureGauge_heisenberg {P Q : 𝔸} (hPP : P * P = 0) (hQQ : Q * Q = 0) (hQP : Q * P = 0)
    (p v : ℝ × ℝ) :
    pureGauge 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (1 + p.1 • P) * (1 + p.2 • Q)) p ![v] =
      v.1 • (P + p.2 • (P * Q)) + v.2 • Q := by
  have hu : IsUnit ((1 + p.1 • P) * (1 + p.2 • Q)) :=
    (isUnit_one_add_smul hPP p.1).mul (isUnit_one_add_smul hQQ p.2)
  refine hu.mul_left_cancel ((mul_pureGauge_apply (I := 𝓘(ℝ, ℝ × ℝ))
    (g := fun p : ℝ × ℝ => (1 + p.1 • P) * (1 + p.2 • Q)) hu v).trans ?_)
  have ha : HasFDerivAt (fun q : ℝ × ℝ => (1 : 𝔸) + q.1 • P)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight P) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight P).hasFDerivAt.const_add 1
  have hb : HasFDerivAt (fun q : ℝ × ℝ => (1 : 𝔸) + q.2 • Q)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q).hasFDerivAt.const_add 1
  have hd : HasFDerivAt (fun p : ℝ × ℝ => (1 + p.1 • P) * (1 + p.2 • Q)) _ p := ha.mul' hb
  rw [mvfderiv_vectorSpace_apply, hd.fderiv]
  show (1 + p.1 • P) * (v.2 • Q) + (v.1 • P) * (1 + p.2 • Q) = _
  have hPP' : ∀ X : 𝔸, P * (P * X) = 0 := fun X => by rw [← mul_assoc, hPP, zero_mul]
  have hQP' : ∀ X : 𝔸, Q * (P * X) = 0 := fun X => by rw [← mul_assoc, hQP, zero_mul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, hPP,
    hQQ, hQP, hPP', hQP', smul_zero, mul_zero, add_zero, smul_add]
  module

/-! ### Pure gauge on an open set -/

/-- Property. On the whole manifold the maps by which a connection is pure gauge are the gauge
transformations that carry the trivial connection to it. -/
theorem isPureGaugeOn_univ_iff [IsManifold I ∞ M] (A : Connection I M G) (f : M → 𝔸) :
    IsPureGaugeOn I G A.toFun univ f ↔
      ∃ g : GaugeTransformation I M G, g.toFun = f ∧ g.Carries (Connection.trivial I M G) A := by
  constructor
  · intro h
    refine ⟨⟨f, contMDiffOn_univ.1 h.contMDiffOn, fun x => h.mem x (mem_univ x),
      fun x => h.isUnit x (mem_univ x), fun x => h.inverse_mem x (mem_univ x)⟩, rfl, ?_⟩
    rw [carries_trivial_iff]
    funext x
    exact h.eq_pureGauge x (mem_univ x)
  · rintro ⟨g, rfl, hg⟩
    rw [carries_trivial_iff] at hg
    exact ⟨isOpen_univ, contMDiffOn_univ.2 g.smooth', fun x _ => g.isUnit' x,
      fun x _ => g.mem' x, fun x _ => g.inverse_mem' x, fun x _ => congrFun hg x⟩

/-- Property. **A flat connection is locally pure gauge.**  On a vector space every point has an
open neighbourhood on which a flat `U(n)`-connection is pure gauge, by a map to `U(n)`. -/
theorem exists_isPureGaugeOn_of_isFlat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    {A : Connection 𝓘(ℝ, E) E (Matrix.unitaryGroup (Fin n) ℂ)} (hA : A.IsFlat) (x : E) :
    ∃ (U : Set E) (g : E → Matrix (Fin n) (Fin n) ℂ), x ∈ U ∧
      IsPureGaugeOn 𝓘(ℝ, E) (Matrix.unitaryGroup (Fin n) ℂ) A.toFun U g := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)
  let a : E → E →L[ℝ] Matrix (Fin n) (Fin n) ℂ := fun y => e.symm (A y)
  have haA : ∀ y v : E, a y v = A y ![v] := fun y v => by
    show A y (fun _ => v) = A y ![v]
    congr 1
    funext i
    fin_cases i
    rfl
  have ha : ContDiff ℝ ∞ a := e.symm.contDiff.comp
    ((Manifold.isSmoothForm_self_iff (E := E) (V := Matrix (Fin n) (Fin n) ℂ) (k := 1) A.toFun).1
      A.smooth')
  obtain ⟨g, hg, hgy⟩ := exists_unitary_primitive (c := x) one_lt_two ha.contDiffOn
    (fun y _ v => by
      rw [haA]
      exact (mem_lieAlgebra_unitaryGroup_iff _).1 (A.mem_lieAlgebra' y ![v]))
    (fun y _ u v => by
      have h1 := (ConnectionSanity.isFlat_normedSpace_iff A).1 hA y u v
      have h2 : ∀ w t : E, fderiv ℝ (fun z : E => A z ![w]) y t = fderiv ℝ a y t w := fun w t => by
        have h3 : (fun z : E => A z ![w]) = fun z => a z w := funext fun z => (haA z w).symm
        have h4 := ((ha.differentiable (by simp)) y).hasFDerivAt.clm_apply (hasFDerivAt_const w y)
        rw [h3, h4.fderiv]
        simp
      rw [h2, h2] at h1
      rw [haA, haA]
      exact h1)
  refine ⟨Metric.ball x 1, g, Metric.mem_ball_self one_pos, Metric.isOpen_ball,
    hg.contMDiff.contMDiffOn, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hgy y hy
    exact ⟨⟨g y, star (g y), h1, h2⟩, rfl⟩
  · exact Matrix.mem_unitaryGroup_iff.2 (hgy y hy).1
  · obtain ⟨h1, h2, -⟩ := hgy y hy
    rw [show Ring.inverse (g y) = star (g y) from
      Ring.inverse_unit (⟨g y, star (g y), h1, h2⟩ : (Matrix (Fin n) (Fin n) ℂ)ˣ)]
    exact Matrix.mem_unitaryGroup_iff.2 (by rw [star_star]; exact h2)
  · obtain ⟨h1, h2, h3⟩ := hgy y hy
    have hu : IsUnit (g y) := ⟨⟨g y, star (g y), h1, h2⟩, rfl⟩
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [hw]
    refine hu.mul_left_cancel (Eq.trans ?_ (mul_pureGauge_apply (I := 𝓘(ℝ, E)) hu (w 0)).symm)
    refine Eq.trans ?_ (mvfderiv_vectorSpace_apply g y (w 0)).symm
    rw [h3.fderiv]
    exact congrArg (fun X => g y * X) (haA y (w 0)).symm

/-- Property. On a connected open set of a vector space two maps by which the same form is pure
gauge differ by a constant factor on the left. -/
theorem exists_eq_const_mul [CompleteSpace 𝔸]
    {A : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] 𝔸} {U : Set E}
    (hU : IsPreconnected U) {g h : E → 𝔸} (hg : IsPureGaugeOn 𝓘(ℝ, E) G A U g)
    (hh : IsPureGaugeOn 𝓘(ℝ, E) G A U h) : ∃ a : 𝔸, ∀ x ∈ U, h x = a * g x := by
  have hd : ∀ x ∈ U, HasFDerivAt (fun y => h y * Ring.inverse (g y)) (0 : E →L[ℝ] 𝔸) x := by
    intro x hx
    have hgx := ((contMDiffOn_iff_contDiffOn.1 hg.contMDiffOn).contDiffAt
      (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hhx := ((contMDiffOn_iff_contDiffOn.1 hh.contMDiffOn).contDiffAt
      (hh.isOpen.mem_nhds hx)).differentiableAt (by simp)
    obtain ⟨u, hu⟩ := hg.isUnit x hx
    have hr : HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ 𝔸
        (Ring.inverse (g x)) (Ring.inverse (g x))) (g x) := by
      rw [← hu, Ring.inverse_unit]
      exact hasFDerivAt_ringInverse u
    have hi := hr.comp x hgx.hasFDerivAt
    have h1 : ∀ v : E, g x * A x ![v] = fderiv ℝ g x v := fun v => by
      rw [hg.eq_pureGauge x hx]
      exact (mul_pureGauge_apply (I := 𝓘(ℝ, E)) (hg.isUnit x hx) v).trans
        (mvfderiv_vectorSpace_apply g x v)
    have h2 : ∀ v : E, h x * A x ![v] = fderiv ℝ h x v := fun v => by
      rw [hh.eq_pureGauge x hx]
      exact (mul_pureGauge_apply (I := 𝓘(ℝ, E)) (hh.isUnit x hx) v).trans
        (mvfderiv_vectorSpace_apply h x v)
    refine (hhx.hasFDerivAt.mul' hi).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    show h x * -(Ring.inverse (g x) * fderiv ℝ g x v * Ring.inverse (g x)) +
      fderiv ℝ h x v * Ring.inverse (g x) = 0
    rw [← h1, ← h2, ← mul_assoc (Ring.inverse (g x)), Ring.inverse_mul_cancel _ ⟨u, hu⟩, one_mul]
    noncomm_ring
  obtain ⟨a, ha⟩ := hg.isOpen.exists_is_const_of_fderiv_eq_zero hU
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).fderiv)
  refine ⟨a, fun x hx => ?_⟩
  rw [← ha x hx, mul_assoc, Ring.inverse_mul_cancel _ (hg.isUnit x hx), mul_one]

/-- Non-example. On the plane the connection `x X dy`, with curvature `X dx ∧ dy`, is pure gauge on
no non-empty open set, for any group and any `X` other than zero in its Lie algebra. -/
theorem not_isPureGaugeOn_fst_smul_dy {X : 𝔸} (hX : X ≠ 0) (A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) G)
    (hA : ∀ p v : ℝ × ℝ, A p ![v] = (p.1 * v.2) • X) {U : Set (ℝ × ℝ)} (hU : U.Nonempty)
    (g : ℝ × ℝ → 𝔸) : ¬ IsPureGaugeOn 𝓘(ℝ, ℝ × ℝ) G A.toFun U g := by
  intro h
  obtain ⟨p, hp⟩ := hU
  let α : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] 𝔸 := A.toFun
  have hα : ContDiff ℝ ∞ α := (Manifold.isSmoothForm_self_iff _).1 A.smooth'
  -- the curvature, computed with the map `g` and with the formula for the form
  have key := mul_curvature_eq_of_eventually (a := 0) (a' := α) (γ := g) (s := univ) (x := p)
    uniqueDiffOn_univ (mem_univ p) (by simp) (differentiableWithinAt_const 0)
    ((hα.differentiable (by simp)).differentiableAt.differentiableWithinAt)
    (((contMDiffOn_iff_contDiffOn.1 h.contMDiffOn).contDiffAt
      (h.isOpen.mem_nhds hp)).of_le (by norm_cast)).contDiffWithinAt (by
      rw [nhdsWithin_univ]
      filter_upwards [h.isOpen.mem_nhds hp] with z hz w
      have h1 := mul_pureGauge_apply (I := 𝓘(ℝ, ℝ × ℝ)) (h.isUnit z hz) w
      rw [← h.eq_pureGauge z hz, mvfderiv_vectorSpace_apply] at h1
      refine h1.trans ?_
      rw [fderivWithin_univ]
      show _ = 0 * g z + fderiv ℝ g z w
      rw [zero_mul, zero_add]) (1, 0) (0, 1)
  have hd : Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) A.toFun p ![((1 : ℝ), (0 : ℝ)), (0, 1)] =
      extDeriv α p ![(1, 0), (0, 1)] :=
    congrArg (fun ζ : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] 𝔸 => ζ ![(1, 0), (0, 1)])
      (congrFun (Manifold.extDeriv_self (E := ℝ × ℝ) (V := 𝔸) (k := 1) A.toFun) p)
  have hc : extDeriv α p ![(1, 0), (0, 1)] +
      (α p ![(1, 0)] * α p ![(0, 1)] - α p ![(0, 1)] * α p ![(1, 0)]) = X := by
    rw [← hd]
    refine (ConnectionSanity.curvature_apply A p (1, 0) (0, 1)).symm.trans
      ((ConnectionSanity.curvature_fst_smul_dy A hA p (1, 0) (0, 1)).trans ?_)
    simp
  rw [extDerivWithin_univ, hc] at key
  have h0 : g p * X = 0 := key.trans (by
    have h1 := extDeriv_smul (x := p) (0 : ℝ) (0 : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] 𝔸)
    rw [zero_smul, zero_smul] at h1
    rw [extDerivWithin_univ, h1]
    simp)
  exact hX ((h.isUnit p hp).mul_right_eq_zero.1 h0)

end

end Published2.GaugeTheory.PureGaugeSanity
