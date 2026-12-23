import Canon.Gauge.ChernSimons.Sanity
import Canon.Lemmas.Geometry.Manifold.LieGroup.LatitudeSphere
import Canon.Lemmas.Links2.CartanForm.UnipotentPeriod
import Canon.Published2.CartanForm.Cubic

/-!
# Tests for the Cartan three-form of a map to a group of matrices
-/

namespace Published2.CartanFormTests

open CartanForm GaugeTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real Quaternion

noncomputable section

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The value on three tangent vectors. -/
theorem cubicForm_apply (g : M → Matrix (Fin n) (Fin n) ℂ) (x : M) (u v w : TangentSpace I x) :
    cubicForm I g x ![u, v, w] = (pureGauge I g x ![u] *
      (pureGauge I g x ![v] * pureGauge I g x ![w] - pureGauge I g x ![w] *
        pureGauge I g x ![v])).trace / (8 * π ^ 2) :=
  cubicForm_eq_trace g x u v w

/-- The one-form `g⁻¹ dg` of a composite. -/
theorem pureGauge_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {g : M → Matrix (Fin n) (Fin n) ℂ} {f : N → M} {y : N}
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g (f y))
    (hf : MDifferentiableAt J I f y) (v : TangentSpace J y) :
    pureGauge J (g ∘ f) y ![v] = pureGauge I g (f y) ![mfderiv J I f y v] := by
  have h : mvfderiv J (g ∘ f) y v = mvfderiv I g (f y) (mfderiv J I f y v) :=
    congrArg (fun T : E' →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T v)
      (mfderiv_comp (I' := I) (I'' := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (g := g) y hg hf)
  exact congrArg (Ring.inverse (g (f y)) * ·) h

/-- Naturality: the form of a composite is the pull-back of the form. -/
theorem cubicForm_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {g : M → Matrix (Fin n) (Fin n) ℂ} {f : N → M} {y : N}
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g (f y))
    (hf : MDifferentiableAt J I f y) :
    cubicForm J (g ∘ f) y = Manifold.pullback J I f (cubicForm I g) y := by
  ext v
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  have hv' : (fun i => mfderiv J I f y (v i)) =
      ![mfderiv J I f y (v 0), mfderiv J I f y (v 1), mfderiv J I f y (v 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [Manifold.pullback_apply, hv', cubicForm_apply]
  conv_lhs => rw [hv]
  rw [cubicForm_apply, pureGauge_comp hg hf, pureGauge_comp hg hf, pureGauge_comp hg hf]

/-- Naturality of the periods. -/
theorem cubicPeriod_pushChain {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {g : M → Matrix (Fin n) (Fin n) ℂ} {f : N → M}
    (hg : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ g) (hf : ContMDiff J I ∞ f)
    (c : Manifold.SmoothSimplex J N 3 →₀ ℤ) :
    cubicPeriod I g (Manifold.pushChain hf 3 c) = cubicPeriod J (g ∘ f) c := by
  have h : cubicForm J (g ∘ f) = Manifold.pullback J I f (cubicForm I g) := funext fun y =>
    cubicForm_comp (hg.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)
  refine Complex.ext ?_ ?_
  · refine (Manifold.chainIntegral_pushChain hf _ c).trans ?_
    change _ = Manifold.chainIntegral J _ c
    rw [h]
    rfl
  · refine (Manifold.chainIntegral_pushChain hf _ c).trans ?_
    change _ = Manifold.chainIntegral J _ c
    rw [h]
    rfl

/-- For a unitary representation of a Lie group the form is the Wess–Zumino three-form of the trace
in the representation. -/
theorem re_cubicForm_eq_wessZuminoThreeForm [FiniteDimensional ℝ E] {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [BoundarylessManifold I G]
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hρ : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ))
    (x : G) (v : Fin 3 → TangentSpace I x) :
    (cubicForm I (fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ)) x v).re =
      (LieGroup.unitaryTraceForm I ρ hρ).wessZuminoThreeForm x v := by
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  set A : TangentSpace I x → Matrix (Fin n) (Fin n) ℂ := fun w =>
    (ρ x⁻¹ : Matrix (Fin n) (Fin n) ℂ) * mvfderiv I (fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ)) x w
  have hA : ∀ w : TangentSpace I x,
      pureGauge I (fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ)) x ![w] = A w := fun w => by
    have h₁ : (ρ x : Matrix (Fin n) (Fin n) ℂ) * (ρ x⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      rw [← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one, Submonoid.coe_one]
    have h₂ : (ρ x⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (ρ x : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, Submonoid.coe_one]
    exact congrArg (· * mvfderiv I (fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ)) x w)
      (Ring.inverse_unit ⟨_, _, h₁, h₂⟩)
  have h : (LieGroup.unitaryTraceForm I ρ hρ).wessZuminoThreeForm x ![v 0, v 1, v 2] =
      (8 * π ^ 2)⁻¹ * (A (v 0) * (A (v 1) * A (v 2) - A (v 2) * A (v 1))).trace.re :=
    LieGroup.wessZuminoThreeForm_pullbackTraceForm_apply
      ((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp ρ) hρ
      (Complex.reCLM ∘L LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℝ ℂ))
      (fun a b => by simp [Matrix.trace_mul_comm a b]) x (v 0) (v 1) (v 2)
  have h₃ : ∀ z : ℂ, (z / (8 * π ^ 2)).re = (8 * π ^ 2)⁻¹ * z.re := fun z => by
    rw [show (8 * π ^ 2 : ℂ) = (8 * π ^ 2 : ℝ) by push_cast; rfl, Complex.div_ofReal_re,
      div_eq_inv_mul]
  rw [hv, cubicForm_apply, hA, hA, hA, h, h₃]

/-- For a map to the unitary group the values of `g⁻¹ dg` are skew-Hermitian. -/
theorem star_pureGauge {g : M → Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ y, g y ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {x : M} (hd : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x) (v : TangentSpace I x) :
    star (pureGauge I g x ![v]) = -pureGauge I g x ![v] := by
  have h₁ : star (g x) * g x = 1 := (Matrix.mem_unitaryGroup_iff'.1 (hg x))
  have h₂ : g x * star (g x) = 1 := (Matrix.mem_unitaryGroup_iff.1 (hg x))
  have hA : pureGauge I g x ![v] = star (g x) * mvfderiv I g x v :=
    congrArg (· * mvfderiv I g x v) (Ring.inverse_unit ⟨_, _, h₂, h₁⟩)
  have hq : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ => star X * X) _ (g x) :=
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).hasFDerivAt.mul' (hasFDerivAt_id (g x))
  have h₃ := (hq.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv
  have h₄ : (fun X : Matrix (Fin n) (Fin n) ℂ => star X * X) ∘ g = fun _ => 1 :=
    funext fun y => Matrix.mem_unitaryGroup_iff'.1 (hg y)
  rw [h₄, mfderiv_const] at h₃
  have h₅ : 0 = star (g x) * mvfderiv I g x v + star (mvfderiv I g x v) * g x :=
    congrArg (fun T : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T v) h₃
  rw [hA, star_mul, star_star]
  exact eq_neg_of_add_eq_zero_right h₅.symm

/-- For a map to the unitary group the form is real. -/
theorem im_cubicForm {g : M → Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ y, g y ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {x : M} (hd : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x)
      (v : Fin 3 → TangentSpace I x) :
    (cubicForm I g x v).im = 0 := by
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  have h₀ := star_pureGauge hg hd (v 0)
  have h₁ := star_pureGauge hg hd (v 1)
  have h₂ := star_pureGauge hg hd (v 2)
  rw [hv, cubicForm_apply]
  generalize pureGauge I g x ![v 0] = a at *
  generalize pureGauge I g x ![v 1] = b at *
  generalize pureGauge I g x ![v 2] = c at *
  have h : (starRingEnd ℂ) (a * (b * c - c * b)).trace = (a * (b * c - c * b)).trace := by
    rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul,
      star_sub, star_mul, star_mul, h₀, h₁, h₂, Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  rw [show (8 * π ^ 2 : ℂ) = (8 * π ^ 2 : ℝ) by push_cast; rfl, ← Complex.conj_eq_iff_im, map_div₀,
    h, Complex.conj_ofReal]

/-- **The Chern–Simons form of a pure gauge connection.** When the gauge transformation `g` carries
the trivial connection to `A`, the Chern–Simons form of `A = g⁻¹ dg` is `-(1 / 3) Tr (g⁻¹ dg)³`,
which is `-8 π²` times the Cartan form. -/
theorem chernSimons_form_eq_cubicForm [IsManifold I ∞ M] {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {g : Gauge.GaugeTransformation I M G} {A : Gauge.Connection I M G}
    (h : g.Carries (Gauge.Connection.trivial I M G) A) (x : M) (u v w : TangentSpace I x) :
    Gauge.chernSimons.form A x ![u, v, w] = -(8 * π ^ 2) * cubicForm I g x ![u, v, w] := by
  have hA : ∀ u : TangentSpace I x, A x ![u] = pureGauge I g x ![u] := fun u => by
    refine (h x u).trans ?_
    have h₀ : Gauge.Connection.trivial I M G x ![u] = 0 := rfl
    rw [h₀, mul_zero, zero_mul, zero_add]
    rfl
  have hF : A.IsFlat :=
    (Gauge.GaugeEquivalenceSanity.isFlat_iff_of_gaugeEquivalent ⟨g, h⟩).1
      Gauge.ConnectionSanity.isFlat_trivial
  have := Real.pi_ne_zero
  rw [Gauge.chernSimons_form_apply_of_isFlat hF, cubicForm_apply, hA, hA, hA]
  field_simp

/-- **A complex value.** For the product of the unipotent matrices with the parameters `c x₀`,
`1 - x₀ - x₁ - x₂` and `x₂` the integral over the standard simplex is `c / (96 π²)`. -/
theorem cubicPeriod_unipotentProduct (c : ℂ) :
    cubicPeriod 𝓘(ℝ, Fin 3 → ℝ) (unipotentProduct c)
      (Finsupp.single (Manifold.SmoothSimplex.standard 3) 1) = c / (96 * π ^ 2) :=
  CartanForm.cubicPeriod_unipotentProduct c

section Quaternions

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
    Quaternion.lieGroup_infty_unitSphere

/-- The periods for the matrices of the unit quaternions are the integrals of the Wess–Zumino
form. -/
theorem cubicPeriod_unitaryHom
    (c : Manifold.SmoothSimplex (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1) 3 →₀ ℤ) :
    cubicPeriod (𝓡 3) (fun x => (Quaternion.unitaryHom x : Matrix (Fin 2) (Fin 2) ℂ)) c =
      (Manifold.chainIntegral (𝓡 3) Quaternion.unitTrace.wessZuminoThreeForm c : ℝ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re]
    change Manifold.chainIntegral (𝓡 3) _ c = _
    congr 2
    funext x
    ext v
    exact re_cubicForm_eq_wessZuminoThreeForm Quaternion.unitaryHom
      Quaternion.contMDiff_unitaryHom x v
  · rw [Complex.ofReal_im, ← Manifold.chainIntegral_zero c]
    change Manifold.chainIntegral (𝓡 3) _ c = _
    congr 2
    funext x
    ext v
    exact im_cubicForm (fun y => (Quaternion.unitaryHom y).2)
      (Quaternion.contMDiff_unitaryHom.mdifferentiable (by simp) x) v

/-- **Winding number one.** For the identity of `SU(2)`, the unit quaternions, the integral over the
ball of angle `a` about `1` is `-(a - sin a cos a) / π`; for `a = π`, when the ball covers the group
once, it is `-1`. -/
theorem cubicPeriod_latitudeBall (a : ℝ) :
    cubicPeriod (𝓡 3) (fun x => (Quaternion.unitaryHom x : Matrix (Fin 2) (Fin 2) ℂ))
      (Finsupp.single (Quaternion.latitudeBall a) 1) =
        (-(a - Real.sin a * Real.cos a) / π : ℝ) := by
  rw [cubicPeriod_unitaryHom, Quaternion.chainIntegral_latitudeBall, neg_div]

/-- On cycles of the unit quaternions the values are integers, and on boundaries they vanish. -/
theorem cubicPeriod_cycle :
    (∀ c : Manifold.SmoothSimplex (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1) 3 →₀ ℤ,
      Manifold.chainBoundary 2 c = 0 → ∃ m : ℤ,
        cubicPeriod (𝓡 3) (fun x => (Quaternion.unitaryHom x : Matrix (Fin 2) (Fin 2) ℂ)) c = m) ∧
    ∀ B : Manifold.SmoothSimplex (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1) 4 →₀ ℤ,
      cubicPeriod (𝓡 3) (fun x => (Quaternion.unitaryHom x : Matrix (Fin 2) (Fin 2) ℂ))
        (Manifold.chainBoundary 3 B) = 0 := by
  refine ⟨fun c hc => ?_, fun B => ?_⟩
  · obtain ⟨m, hm⟩ := Quaternion.hasIntegralPeriods_unitTrace c hc
    exact ⟨m, by rw [cubicPeriod_unitaryHom, hm, Complex.ofReal_intCast]⟩
  · rw [cubicPeriod_unitaryHom, Quaternion.chainIntegral_unitTrace_chainBoundary,
      Complex.ofReal_zero]

end Quaternions

end

end Published2.CartanFormTests
