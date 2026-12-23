/-
Tests for infinitesimal gauge transformations and parallel sections of the adjoint bundle.
-/
import Canon.Published2.GaugeTheory.ParallelSections
import Canon.Gauge.Irreducible.Sanity
import Canon.Gauge.ReidemeisterTorsion
import Canon.Gauge.TwistedCohomology.Sanity
import Canon.Lemmas.Links2.Gauge.Conjugation
import Canon.Lemmas.Links2.Gauge.ExpConjugation
import Canon.Lemmas.Links2.Gauge.SpecialUnitary

/-!
# Tests for infinitesimal gauge transformations and parallel sections

Infinitesimal gauge transformations.  For `SU(n)` their values are the skew-Hermitian matrices of
trace zero; they are the forms of degree zero of the covariant derivative complex.  For a smooth map
`f` to the Lie algebra the maps `exp (t f)` are gauge transformations, and to first order in `t`
they change a connection `A` by `d_A f`.

Covariantly closed forms.  With values in the Lie algebra they are the kernel of `d_A`; for a flat
connection the forms `d_A η` are among them.  A one-form `a` such that all the connections `A + t a`
are flat is covariantly closed.  On the plane, for the connection `X dx`, the form `Y dy` is
covariantly closed exactly when `X` and `Y` commute.

Parallel sections.  They are the maps `f` to the Lie algebra for which all the gauge transformations
`exp (t f)` fix the connection.  For the trivial connection on a connected manifold they are the
constant maps, and an `SU(n)`-connection is irreducible exactly when zero is the only one.
-/

namespace Published2.GaugeTheory.ParallelSectionsSanity

open Gauge Gauge.TwistedCohomologySanity Matrix SU2Rep
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-! ### Infinitesimal gauge transformations -/

/-- Value. For `SU(n)` the infinitesimal gauge transformations are the smooth maps whose values are
skew-Hermitian matrices of trace zero. -/
theorem mem_infinitesimalGauge_su_iff {n : ℕ} (f : M → Matrix (Fin n) (Fin n) ℂ) :
    f ∈ infinitesimalGauge I M (specialUnitaryGroup (Fin n) ℂ) ↔
      ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ f ∧ ∀ x, (f x)ᴴ = -f x ∧ (f x).trace = 0 := by
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  rw [← SetLike.mem_coe, coe_span_lieAlgebra_su]
  exact mem_lieAlgebra_specialUnitaryGroup_iff (f x)

variable [IsManifold I ∞ M]

/-- Property. The infinitesimal gauge transformations are the forms of degree zero of the covariant
derivative complex. -/
theorem mem_infinitesimalGauge_iff_mem_lieAlgebraForms (f : M → 𝔸) :
    f ∈ infinitesimalGauge I M G ↔
      (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)) ∈
        lieAlgebraForms I M G 0 :=
  and_congr (Manifold.isSmoothForm_constOfIsEmpty_iff f).symm
    (forall_congr' fun _ => ⟨fun h _ => h, fun h => h ![]⟩)

/-- Property. **The exponential.** For a smooth map `f` to the Lie algebra and every real number `t`
the map `exp (t f)` is a gauge transformation. -/
theorem exists_gaugeTransformation_exp [CompleteSpace 𝔸] {f : M → 𝔸}
    (hf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ f) (hfG : ∀ x, f x ∈ lieAlgebra G) (t : ℝ) :
    ∃ g : GaugeTransformation I M G, ∀ x, g x = NormedSpace.exp (t • f x) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  refine ⟨⟨fun x => NormedSpace.exp (t • f x), contDiff_exp_algebra.comp_contMDiff
    ((t • ContinuousLinearMap.id ℝ 𝔸).contMDiff.comp hf), fun x => hfG x t,
    fun x => NormedSpace.isUnit_exp _, fun x => ?_⟩, fun _ => rfl⟩
  rw [Ring.inverse_exp, ← neg_smul]
  exact hfG x (-t)

/-- Property. **The infinitesimal action on connections.** If `exp (t f)` carries the connection `A`
to `A' t` for every `t`, then the derivative of `A' t` at `t = 0` is `d_A f = df + [A, f]`. -/
theorem hasDerivAt_of_carries_exp [CompleteSpace 𝔸] {f : M → 𝔸} (hf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ f)
    {A : Connection I M G} {A' : ℝ → Connection I M G} {g : ℝ → GaugeTransformation I M G}
    (hg : ∀ t x, g t x = NormedSpace.exp (t • f x)) (h : ∀ t, (g t).Carries A (A' t)) (x : M)
    (v : TangentSpace I x) :
    HasDerivAt (fun t => A' t x ![v]) (A.covariantExtDeriv
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x
        ![v]) 0 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hfx : MDifferentiableAt I 𝓘(ℝ, 𝔸) f x := (hf x).mdifferentiableAt (by simp)
  have h1 : (fun t => A' t x ![v]) = fun t : ℝ =>
      NormedSpace.exp (t • -f x) * A x ![v] * NormedSpace.exp (t • f x) +
        NormedSpace.exp (t • -f x) *
          fderiv ℝ NormedSpace.exp (t • f x) (t • mvfderiv I f x v) := by
    funext t
    have h2 : A' t x ![v] = Ring.inverse (g t x) * A x ![v] * g t x +
      Ring.inverse (g t x) * mvfderiv I (g t).toFun x v := h t x v
    rw [h2, hg, Ring.inverse_exp, ← smul_neg, show (g t).toFun = _ from funext (hg t),
      mvfderiv_exp_smul_apply hfx]
  have h3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-f x) 0
  have h4 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (f x) 0
  have h5 := ((h3.mul_const (A x ![v])).mul h4).add
    (h3.mul (hasDerivAt_fderiv_exp_smul (f x) (mvfderiv I f x v)))
  rw [h1, covariantExtDeriv_function A f x hfx v]
  refine h5.congr_deriv ?_
  show _ = mvfderiv I f x v + _
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, map_zero, mul_zero]
  noncomm_ring

/-! ### Covariantly closed forms -/

/-- Property. On the smooth forms with values in the Lie algebra the covariantly closed ones are the
kernel of `d_A` in the covariant derivative complex. -/
theorem isCovariantlyClosed_iff_mem_ker (A : Connection I M G) {k : ℕ}
    (η : lieAlgebraForms I M G k) :
    IsCovariantlyClosed A η.1 ↔ η ∈ LinearMap.ker (A.covariantExtDerivLinear k) :=
  and_iff_right η.2.1

/-- Property. For a flat connection the forms `d_A η` are covariantly closed. -/
theorem isCovariantlyClosed_covariantExtDeriv {n : ℕ}
    {A : Connection I M (specialUnitaryGroup (Fin n) ℂ)} (hA : A.IsFlat) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : η ∈ lieAlgebraForms I M (specialUnitaryGroup (Fin n) ℂ) k) :
    IsCovariantlyClosed A (A.covariantExtDeriv η) :=
  ⟨(covariantExtDeriv_mem_lieAlgebraForms A hη).1, covariantExtDeriv_covariantExtDeriv hA hη.1⟩

/-- Property. **Infinitesimal deformations.**  If all the connections `A + t a` are flat, then the
one-form `a` is covariantly closed for `A`. -/
theorem isCovariantlyClosed_of_forall_isFlat {A : Connection I M G}
    {a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸} (ha : Manifold.IsSmoothForm I a)
    {A' : ℝ → Connection I M G} (h : ∀ t, (A' t).toFun = A.toFun + t • a)
    (hA : ∀ t, (A' t).IsFlat) : IsCovariantlyClosed A a := by
  refine ⟨ha, funext fun x => ContinuousAlternatingMap.ext fun w => ?_⟩
  have hw : w = ![w 0, w 1] := by
    funext i
    fin_cases i <;> rfl
  have h0 : A.IsFlat := by
    have h1 := hA 0
    rwa [show A' 0 = A from Connection.ext_apply fun x v => by rw [h, zero_smul, add_zero]] at h1
  have key : ∀ t : ℝ, t • A.covariantExtDeriv a x ![w 0, w 1] +
      (t * t) • (a x ![w 0] * a x ![w 1] - a x ![w 1] * a x ![w 0]) = 0 := by
    intro t
    have e : ∀ u : TangentSpace I x, A' t x ![u] - A x ![u] = t • a x ![u] := fun u => by
      rw [h t]
      exact add_sub_cancel_left _ _
    have h1 := curvature_eq_curvature_add_covariantExtDeriv A (A' t) x (w 0) (w 1)
    rw [hA t x, h0 x, e, e, show (A' t).toFun - A.toFun = t • a by rw [h t, add_sub_cancel_left],
      covariantExtDeriv_smul, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub] at h1
    refine Eq.trans ?_ h1.symm
    rw [show (0 : TangentSpace I x [⋀^Fin 2]→L[ℝ] 𝔸) ![w 0, w 1] = 0 from rfl, zero_add]
    rfl
  have h1 := key 1
  have h2 := key (-1)
  rw [one_smul, one_mul, one_smul] at h1
  rw [neg_one_smul, neg_mul_neg, one_mul, one_smul] at h2
  have h3 : (2 : ℝ) • A.covariantExtDeriv a x ![w 0, w 1] = 0 := by
    refine Eq.trans ?_ ((congrArg₂ (· - ·) h1 h2).trans (sub_zero 0))
    rw [two_smul]
    abel
  rw [hw]
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- Example. On the plane, for the connection `X dx`, the one-form `Y dy` is covariantly closed
exactly when `X` and `Y` commute. -/
theorem isCovariantlyClosed_dy_iff {X Y : 𝔸} {A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) G}
    (hA : ∀ p v : ℝ × ℝ, A p ![v] = v.1 • X)
    {η : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] 𝔸}
    (hη : ∀ p v : ℝ × ℝ, η p ![v] = v.2 • Y) : IsCovariantlyClosed A η ↔ X * Y = Y * X := by
  let η₀ : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] 𝔸 := η 0
  have hc : η = fun _ => η₀ := by
    funext p
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [hw]
    exact (hη p (w 0)).trans (hη 0 (w 0)).symm
  have hs : Manifold.IsSmoothForm 𝓘(ℝ, ℝ × ℝ) η := by
    rw [hc]
    exact (Manifold.isSmoothForm_self_iff (fun _ => η₀)).2 contDiff_const
  have hd : Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) η = 0 := by
    rw [hc]
    refine (Manifold.extDeriv_self (fun _ => η₀)).trans (funext fun p => ?_)
    show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fun _ => η₀) p) = 0
    rw [fderiv_fun_const]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℝ × ℝ) 𝔸)
  have key : ∀ p u w : ℝ × ℝ, A.covariantExtDeriv η p ![u, w] =
      (u.1 * w.2 - w.1 * u.2) • (X * Y - Y * X) := by
    intro p u w
    refine (covariantExtDeriv_apply_one A η p u w).trans ?_
    rw [hd, hA, hA, hη, hη]
    refine (zero_add _).trans ?_
    simp only [smul_mul_smul_comm]
    module
  constructor
  · rintro ⟨-, h⟩
    have h1 := key 0 (1, 0) (0, 1)
    rw [h] at h1
    have h2 : (0 : 𝔸) = X * Y - Y * X := h1.trans (by simp)
    exact sub_eq_zero.1 h2.symm
  · intro h
    refine ⟨hs, funext fun p => ContinuousAlternatingMap.ext fun w => ?_⟩
    have hw : w = ![w 0, w 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hw]
    refine (key p (w 0) (w 1)).trans ?_
    rw [h, sub_self, smul_zero]
    rfl

/-! ### Parallel sections -/

/-- Property. A section of the adjoint bundle is parallel when it is covariantly closed as a form of
degree zero. -/
theorem mem_parallelSections_iff_isCovariantlyClosed (A : Connection I M G) {f : M → 𝔸}
    (hf : f ∈ infinitesimalGauge I M G) :
    f ∈ parallelSections A ↔ IsCovariantlyClosed A
      (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)) := by
  have hd : ∀ x (v : TangentSpace I x), A.covariantExtDeriv
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x ![v] =
        mvfderiv I f x v + (A x ![v] * f x - f x * A x ![v]) := fun x v =>
    covariantExtDeriv_function A f x ((hf.1 x).mdifferentiableAt (by simp)) v
  constructor
  · rintro ⟨-, h⟩
    refine ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff f).2 hf.1, funext fun x =>
      ContinuousAlternatingMap.ext fun w => ?_⟩
    have hw : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [hw, hd, h]
    rfl
  · rintro ⟨-, h⟩
    refine ⟨hf, fun x v => ?_⟩
    rw [← hd, h]
    rfl

/-- Property. The smooth sections that are parallel are the smooth ones among the parallel sections
over the whole manifold from which the Reidemeister torsion is computed. -/
theorem mem_parallelSections_iff_mem_univ (A : Connection I M G) {f : M → 𝔸}
    (hf : f ∈ infinitesimalGauge I M G) :
    f ∈ parallelSections A ↔ f ∈ IsReidemeisterTorsion.parallelSections A Set.univ := by
  have h : ∀ x (v : TangentSpace I x), mvfderiv I f x v + (A x ![v] * f x - f x * A x ![v]) = 0 ↔
      mvfderiv I f x v = f x * A x ![v] - A x ![v] * f x := fun x v => by
    rw [add_eq_zero_iff_eq_neg, neg_sub]
  constructor
  · rintro ⟨-, h1⟩ x
    exact ⟨fun hx => absurd (Set.mem_univ x) hx, fun _ =>
      ⟨hf.2 x, (hf.1 x).mdifferentiableAt (by simp), fun v => (h x v).1 (h1 x v)⟩⟩
  · intro h1
    exact ⟨hf, fun x v => (h x v).2 (((h1 x).2 (Set.mem_univ x)).2.2 v)⟩

/-- Property. **The parallel sections are the Lie algebra of the stabiliser.**  A smooth map `f` to
the Lie algebra is a parallel section for `A` exactly when the gauge transformations `exp (t f)` fix
the connection `A`. -/
theorem mem_parallelSections_iff_forall_carries_exp [CompleteSpace 𝔸] (A : Connection I M G)
    {f : M → 𝔸} (hf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ f) (hfG : ∀ x, f x ∈ lieAlgebra G) :
    f ∈ parallelSections A ↔ ∀ t : ℝ, ∃ g : GaugeTransformation I M G,
      (∀ x, g x = NormedSpace.exp (t • f x)) ∧ g.Carries A A := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hfx : ∀ x, MDifferentiableAt I 𝓘(ℝ, 𝔸) f x := fun x => (hf x).mdifferentiableAt (by simp)
  constructor
  · rintro ⟨-, h⟩ t
    obtain ⟨g, hg⟩ := exists_gaugeTransformation_exp hf hfG t
    refine ⟨g, hg, fun x v => ?_⟩
    have h1 : mvfderiv I f x v = f x * A x ![v] - A x ![v] * f x :=
      (eq_neg_of_add_eq_zero_left (h x v)).trans (neg_sub _ _)
    have h2 : mvfderiv I g.toFun x v = g x * A x ![v] - A x ![v] * g x := by
      rw [show g.toFun = _ from funext hg, mvfderiv_exp_smul_apply (hfx x), h1, smul_sub,
        ← smul_mul_assoc, ← mul_smul_comm, fderiv_exp_mul_sub_mul]
    have h3 : Ring.inverse (g x) * g x = 1 := Ring.inverse_mul_cancel _ (g.isUnit' x)
    show _ = _ + Ring.inverse (g x) * mvfderiv I g.toFun x v
    rw [h2, mul_sub, ← mul_assoc, h3, one_mul, ← mul_assoc]
    abel
  · intro h
    choose g hg hA using h
    refine ⟨⟨hf, fun x => Submodule.subset_span (hfG x)⟩, fun x v => ?_⟩
    have h1 := hasDerivAt_of_carries_exp hf hg hA x v
    rw [covariantExtDeriv_function A f x (hfx x) v] at h1
    exact h1.unique (hasDerivAt_const 0 _)

/-- Example. For the trivial connection on a connected manifold the parallel sections are the
constant maps. -/
theorem mem_parallelSections_trivial_iff [ConnectedSpace M] (f : M → 𝔸) :
    f ∈ parallelSections (Connection.trivial I M G) ↔
      ∃ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ x, f x = X := by
  constructor
  · intro h
    obtain ⟨x₀⟩ : Nonempty M := inferInstance
    obtain ⟨h1, h2⟩ := (mem_parallelSections_iff_isCovariantlyClosed _ h.1).1 h
    rw [covariantExtDeriv_trivial] at h2
    exact ⟨f x₀, h.1.2 x₀, fun x => Manifold.eq_of_extDeriv_eq_zero h1 h2 x x₀⟩
  · rintro ⟨X, hX, hf⟩
    obtain rfl : f = fun _ => X := funext hf
    refine ⟨⟨contMDiff_const, fun _ => hX⟩, fun x v => ?_⟩
    rw [mvfderiv_const]
    show (0 : 𝔸) + (0 * X - X * 0) = 0
    simp

/-- A smooth function whose derivative vanishes is locally constant. -/
theorem isLocallyConstant_of_mvfderiv_eq_zero {f : M → 𝔸} (hf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ f)
    (h : ∀ x (v : TangentSpace I x), mvfderiv I f x v = 0) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq f).2 <| Manifold.eventually_eq_of_extDeriv_eq_zero
    ((Manifold.isSmoothForm_constOfIsEmpty_iff f).2 hf) <| funext fun x =>
      ContinuousAlternatingMap.ext fun w => by
        have hw : w = ![w 0] := by
          funext i
          fin_cases i
          rfl
        rw [hw]
        exact (Manifold.extDeriv_constOfIsEmpty_apply f x ((hf x).mdifferentiableAt (by simp))
          (w 0)).trans (h x (w 0))

/-- Property. **Irreducible connections.**  An `SU(n)`-connection is irreducible exactly when zero
is its only parallel section. -/
theorem isIrreducible_su_iff_parallelSections_eq_bot {n : ℕ}
    (A : Connection I M (specialUnitaryGroup (Fin n) ℂ)) :
    A.IsIrreducible ↔ parallelSections A = ⊥ := by
  rw [IrreducibleSanity.isIrreducible_iff_forall_carries, Submodule.eq_bot_iff]
  constructor
  · intro h f hf
    have hfG : ∀ x, f x ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ) := fun x => by
      have h1 := hf.1.2 x
      rwa [← SetLike.mem_coe, coe_span_lieAlgebra_su] at h1
    have h1 := (mem_parallelSections_iff_forall_carries_exp A hf.1.1 hfG).1 hf
    funext x
    obtain ⟨c, hc⟩ := exists_eq_smul_one_of_forall_commute (X := f x) fun U hU =>
      (mul_comm_of_forall_exp_smul fun t => by
        obtain ⟨g, hg, hA⟩ := h1 t
        rw [← hg]
        exact ((h g hA).2 x U hU).symm).symm
    have htr : (f x).trace = 0 := ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (hfG x)).2
    rw [hc, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_eq_zero] at htr
    rcases htr with rfl | hn
    · rw [hc, zero_smul]
      rfl
    · obtain rfl : n = 0 := by exact_mod_cast hn
      exact Subsingleton.elim _ _
  · intro h g hg
    obtain ⟨P, hP, hPA, hP0⟩ := exists_projection_specialUnitary n
    have hgd : ∀ x, MDifferentiableAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g.toFun x := fun x =>
      (g.smooth' x).mdifferentiableAt (by simp)
    have hdg : ∀ x (v : TangentSpace I x),
        mvfderiv I g.toFun x v = g x * A x ![v] - A x ![v] * g x := fun x v =>
      eq_sub_of_add_eq' (mul_apply_of_carries hg x v).symm
    -- the parts of `g` in the Lie algebra are parallel sections, so they vanish
    have key : ∀ (c : ℂ) x, P (c • g x) = 0 := by
      intro c x
      let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
        P ∘L (c • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℂ))
      refine congrFun (h (fun y => L (g y)) ⟨(mem_infinitesimalGauge_su_iff _).2
        ⟨L.contMDiff.comp g.smooth', fun y => hP _⟩, fun y v => ?_⟩) x
      have h1 : mvfderiv I (fun z => L (g z)) y v = L (mvfderiv I g.toFun y v) := by
        have h2 := L.hasMFDerivAt.comp y (hgd y).hasMFDerivAt
        have h3 : mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (fun z => L (g z)) y = _ := h2.mfderiv
        show NormedSpace.fromTangentSpace _ (mfderiv I _ (fun z => L (g z)) y v) = _
        rw [h3]
        rfl
      rw [h1, hdg]
      show P (c • (g y * A y ![v] - A y ![v] * g y)) +
        (A y ![v] * P (c • g y) - P (c • g y) * A y ![v]) = 0
      rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm,
        hPA _ _ ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (A.mem_lieAlgebra' y ![v])).1]
      abel
    have hs : ∀ x, ∃ c : ℂ, g x = c • 1 := fun x =>
      hP0 _ (by simpa using key 1 x) (key Complex.I x)
    refine ⟨isLocallyConstant_of_mvfderiv_eq_zero g.smooth' fun x v => ?_, fun x U _ => ?_⟩
    · obtain ⟨c, hc⟩ := hs x
      rw [hdg, hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
    · obtain ⟨c, hc⟩ := hs x
      rw [hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

end

end Published2.GaugeTheory.ParallelSectionsSanity
