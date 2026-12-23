import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Canon.Gauge.HolonomyRepresentation.Sanity
import Canon.Geometry.Manifold.RiemannSurface.FatGraph.Sanity
import Canon.Lemmas.Checks.PathOrderedExponential
import Canon.Lemmas.Gauge.Holonomy.GaugeConjugation
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.LinearAlgebraicGroup.OneParameter
import Canon.Lemmas.FurtherNotions.LinkVariables
import Canon.Published2.GaugeTheory.ParallelTransport
import Canon.Published2.PathTransport.LinkVariables

/-!
# Tests for link variables

* On the torus, cut open by two loops `a`, `b`, a gauge field need not be flat: the link variables
  of the two loops need not commute.
* Around a marked point a field that is flat elsewhere has a link variable other than `1`.
* The link variable is the ordered exponential series of the field along the link, and a gauge
  transformation changes it by its values at the ends of the link.
* Of a Lie group: the link variable in a representation is the matrix of the link variable in the
  group.
-/

namespace Published2.PathTransport.LinkVariablesSanity

open Gauge Manifold MulOpposite Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator Real

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L : Type*} {arc : L → ℝ → M} {i : L}

/-- A link that is not smooth has the value `0`. -/
theorem linkVariables_eq_zero (A : (x : M) → TangentSpace I x →ₗ[ℝ] 𝔤)
    (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (h : ¬ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (arc i) (Icc 0 1)) :
    linkVariables I A ρ arc i = 0 :=
  dif_neg fun ⟨_, hk⟩ => h hk.2.1

/-- The Wilson loop of a closed link is the trace of its link variable. -/
theorem eq_trace_linkVariables {A : (x : M) → TangentSpace I x →ₗ[ℝ] 𝔤}
    {ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ} {w : ℂ} (h : IsWilsonLoop I A ρ 0 1 (arc i) w) :
    w = (linkVariables I A ρ arc i).trace := by
  obtain ⟨-, k, hk, rfl⟩ := h
  rw [linkVariables_eq_of_isHolonomy hk]

variable {G : Submonoid (Matrix ι ι ℂ)} (A : Connection I M G)

/-- The link variables `U(i)` of a connection on the trivial bundle of a group of matrices. -/
noncomputable abbrev variablesOf (arc : L → ℝ → M) : L → Matrix ι ι ℂ :=
  linkVariables I (linearOfOneForm A.toFun) (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ) arc

variable {A}

/-- The link variable of a smooth link is the holonomy `P exp ∫ A` along it. -/
theorem hasHolonomyAlong_variablesOf (h : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (arc i) (Icc 0 1)) :
    A.HasHolonomyAlong (arc i) (variablesOf A arc i) := by
  obtain ⟨k, -, -, hk⟩ := FurtherTheory.BoundaryValues.exists_hasHolonomyAlong A h
  have h1 : A.HasHolonomyAlong (arc i) (k 1) := by
    simpa using hk 1 (right_mem_Icc.2 zero_le_one)
  rwa [variablesOf, linkVariables_eq_of_hasHolonomyAlong h1]

/-- The link variable of a smooth link is the series of the ordered integrals
`∫ A(t₁) ⋯ A(tₙ)` over `t₁ ≤ ⋯ ≤ tₙ` along the link. -/
theorem hasSum_variablesOf (h : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (arc i) (Icc 0 1)) :
    HasSum (fun n => Checks.PathOrderedExponential.orderedIntegral (fun t =>
      A (arc i t) ![mfderivWithin 𝓘(ℝ, ℝ) I (arc i) (Icc 0 1) t (1 : ℝ)]) n 1)
      (variablesOf A arc i) :=
  (Checks.PathOrderedExponential.hasHolonomyAlong_iff_hasSum A h _).1
    (hasHolonomyAlong_variablesOf h)

/-- A gauge transformation `g` changes the link variable `U(i)` to `g(s(i))⁻¹ U(i) g(t(i))`. -/
theorem variablesOf_of_carries {A' : Connection I M G} {g : GaugeTransformation I M G}
    (hg : g.Carries A A') (h : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (arc i) (Icc 0 1)) :
    variablesOf A' arc i = Ring.inverse (g (arc i 0)) * variablesOf A arc i * g (arc i 1) :=
  linkVariables_eq_of_hasHolonomyAlong ((hasHolonomyAlong_variablesOf h).of_carries hg)

/-- The link variable of a link run backwards is the inverse. -/
theorem variablesOf_reverse {j : L} (h : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (arc i) (Icc 0 1))
    (hj : arc j = fun t => arc i (1 - t)) : variablesOf A arc j * variablesOf A arc i = 1 := by
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (arc j) (Icc 0 1) := by
    rw [hj]
    exact h.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
  exact mul_eq_one_of_hasHolonomyAlong (hasHolonomyAlong_variablesOf h)
    (hj ▸ hasHolonomyAlong_variablesOf hs)

/-- For a flat connection the link variable is the parallel transport along the class of the
link. -/
theorem variablesOf_eq_of_isParallelTransport {K : Type*} [Group K] {φ : K →* Matrix ι ι ℂ}
    {τ : PathTransport M K} (h : GaugeTheory.IsParallelTransport A φ τ) {x y : M} (γ : Path x y)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) (hi : arc i = γ.extend) :
    variablesOf A arc i = φ (τ.toFun γ) :=
  linkVariables_eq_of_hasHolonomyAlong (hi ▸ h γ hγ)

/-- The factors of later times stand to the right: the connection `(E₁₂ + t E₂₃) dt` has along
`[0, 1]` the link variable with corner entry `1 / 3`, and not `1 / 6` as in the opposite order. -/
theorem variablesOf_nilpotent :
    variablesOf HolonomyNilpotent.connection (fun _ : Unit => id) () =
        HolonomyNilpotent.path (1 / 3) 1 ∧
      HolonomyNilpotent.path (1 / 6) 1 ≠ HolonomyNilpotent.path (1 / 3) 1 :=
  ⟨linkVariables_eq_of_hasHolonomyAlong HolonomyRepresentationSanity.nilpotent_holonomy.1,
    HolonomyNilpotent.path_one_ne⟩

end General

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H' G] [Group G]
  [LieGroup J (minSmoothness ℝ 3) G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Let `U(i)` be the link variables of a gauge field in a Lie group `G`, and `φ` a representation
of `G` with the derivative `ρ` at `1`. Then the link variables in the representation `ρ` are the
matrices `φ (U(i))`. -/
theorem linkVariables_eq_of_isLinkHolonomy {V L : Type*} (Γ : LinkGraph V L)
    {A : (x : M) → TangentSpace I x →L[ℝ] GroupLieAlgebra J G} {p : V → M} {arc : L → ℝ → M}
    {U : L → G} (h : Γ.IsLinkHolonomy J I A p arc U) {φ : G →* Matrix ι ι ℂ}
    {T : GroupLieAlgebra J G →L[ℝ] Matrix ι ι ℂ} (hφ : HasMFDerivAt J 𝓘(ℝ, Matrix ι ι ℂ) φ 1 T)
    {ρ : GroupLieAlgebra J G →ₗ⁅ℝ⁆ Matrix ι ι ℂ} (hρ : ∀ X, ρ X = T X) (i : L) :
    linkVariables I (fun x => (A x).toLinearMap) ρ arc i = φ (U i) := by
  obtain ⟨hc, -, -, -, g, hg, hU⟩ := h i
  rw [hU]
  refine linkVariables_eq_of_hasDerivWithinAt (k := fun t => φ (g t)) hc.contMDiffOn
    (by simp [hg.apply_zero]) (fun t _ => (Group.isUnit (g t)).map φ) fun t ht => ?_
  rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    ((hc t).mdifferentiableAt (by simp))]
  obtain ⟨D, hD, h1⟩ := exists_hasMFDerivAt_of_one hφ (g t)
  have h2 : HasFDerivAt (fun s => φ (g s)) ((1 : ℝ →L[ℝ] ℝ).smulRight
      (φ (g t) * ρ (A (arc i t) (mfderiv 𝓘(ℝ, ℝ) I (arc i) t (1 : ℝ))))) t := by
    refine (hasMFDerivAt_iff_hasFDerivAt.1 (hD.comp t (hg.hasMFDerivAt t))).congr_fderiv ?_
    rw [hρ, ← h1]
    exact ContinuousLinearMap.ext fun r => map_smul D (show ℝ from r) _
  simpa using h2.hasDerivAt.hasDerivWithinAt

end LieGroup

section MarkedPoint

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ}

/-- On the line, with the integers as vertices, the constant field `X dt` has the link variables
`exp (ρ X)`. -/
theorem linkVariables_line (X : 𝔤) (n : ℤ) :
    linkVariables 𝓘(ℝ, ℝ) (fun _ => LinearMap.toSpanSingleton ℝ 𝔤 X) ρ (fun (n : ℤ) t => n + t) n =
      NormedSpace.exp (ρ X) := by
  refine (linkVariables_eq_of_hasDerivWithinAt (k := fun t => NormedSpace.exp (t • ρ X))
    (contDiff_const.add contDiff_id).contMDiff.contMDiffOn (by simp)
    (fun t _ => Matrix.isUnit_exp _) fun t ht => ?_).trans (by simp)
  refine (hasDerivAt_exp_smul_const (ρ X) t).hasDerivWithinAt.congr_deriv (congrArg _ ?_)
  rw [mfderivWithin_eq_fderivWithin]
  refine ((congrArg (fun r : ℝ => ρ (r • X)) (((hasDerivAt_id t).const_add
    (n : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))).trans ?_).symm
  simp

/-- The gauge field `X dθ` on the plane with the marked point `0`, for the angle `θ`. -/
noncomputable def angleField (X : 𝔤) (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] 𝔤 :=
  (Complex.imLm ∘ₗ LinearMap.mulRight ℝ z⁻¹).smulRight X

/-- The field `X dθ` is flat away from the marked point: the link variable along `exp w` depends
only on the angle by which the link turns about that point. -/
theorem linkVariables_angleField (X : 𝔤) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) :
    linkVariables 𝓘(ℝ, ℂ) (angleField X) ρ (fun _ t => Complex.exp (w t)) () =
      NormedSpace.exp ((w 1 - w 0).im • ρ X) := by
  have hd : ∀ t : ℝ, HasDerivAt w (deriv w t) t := fun t =>
    (hw.differentiable (by simp) t).hasDerivAt
  have hi : ∀ t : ℝ, HasDerivAt (fun s => (w s - w 0).im) (deriv w t).im t := fun t =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hd t).sub_const _)
  refine linkVariables_eq_of_hasDerivWithinAt
    (k := fun t => NormedSpace.exp ((w t - w 0).im • ρ X))
    hw.cexp.contMDiff.contMDiffOn (by simp) (fun t _ => Matrix.isUnit_exp _) fun t ht => ?_
  have h1 : angleField X (Complex.exp (w t))
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s => Complex.exp (w s)) (Icc 0 1) t (1 : ℝ)) =
      (deriv w t).im • X := by
    rw [mfderivWithin_eq_fderivWithin]
    refine congrArg (fun v : ℂ => (v * (Complex.exp (w t))⁻¹).im • X)
      ((hd t).cexp.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)) |>.trans ?_
    rw [mul_right_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
  rw [h1]
  refine (((hasDerivAt_exp_smul_const (ρ X) (w t - w 0).im).scomp t
    (hi t)).hasDerivWithinAt).congr_deriv ?_
  simp

end MarkedPoint

section Torus

open HeegaardFloer HeegaardFloer.AngleTorus RiemannSurface

/-- The torus as a real manifold. -/
theorem isManifold_angleTorus : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _

attribute [local instance] isManifold_angleTorus

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The gauge field `X dx + Y dy` on the torus of two angles `x`, `y`. -/
noncomputable def torusField (X Y : 𝔤) (p : AngleTorus) : TangentSpace 𝓘(ℝ, ℂ) p →ₗ[ℝ] 𝔤 :=
  (Complex.reLm.smulRight X + Complex.imLm.smulRight Y : ℂ →ₗ[ℝ] 𝔤)

/-- The velocities of the two loops are `2π` and `2π i`. -/
theorem mfderivWithin_loop (l : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (show ℂ from mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (loop l) (Icc 0 1) t (1 : ℝ)) =
      (2 * π : ℝ) * if l then Complex.I else 1 := by
  have h1 : HasDerivAt (fun s : ℝ => (2 * π * s * if l then Complex.I else 1 : ℂ))
      ((2 * π : ℝ) * if l then Complex.I else 1) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (2 * π : ℂ)).mul_const
      (if l then Complex.I else 1 : ℂ)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (loop l) t
      (ContinuousLinearMap.toSpanSingleton ℝ ((2 * π : ℝ) * if l then Complex.I else 1 : ℂ)) :=
    ⟨(continuous_loop l).continuousAt, (hasDerivAt_chartAt_proj_comp (p := loop l t) h1
      (mem_chart_source ℂ (loop l t))).hasFDerivAt.hasFDerivWithinAt⟩
  rw [h2.hasMFDerivWithinAt.mfderivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt]
  exact one_smul ℝ _

/-- The fat graph on the torus with the two coordinate circles as links has the link variables
`exp (2π X)` and `exp (2π Y)`. -/
theorem linkVariables_torusBunch (P : Finset AngleTorus)
    (hP : ∀ p ∈ P, (p.1 ≠ 1 ∧ p.2 ≠ 1) ∧ ∀ q ∈ P, p = q) (X Y : 𝔤)
    (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (l : Bool) :
    linkVariables 𝓘(ℝ, ℂ) (torusField X Y) ρ (torusBunch P hP).arc l =
      NormedSpace.exp ((2 * π) • if l then ρ Y else ρ X) := by
  set Z : Matrix ι ι ℂ := (2 * π) • if l then ρ Y else ρ X with hZ
  refine (linkVariables_eq_of_hasDerivWithinAt (k := fun t => NormedSpace.exp (t • Z))
    (contMDiff_proj_comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul
      contDiff_const)).contMDiffOn (by simp) (fun t _ => Matrix.isUnit_exp _) fun t ht =>
    (hasDerivAt_exp_smul_const Z t).hasDerivWithinAt.congr_deriv (congrArg _ ?_)).trans (by simp)
  refine ((congrArg (fun v : ℂ => ρ (v.re • X + v.im • Y)) (mfderivWithin_loop l ht)).trans ?_).symm
  cases l <;> simp [hZ]

/-- The gauge field `E₁₂ dx + E₂₁ dy` is not flat: the product of its link variables once around
the plaquette `a b a⁻¹ b⁻¹` is not `1`. -/
theorem linkVariables_plaquette_ne_one (P : Finset AngleTorus)
    (hP : ∀ p ∈ P, (p.1 ≠ 1 ∧ p.2 ≠ 1) ∧ ∀ q ∈ P, p = q)
    {U : Bool → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U = linkVariables 𝓘(ℝ, ℂ) (torusField (Matrix.single 0 1 1) (Matrix.single 1 0 1))
      LieHom.id (torusBunch P hP).arc) :
    U false * U true * (U false)⁻¹ * (U true)⁻¹ ≠ 1 := fun h => by
  rw [hU, linkVariables_torusBunch, linkVariables_torusBunch, ← Matrix.exp_neg, ← Matrix.exp_neg,
    LinearAlgebraicGroup.exp_of_mul_self_eq_zero _ (by simp),
    LinearAlgebraicGroup.exp_of_mul_self_eq_zero _ (by simp),
    LinearAlgebraicGroup.exp_of_mul_self_eq_zero _ (by simp),
    LinearAlgebraicGroup.exp_of_mul_self_eq_zero _ (by simp)] at h
  have h2 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] at h2
  have h3 : (2 * π) ^ 2 * (1 + (2 * π) ^ 2) = 0 := by
    exact_mod_cast (show (2 * π : ℂ) ^ 2 * (1 + (2 * π) ^ 2) = 0 by linear_combination h2)
  have h4 : 0 < (2 * π) ^ 2 * (1 + (2 * π) ^ 2) := by positivity
  exact h4.ne' h3

end Torus

end Published2.PathTransport.LinkVariablesSanity
