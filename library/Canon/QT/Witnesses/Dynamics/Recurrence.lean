import Canon.Dynamics.Recurrence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open Set MeasureTheory Real

namespace QT.Witnesses.Dynamics.Recurrence

/-- The Minkowski form `⟨a, b⟩ = -a₀b₀ + a₁b₁ + a₂b₂` on `ℝ^{2,1} = ℝ × ℝ × ℝ`. -/
def minkowski (a b : ℝ × ℝ × ℝ) : ℝ := -(a.1 * b.1) + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- `(x, v)` is a unit tangent vector of the hyperboloid `ℍ²`: `⟨x, x⟩ = -1`, `x₀ > 0`,
`⟨x, v⟩ = 0` and `⟨v, v⟩ = 1`. -/
def IsUnitTangentH2 (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : Prop :=
  minkowski p.1 p.1 = -1 ∧ 0 < p.1.1 ∧ minkowski p.1 p.2 = 0 ∧ minkowski p.2 p.2 = 1

/-- The unit tangent bundle `T¹ℍ²` of the hyperbolic plane, in the hyperboloid model. -/
abbrev UnitTangentH2 : Type := {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) // IsUnitTangentH2 p}

/-- On `T¹ℍ²`, `v₀² + 1 ≤ x₀²`: the time component of `v` is dominated by that of `x`. -/
theorem sq_add_one_le_sq {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hp : IsUnitTangentH2 p) :
    p.2.1 ^ 2 + 1 ≤ p.1.1 ^ 2 := by
  rcases p with ⟨⟨x₀, x₁, x₂⟩, ⟨v₀, v₁, v₂⟩⟩
  obtain ⟨hxx, -, hxv, hvv⟩ := hp
  simp only [minkowski] at hxx hxv hvv ⊢
  have key : x₀ ^ 2 - 1 - v₀ ^ 2 = (x₁ * v₂ - x₂ * v₁) ^ 2 := by
    linear_combination (-(x₀ ^ 2 - 1) - (x₁ ^ 2 + x₂ ^ 2 - x₀ ^ 2 + 1)) * hvv -
      (1 + v₀ ^ 2) * hxx + (2 * x₀ * v₀ + (x₁ * v₁ + x₂ * v₂ - x₀ * v₀)) * hxv
  nlinarith [sq_nonneg (x₁ * v₂ - x₂ * v₁)]

/-- On `T¹ℍ²`, `x₀ + v₀ > 0` and `x₀ - v₀ > 0`. -/
theorem add_pos_and_sub_pos {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hp : IsUnitTangentH2 p) :
    0 < p.1.1 + p.2.1 ∧ 0 < p.1.1 - p.2.1 := by
  have h := sq_add_one_le_sq hp
  have h0 := hp.2.1
  constructor <;> nlinarith [sq_nonneg (p.1.1 + p.2.1), sq_nonneg (p.1.1 - p.2.1)]

/-- The time component of `φ_t(x, v)` in exponential form. -/
theorem cosh_mul_add_sinh_mul (t a b : ℝ) :
    cosh t * a + sinh t * b = (exp t * (a + b) + exp (-t) * (a - b)) / 2 := by
  rw [cosh_eq, sinh_eq]
  ring

/-- The geodesic flow on `T¹ℍ²`: `φ_t(x, v) = (cosh t · x + sinh t · v, sinh t · x + cosh t · v)`,
the unit-speed geodesic through `x` in direction `v` with its velocity. -/
def geodesicFlow (t : ℝ) (p : UnitTangentH2) : UnitTangentH2 :=
  ⟨(cosh t • p.1.1 + sinh t • p.1.2, sinh t • p.1.1 + cosh t • p.1.2), by
    obtain ⟨hxx, hx0, hxv, hvv⟩ := p.2
    have hcs := cosh_sq_sub_sinh_sq t
    simp only [minkowski] at hxx hxv hvv
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [minkowski, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination cosh t ^ 2 * hxx + 2 * cosh t * sinh t * hxv + sinh t ^ 2 * hvv - hcs
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [cosh_mul_add_sinh_mul]
      obtain ⟨h1, h2⟩ := add_pos_and_sub_pos p.2
      positivity
    · simp only [minkowski, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination cosh t * sinh t * hxx + (cosh t ^ 2 + sinh t ^ 2) * hxv +
        cosh t * sinh t * hvv
    · simp only [minkowski, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination sinh t ^ 2 * hxx + 2 * cosh t * sinh t * hxv + cosh t ^ 2 * hvv + hcs⟩

/-- The geodesic flow at time `0` is the identity. -/
theorem geodesicFlow_zero : geodesicFlow 0 = id := by
  funext p
  apply Subtype.ext
  simp [geodesicFlow]

/-- The geodesic flow is a flow: `φ_{s+t} = φ_s ∘ φ_t`. -/
theorem geodesicFlow_add (s t : ℝ) : geodesicFlow (s + t) = geodesicFlow s ∘ geodesicFlow t := by
  funext p
  apply Subtype.ext
  simp only [geodesicFlow, Function.comp_apply, cosh_add, sinh_add]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    ring

/-- Geodesic polar coordinates on `T¹ℍ²`: the base point `(cosh r, sinh r cos α, sinh r sin α)`
and the unit vector at angle `θ` from the radial direction. -/
def polarFrame (q : ℝ × ℝ × ℝ) : UnitTangentH2 :=
  ⟨((cosh q.1, sinh q.1 * cos q.2.1, sinh q.1 * sin q.2.1),
    (cos q.2.2 * sinh q.1, cos q.2.2 * cosh q.1 * cos q.2.1 - sin q.2.2 * sin q.2.1,
      cos q.2.2 * cosh q.1 * sin q.2.1 + sin q.2.2 * cos q.2.1)), by
    have h1 := sin_sq_add_cos_sq q.2.1
    have h2 := cosh_sq_sub_sinh_sq q.1
    have h3 := sin_sq_add_cos_sq q.2.2
    refine ⟨?_, cosh_pos q.1, ?_, ?_⟩ <;> simp only [minkowski]
    · linear_combination sinh q.1 ^ 2 * h1 - h2
    · linear_combination cos q.2.2 * cosh q.1 * sinh q.1 * h1
    · linear_combination (cos q.2.2 ^ 2 * cosh q.1 ^ 2 + sin q.2.2 ^ 2) * h1 +
        cos q.2.2 ^ 2 * h2 + h3⟩

theorem continuous_polarFrame : Continuous polarFrame :=
  Continuous.subtype_mk (by fun_prop) _

/-- The Liouville density `sinh r dr dα dθ` on `r > 0`, `α, θ ∈ [0, 2π)`. -/
def liouvilleDensity : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Ioi 0 ×ˢ Ico 0 (2 * π) ×ˢ Ico 0 (2 * π))).withDensity
    fun q ↦ ENNReal.ofReal (sinh q.1)

/-- The Liouville measure of `T¹ℍ²`: hyperbolic area `sinh r dr dα` times arc length `dθ` on the
fibre circle, as the pushforward of `liouvilleDensity` by geodesic polar coordinates. -/
def liouville : Measure UnitTangentH2 :=
  liouvilleDensity.map polarFrame

/-- The Liouville measure of `T¹ℍ²` is not zero. -/
theorem liouville_ne_zero : liouville ≠ 0 := by
  intro h
  have hu := congrArg (fun μ : Measure UnitTangentH2 ↦ μ univ) h
  simp only [liouville, Measure.coe_zero, Pi.zero_apply] at hu
  rw [Measure.map_apply continuous_polarFrame.measurable MeasurableSet.univ, preimage_univ,
    liouvilleDensity, withDensity_apply_eq_zero'
      (by fun_prop : AEMeasurable (fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (sinh q.1)) _),
    inter_univ, Measure.restrict_apply' (by measurability)] at hu
  have hsub : Ioi 0 ×ˢ Ico 0 (2 * π) ×ˢ Ico 0 (2 * π) ⊆
      {q : ℝ × ℝ × ℝ | ENNReal.ofReal (sinh q.1) ≠ 0} ∩
        Ioi 0 ×ˢ Ico 0 (2 * π) ×ˢ Ico 0 (2 * π) := fun q hq ↦
    ⟨by
      have hr : -q.1 < q.1 := by linarith [mem_Ioi.1 hq.1]
      have := exp_lt_exp.2 hr
      simp only [mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le, sinh_eq]
      linarith, hq⟩
  have h0 := measure_mono_null hsub hu
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioi, Real.volume_Ico, sub_zero] at h0
  simp at h0
  linarith [pi_pos]

/-- The unit tangent vectors over the ball of radius `arcosh n` about `e₀`. -/
def ballBundle (n : ℕ) : Set UnitTangentH2 := {p | p.1.1.1 ≤ n}

/-- The balls `ballBundle n` exhaust `T¹ℍ²`. -/
theorem iUnion_ballBundle : ⋃ n, ballBundle n = univ :=
  eq_univ_of_forall fun p ↦ mem_iUnion.2 ⟨⌈p.1.1.1⌉₊, show p.1.1.1 ≤ _ from Nat.le_ceil _⟩

/-- Under the geodesic flow, the unit tangent vectors over a ball eventually do not return. -/
theorem isEventuallyNonreturning_ballBundle (n : ℕ) :
    IsEventuallyNonreturning geodesicFlow liouville (ballBundle n) := by
  refine ⟨measurableSet_le (by fun_prop) measurable_const, 4 * (n : ℝ) ^ 2 + 1, by positivity,
    fun t ht ↦ ?_⟩
  convert measure_empty (μ := liouville)
  refine eq_empty_of_forall_notMem fun q ⟨hq, p, hp, hpq⟩ ↦ ?_
  subst hpq
  simp only [ballBundle, mem_ofPred_eq, geodesicFlow, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul] at hp hq
  rw [cosh_mul_add_sinh_mul] at hq
  obtain ⟨ha, hb⟩ := add_pos_and_sub_pos p.2
  have hab := sq_add_one_le_sq p.2
  have hE := add_one_le_exp t
  have hE' := exp_pos (-t)
  set a := p.1.1.1 + p.1.2.1
  set b := p.1.1.1 - p.1.2.1
  have hab' : 1 ≤ a * b := by simp only [a, b]; nlinarith
  have hb2 : b ≤ 2 * n := by simp only [b]; linarith
  have hEa : exp t * a ≤ 2 * n := by nlinarith [mul_pos hE' hb]
  nlinarith [mul_le_mul_of_nonneg_right hEa hb.le, mul_le_mul_of_nonneg_left hab' (exp_pos t).le,
    mul_le_mul_of_nonneg_left hb2 (show (0 : ℝ) ≤ 2 * n by positivity)]

/-- The Hopf decomposition of the geodesic flow on `T¹ℍ²` of the
hyperbolic plane, with its Liouville measure. `ℍ²` is a complete hyperbolic surface of infinite
volume, and the decomposition is totally dissipative: `D = T¹ℍ²` is the union of the unit tangent
vectors over the balls about `e₀`, each of which eventually does not return, and `R = ∅`
(`hopfDecomposition_recurrentPart`).
See more: Thurston, The Geometry and Topology of Three-Manifolds, §9.9, proof of Theorem 9.9.1. -/
def hopfDecomposition : HopfDecomposition geodesicFlow liouville where
  dissipativePart := univ
  exists_eq_iUnion :=
    ⟨ballBundle, isEventuallyNonreturning_ballBundle, iUnion_ballBundle.symm⟩
  ae_subset := fun _ _ ↦ Filter.Eventually.of_forall fun x _ ↦ mem_univ x

/-- The geodesic flow of `ℍ²` has empty recurrent part. -/
theorem hopfDecomposition_recurrentPart : hopfDecomposition.recurrentPart = ∅ :=
  compl_univ

end QT.Witnesses.Dynamics.Recurrence
