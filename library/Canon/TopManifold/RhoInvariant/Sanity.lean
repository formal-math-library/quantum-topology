/-
Tests for L²-signatures and the rho invariant.
-/
import Canon.GroupTheory.PolyTorsionFreeAbelian.Sanity
import Canon.TopManifold.RhoInvariant
import Canon.Lemmas.MeasureTheory.CompactMoments
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.RelativeCohomology.VectorSpace
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Manifold.FundamentalCycle.Sanity
import Canon.Manifold.Models.ClosedBallFundamentalCycle
import Canon.TopManifold.Basic.Sanity
import Canon.TopManifold.Boundary.Sanity
import Canon.TopManifold.Signature
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cocycle
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cycle
import Canon.Lemmas.FurtherTheory.RhoInvariant.BaseKnot
import Canon.Lemmas.FurtherTheory.RhoInvariant.CompactSignature
import Canon.Lemmas.FurtherTheory.RhoInvariant.Handlebody
import Canon.Lemmas.FurtherTheory.RhoInvariant.Homeomorph
import Canon.Lemmas.FurtherTheory.RhoInvariant.Independence
import Canon.Lemmas.FurtherTheory.RhoInvariant.InfectionAdditivity
import Canon.Lemmas.FurtherTheory.RhoInvariant.KnotInfection
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.CircleMean
import Canon.Lemmas.FurtherTheory.RhoInvariant.OrdinarySignature
import Canon.Lemmas.FurtherTheory.RhoInvariant.RelativeClass
import Canon.Lemmas.FurtherTheory.RhoInvariant.Subgroup
import Canon.Lemmas.FurtherTheory.RhoInvariant.ThreeTorus
import Canon.Lemmas.FurtherTheory.RhoInvariant.Trefoil
import Canon.Lemmas.FurtherTheory.RhoInvariant.WittClass
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.ProjectivePlaneCircleSignature
import Canon.Lemmas.TopManifold.ProjectivePlaneCyclicSignature
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tests for L²-signatures

A hermitian matrix over the group algebra of any group has exactly one signature, another matrix
none.  That of `1` is `1`, that of `-1` is `-1`, that of the hyperbolic matrix is `0`, and that of
`1 + g`, for `g` of order two, is `1/2`, half of the ordinary signature of its image over the
trivial group.  Over `ℤ` it is the mean over the circle of the signatures of the values of the
matrix, and that of the example of Cochran, Orr and Teichner is `-4/3`.  The signature changes its
sign with the matrix, and a form that vanishes on two complementary halves has signature `0`.

A compact connected 4-manifold with a homomorphism to a PTFA group and a relative fundamental cycle
has exactly one equivariant signature, whatever the cocycle that induces the homomorphism and the
cycle in its class.  It is that of the matrix of any generating family, so of the form over the
field of fractions, where it is the value of a homomorphism from the Witt group; the ordinary
signature over the trivial group, and on closed manifolds over every group; and `0` if the form
vanishes on a half-rank part, or if the second homology comes from the boundary, as in a cylinder
and in the cobordism of an infection by a knot.  It is the same over a subgroup and over the group.

Over every PTFA group the closed 4-ball has equivariant signature `0` and no other, so the rho
invariant of the 3-sphere is `0`, and over a group with torsion it has none; so is every rho
invariant over the trivial group; euclidean 3-space bounds no compact manifold and has none.  The
complex projective plane has equivariant signature `1` over the trivial group.  Both signatures and
the rho invariant change their signs with the orientation, and the twisted intersection number is
sesquilinear and vanishes on a coboundary and a cocycle on a relative cycle.

A 3-manifold that bounds over a PTFA group has a rho invariant, which does not depend on the
bounding manifold, whose signatures are additive under gluing along the boundary.  Homeomorphisms
keep it, and of a homomorphism onto a group only the kernel matters; so it is `0` if the kernel is
characteristic and a homeomorphism reverses the orientation.  It is `0` if the bounding manifold has
ordinary signature `0` and its form vanishes on a half-rank part, and for the trivial homomorphism
over every PTFA group, and the same over a subgroup and over the group, where both exist, as they do
together for a factor of a product.  Any two elements of a PTFA group, so also two that do not
commute, generate the image of a homomorphism with rho invariant `0`.  For the 3-torus it is `0` and
no other number, whatever the homomorphism, and every homomorphism has it in a bigger group.  For
the zero surgery on a knot and a surjection onto `ℤ` it is the mean over the circle of the
signatures of the knot, so `-4/3` for the right-handed trefoil.  If the Seifert matrix has genus one
and the diagonal `-2`, `-m`, this is `2θ/π - 2`, `cos θ = 1 - 1/(4m)`, a negative number, which
becomes positive for the opposite orientation.  Infection by a knot adds the rho invariant of the
zero surgery on the knot.
-/

namespace GroupRing.L2SignatureSanity

open MeasureTheory Set

/-- The group of order two. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The non-trivial element of the group of order two. -/
abbrev gen : C2 := Multiplicative.ofAdd 1

/-- A matrix has at most one `L²`-signature. -/
theorem isL2Signature_unique {Γ : Type} [Group Γ] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)) {s t : ℝ}
    (hs : IsL2Signature A s) (ht : IsL2Signature A t) : s = t := by
  obtain ⟨-, μ, hμ, ⟨R, hR⟩, hμn, rfl⟩ := hs
  obtain ⟨-, ν, hν, ⟨S, hS⟩, hνn, rfl⟩ := ht
  rw [Measure.ext_of_moments hR hS fun n => by exact_mod_cast (hμn n).trans (hνn n).symm]

/-- **Existence.**  A matrix over the group algebra of any group that equals its conjugate transpose
has exactly one `L²`-signature. -/
theorem existsUnique_isL2Signature {Γ : Type} [Group Γ] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)} (hA : ∀ i j, A i j = adjointElement (A j i)) :
    ∃! s, IsL2Signature A s :=
  (TopologicalFour.LTwo.exists_isL2Signature hA).imp fun _ h =>
    ⟨h, fun _ h' => isL2Signature_unique A h' h⟩

/-- The integral of a power against a point mass with weight. -/
theorem integral_pow_smul_dirac (w a : ℝ) (hw : 0 ≤ w) (n : ℕ) :
    ∫ x, x ^ n ∂(ENNReal.ofReal w • Measure.dirac a) = w * a ^ n := by
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw, smul_eq_mul]

/-- The `n`-th power of a matrix with one entry. -/
theorem pow_one_by_one {Γ : Type} [Group Γ] (r : MonoidAlgebra ℂ Γ) (n : ℕ) :
    ((!![r] : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ Γ)) ^ n) 0 0 = r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
    simp

/-- The signature of a one by one matrix with entry the constant `a` is the sign of `a`. -/
theorem isL2Signature_const {Γ : Type} [Group Γ] (a : ℝ) :
    IsL2Signature (!![MonoidAlgebra.single (1 : Γ) (a : ℂ)] :
      Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ Γ))
      (if 0 < a then 1 else if a < 0 then -1 else 0) := by
  refine ⟨fun i j => ?_, Measure.dirac a, inferInstance, ⟨|a|, ?_⟩, fun n => ?_, ?_⟩
  · fin_cases i; fin_cases j; simp [adjointElement]
  · simp [le_abs_self, neg_abs_le]
  · simp only [powerTrace, Fin.sum_univ_one]
    rw [pow_one_by_one, MonoidAlgebra.single_pow, integral_dirac]
    simp
  · rcases lt_trichotomy a 0 with h | h | h
    · simp [h, h.le.not_gt, Measure.dirac_apply' _ measurableSet_Ioi,
        Measure.dirac_apply' _ measurableSet_Iio]
    · simp [h]
    · simp [h, h.le.not_gt, Measure.dirac_apply' _ measurableSet_Ioi,
        Measure.dirac_apply' _ measurableSet_Iio]

/-- The signature of `1 + g`, for `g` of order two, is `1/2`: it is twice a projection of trace
`1/2`. -/
theorem isL2Signature_one_add_gen :
    IsL2Signature (!![1 + MonoidAlgebra.single gen 1] :
      Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ C2)) (1 / 2) := by
  refine ⟨fun i j => ?_,
    ENNReal.ofReal (1 / 2) • Measure.dirac 2 + ENNReal.ofReal (1 / 2) • Measure.dirac 0,
    ⟨by simp⟩, ⟨2, ?_⟩, fun n => ?_, ?_⟩
  · have hg : gen⁻¹ = gen := by decide
    have hne : ((1 : C2)) ≠ gen := by decide
    fin_cases i; fin_cases j
    simp only [adjointElement, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]
    rw [Finsupp.sum_add_index (by simp) (by simp)]
    simp [hg]
  · simp [Measure.dirac_apply' _ measurableSet_Icc.compl]
  · have hsq : (1 + MonoidAlgebra.single gen (1 : ℂ)) * (1 + MonoidAlgebra.single gen 1) =
        (2 : ℂ) • (1 + MonoidAlgebra.single gen (1 : ℂ)) := by
      have : gen * gen = 1 := by decide
      simp [add_mul, mul_add, MonoidAlgebra.single_mul_single, this, MonoidAlgebra.one_def,
        two_smul]
      abel
    have hpow : ∀ m : ℕ, (1 + MonoidAlgebra.single gen (1 : ℂ)) ^ (m + 1) =
        (2 : ℂ) ^ m • (1 + MonoidAlgebra.single gen (1 : ℂ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, smul_mul_assoc, hsq, smul_smul, pow_succ]
    have hint : ∀ c : ℝ, Integrable (fun x => x ^ n)
        (ENNReal.ofReal (1 / 2) • Measure.dirac c) :=
      fun c => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure (hint _) (hint _), integral_pow_smul_dirac _ _ (by norm_num),
      integral_pow_smul_dirac _ _ (by norm_num)]
    simp only [powerTrace, Fin.sum_univ_one]
    rw [pow_one_by_one]
    have hne : gen ≠ 1 := by decide
    cases n with
    | zero => simp [MonoidAlgebra.one_def]; norm_num
    | succ m =>
      rw [hpow]
      simp [MonoidAlgebra.one_def, hne.symm, pow_succ]
      ring
  · simp [Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Iio]

/-- The signature of the hyperbolic matrix is `0`. -/
theorem isL2Signature_hyperbolic {Γ : Type} [Group Γ] :
    IsL2Signature (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ Γ)) 0 := by
  have hsq : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ Γ)) * !![0, 1; 1, 0] =
      1 := by simp [Matrix.one_fin_two]
  refine ⟨fun i j => ?_, Measure.dirac 1 + Measure.dirac (-1), inferInstance, ⟨1, ?_⟩,
    fun n => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [adjointElement, MonoidAlgebra.one_def]
  · simp [Measure.dirac_apply' _ measurableSet_Icc.compl]
  · rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [powerTrace, pow_mul (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ Γ)),
        pow_two, hsq, one_pow]
      simp [MonoidAlgebra.one_def]
      norm_num
    · rw [powerTrace, pow_succ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ Γ)),
        pow_mul (!![0, 1; 1, 0] :
        Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ Γ)), pow_two, hsq, one_pow]
      simp [pow_succ, pow_mul]
  · simp [Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Iio]

/-- A matrix that is not hermitian has no signature. -/
theorem not_isL2Signature_of_not_hermitian (s : ℝ) :
    ¬ IsL2Signature (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ Unit)) s := by
  intro h
  have := h.1 0 1
  simp [adjointElement, MonoidAlgebra.one_def] at this

/-- The generator of the infinite cyclic group. -/
abbrev tee : Multiplicative ℤ := Multiplicative.ofAdd 1

/-- The Laurent polynomial `t + t⁻¹ - 2`. -/
noncomputable def laurent : MonoidAlgebra ℂ (Multiplicative ℤ) :=
  MonoidAlgebra.single tee 1 + MonoidAlgebra.single tee⁻¹ 1 + MonoidAlgebra.single 1 (-2)

/-- The value of a Laurent polynomial at `exp (i θ)`. -/
noncomputable def evalAt (θ : ℝ) : MonoidAlgebra ℂ (Multiplicative ℤ) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ)
    { toFun := fun k => Complex.exp ((Multiplicative.toAdd k : ℤ) * θ * Complex.I)
      map_one' := by simp
      map_mul' := fun a b => by rw [← Complex.exp_add]; push_cast [toAdd_mul]; ring_nf }

/-- The value of a monomial. -/
theorem evalAt_single (θ : ℝ) (k : Multiplicative ℤ) (c : ℂ) :
    evalAt θ (MonoidAlgebra.single k c) =
      c * Complex.exp ((Multiplicative.toAdd k : ℤ) * θ * Complex.I) := by
  simp [evalAt]

/-- On the circle `t + t⁻¹ - 2` is `2 cos θ - 2`. -/
theorem evalAt_laurent (θ : ℝ) : evalAt θ laurent = ((2 * Real.cos θ - 2 : ℝ) : ℂ) := by
  simp only [laurent, map_add, evalAt_single]
  simp only [toAdd_inv, toAdd_ofAdd, toAdd_one]
  push_cast
  rw [Complex.cos]
  ring_nf
  simp
  ring

/-- The constant coefficient is the mean value over the circle. -/
theorem integral_evalAt (r : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    Continuous (fun θ => evalAt θ r) ∧
      ∫ θ in -Real.pi..Real.pi, evalAt θ r = 2 * Real.pi * r.coeff 1 := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simpa using continuous_const
  | add f g hf hg =>
    refine ⟨by simpa using hf.1.fun_add hg.1, ?_⟩
    simp only [map_add]
    rw [intervalIntegral.integral_add (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _),
      hf.2, hg.2]
    simp [mul_add]
  | single k c =>
    simp only [evalAt_single]
    refine ⟨by fun_prop, ?_⟩
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective k
    rw [intervalIntegral.integral_const_mul]
    simp only [toAdd_ofAdd]
    rcases eq_or_ne m 0 with rfl | hm
    · simp; ring
    · have hne : Multiplicative.ofAdd m ≠ 1 := by simpa using hm
      have h : ((m : ℂ) * Complex.I) ≠ 0 := by simp [hm]
      have := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) h
      simp only [mul_right_comm (m : ℂ) _ Complex.I] at this ⊢
      rw [this]
      have he : Complex.exp ((m : ℂ) * Complex.I * (Real.pi : ℝ)) =
          Complex.exp ((m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) :=
        Complex.exp_eq_exp_iff_exists_int.2 ⟨m, by push_cast; ring⟩
      simp [he, hne.symm]

/-- The trace of a power of `t + t⁻¹ - 2 + c` is the mean of the power of its values. -/
theorem coeff_pow (c : ℝ) (n : ℕ) :
    (((laurent + MonoidAlgebra.single 1 (c : ℂ)) ^ n).coeff 1 : ℂ) =
      (((∫ θ in -Real.pi..Real.pi, (2 * Real.cos θ - 2 + c) ^ n) / (2 * Real.pi) : ℝ) : ℂ) := by
  have h := (integral_evalAt ((laurent + MonoidAlgebra.single 1 (c : ℂ)) ^ n)).2
  have hf : (fun θ => evalAt θ ((laurent + MonoidAlgebra.single 1 (c : ℂ)) ^ n)) =
      fun θ => (((2 * Real.cos θ - 2 + c) ^ n : ℝ) : ℂ) := by
    funext θ
    simp [map_pow, evalAt_laurent, evalAt_single]
  rw [hf, intervalIntegral.integral_ofReal] at h
  have : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast
  rw [h]
  field_simp

/-- The hermitian matrix of two by two with `t + t⁻¹ - 2` on the diagonal and the group elements
`g`, `g⁻¹` beside it has signature `-4/3`: for `g = 1` this is the example of Cochran, Orr and
Teichner over `ℤ`, and for `g = t` the hermitian condition needs the inverse of `t`. -/
theorem isL2Signature_neg_four_thirds (g : Multiplicative ℤ) :
    IsL2Signature (!![laurent, MonoidAlgebra.single g 1; MonoidAlgebra.single g⁻¹ 1, laurent] :
      Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ (Multiplicative ℤ))) (-4 / 3) := by
  set u : MonoidAlgebra ℂ (Multiplicative ℤ) := MonoidAlgebra.single g 1
  set v : MonoidAlgebra ℂ (Multiplicative ℤ) := MonoidAlgebra.single g⁻¹ 1
  have huv : u * v = 1 := by simp [u, v, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  obtain ⟨p, hp⟩ : ∃ p, p = laurent + MonoidAlgebra.single 1 ((1 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = laurent + MonoidAlgebra.single 1 ((-1 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hp' : p = laurent + 1 := by simp [hp, MonoidAlgebra.one_def]
  have hq' : q = laurent - 1 := by simp [hq, MonoidAlgebra.one_def, sub_eq_add_neg]
  have hpow : ∀ n : ℕ, (2 : ℂ) • (!![laurent, u; v, laurent] : Matrix (Fin 2) (Fin 2) _) ^ n =
      !![p ^ n + q ^ n, u * (p ^ n - q ^ n); v * (p ^ n - q ^ n), p ^ n + q ^ n] := by
    intro n
    induction n with
    | zero => refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [two_smul]
    | succ n ih =>
      rw [pow_succ, ← smul_mul_assoc, ih]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_succ, hp', hq']
      · linear_combination ((laurent + 1) ^ n - (laurent - 1) ^ n) * huv
      · ring
      · ring
      · linear_combination ((laurent + 1) ^ n - (laurent - 1) ^ n) * huv
  let ν : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  let f : ℝ → ℝ → ℝ := fun c θ => 2 * Real.cos θ - 2 + c
  let w : ENNReal := ENNReal.ofReal (1 / (2 * Real.pi))
  have hfc : ∀ c, Continuous (f c) := fun c => by fun_prop
  refine ⟨fun i j => ?_, w • (ν.map (f 1)) + w • (ν.map (f (-1))), ?_, ⟨5, ?_⟩, fun n => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [adjointElement, u, v, laurent, Finsupp.sum_add_index', ← Finsupp.single_neg,
        map_ofNat] <;> abel
  · have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    have : ∀ c, IsFiniteMeasure (w • ν.map (f c)) := fun c =>
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    infer_instance
  · have h : ∀ c : ℝ, |c| ≤ 1 → ν.map (f c) (Icc (-5) 5)ᶜ = 0 := fun c hc => by
      rw [Measure.map_apply (hfc c).measurable measurableSet_Icc.compl]
      convert measure_empty (μ := ν)
      ext θ
      have := Real.abs_cos_le_one θ
      rw [abs_le] at this hc
      simp only [mem_preimage, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_not, f]
      constructor <;> linarith
    simp [h 1 (by norm_num), h (-1) (by norm_num)]
  · have hint : ∀ c, Integrable (fun x : ℝ => x ^ n) (w • ν.map (f c)) := fun c => by
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      rw [integrable_map_measure (by fun_prop) (hfc c).aemeasurable]
      exact (((hfc c).pow n).intervalIntegrable (-Real.pi) Real.pi).1
    have hmom : ∀ c, ((∫ x, x ^ n ∂(w • ν.map (f c)) : ℝ) : ℂ) =
        (((laurent + MonoidAlgebra.single 1 (c : ℂ)) ^ n).coeff 1 : ℂ) := fun c => by
      rw [coeff_pow, integral_smul_measure, integral_map (hfc c).aemeasurable (by fun_prop),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      simp only [w, smul_eq_mul,
        ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / (2 * Real.pi) by positivity)]
      norm_cast
      simp [ν, f, div_eq_inv_mul]
    rw [integral_add_measure (hint 1) (hint (-1)), Complex.ofReal_add, hmom, hmom, ← hp, ← hq]
    have h00 := congrArg (fun M => (M 0 0).coeff 1) (hpow n)
    have h11 := congrArg (fun M => (M 1 1).coeff 1) (hpow n)
    simp at h00 h11
    simp only [powerTrace, Fin.sum_univ_two]
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply]
    linear_combination (-1 / 2 : ℂ) * h00 + (-1 / 2 : ℂ) * h11
  · have hv : ∀ (c : ℝ) (S : Set ℝ), MeasurableSet S → ((w • ν.map (f c)) S).toReal =
        1 / (2 * Real.pi) * (volume (f c ⁻¹' S ∩ Ioc (-Real.pi) Real.pi)).toReal := fun c S hS => by
      rw [Measure.smul_apply, Measure.map_apply (hfc c).measurable hS,
        Measure.restrict_apply ((hfc c).measurable hS), smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1 / (2 * Real.pi) by positivity)]
    have hlt : ∀ θ ∈ Ioc (-Real.pi) Real.pi,
        1 / 2 < Real.cos θ ↔ -(Real.pi / 3) < θ ∧ θ < Real.pi / 3 := fun θ hθ => by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs θ, ← abs_lt]
      exact Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨abs_nonneg θ, abs_le.2 ⟨hθ.1.le, hθ.2⟩⟩
    have hle : ∀ θ, Real.cos θ ≤ 1 := Real.cos_le_one
    have e1 : f 1 ⁻¹' Ioi 0 ∩ Ioc (-Real.pi) Real.pi = Ioo (-(Real.pi / 3)) (Real.pi / 3) := by
      ext θ
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, f]
      constructor
      · rintro ⟨h, hθ⟩; exact (hlt θ hθ).1 (by linarith)
      · rintro h
        have hθ : θ ∈ Ioc (-Real.pi) Real.pi :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        exact ⟨by linarith [(hlt θ hθ).2 h], hθ⟩
    have e2 : f 1 ⁻¹' Iio 0 ∩ Ioc (-Real.pi) Real.pi =
        Ioo (-Real.pi) (-(Real.pi / 3)) ∪ Ioc (Real.pi / 3) Real.pi := by
      ext θ
      simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_union, mem_Ioo, mem_Ioc, f]
      have hpi := Real.pi_pos
      constructor
      · rintro ⟨h, hθ⟩
        by_contra hn
        push Not at hn
        rcases eq_or_lt_of_le (hn.1 hθ.1) with he | hl
        · rw [← he, Real.cos_neg, Real.cos_pi_div_three] at h; linarith
        · rcases lt_or_ge (Real.pi / 3) θ with hg | hg
          · linarith [hn.2 hg, hθ.2]
          · rcases hg.eq_or_lt with he | hg
            · rw [he, Real.cos_pi_div_three] at h; linarith
            · linarith [(hlt θ hθ).2 ⟨hl, hg⟩]
      · intro h
        have hθ : θ ∈ Ioc (-Real.pi) Real.pi := by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
        refine ⟨?_, hθ⟩
        have hne : Real.cos θ ≠ 1 / 2 := fun he => by
          rw [← Real.cos_pi_div_three, ← Real.cos_abs θ] at he
          have := Real.injOn_cos ⟨abs_nonneg θ, abs_le.2 ⟨hθ.1.le, hθ.2⟩⟩
            ⟨by positivity, by linarith⟩ he
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_choice θ with ha | ha <;> linarith
        have hnot : ¬ 1 / 2 < Real.cos θ := fun hh => by
          have := (hlt θ hθ).1 hh
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        rcases lt_or_eq_of_le (not_lt.1 hnot) with hh | hh
        · linarith
        · exact absurd hh hne
    have e3 : f (-1) ⁻¹' Ioi 0 ∩ Ioc (-Real.pi) Real.pi = ∅ := by
      ext θ; simp [f]; intro h; linarith [hle θ]
    have e4 : f (-1) ⁻¹' Iio 0 ∩ Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) Real.pi := by
      ext θ; simp [f]; intros; linarith [hle θ]
    have hfin : ∀ c S, (w • ν.map (f c)) S ≠ ⊤ := fun c S => by
      have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    simp only [Measure.add_apply, ENNReal.toReal_add (hfin _ _) (hfin _ _),
      hv _ _ measurableSet_Ioi, hv _ _ measurableSet_Iio, e1, e2, e3, e4]
    rw [measure_union (by
      rw [Set.disjoint_left]; rintro θ ⟨-, h1⟩ ⟨h2, -⟩; linarith [Real.pi_pos]) measurableSet_Ioc]
    have hpi := Real.pi_pos
    simp only [Real.volume_Ioo, Real.volume_Ioc, measure_empty, ENNReal.toReal_zero]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    repeat rw [ENNReal.toReal_ofReal (by linarith)]
    field_simp
    ring

/-- **Over `ℤ` the signature is a mean**: of the signatures of the complex hermitian matrices that
arise when the generator becomes a number `ω` on the unit circle. -/
theorem isL2Signature_int_iff {k : ℕ}
    {A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ (Multiplicative ℤ))}
    (hA : ∀ i j, A i j = adjointElement (A j i)) (s : ℝ) :
    IsL2Signature A s ↔ s = (∫ θ in -Real.pi..Real.pi,
      ((A.map fun r => r.coeff.sum fun n c =>
        c * Complex.exp (θ * Complex.I) ^ n.toAdd).hermitianSignature : ℝ)) / (2 * Real.pi) := by
  have h := FurtherTheory.RhoInvariant.isL2Signature_circle hA
  have e : ∀ θ : ℝ, (TopologicalFour.InfiniteRank.circleEval θ : _ → ℂ) = fun r =>
      r.coeff.sum fun n c => c * Complex.exp (θ * Complex.I) ^ n.toAdd := fun θ => by
    funext r
    rw [TopologicalFour.InfiniteRank.circleEval, MonoidAlgebra.lift_apply]
    refine Finsupp.sum_congr fun n _ => ?_
    simp [← Complex.exp_int_mul, mul_assoc]
  simp only [e] at h
  exact ⟨fun hs => isL2Signature_unique A hs h, fun hs => hs ▸ h⟩

/-- The signature changes its sign with the matrix: its spectral measure is reflected. -/
theorem isL2Signature_neg {Γ : Type} [Group Γ] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)} {s : ℝ} (h : IsL2Signature A s) :
    IsL2Signature (-A) (-s) := by
  obtain ⟨hA, μ, hμ, ⟨R, hR⟩, hn, rfl⟩ := h
  refine ⟨fun i j => ?_, μ.map fun x => -x, inferInstance, ⟨R, ?_⟩, fun n => ?_, ?_⟩
  · simp only [Matrix.neg_apply, hA i j, adjointElement, MonoidAlgebra.coeff_neg]
    rw [Finsupp.sum_neg_index (by simp)]
    simp [Finsupp.sum]
  · rw [Measure.map_apply measurable_neg measurableSet_Icc.compl]
    simpa [preimage_compl, neg_preimage, neg_Icc] using hR
  · rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    have : (fun x : ℝ => (-x) ^ n) = fun x => (-1) ^ n * x ^ n := funext fun x => neg_pow x n
    rw [this, integral_const_mul, Complex.ofReal_mul, hn]
    rcases n.even_or_odd with he | ho
    · simp [powerTrace, he.neg_pow]
    · simp [powerTrace, ho.neg_pow, Finset.sum_neg_distrib]
  · rw [Measure.map_apply measurable_neg measurableSet_Ioi,
      Measure.map_apply measurable_neg measurableSet_Iio]
    simp

/-- A form that vanishes on two complementary halves of a basis has signature `0`, whatever the
intersection numbers between the halves. -/
theorem isL2Signature_eq_zero_of_offDiagonal {Γ : Type} [Group Γ] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)} (half : Fin k → Bool)
    (h0 : ∀ i j, half i = half j → A i j = 0) {s : ℝ} (h : IsL2Signature A s) : s = 0 := by
  let P : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ) :=
    Matrix.diagonal fun i => if half i then 1 else -1
  have hP : P * P = 1 := by
    simp only [P, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    split <;> simp
  have hPA : P * A * P = -A := by
    refine Matrix.ext fun i j => ?_
    simp only [P, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
    by_cases hij : half i = half j
    · simp [h0 i j hij]
    · rcases hi : half i <;> rcases hj : half j <;> simp_all
  have hpow : ∀ n : ℕ, (-A) ^ n = P * A ^ n * P := fun n => by
    induction n with
    | zero => simp [hP]
    | succ n ih =>
      rw [pow_succ, ih, ← hPA, pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc P P, hP, one_mul]
  have htr : ∀ n, powerTrace (-A) n = powerTrace A n := fun n => by
    simp only [powerTrace, hpow, P, Matrix.mul_diagonal, Matrix.diagonal_mul]
    refine congrArg (fun r : MonoidAlgebra ℂ Γ => r.coeff 1)
      (Finset.sum_congr rfl fun i _ => ?_)
    split <;> simp
  have hneg := isL2Signature_neg h
  obtain ⟨-, μ, hμ, hR, hn, hs⟩ := h
  have := isL2Signature_unique (-A) hneg ⟨hneg.1, μ, hμ, hR, fun n => by rw [hn, htr], hs⟩
  linarith

/-- The involution reverses products. -/
theorem adjointElement_mul {Γ : Type} [Group Γ] (r t : MonoidAlgebra ℂ Γ) :
    adjointElement (r * t) = adjointElement t * adjointElement r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp [adjointElement]
  | add f g hf hg =>
    have e : ∀ u v : MonoidAlgebra ℂ Γ, adjointElement (u + v) =
        adjointElement u + adjointElement v := fun u v => by
      simp only [adjointElement, MonoidAlgebra.coeff_add]
      exact Finsupp.sum_add_index' (fun g => by simp) (fun g a b => by simp)
    rw [add_mul, e, hf, hg, e, mul_add]
  | single a c =>
    induction t using MonoidAlgebra.induction_linear with
    | zero => simp [adjointElement]
    | add f g hf hg =>
      have e : ∀ u v : MonoidAlgebra ℂ Γ, adjointElement (u + v) =
          adjointElement u + adjointElement v := fun u v => by
        simp only [adjointElement, MonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun g => by simp) (fun g a b => by simp)
      rw [mul_add, e, hf, hg, e, add_mul]
    | single b d =>
      simp only [adjointElement, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), MonoidAlgebra.single_mul_single, mul_inv_rev, map_mul,
        mul_comm]

end GroupRing.L2SignatureSanity

noncomputable section

namespace TopManifold.RhoInvariantSanity

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology MeasureTheory
open IsEquivariantL2Signature IsRhoInvariant

/-- The closed 4-ball. -/
abbrev ball4 : Type := Manifold.ClosedBall 4

/-- The zero matrix has signature `0` and no other. -/
theorem isL2Signature_zero_iff {Γ : Type} [Group Γ] {k : ℕ} (s : ℝ) :
    GroupRing.IsL2Signature (0 : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)) s ↔ s = 0 := by
  have h : GroupRing.IsL2Signature (0 : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)) 0 := by
    refine ⟨fun i j => by simp [GroupRing.adjointElement],
      ENNReal.ofReal k • Measure.dirac 0, Measure.smul_finite _ ENNReal.ofReal_ne_top, ⟨0, ?_⟩,
      fun n => ?_, ?_⟩
    · simp
    · rw [GroupRing.L2SignatureSanity.integral_pow_smul_dirac k 0 k.cast_nonneg]
      cases n with
      | zero => simp [GroupRing.powerTrace, MonoidAlgebra.one_def]
      | succ m => simp [GroupRing.powerTrace]
    · simp
  exact ⟨fun h' => GroupRing.L2SignatureSanity.isL2Signature_unique _ h' h, fun e => e ▸ h⟩

/-- The involution of the group algebra is additive. -/
def adjointHom {Γ : Type} [Group Γ] : MonoidAlgebra ℂ Γ →ₗ[ℤ] MonoidAlgebra ℂ Γ :=
  AddMonoidHom.toIntLinearMap
    { toFun := GroupRing.adjointElement
      map_zero' := by simp [GroupRing.adjointElement]
      map_add' := fun r r' => by
        simp only [GroupRing.adjointElement, MonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun g => by simp) (fun g a b => by simp) }

/-- With the trivial cocycle the twisted coboundary is the coboundary. -/
theorem equivariantCoboundary_one {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ] {n : ℕ}
    (φ : singularCochain V (MonoidAlgebra ℂ Γ) n) :
    equivariantCoboundary (fun _ => (1 : Γ)) φ =
      singularCoboundary ℤ V (MonoidAlgebra ℂ Γ) n φ := by
  funext σ
  show _ = ∑ i : Fin (n + 2), _
  rw [Fin.sum_univ_succ]
  simp [equivariantCoboundary, edgeValue, ← MonoidAlgebra.one_def]

/-- The intersection numbers of the ball vanish. -/
theorem equivariantPairing_ball {Γ : Type} [Group Γ] {z : singularChain ball4 4}
    (hz : singularChainBoundary ball4 4 z ∈ singularChainsIn ball4 (boundary 4 ball4) 3)
    {φ ψ : singularCochain ball4 (MonoidAlgebra ℂ Γ) 2}
    (hφ : φ ∈ equivariantCocycles (fun _ => (1 : Γ)) (boundary 4 ball4))
    (hψ : ψ ∈ equivariantCocycles (fun _ => (1 : Γ)) (boundary 4 ball4)) :
    equivariantPairing (fun _ => (1 : Γ)) z φ ψ = 0 := by
  let A := MonoidAlgebra ℂ Γ
  have hψ' : ψ ∈ relativeCocycles ℤ ball4 A (boundary 4 ball4) 2 :=
    ⟨hψ.1, (equivariantCoboundary_one ψ).symm.trans hψ.2⟩
  have hφd : singularCoboundary ℤ ball4 A 2 φ = 0 := (equivariantCoboundary_one φ).symm.trans hφ.2
  let φ' : singularCochain ball4 A 2 := fun σ => GroupRing.adjointElement (φ σ)
  have hmem : φ' ∈ relativeCocycles ℤ ball4 A (∅ : Set ball4) 2 := by
    refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (Classical.arbitrary _)).elim, ?_⟩
    show singularCoboundary ℤ ball4 A 2 φ' = 0
    funext σ
    have h1 := congrArg adjointHom (congrFun hφd σ)
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul,
      Pi.zero_apply, map_zero] at h1
    exact h1
  have hc : ∀ q : unitInterval × ball4, ‖(1 - (q.1 : ℝ)) • q.2.val‖ ≤ 1 := fun q => by
    rw [norm_smul]
    exact mul_le_one₀ (by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [q.1.2.1, q.1.2.2]) (norm_nonneg _) q.2.norm_val_le
  have hH : Subsingleton (relativeCohomology ℤ ball4 A (∅ : Set ball4) 2) :=
    relativeCohomology.subsingleton_of_contraction ℤ A rfl
      ⟨fun q => Manifold.ClosedBall.mk _ (hc q),
        Manifold.ClosedBall.isEmbedding_val.continuous_iff.2
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (Manifold.ClosedBall.continuous_val.comp continuous_snd))⟩
      (Manifold.ClosedBall.mk 0 (by simp))
      (fun x => Manifold.ClosedBall.ext
        (show (1 - ((0 : unitInterval) : ℝ)) • x.val = x.val by simp))
      (fun x => Manifold.ClosedBall.ext (show (1 - ((1 : unitInterval) : ℝ)) • x.val = 0 by simp))
      two_ne_zero
  have hφ' : φ' ∈ relativeCoboundaries ℤ ball4 A (∅ : Set ball4) 2 :=
    (relativeCohomology.mk_eq_zero_iff (φ := (⟨φ', hmem⟩ :
      relativeCocycles ℤ ball4 A (∅ : Set ball4) 2))).1 (Subsingleton.elim (h := hH) _ _)
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left (LinearMap.mul ℤ A) hφ' hψ'
  change singularCoboundaryTo ℤ ball4 A (2 + 2) θ = _ at h
  have h2 : equivariantPairing (fun _ => (1 : Γ)) z φ ψ =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ A) 2 2 φ' ψ) z := by
    refine congrArg (fun F => Finsupp.linearCombination ℤ F z) (funext fun σ => ?_)
    simp [edgeValue, ← MonoidAlgebra.one_def, cochainCup, φ']
  rw [h2, ← h, linearCombination_singularCoboundaryTo]
  exact linearCombination_eq_zero_of_mem_relativeCochains hθ.2 hz

/-- Over every PTFA group the 4-ball has equivariant signature `0` and no other. -/
theorem isEquivariantL2Signature_ball_iff {Γ : Type} [Group Γ]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {z : singularChain ball4 4}
    (hz : singularChainBoundary ball4 4 z ∈ singularChainsIn ball4 (boundary 4 ball4) 3) (s : ℝ) :
    IsEquivariantL2Signature (fun _ => (1 : Γ)) z s ↔ s = 0 := by
  constructor
  · rintro ⟨-, k, φ, hφ, h⟩
    have h0 := h 0 Fin.elim0 fun i => i.elim0
    have hmat : (fun i j => equivariantPairing (fun _ => (1 : Γ)) z
        (Fin.append φ Fin.elim0 i) (Fin.append φ Fin.elim0 j)) =
        (0 : Matrix (Fin (k + 0)) (Fin (k + 0)) (MonoidAlgebra ℂ Γ)) := by
      funext i j
      refine equivariantPairing_ball hz ?_ ?_
      all_goals
        first
          | (induction i using Fin.addCases with
              | left i => simpa using hφ i
              | right i => exact i.elim0)
          | (induction j using Fin.addCases with
              | left i => simpa using hφ i
              | right i => exact i.elim0)
    rw [hmat] at h0
    exact (isL2Signature_zero_iff s).1 h0
  · rintro rfl
    refine ⟨hΓ, 0, Fin.elim0, fun i => i.elim0, fun l ψ hψ => ?_⟩
    have hmat : (fun i j => equivariantPairing (fun _ => (1 : Γ)) z
        (Fin.append Fin.elim0 ψ i) (Fin.append Fin.elim0 ψ j)) =
        (0 : Matrix (Fin (0 + l)) (Fin (0 + l)) (MonoidAlgebra ℂ Γ)) := by
      funext i j
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i =>
        induction j using Fin.addCases with
        | left j => exact j.elim0
        | right j => simpa using equivariantPairing_ball hz (hψ i) (hψ j)
    rw [hmat]
    exact (isL2Signature_zero_iff 0).2 rfl

/-- A chain of the ball with boundary in the boundary sphere. -/
theorem boundary_ballChain_mem :
    singularChainBoundary ball4 4 (Manifold.ClosedBall.ballChain 4) ∈
      singularChainsIn ball4 (boundary 4 ball4) 3 := by
  have h := Manifold.ClosedBall.singularChainBoundary_ballChain_mem (n := 4)
  rw [Manifold.ClosedBall.boundary_eq] at h
  rw [show boundary 4 ball4 = {x | ‖x.val‖ = 1} from boundary_closedBall]
  exact h

/-- The unit sphere of euclidean 4-space. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The trivial group is PTFA. -/
theorem isPolyTorsionFreeAbelian_unit : Group.IsPolyTorsionFreeAbelian Unit :=
  ⟨0, fun _ => ⊤, rfl, Subsingleton.elim _ _, by simp⟩

/-- **The 3-torus.**  Every homomorphism of its fundamental group `ℤ³` to a PTFA group has the rho
invariant `0` in a bigger PTFA group, and no other value there or in the group itself. -/
theorem exists_isRhoInvariant_threeTorus_iff
    (o : Manifold.Orientation (𝓡 3) (Manifold.FlatTorus 3)) {Γ : Type} [Group Γ]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    (φ : FundamentalGroup (Manifold.FlatTorus 3) 0 →* Γ) :
    (∀ r, IsRhoInvariant o φ r → r = 0) ∧
      ∃ (Γ' : Type) (_ : Group Γ') (j : Γ →* Γ'), Group.IsPolyTorsionFreeAbelian Γ' ∧
        Function.Injective j ∧ ∀ r, IsRhoInvariant o (j.comp φ) r ↔ r = 0 := by
  obtain ⟨Γ', _, j, hΓ', hj, h⟩ :=
    FurtherTheory.RhoInvariant.exists_isRhoInvariant_threeTorus o hΓ φ
  exact ⟨fun r => FurtherTheory.RhoInvariant.isRhoInvariant_threeTorus_eq_zero, Γ', _, j, hΓ', hj,
    fun r => ⟨FurtherTheory.RhoInvariant.isRhoInvariant_threeTorus_eq_zero, fun hr => hr ▸ h⟩⟩

/-- The rho invariant of the 3-sphere is `0` over every PTFA group. -/
theorem isRhoInvariant_sphere (Γ : Type) [Group Γ] (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    (x : S3) :
    IsRhoInvariant (Manifold.sphereOrientation 3) (1 : FundamentalGroup S3 x →* Γ) 0 := by
  obtain ⟨zM, hzM, hd⟩ := Manifold.singularChainBoundary_closedBall 3
  refine ⟨Subtype.connectedSpace (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one),
    ball4, inferInstance, Manifold.sphereToBall 3, zM, Manifold.ClosedBall.ballChain 4, 0,
    fun _ => 1, isTopologicalManifold_closedBall, inferInstance, ?_, ?_, hzM,
    ⟨boundary_ballChain_mem, fun y hy c hc => ?_⟩, Submodule.zero_mem _, ?_, fun _ => mul_one 1,
    fun _ => by simp, 0, 0, (isEquivariantL2Signature_ball_iff hΓ boundary_ballChain_mem 0).2 rfl,
    (isEquivariantL2Signature_ball_iff isPolyTorsionFreeAbelian_unit
      boundary_ballChain_mem 0).2 rfl, (sub_zero 0).symm⟩
  · exact Topology.IsEmbedding.of_comp (Manifold.sphereToBall 3).continuous
      Manifold.ClosedBall.continuous_val Topology.IsEmbedding.subtypeVal
  · rw [show boundary 4 ball4 = {x | ‖x.val‖ = 1} from boundary_closedBall]
    ext y
    exact ⟨fun ⟨p, hp⟩ => hp ▸ mem_sphere_zero_iff_norm.1 p.2,
      fun hy => ⟨⟨y.val, mem_sphere_zero_iff_norm.2 hy⟩, rfl⟩⟩
  · have hi : (𝓡∂ 4).IsInteriorPoint y := by
      rw [show boundary 4 ball4 = {x | ‖x.val‖ = 1} from boundary_closedBall,
        ← Manifold.ClosedBall.boundary_eq] at hy
      exact ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint y).resolve_right hy
    obtain ⟨m, w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.exists_homologousRel_zsmul
      finrank_euclideanSpace_fin hi
      ((Manifold.ClosedBall.isFundamentalCycle_ballChain 4).2.2 y hi) hc
    exact ⟨m, w, u, hu, hw⟩
  · rw [map_zero, add_zero]
    exact hd

/-- A renumbering of the rows and columns does not change the traces of the powers. -/
theorem powerTrace_submatrix {Γ : Type} [Group Γ] {k l : ℕ} (e : Fin k ≃ Fin l)
    (A : Matrix (Fin l) (Fin l) (MonoidAlgebra ℂ Γ)) (n : ℕ) :
    GroupRing.powerTrace (A.submatrix e e) n = GroupRing.powerTrace A n := by
  have h : (A.submatrix e e) ^ n = (A ^ n).submatrix e e := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv]
  simp only [GroupRing.powerTrace, h, Matrix.submatrix_apply]
  exact congrArg (fun r => r.coeff 1) (e.sum_comp fun i => (A ^ n) i i)

/-- A 4-manifold over a group has at most one equivariant signature on a chain. -/
theorem isEquivariantL2Signature_unique {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ]
    {a : singularCochain V Γ 1} {z : singularChain V 4} {s t : ℝ}
    (hs : IsEquivariantL2Signature a z s) (ht : IsEquivariantL2Signature a z t) : s = t := by
  obtain ⟨-, k, φ, hφ, h⟩ := hs
  obtain ⟨-, l, ψ, hψ, h'⟩ := ht
  obtain ⟨-, μ, hμ, ⟨R, hR⟩, hμn, rfl⟩ := h l ψ hψ
  obtain ⟨-, ν, hν, ⟨S, hS⟩, hνn, rfl⟩ := h' k φ hφ
  rw [Measure.ext_of_moments hR hS fun n => ?_]
  have he : ∀ i, Fin.append ψ φ (finAddFlip i) = Fin.append φ ψ i := fun i => by
    induction i using Fin.addCases <;> simp
  have hm : (fun i j => equivariantPairing a z (Fin.append φ ψ i) (Fin.append φ ψ j)) =
      Matrix.submatrix (fun i j => equivariantPairing a z (Fin.append ψ φ i) (Fin.append ψ φ j))
        finAddFlip finAddFlip := by
    funext i j
    exact congrArg₂ (equivariantPairing a z) (he i).symm (he j).symm
  exact_mod_cast (hμn n).trans ((congrArg (GroupRing.powerTrace · n) hm).trans
    ((powerTrace_submatrix _ _ n).trans (hνn n).symm))

/-- **The signature of a compact manifold.**  Let `V` be a compact connected 4-manifold, `z` a
fundamental cycle relative to the boundary and `ψ : π₁(V) → Γ` a homomorphism to a PTFA group.
Exactly one number is the signature for every cocycle that induces `ψ` and every cycle homologous
to `z` relative to the boundary. -/
theorem existsUnique_isEquivariantL2Signature {V : Type} [TopologicalSpace V] [CompactSpace V]
    [PathConnectedSpace V] (hV : IsTopologicalManifold 4 V) {Γ : Type} [Group Γ]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {x : V} (ψ : FundamentalGroup V x →* Γ)
    {z : singularChain V 4} (hz : IsRelativeFundamentalCycle z) :
    ∃! s : ℝ, ∀ a : singularCochain V Γ 1, IsGroupCocycle a → InducesHom a x ψ →
      ∀ w : singularChain V 5, ∀ b ∈ singularChainsIn V (boundary 4 V) 4,
        IsEquivariantL2Signature a (z + singularChainBoundary V 5 w + b) s := by
  obtain ⟨a, ha, hψ⟩ : ∃ a : singularCochain V Γ 1, IsGroupCocycle a ∧ InducesHom a x ψ := by
    obtain ⟨a, ha, h⟩ := FarTopology.Rho.exists_isGroupCocycle_inducesHom (ContinuousMap.id V) x ψ
    refine ⟨a, ha, fun γ => (h γ).trans ?_⟩
    refine congrArg (fun g => (ψ g)⁻¹) ?_
    exact congrArg (fun p => FundamentalGroup.fromPath ⟦p⟧) (Path.map_id γ)
  obtain ⟨s, hs⟩ := FurtherTheory.Rho.exists_isEquivariantL2Signature hV hΓ ha hz.1
  refine ⟨s, fun a' ha' hψ' w b hb => FurtherTheory.Rho.isEquivariantL2Signature_add_boundary ha' w
    hb (FurtherTheory.Rho.isEquivariantL2Signature_of_inducesHom hV ha ha' hψ hψ' hz.1 hs),
    fun t ht => ?_⟩
  have h := ht a ha hψ 0 0 (Submodule.zero_mem _)
  rw [map_zero, add_zero, add_zero] at h
  exact isEquivariantL2Signature_unique h hs

/-- **The form over the field of fractions.**  Let `K` be the skew field of fractions of `ℂ[Γ]`, and
let relative cocycles `φ₁, …, φₖ` generate all others up to a nonzero factor and up to coboundaries
of cochains that need not vanish on the boundary, so that their classes span the image of
`H²(V, ∂V; K)` in `H²(V; K)`.  The signature is that of their matrix of intersection numbers. -/
theorem isEquivariantL2Signature_iff_of_generating {V : Type} [TopologicalSpace V] [CompactSpace V]
    (hV : IsTopologicalManifold 4 V) {Γ : Type} [Group Γ] (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    {a : singularCochain V Γ 1} (ha : IsGroupCocycle a) {z : singularChain V 4}
    (hz : IsRelativeFundamentalCycle z) {k : ℕ}
    {φ : Fin k → singularCochain V (MonoidAlgebra ℂ Γ) 2}
    (hφ : ∀ i, φ i ∈ equivariantCocycles a (boundary 4 V))
    (hgen : ∀ ψ ∈ equivariantCocycles a (boundary 4 V), ∃ r ≠ (0 : MonoidAlgebra ℂ Γ),
      ∃ (d : Fin k → MonoidAlgebra ℂ Γ) (θ : singularCochain V (MonoidAlgebra ℂ Γ) 1),
        (fun σ => ψ σ * r) = (fun σ => ∑ i, φ i σ * d i) + equivariantCoboundary a θ) (s : ℝ) :
    IsEquivariantL2Signature a z s ↔
      GroupRing.IsL2Signature (fun i j => equivariantPairing a z (φ i) (φ j)) s := by
  have h := fun t => FurtherTheory.Rho.isEquivariantL2Signature_of_generating (s := t) hV hΓ ha hz.1
    hφ hgen
  refine ⟨fun hs => ?_, h s⟩
  obtain ⟨t, ht⟩ := TopologicalFour.LTwo.exists_isL2Signature
    (A := fun i j => equivariantPairing a z (φ i) (φ j))
    fun i j => FarTopology.Rho.equivariantPairing_symm ha hz.1 (hφ i) (hφ j)
  rwa [isEquivariantL2Signature_unique hs (h t ht)]

/-- **The homomorphism `L⁰(K) → ℝ`.**  Let `K` be the skew field of fractions of `ℂ[Γ]`, for a PTFA
group `Γ`.  A non-singular hermitian form over `K` has in some basis a hermitian matrix over `ℂ[Γ]`
with independent rows.  The `L²`-signature `σ` of these matrices is unchanged by a change of the
basis over `K`, additive for orthogonal sums and `0` if the form vanishes on half of the basis: it
is a homomorphism from the Witt group of `K`.  The intersection form of a compact 4-manifold modulo
its radical is such a form, and the signature of the manifold is the value of `σ` at it. -/
theorem exists_wittHomomorphism {Γ : Type} [Group Γ] (hΓ : Group.IsPolyTorsionFreeAbelian Γ) :
    ∃ σ : ∀ k : ℕ, Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ) → ℝ,
      (∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)),
        (∀ i j, A i j = GroupRing.adjointElement (A j i)) → GroupRing.IsL2Signature A (σ k A)) ∧
      (∀ (k : ℕ) (A P : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)),
        (∀ i j, A i j = GroupRing.adjointElement (A j i)) →
          (∀ x, Matrix.vecMul x P = 0 → x = 0) →
            σ k (P * A * Matrix.of fun i j => GroupRing.adjointElement (P j i)) = σ k A) ∧
      (∀ (k l : ℕ) (A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ))
        (B : Matrix (Fin l) (Fin l) (MonoidAlgebra ℂ Γ)),
        (∀ i j, A i j = GroupRing.adjointElement (A j i)) →
          (∀ i j, B i j = GroupRing.adjointElement (B j i)) →
            σ (k + l) ((Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv) =
              σ k A + σ l B) ∧
      (∀ (k : ℕ) (A : Matrix (Fin (k + k)) (Fin (k + k)) (MonoidAlgebra ℂ Γ)),
        (∀ i j, A i j = GroupRing.adjointElement (A j i)) →
          (∀ x, Matrix.vecMul x A = 0 → x = 0) →
            (∀ i j : Fin k, A (Fin.castAdd k i) (Fin.castAdd k j) = 0) → σ (k + k) A = 0) ∧
      ∀ (V : Type) [TopologicalSpace V] [CompactSpace V], IsTopologicalManifold 4 V →
        ∀ (a : singularCochain V Γ 1) (z : singularChain V 4), IsGroupCocycle a →
          IsRelativeFundamentalCycle z →
            ∃ (k : ℕ) (φ : Fin k → singularCochain V (MonoidAlgebra ℂ Γ) 2),
              (∀ i, φ i ∈ equivariantCocycles a (boundary 4 V)) ∧
              (∀ x, Matrix.vecMul x
                (Matrix.of fun i j => equivariantPairing a z (φ i) (φ j)) = 0 → x = 0) ∧
              (∀ ψ ∈ equivariantCocycles a (boundary 4 V), ∃ r ≠ (0 : MonoidAlgebra ℂ Γ),
                ∃ d : Fin k → MonoidAlgebra ℂ Γ, ∀ χ ∈ equivariantCocycles a (boundary 4 V),
                  r * equivariantPairing a z ψ χ = ∑ i, d i * equivariantPairing a z (φ i) χ) ∧
              ∀ s, IsEquivariantL2Signature a z s ↔
                s = σ k (Matrix.of fun i j => equivariantPairing a z (φ i) (φ j)) := by
  obtain ⟨σ, h0, h1, h2, h3, h4⟩ := FurtherTheory.Rho.exists_wittHomomorphism hΓ
  refine ⟨σ, h0, h1, h2, h3, fun V _ _ hV a z ha hz => ?_⟩
  obtain ⟨k, φ, hφ, hn, hs, h⟩ := h4 V hV a z ha hz.1
  exact ⟨k, φ, hφ, hn, hs, fun s => ⟨fun h' => isEquivariantL2Signature_unique h' h,
    fun e => e ▸ h⟩⟩

/-- **Half-rank summands.**  If the form has rank at most `2 k` and vanishes on `k` classes that are
independent modulo its radical, the signature is `0` and no other number. -/
theorem isEquivariantL2Signature_iff_eq_zero_of_isotropic {V : Type} [TopologicalSpace V] {Γ : Type}
    [Group Γ] (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {a : singularCochain V Γ 1}
    (ha : IsGroupCocycle a) {z : singularChain V 4} (hz : IsRelativeFundamentalCycle z) {k : ℕ}
    {φ : Fin k → singularCochain V (MonoidAlgebra ℂ Γ) 2}
    (hφ : ∀ i, φ i ∈ equivariantCocycles a (boundary 4 V))
    (hiso : ∀ i j, equivariantPairing a z (φ i) (φ j) = 0)
    (hind : ∀ r : Fin k → MonoidAlgebra ℂ Γ, (∀ ψ ∈ equivariantCocycles a (boundary 4 V),
      ∑ i, r i * equivariantPairing a z (φ i) ψ = 0) → r = 0)
    (hrank : ∀ ξ : Fin (2 * k + 1) → singularCochain V (MonoidAlgebra ℂ Γ) 2,
      (∀ i, ξ i ∈ equivariantCocycles a (boundary 4 V)) → ∃ r ≠ (0 : Fin (2 * k + 1) → _),
        ∀ ψ ∈ equivariantCocycles a (boundary 4 V),
          ∑ i, r i * equivariantPairing a z (ξ i) ψ = 0) (s : ℝ) :
    IsEquivariantL2Signature a z s ↔ s = 0 := by
  have h := FurtherTheory.RhoInvariant.isEquivariantL2Signature_zero_of_isotropic hΓ ha hz.1
    (fun ξ => let ⟨r, hr, h⟩ := hrank (fun i => (ξ i).1) fun i => (ξ i).2
      ⟨r, hr, fun ψ => h ψ.1 ψ.2⟩)
    (fun i => ⟨φ i, hφ i⟩) (fun r hr => hind r fun ψ hψ => hr ⟨ψ, hψ⟩) hiso
  exact ⟨fun hs => isEquivariantL2Signature_unique hs h, fun e => e ▸ h⟩

/-- **The ordinary signature.**  On a compact smooth 4-manifold, possibly with boundary, the number
for the trivial group is the signature of the manifold. -/
theorem exists_isSignature_isEquivariantL2Signature {W : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W 4}
    (hz : Manifold.IsFundamentalCycle o z) :
    ∃ n : ℤ, Manifold.IsSignature 1 o n ∧
      ∀ s, IsEquivariantL2Signature (fun _ => (1 : Unit)) z s ↔ s = n := by
  have hW : IsTopologicalManifold 4 W :=
    isTopologicalManifold_of_compactSpace fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem (m := 2) hz.2.1
  have h := FurtherTheory.Rho.isEquivariantL2Signature_unit hW boundary_eq_modelBoundary hz.2.1 hQ
  refine ⟨sigPos Q - sigNeg Q,
    Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨z, Q, hz, hQ, rfl⟩, fun s => ?_⟩
  push_cast
  exact ⟨fun hs => isEquivariantL2Signature_unique hs h, fun e => e ▸ h⟩

/-- **Closed manifolds.**  Over every PTFA group and for every coefficient system a closed
4-manifold has its ordinary signature, and no other. -/
theorem isEquivariantL2Signature_iff_eq_manifoldSignature {V : Type} [TopologicalSpace V]
    (hV : IsClosedManifold 4 V) {z : singularChain V 4} (hz : IsFundamentalCycle z) {Γ : Type}
    [Group Γ] (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {a : singularCochain V Γ 1}
    (ha : IsGroupCocycle a) (s : ℝ) :
    IsEquivariantL2Signature a z s ↔ s = manifoldSignature (k := 1) hV z hz := by
  obtain ⟨hV', _, hb⟩ := isClosedManifold_iff_isTopologicalManifold.1 hV
  have hz₀ : ∀ S, singularChainBoundary V 4 z ∈ singularChainsIn V S 3 := fun S => by
    rw [hz.1]
    exact Submodule.zero_mem _
  have h := FurtherTheory.Rho.isEquivariantL2Signature_of_unit hV' hb hΓ ha
    ⟨hz₀ _, fun x _ => hz.2 x⟩ (FurtherTheory.Rho.isEquivariantL2Signature_unit hV' hb (hz₀ _)
      (middleIntersectionForm_mk (k := 1) hz))
  have e : (manifoldSignature (k := 1) hV z hz : ℝ) = sigPos (middleIntersectionForm (k := 1) hz) -
      sigNeg (middleIntersectionForm (k := 1) hz) := by
    push_cast [manifoldSignature]
    rfl
  rw [e]
  exact ⟨fun hs => isEquivariantL2Signature_unique hs h, fun e => e ▸ h⟩

/-- **Homology from the boundary.**  If every relative cocycle is, up to a nonzero factor, the
coboundary of a cochain that need not vanish on the boundary, that is if the second homology comes
from the boundary, the form is zero and the signature is `0`. -/
theorem isEquivariantL2Signature_iff_eq_zero_of_torsion {V : Type} [TopologicalSpace V] {Γ : Type}
    [Group Γ] (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {a : singularCochain V Γ 1}
    (ha : IsGroupCocycle a) {z : singularChain V 4} (hz : IsRelativeFundamentalCycle z)
    (h : ∀ φ ∈ equivariantCocycles a (boundary 4 V), ∃ r ≠ (0 : MonoidAlgebra ℂ Γ),
      ∃ θ : singularCochain V (MonoidAlgebra ℂ Γ) 1,
        (fun σ => φ σ * r) = equivariantCoboundary a θ) (s : ℝ) :
    IsEquivariantL2Signature a z s ↔ s = 0 := by
  have h0 := FurtherTheory.RhoInvariant.isEquivariantL2Signature_zero_of_coboundary hΓ ha hz.1
    fun φ hφ => let ⟨r, hr, θ, hθ⟩ := h φ hφ
      ⟨r, hr, θ, hθ.symm⟩
  exact ⟨fun hs => isEquivariantL2Signature_unique hs h0, fun e => e ▸ h0⟩

/-- **Cylinders.**  The cylinder over a closed 3-manifold has signature `0` for every coefficient
system over every PTFA group. -/
theorem isEquivariantL2Signature_cylinder_iff {M : Type} [TopologicalSpace M]
    (hM : IsClosedManifold 3 M) {Γ : Type} [Group Γ] (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    {a : singularCochain (M × unitInterval) Γ 1} (ha : IsGroupCocycle a)
    {z : singularChain (M × unitInterval) 4} (hz : IsRelativeFundamentalCycle z) (s : ℝ) :
    IsEquivariantL2Signature a z s ↔ s = 0 := by
  have h0 := FurtherTheory.RhoInvariant.isEquivariantL2Signature_prod_unitInterval hM hΓ ha hz.1
  exact ⟨fun hs => isEquivariantL2Signature_unique hs h0, fun e => e ▸ h0⟩

/-- **Infection by a knot.**  Glue `M × [0, 1]`, for a closed 3-manifold `M` with a solid torus `η`,
to `M_J × [0, 1]`, for the zero surgery `M_J` on a knot `J`, along `η` at the end of the first
product and the new solid torus of the surgery at the start of the second one.  This 4-manifold,
whose boundary consists of `M`, `M_J` and the infected manifold, has signature `0` over every PTFA
group for every coefficient system. -/
theorem isEquivariantL2Signature_infectionCobordism_iff
    {J : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube J)
    (hT : T.IsZeroFramed) :
    ∃ ν : C(Circle × ℂ, T.ZeroSurgerySpace), Topology.IsOpenEmbedding ν ∧
      (∀ u v, ∀ h : ‖v‖ ≤ 1, ν (u, v) = T.newTorus (⟨v, mem_closedBall_zero_iff.2 h⟩, u)) ∧
      ∀ (M : Type) [TopologicalSpace M] (_ : IsClosedManifold 3 M) (η : Circle × ℂ → M)
        (_ : Topology.IsEmbedding η),
        IsTopologicalManifold 4 (FurtherTheory.RhoInvariant.InfectionCobordism η ν) ∧
          ∀ (Γ : Type) [Group Γ] (_ : Group.IsPolyTorsionFreeAbelian Γ)
            (a : singularCochain (FurtherTheory.RhoInvariant.InfectionCobordism η ν) Γ 1)
            (z : singularChain (FurtherTheory.RhoInvariant.InfectionCobordism η ν) 4),
            IsGroupCocycle a → IsRelativeFundamentalCycle z →
              ∀ s, IsEquivariantL2Signature a z s ↔ s = 0 := by
  obtain ⟨ν, hν, hnew, h⟩ := FurtherTheory.RhoInvariant.exists_infectionCobordism_zeroSurgery T hT
  obtain ⟨i⟩ := T.isDehnSurgery_zeroSurgerySpace.nonempty_chartedSpace
  refine ⟨ν, hν, hnew, fun M _ hM η hη => ⟨
    FurtherTheory.RhoInvariant.isTopologicalManifold_infectionCobordism hM .of_chartedSpace hη
      hν.isEmbedding, fun Γ _ hΓ a z ha hz s => ?_⟩⟩
  have h0 := h hM hη hΓ ha hz.1
  exact ⟨fun hs => isEquivariantL2Signature_unique hs h0, fun e => e ▸ h0⟩

/-- **Subgroups.**  A coefficient system with values in a subgroup has the same signature over the
subgroup and over the group. -/
theorem isEquivariantL2Signature_subgroup_iff {V : Type} [TopologicalSpace V] [CompactSpace V]
    (hV : IsTopologicalManifold 4 V) {Γ : Type} [Group Γ] (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    (A : Subgroup Γ) {a : singularCochain V A 1} (ha : IsGroupCocycle a) {z : singularChain V 4}
    (hz : IsRelativeFundamentalCycle z) (s : ℝ) :
    IsEquivariantL2Signature (fun σ => (a σ : Γ)) z s ↔ IsEquivariantL2Signature a z s := by
  have h : ∀ t, IsEquivariantL2Signature a z t →
      IsEquivariantL2Signature (fun σ => (a σ : Γ)) z t := fun t ht =>
    (FurtherTheory.Rho.isEquivariantL2Signature_comp A.subtype_injective hΓ hV ha hz.1 ht).2
  obtain ⟨t, ht⟩ := FurtherTheory.Rho.exists_isEquivariantL2Signature hV
    (Group.PolyTorsionFreeAbelianSanity.isPTFA_subgroup hΓ A) ha hz.1
  exact ⟨fun hs => isEquivariantL2Signature_unique (h t ht) hs ▸ ht, h s⟩

/-- Over the trivial group the rho invariant vanishes: there the signature of the intersection
form over the group is the ordinary one. -/
theorem isRhoInvariant_unit {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {x : M} {φ : FundamentalGroup M x →* Unit} {ρ : ℝ}
    (h : IsRhoInvariant o φ ρ) : ρ = 0 := by
  obtain ⟨-, V, _, i, zM, z, b, a, -, -, -, -, -, -, -, -, -, -, s, s₀, hs, hs₀, rfl⟩ := h
  rw [Subsingleton.elim a fun _ => (1 : Unit)] at hs
  rw [isEquivariantL2Signature_unique hs hs₀, sub_self]

/-- The group of order two is no coefficient group of the source, so over it even the zero chain
has no equivariant signature. -/
theorem not_isEquivariantL2Signature_C2 {V : Type} [TopologicalSpace V] (s : ℝ) :
    ¬ IsEquivariantL2Signature (fun _ => (1 : GroupRing.L2SignatureSanity.C2))
      (0 : singularChain V 4) s := by
  rintro ⟨⟨m, H, h0, hm, h⟩, -⟩
  have hall : ∀ i ≤ m, GroupRing.L2SignatureSanity.gen ∈ H i := by
    intro i
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      intro hi
      exact (h i hi).2.2 _ (ih (by omega)) 2 two_pos
        (by rw [show GroupRing.L2SignatureSanity.gen ^ 2 = 1 by decide]; exact one_mem _)
  have := hall m le_rfl
  rw [hm, Subgroup.mem_bot] at this
  exact absurd this (by decide)

/-- Euclidean 3-space bounds no compact manifold, so it has no rho invariant. -/
theorem not_isRhoInvariant_euclidean (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    {x : EuclideanSpace ℝ (Fin 3)} {Γ : Type} [Group Γ]
    (φ : FundamentalGroup (EuclideanSpace ℝ (Fin 3)) x →* Γ) (ρ : ℝ) :
    ¬ IsRhoInvariant o φ ρ := by
  rintro ⟨-, V, _, i, zM, z, b, a, hV, hc, hi, hr, -⟩
  have := hV.t2Space
  have hcl : IsClosed (boundary 4 V) :=
    isClosed_boundary_of_forall_exists_chart hV.exists_halfSpace_chart
  exact not_compactSpace_iff.2 inferInstance
    (isCompact_univ_iff.1 (hi.isCompact_iff.2 (by rw [Set.image_univ, hr]; exact hcl.isCompact)))

/-- The edge cochain of the line: a path goes to the difference of the integral parts of its
ends. -/
theorem isGroupCocycle_floor :
    IsGroupCocycle (fun τ : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋1⦌ => Multiplicative.ofAdd
      (⌊SingularSimplex.toMap τ (stdSimplex.vertex 1)⌋ -
        ⌊SingularSimplex.toMap τ (stdSimplex.vertex 0)⌋)) := by
  intro σ
  simp only [edgeValue, SingularSimplex.toMap_map_op_apply, stdSimplex.map_vertex, ← ofAdd_add]
  exact congrArg _ (sub_add_sub_cancel' _ _ _)

/-- The boundary of a fundamental cycle lies in the boundary: the constant 4-simplex of a point,
a space with empty boundary, is none, its boundary being the constant 3-simplex. -/
theorem not_isRelativeFundamentalCycle_point
    (σ : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋4⦌) :
    ¬ IsRelativeFundamentalCycle (Finsupp.single σ 1) := by
  intro h
  have hss : ∀ n : ℕ, Subsingleton ((TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋n⦌) := fun n =>
    (TopCat.toSSetObjEquiv _ _).subsingleton
  have := hss 3
  have := hss 4
  have hb : boundary 4 PUnit.{1} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x ⟨Φ, hs, _⟩ => not_isOpen_singleton (0 : ℝ) ?_
    let γ : ℝ → EuclideanHalfSpace 4 := fun t =>
      ⟨(Φ x).1 + t • EuclideanSpace.single 1 1, by simpa using (Φ x).2⟩
    have hγ : Continuous γ := by fun_prop
    convert Φ.open_target.preimage hγ using 1
    ext t
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · have : γ t = Φ x := Subtype.ext (by simp [γ, Set.mem_singleton_iff.1 ht])
      exact Set.mem_preimage.2 (this ▸ Φ.map_source hs)
    · have hz : γ t = Φ x := by
        rw [← Φ.right_inv ht, Subsingleton.elim (Φ.symm (γ t)) x]
      simpa [γ] using congrArg (fun z : EuclideanHalfSpace 4 => z.1 1) hz
  have hin : ∀ c ∈ singularChainsIn PUnit.{1} ∅ 3, c = 0 := by
    rintro c ⟨l, rfl⟩
    have : IsEmpty ((TopCat.toSSet.obj (TopCat.of (∅ : Set PUnit.{1}))) _⦋3⦌) :=
      ⟨fun s => (TopCat.toSSetObjEquiv _ _ s (Classical.arbitrary _)).2⟩
    rw [Subsingleton.elim l 0, map_zero]
  have hd : ∀ (σ : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋4⦌)
      (τ : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋3⦌) (a : ℤ),
      singularChainBoundary PUnit.{1} 4 (Finsupp.single σ a) τ = a := by
    intro σ τ a
    have hi : ∀ i : Fin 5, Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).δ i)
        (Finsupp.single σ a) = Finsupp.single τ a := fun i => by
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact congrArg (Finsupp.single · a) (Subsingleton.elim _ _)
    simp [singularChainBoundary, Fin.sum_univ_succ, hi]
  rw [IsRelativeFundamentalCycle, hb] at h
  have := congrArg (· ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).δ 0 σ)) (hin _ h.1)
  simp [hd] at this

/-- **Fundamental classes.**  A chain of a compact 4-manifold is a relative fundamental cycle exactly
if its boundary lies in the boundary and its class is the relative fundamental class of an
orientation of the interior. -/
theorem isRelativeFundamentalCycle_iff_exists_class {V : Type} [TopologicalSpace V] [CompactSpace V]
    (hV : IsTopologicalManifold 4 V) {z : singularChain V 4} :
    IsRelativeFundamentalCycle z ↔
      singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3 ∧
        ∃ μ : ROrientation ℤ 4 ↥(manifoldBoundary 4 V)ᶜ,
          IsRelativeFundamentalClass μ (relChainClass (manifoldBoundary 4 V) 4 z) :=
  FurtherTheory.Rho.isRelativeFundamentalCycle_iff_exists_class hV

/-- The twisted cup product of a `1`-cochain and a `2`-cochain. -/
def twistedProduct {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ] (a : singularCochain V Γ 1)
    (θ : singularCochain V (MonoidAlgebra ℂ Γ) 1) (ψ : singularCochain V (MonoidAlgebra ℂ Γ) 2) :
    singularCochain V (MonoidAlgebra ℂ Γ) 3 := fun τ =>
  GroupRing.adjointElement (θ ((TopCat.toSSet.obj (TopCat.of V)).map (frontFace 1 3).op τ)) *
    (MonoidAlgebra.single (edgeValue a 0 1 (by decide) τ) (1 : ℂ) *
      ψ ((TopCat.toSSet.obj (TopCat.of V)).map (backFace 2 3).op τ))

/-- On a simplex the product of a coboundary with a cocycle is the coboundary of the twisted
product. -/
theorem pairing_coboundary_simplex {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ]
    {a : singularCochain V Γ 1} (ha : IsGroupCocycle a)
    (θ : singularCochain V (MonoidAlgebra ℂ Γ) 1) {ψ : singularCochain V (MonoidAlgebra ℂ Γ) 2}
    (hψ : equivariantCoboundary a ψ = 0) (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋4⦌) :
    equivariantPairing a (Finsupp.single σ 1) (equivariantCoboundary a θ) ψ =
      singularCoboundary ℤ V (MonoidAlgebra ℂ Γ) 3 (twistedProduct a θ ψ) σ := by
  classical
  let Θ : Fin 5 → Fin 5 → MonoidAlgebra ℂ Γ := fun p q =>
    if h : p ≤ q then
      θ ((TopCat.toSSet.obj (TopCat.of V)).map (SimplexCategory.mkOfLe p q h).op σ) else 0
  let A : Fin 5 → Fin 5 → Γ := fun p q => if h : p ≤ q then edgeValue a p q h σ else 1
  let Ψ : Fin 5 → Fin 5 → Fin 5 → MonoidAlgebra ℂ Γ := fun p q r =>
    if h : p ≤ q ∧ q ≤ r then ψ ((TopCat.toSSet.obj (TopCat.of V)).map
      (SimplexCategory.mkOfLeComp p q r h.1 h.2).op σ) else 0
  have hθ : ∀ f : ⦋1⦌ ⟶ ⦋4⦌, θ ((TopCat.toSSet.obj (TopCat.of V)).map f.op σ) =
      Θ (f.toOrderHom 0) (f.toOrderHom 1) := fun f => by
    simp only [Θ, dif_pos (f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))]
    refine congrArg (fun g : ⦋1⦌ ⟶ ⦋4⦌ => θ ((TopCat.toSSet.obj (TopCat.of V)).map g.op σ))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    fin_cases i <;> rfl
  have hA : ∀ f : ⦋1⦌ ⟶ ⦋4⦌, a ((TopCat.toSSet.obj (TopCat.of V)).map f.op σ) =
      A (f.toOrderHom 0) (f.toOrderHom 1) := fun f => by
    simp only [A, dif_pos (f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)), edgeValue]
    refine congrArg (fun g : ⦋1⦌ ⟶ ⦋4⦌ => a ((TopCat.toSSet.obj (TopCat.of V)).map g.op σ))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    fin_cases i <;> rfl
  have hΨ : ∀ f : ⦋2⦌ ⟶ ⦋4⦌, ψ ((TopCat.toSSet.obj (TopCat.of V)).map f.op σ) =
      Ψ (f.toOrderHom 0) (f.toOrderHom 1) (f.toOrderHom 2) := fun f => by
    simp only [Ψ]
    rw [dif_pos ⟨f.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide),
      f.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)⟩]
    refine congrArg (fun g : ⦋2⦌ ⟶ ⦋4⦌ => ψ ((TopCat.toSSet.obj (TopCat.of V)).map g.op σ))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    fin_cases i <;> rfl
  have hcomp : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋n⦌ ⟶ ⦋4⦌),
      (TopCat.toSSet.obj (TopCat.of V)).map f.op
        ((TopCat.toSSet.obj (TopCat.of V)).map g.op σ) =
      (TopCat.toSSet.obj (TopCat.of V)).map (f ≫ g).op σ := fun f g => by
    rw [op_comp, Functor.map_comp]; rfl
  have hedge : ∀ {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) (g : ⦋n⦌ ⟶ ⦋4⦌),
      edgeValue a i j h ((TopCat.toSSet.obj (TopCat.of V)).map g.op σ) =
        A (g.toOrderHom i) (g.toOrderHom j) := fun i j h g => by
    rw [edgeValue, hcomp, hA]
    rfl
  have hA012 : A 0 1 * A 1 2 = A 0 2 := by
    have := ha ((TopCat.toSSet.obj (TopCat.of V)).map
      (SimplexCategory.mkOfLeComp (n := 4) 0 1 2 (by decide) (by decide)).op σ)
    rw [hedge, hedge, hedge] at this
    exact this
  have hd : MonoidAlgebra.single (A 1 2) (1 : ℂ) * Ψ 2 3 4 =
      Ψ 1 3 4 - Ψ 1 2 4 + Ψ 1 2 3 := by
    have := congrFun hψ ((TopCat.toSSet.obj (TopCat.of V)).map (SimplexCategory.δ (0 : Fin 5)).op σ)
    simp only [equivariantCoboundary, SimplicialObject.δ_def, hcomp, hΨ, hedge,
      Pi.zero_apply] at this
    simp [SimplexCategory.δ, Fin.succAbove, Fin.sum_univ_succ, pow_succ] at this
    rw [← sub_eq_zero]
    linear_combination (norm := abel) this
  have hlhs : equivariantPairing a (Finsupp.single σ 1) (equivariantCoboundary a θ) ψ =
      GroupRing.adjointElement (MonoidAlgebra.single (A 0 1) (1 : ℂ) * Θ 1 2 - Θ 0 2 + Θ 0 1) *
        (MonoidAlgebra.single (A 0 2) (1 : ℂ) * Ψ 2 3 4) := by
    simp only [equivariantPairing, Finsupp.linearCombination_single, one_smul,
      equivariantCoboundary, SimplicialObject.δ_def, hcomp, hθ, hΨ, hedge]
    simp [SimplexCategory.δ, Fin.succAbove, Fin.sum_univ_succ, frontFace, backFace, sub_eq_add_neg,
      add_assoc]
    rfl
  have hrhs : singularCoboundary ℤ V (MonoidAlgebra ℂ Γ) 3 (twistedProduct a θ ψ) σ =
      GroupRing.adjointElement (Θ 1 2) * (MonoidAlgebra.single (A 1 2) (1 : ℂ) * Ψ 2 3 4) -
        GroupRing.adjointElement (Θ 0 2) * (MonoidAlgebra.single (A 0 2) (1 : ℂ) * Ψ 2 3 4) +
        GroupRing.adjointElement (Θ 0 1) * (MonoidAlgebra.single (A 0 1) (1 : ℂ) * Ψ 1 3 4) -
        GroupRing.adjointElement (Θ 0 1) * (MonoidAlgebra.single (A 0 1) (1 : ℂ) * Ψ 1 2 4) +
        GroupRing.adjointElement (Θ 0 1) * (MonoidAlgebra.single (A 0 1) (1 : ℂ) * Ψ 1 2 3) := by
    have hF : ∀ g : ⦋3⦌ ⟶ ⦋4⦌,
        twistedProduct a θ ψ ((TopCat.toSSet.obj (TopCat.of V)).map g.op σ) =
          GroupRing.adjointElement (Θ (g.toOrderHom 0) (g.toOrderHom 1)) *
            (MonoidAlgebra.single (A (g.toOrderHom 0) (g.toOrderHom 1)) (1 : ℂ) *
              Ψ (g.toOrderHom 1) (g.toOrderHom 2) (g.toOrderHom 3)) := fun g => by
      rw [twistedProduct, hcomp, hcomp, hθ, hΨ, hedge]
      rfl
    rw [singularCoboundary_apply_eq_sum (R := ℤ), Fin.sum_univ_five]
    simp only [SimplicialObject.δ_def, hF]
    have hv : ∀ (i : Fin 5) (j : Fin 4),
        (SimplexCategory.δ i).toOrderHom j = i.succAbove j := fun _ _ => rfl
    simp only [hv]
    rw [show ((0 : Fin 5).succAbove 0) = 1 from rfl, show ((0 : Fin 5).succAbove 1) = 2 from rfl,
      show ((0 : Fin 5).succAbove 2) = 3 from rfl, show ((0 : Fin 5).succAbove 3) = 4 from rfl,
      show ((1 : Fin 5).succAbove 0) = 0 from rfl, show ((1 : Fin 5).succAbove 1) = 2 from rfl,
      show ((1 : Fin 5).succAbove 2) = 3 from rfl, show ((1 : Fin 5).succAbove 3) = 4 from rfl,
      show ((2 : Fin 5).succAbove 0) = 0 from rfl, show ((2 : Fin 5).succAbove 1) = 1 from rfl,
      show ((2 : Fin 5).succAbove 2) = 3 from rfl, show ((2 : Fin 5).succAbove 3) = 4 from rfl,
      show ((3 : Fin 5).succAbove 0) = 0 from rfl, show ((3 : Fin 5).succAbove 1) = 1 from rfl,
      show ((3 : Fin 5).succAbove 2) = 2 from rfl, show ((3 : Fin 5).succAbove 3) = 4 from rfl,
      show ((4 : Fin 5).succAbove 0) = 0 from rfl, show ((4 : Fin 5).succAbove 1) = 1 from rfl,
      show ((4 : Fin 5).succAbove 2) = 2 from rfl, show ((4 : Fin 5).succAbove 3) = 3 from rfl,
      show (((0 : Fin 5) : ℕ)) = 0 from rfl, show (((1 : Fin 5) : ℕ)) = 1 from rfl,
      show (((2 : Fin 5) : ℕ)) = 2 from rfl, show (((3 : Fin 5) : ℕ)) = 3 from rfl,
      show (((4 : Fin 5) : ℕ)) = 4 from rfl]
    simp only [pow_zero, pow_one, neg_one_sq, one_smul, neg_smul, (by norm_num : (-1 : ℤ) ^ 3 = -1),
      (by norm_num : (-1 : ℤ) ^ 4 = 1)]
    abel
  have hadj : ∀ u v : MonoidAlgebra ℂ Γ, GroupRing.adjointElement (u + v) =
      GroupRing.adjointElement u + GroupRing.adjointElement v := fun u v => adjointHom.map_add u v
  have hadjn : ∀ u : MonoidAlgebra ℂ Γ, GroupRing.adjointElement (-u) =
      -GroupRing.adjointElement u := fun u => adjointHom.map_neg u
  have hcancel : MonoidAlgebra.single (A 0 1)⁻¹ (1 : ℂ) * MonoidAlgebra.single (A 0 2) (1 : ℂ) =
      MonoidAlgebra.single (A 1 2) (1 : ℂ) := by
    rw [MonoidAlgebra.single_mul_single, ← hA012, inv_mul_cancel_left, one_mul]
  have hsingle : GroupRing.adjointElement (MonoidAlgebra.single (A 0 1) (1 : ℂ)) =
      MonoidAlgebra.single (A 0 1)⁻¹ (1 : ℂ) := by simp [GroupRing.adjointElement]
  have hcomp2 : MonoidAlgebra.single (A 0 1) (1 : ℂ) * MonoidAlgebra.single (A 1 2) (1 : ℂ) =
      MonoidAlgebra.single (A 0 2) (1 : ℂ) := by
    rw [MonoidAlgebra.single_mul_single, hA012, one_mul]
  have hd' : MonoidAlgebra.single (A 0 1) (1 : ℂ) * Ψ 1 3 4 -
      MonoidAlgebra.single (A 0 1) (1 : ℂ) * Ψ 1 2 4 +
      MonoidAlgebra.single (A 0 1) (1 : ℂ) * Ψ 1 2 3 =
      MonoidAlgebra.single (A 0 2) (1 : ℂ) * Ψ 2 3 4 := by
    rw [← mul_sub, ← mul_add, ← hd, ← mul_assoc, hcomp2]
  rw [hlhs, hrhs, sub_eq_add_neg (MonoidAlgebra.single (A 0 1) (1 : ℂ) * Θ 1 2), hadj, hadj, hadjn,
    GroupRing.L2SignatureSanity.adjointElement_mul, hsingle, ← hd', ← hcancel]
  rw [hd']
  simp only [add_mul, neg_mul, mul_assoc]
  rw [← hd']
  simp only [mul_add, mul_sub]
  abel

/-- On a relative cycle the intersection number of a coboundary and a cocycle vanishes, so it
depends on the classes only, whatever the cocycle with values in `Γ`. -/
theorem equivariantPairing_coboundary {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ]
    {a : singularCochain V Γ 1} (ha : IsGroupCocycle a) {S : Set V} {z : singularChain V 4}
    (hz : singularChainBoundary V 4 z ∈ singularChainsIn V S 3)
    (θ : singularCochain V (MonoidAlgebra ℂ Γ) 1) {ψ : singularCochain V (MonoidAlgebra ℂ Γ) 2}
    (hψ : ψ ∈ equivariantCocycles a S) :
    equivariantPairing a z (equivariantCoboundary a θ) ψ = 0 := by
  have e : ∀ c : singularChain V 4, equivariantPairing a c (equivariantCoboundary a θ) ψ =
      Finsupp.linearCombination ℤ
        (singularCoboundary ℤ V (MonoidAlgebra ℂ Γ) 3 (twistedProduct a θ ψ)) c := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp [equivariantPairing]
    | add f g hf hg => rw [map_add, ← hf, ← hg]; exact map_add _ f g
    | single σ m =>
      rw [← Finsupp.smul_single_one σ m, map_zsmul, Finsupp.linearCombination_single, one_smul,
        ← pairing_coboundary_simplex ha θ hψ.2 σ]
      exact map_zsmul _ m _
  rw [e, linearCombination_singularCoboundary_eq (R := ℤ)]
  refine linearCombination_eq_zero_of_mem_relativeCochains (R := ℤ)
    (mem_relativeCochains_iff_forall.2 fun τ hτ => ?_) hz
  have hψ' := mem_relativeCochains_iff_forall.1 hψ.1
    ((TopCat.toSSet.obj (TopCat.of V)).map (backFace 2 3).op τ) fun t => ?_
  · simp [twistedProduct, hψ']
  · rw [SingularSimplex.toMap_map_op_apply]
    exact hτ _

/-- The signature changes its sign with the chain, that is with the orientation. -/
theorem isEquivariantL2Signature_neg {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ]
    {a : singularCochain V Γ 1} {z : singularChain V 4} {s : ℝ}
    (h : IsEquivariantL2Signature a z s) : IsEquivariantL2Signature a (-z) (-s) := by
  obtain ⟨hΓ, k, φ, hφ, h⟩ := h
  refine ⟨hΓ, k, φ, hφ, fun l ψ hψ => ?_⟩
  have := GroupRing.L2SignatureSanity.isL2Signature_neg (h l ψ hψ)
  rwa [show (fun i j => equivariantPairing a (-z) (Fin.append φ ψ i) (Fin.append φ ψ j)) =
    -(fun i j => equivariantPairing a z (Fin.append φ ψ i) (Fin.append φ ψ j) :
      Matrix (Fin (k + l)) (Fin (k + l)) (MonoidAlgebra ℂ Γ)) from
        funext fun i => funext fun j => map_neg _ z]

/-- The rho invariant changes its sign with the orientation of the manifold. -/
theorem isRhoInvariant_neg {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {x : M} {Γ : Type} [Group Γ]
    {φ : FundamentalGroup M x →* Γ} {ρ : ℝ} (h : IsRhoInvariant o φ ρ) :
    IsRhoInvariant (-o) φ (-ρ) := by
  obtain ⟨hM, V, _, i, zM, z, b, a, hV, hc, hi, hr, hzM, ⟨hz1, hz2⟩, hb, hd, ha, hx, s, s₀, hs,
    hs₀, rfl⟩ := h
  refine ⟨hM, V, inferInstance, i, -zM, -z, -b, a, hV, hc, hi, hr,
    hzM.neg_of_toFun_eq_neg fun _ => rfl, ⟨?_, fun y hy c hcy => ?_⟩, Submodule.neg_mem _ hb, ?_,
    ha, hx, -s, -s₀, isEquivariantL2Signature_neg hs, isEquivariantL2Signature_neg hs₀, by ring⟩
  · rw [map_neg]
    exact Submodule.neg_mem _ hz1
  · obtain ⟨m, w, u, hu, hw⟩ := hz2 y hy c hcy
    exact ⟨-m, w, u, hu, by rw [hw, neg_smul_neg]⟩
  · rw [map_neg, map_neg, hd, ← Finsupp.lmapDomain_apply ℤ ℤ, ← Finsupp.lmapDomain_apply ℤ ℤ,
      map_neg]
    abel

/-- The rho invariant is one of a connected manifold: of a disconnected one there is none. -/
theorem not_isRhoInvariant_of_not_connectedSpace {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : ¬ ConnectedSpace M) (o : Manifold.Orientation (𝓡 3) M) {x : M} {Γ : Type} [Group Γ]
    (φ : FundamentalGroup M x →* Γ) (ρ : ℝ) : ¬ IsRhoInvariant o φ ρ :=
  fun h => hM h.1

/-- The complex projective plane has equivariant signature `1` over the trivial group, which is
its ordinary signature, `-1` with the other orientation, and not `0`. -/
theorem exists_isEquivariantL2Signature_projectivePlane :
    ∃ z : singularChain Kirby.ProjectivePlane 4,
      Manifold.IsFundamentalCycle Kirby.ProjectivePlane.orientation (n := 4) z ∧
      IsEquivariantL2Signature (fun _ => (1 : Unit)) z 1 ∧
      IsEquivariantL2Signature (fun _ => (1 : Unit)) (-z) (-1) ∧
      ¬ IsEquivariantL2Signature (fun _ => (1 : Unit)) z 0 := by
  obtain ⟨z, hz, -, h⟩ := Kirby.ProjectivePlane.exists_isEquivariantL2Signature_one
  exact ⟨z, hz, h, isEquivariantL2Signature_neg h,
    fun h0 => zero_ne_one (isEquivariantL2Signature_unique h0 h)⟩

/-- The intersection number is conjugate linear in the first argument and linear in the second,
for scalars on the right. -/
theorem equivariantPairing_mul_right {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ]
    (a : singularCochain V Γ 1) (z : singularChain V 4)
    (φ ψ : singularCochain V (MonoidAlgebra ℂ Γ) 2) (r t : MonoidAlgebra ℂ Γ) :
    equivariantPairing a z (fun σ => φ σ * r) (fun σ => ψ σ * t) =
      GroupRing.adjointElement r * equivariantPairing a z φ ψ * t := by
  simp only [equivariantPairing, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
    Finset.sum_mul, GroupRing.L2SignatureSanity.adjointElement_mul]
  exact Finset.sum_congr rfl fun σ _ => by
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- The trivial map into the infinite cyclic group on a form of nonzero signature: the projective
plane, whose fundamental cycle is one relative to its empty boundary, has both signatures `1`, so
their difference, the rho invariant of what it bounds, is `0`. -/
theorem exists_signature_cyclic_eq_unit :
    ∃ z : singularChain Kirby.ProjectivePlane 4, IsRelativeFundamentalCycle z ∧
      IsEquivariantL2Signature (fun _ => (1 : Multiplicative ℤ)) z 1 ∧
      ∀ s s₀, IsEquivariantL2Signature (fun _ => (1 : Multiplicative ℤ)) z s →
        IsEquivariantL2Signature (fun _ => (1 : Unit)) z s₀ → s = 1 ∧ s - s₀ = 0 := by
  obtain ⟨z, hz, h, h₀⟩ := Kirby.ProjectivePlane.exists_isEquivariantL2Signature_cyclic
  refine ⟨z, isRelativeFundamentalCycle_of_isFundamentalCycle hz, h,
    fun s s₀ hs hs₀ => ?_⟩
  rw [isEquivariantL2Signature_unique hs h, isEquivariantL2Signature_unique hs₀ h₀]
  norm_num

/-- The twisted signature is no function of the ordinary one: in the product of the projective
plane with the circle one cycle has signature `0` over the integers, for the turns round the
circle, and `1` over the trivial group, so its reduced signature is `-1` and no other number. -/
theorem exists_reducedSignature_eq_neg_one :
    ∃ (z : singularChain (Kirby.ProjectivePlane × AddCircle (1 : ℝ)) 4)
      (a : singularCochain (Kirby.ProjectivePlane × AddCircle (1 : ℝ)) (Multiplicative ℤ) 1),
      IsGroupCocycle a ∧
      singularChainBoundary (Kirby.ProjectivePlane × AddCircle (1 : ℝ)) 4 z = 0 ∧
      IsEquivariantL2Signature a z 0 ∧ IsEquivariantL2Signature (fun _ => (1 : Unit)) z 1 ∧
      IsReducedSignature a z (-1) ∧
      ∀ r, IsReducedSignature a z r → r = -1 := by
  obtain ⟨z, a, ha, hz, h, h₀⟩ := Kirby.ProjectivePlane.exists_isEquivariantL2Signature_zero_and_one
  refine ⟨z, a, ha, hz, h, h₀, ⟨0, 1, h, h₀, by norm_num⟩, fun r ⟨s, s₀, hs, hs₀, hr⟩ => ?_⟩
  rw [hr, isEquivariantL2Signature_unique hs h, isEquivariantL2Signature_unique hs₀ h₀]
  norm_num

/-- **Independence of the bounding manifold.**  An oriented 3-manifold with a homomorphism to a
group has at most one rho invariant. -/
theorem isRhoInvariant_unique {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {x : M} {Γ : Type} [Group Γ]
    {φ : FundamentalGroup M x →* Γ} {ρ ρ' : ℝ} (h : IsRhoInvariant o φ ρ)
    (h' : IsRhoInvariant o φ ρ') : ρ = ρ' :=
  FurtherTheory.Rho.isRhoInvariant_unique h h'

/-- **Change of groups.**  Where a homomorphism to a PTFA group has a rho invariant, so has its
composite with every homomorphism to another PTFA group. -/
theorem exists_isRhoInvariant_comp {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {x : M} {Γ H : Type} [Group Γ] [Group H] (f : Γ →* H)
    (hH : Group.IsPolyTorsionFreeAbelian H) {φ : FundamentalGroup M x →* Γ} {ρ : ℝ}
    (h : IsRhoInvariant o φ ρ) : ∃ ρ', IsRhoInvariant o (f.comp φ) ρ' := by
  obtain ⟨hM, V, _, i, zM, z, b, a, hV, _, hi, hr, hzM, hz, hb, hd, ha, hx, -, s₀, -, hs₀, -⟩ := h
  have ha' : IsGroupCocycle fun σ => f (a σ) := fun σ => by
    simp only [edgeValue, ← map_mul]
    exact congrArg f (ha σ)
  obtain ⟨s, hs⟩ := FurtherTheory.Rho.exists_isEquivariantL2Signature hV hH ha' hz.1
  exact ⟨s - s₀, hM, V, inferInstance, i, zM, z, b, fun σ => f (a σ), hV, inferInstance, hi, hr,
    hzM, hz, hb, hd, ha', fun γ => (congrArg f (hx γ)).trans (map_inv f _), s, s₀, hs, hs₀, rfl⟩

/-- **The trivial homomorphism.**  If a 3-manifold has any rho invariant, so bounds, the trivial
homomorphism to every PTFA group has the rho invariant `0` and no other. -/
theorem isRhoInvariant_one_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {x : M} {Γ H : Type} [Group Γ] [Group H]
    (hH : Group.IsPolyTorsionFreeAbelian H) {φ : FundamentalGroup M x →* Γ}
    (h : ∃ r, IsRhoInvariant o φ r) (ρ : ℝ) :
    IsRhoInvariant o (1 : FundamentalGroup M x →* H) ρ ↔ ρ = 0 := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := exists_isRhoInvariant_comp (1 : Γ →* H) hH hr
  rw [MonoidHom.one_comp] at hr'
  refine ⟨FurtherTheory.Rho.isRhoInvariant_one_eq_zero, ?_⟩
  rintro rfl
  rwa [FurtherTheory.Rho.isRhoInvariant_one_eq_zero hr'] at hr'

/-- **A homomorphism into a subgroup.**  A homomorphism that has a rho invariant over the subgroup
has the same one, and no other, over every PTFA group that contains it, and conversely. -/
theorem isRhoInvariant_comp_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {x : M} {H Γ : Type} [Group H] [Group Γ] {j : H →* Γ}
    (hj : Function.Injective j) (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    {φ : FundamentalGroup M x →* H} (h : ∃ r, IsRhoInvariant o φ r) (ρ : ℝ) :
    IsRhoInvariant o (j.comp φ) ρ ↔ IsRhoInvariant o φ ρ := by
  obtain ⟨r, hr⟩ := h
  refine ⟨fun h' => ?_, FurtherTheory.Rho.isRhoInvariant_comp hj hΓ⟩
  rwa [isRhoInvariant_unique h' (FurtherTheory.Rho.isRhoInvariant_comp hj hΓ hr)]

/-- **A homomorphism into a factor.**  If the subgroup is a retract of the group, as a factor of a
product is, the rho invariants over the two are the same without any condition. -/
theorem isRhoInvariant_comp_iff_of_retraction {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {x : M} {H Γ : Type} [Group H] [Group Γ] {j : H →* Γ}
    {f : Γ →* H} (hf : f.comp j = MonoidHom.id H) (hH : Group.IsPolyTorsionFreeAbelian H)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (φ : FundamentalGroup M x →* H) (ρ : ℝ) :
    IsRhoInvariant o (j.comp φ) ρ ↔ IsRhoInvariant o φ ρ := by
  have hj : Function.Injective j := Function.LeftInverse.injective (DFunLike.congr_fun hf)
  refine ⟨fun h => (isRhoInvariant_comp_iff hj hΓ ?_ ρ).1 h,
    FurtherTheory.Rho.isRhoInvariant_comp hj hΓ⟩
  have := exists_isRhoInvariant_comp f hH h
  rwa [← MonoidHom.comp_assoc, hf, MonoidHom.id_comp] at this

/-- **Existence.**  Let the connected 3-manifold `M` be the boundary of a compact connected
orientable 4-manifold `V`, and let `ψ` be a homomorphism of `π₁(V)` to a PTFA group.  Then `M` has
with either orientation exactly one rho invariant for the homomorphism that `ψ` induces on
`π₁(M)`. -/
theorem existsUnique_isRhoInvariant {M V : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    [TopologicalSpace V] [CompactSpace V] [PathConnectedSpace V] (hV : IsTopologicalManifold 4 V)
    (μ : Orientation 4 V) {i : C(M, V)} (hi : Topology.IsEmbedding i)
    (hr : Set.range i = boundary 4 V) {Γ : Type} [Group Γ]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {x : M} (ψ : FundamentalGroup V (i x) →* Γ)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃! ρ : ℝ, IsRhoInvariant o (ψ.comp (FundamentalGroup.map i x)) ρ := by
  have := compactSpace_of_range_eq_boundary (n := 3) hV hi hr
  have := hV.t2Space
  have := hi.t2Space
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨zM, hzM⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o
    (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
  obtain ⟨z, b, hz, hb, hd⟩ := FarTopology.Rho.exists_boundingCycle hV μ hi hr hzM
  obtain ⟨a, ha, hψ⟩ := FarTopology.Rho.exists_isGroupCocycle_inducesHom i x ψ
  obtain ⟨s, hs⟩ := FurtherTheory.Rho.exists_isEquivariantL2Signature hV hΓ ha hz.1
  obtain ⟨s₀, hs₀⟩ := FurtherTheory.Rho.exists_isEquivariantL2Signature hV
    isPolyTorsionFreeAbelian_unit (a := fun _ => (1 : Unit)) (fun _ => rfl) hz.1
  exact ⟨s - s₀, ⟨‹_›, V, inferInstance, i, zM, z, b, a, hV, inferInstance, hi, hr, hzM, hz, hb, hd,
    ha, hψ, s, s₀, hs, hs₀, rfl⟩, fun ρ hρ => isRhoInvariant_unique hρ ⟨‹_›, V, inferInstance, i,
    zM, z, b, a, hV, inferInstance, hi, hr, hzM, hz, hb, hd, ha, hψ, s, s₀, hs, hs₀, rfl⟩⟩

/-- **Groups that are not abelian.**  For any two elements of a PTFA group, whether they commute or
not, some closed 3-manifold has a homomorphism onto the subgroup that they generate whose rho
invariant is `0` and no other number. -/
theorem exists_isRhoInvariant_iff_of_closure {Γ : Type} [Group Γ]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (g h : Γ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (x : M)
      (φ : FundamentalGroup M x →* Γ), CompactSpace M ∧ φ.range = Subgroup.closure {g, h} ∧
        ∀ ρ : ℝ, IsRhoInvariant o φ ρ ↔ ρ = 0 := by
  obtain ⟨M, _, _, _, o, x, φ, hM, hφ, h0⟩ :=
    FurtherTheory.RhoInvariant.exists_isRhoInvariant_range_eq_closure hΓ g h
  exact ⟨M, _, _, inferInstance, o, x, φ, hM, hφ, fun ρ =>
    ⟨fun hρ => isRhoInvariant_unique hρ h0, fun e => e ▸ h0⟩⟩

/-- **Half-rank summands and the rho invariant.**  If `(M, φ)` bounds over `Γ` a compact connected
4-manifold with ordinary signature `0` whose form has rank at most `2 k` and vanishes on `k` classes
that are independent modulo its radical, its rho invariant is `0` and no other number. -/
theorem isRhoInvariant_iff_eq_zero_of_isotropic {M V : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) [TopologicalSpace V] [CompactSpace V] [ConnectedSpace V]
    (hV : IsTopologicalManifold 4 V) {i : C(M, V)} (hi : Topology.IsEmbedding i)
    (hr : Set.range i = boundary 4 V) {Γ : Type} [Group Γ]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {x : M} {φ : FundamentalGroup M x →* Γ}
    {a : singularCochain V Γ 1} (ha : IsGroupCocycle a)
    (hφ : InducesHom (fun σ => a ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋1⦌) σ)) x φ)
    {z : singularChain V 4} (hz : IsRelativeFundamentalCycle z)
    (h₀ : IsEquivariantL2Signature (fun _ => (1 : Unit)) z 0) {k : ℕ}
    {ψ : Fin k → singularCochain V (MonoidAlgebra ℂ Γ) 2}
    (hψ : ∀ i, ψ i ∈ equivariantCocycles a (boundary 4 V))
    (hiso : ∀ i j, equivariantPairing a z (ψ i) (ψ j) = 0)
    (hind : ∀ r : Fin k → MonoidAlgebra ℂ Γ, (∀ ξ ∈ equivariantCocycles a (boundary 4 V),
      ∑ i, r i * equivariantPairing a z (ψ i) ξ = 0) → r = 0)
    (hrank : ∀ ξ : Fin (2 * k + 1) → singularCochain V (MonoidAlgebra ℂ Γ) 2,
      (∀ i, ξ i ∈ equivariantCocycles a (boundary 4 V)) → ∃ r ≠ (0 : Fin (2 * k + 1) → _),
        ∀ η ∈ equivariantCocycles a (boundary 4 V),
          ∑ i, r i * equivariantPairing a z (ξ i) η = 0) (ρ : ℝ) :
    IsRhoInvariant o φ ρ ↔ ρ = 0 := by
  have h := (isEquivariantL2Signature_iff_eq_zero_of_isotropic hΓ ha hz hψ hiso hind hrank 0).2 rfl
  obtain ⟨o', zM, b, hzM, hb, hd⟩ :=
    FurtherTheory.Rho.exists_boundary_eq_isFundamentalCycle o hV hi hr hz
  have h0 : IsRhoInvariant o' φ 0 := ⟨‹_›, V, inferInstance, i, zM, z, b, a, hV, inferInstance, hi,
    hr, hzM, hz, hb, hd, ha, hφ, 0, 0, h, h₀, by simp⟩
  have h1 : IsRhoInvariant o φ 0 := by
    rcases Manifold.Orientation.eq_or_eq_neg o o' with rfl | rfl
    · exact h0
    · simpa using isRhoInvariant_neg h0
  exact ⟨fun h => isRhoInvariant_unique h h1, fun e => e ▸ h1⟩

/-- **An invariant of oriented manifolds.**  A homeomorphism that matches the fundamental cycles of
two orientations matches the rho invariants. -/
theorem isRhoInvariant_homeomorph_iff {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N} (h : M ≃ₜ N)
    (hh : ∀ z : singularChain M 3, Manifold.IsFundamentalCycle o z ↔
      Manifold.IsFundamentalCycle o' (singularChainPush 3 (h : C(M, N)) z))
    {x : M} {Γ : Type} [Group Γ] (φ : FundamentalGroup N (h x) →* Γ) (ρ : ℝ) :
    IsRhoInvariant o (φ.comp (FundamentalGroup.map (h : C(M, N)) x)) ρ ↔ IsRhoInvariant o' φ ρ :=
  ⟨FurtherTheory.Rho.isRhoInvariant_of_homeomorph h fun z => (hh z).1,
    FurtherTheory.Rho.isRhoInvariant_comp_homeomorph h fun z => (hh z).2⟩

/-- **An invariant of regular coverings.**  Two homomorphisms onto PTFA groups with the same
kernel, that is with the same covering, have the same rho invariants. -/
theorem isRhoInvariant_iff_of_ker_eq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {x : M} {Γ H : Type} [Group Γ] [Group H]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (hH : Group.IsPolyTorsionFreeAbelian H)
    {φ : FundamentalGroup M x →* Γ} {ψ : FundamentalGroup M x →* H} (hφ : Function.Surjective φ)
    (hψ : Function.Surjective ψ) (hker : φ.ker = ψ.ker) (ρ : ℝ) :
    IsRhoInvariant o φ ρ ↔ IsRhoInvariant o ψ ρ :=
  ⟨FurtherTheory.Rho.isRhoInvariant_of_ker_eq hH hφ hker,
    FurtherTheory.Rho.isRhoInvariant_of_ker_eq hΓ hψ hker.symm⟩

/-- **Amphichiral manifolds.**  If the 3-manifold has a homeomorphism that reverses its orientation,
every homomorphism onto a group with characteristic kernel has rho invariant `0`. -/
theorem isRhoInvariant_eq_zero_of_reversing {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (h : M ≃ₜ M)
    (hh : ∀ z : singularChain M 3, Manifold.IsFundamentalCycle o z →
      Manifold.IsFundamentalCycle (-o) (singularChainPush 3 (h : C(M, M)) z))
    {x : M} {Γ : Type} [Group Γ] {φ : FundamentalGroup M x →* Γ} (hφ : Function.Surjective φ)
    (hker : φ.ker.Characteristic) {ρ : ℝ} (hρ : IsRhoInvariant o φ ρ) : ρ = 0 := by
  have h1 := isRhoInvariant_unique (FurtherTheory.Rho.isRhoInvariant_neg_of_reversing h hh hφ hρ)
    (isRhoInvariant_neg hρ)
  linarith

/-- **Additivity.**  Two manifolds bounded by one oriented 3-manifold that induce one
homomorphism glue, the second reversed, to a closed manifold whose twisted and ordinary signatures
are the differences of theirs and are equal. -/
theorem exists_isEquivariantL2Signature_glued {M V W : Type} [TopologicalSpace M]
    [TopologicalSpace V] [TopologicalSpace W] [CompactSpace V] [CompactSpace W]
    [PathConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {zM : singularChain M 3}
    (hzM : Manifold.IsFundamentalCycle o zM) {iV : C(M, V)} {iW : C(M, W)}
    (hV : IsTopologicalManifold 4 V) (hW : IsTopologicalManifold 4 W)
    (hiV : Topology.IsEmbedding iV) (hiW : Topology.IsEmbedding iW)
    (hbV : Set.range iV = boundary 4 V) (hbW : Set.range iW = boundary 4 W)
    {zV bV : singularChain V 4} {zW bW : singularChain W 4}
    (hbV' : bV ∈ singularChainsIn V (boundary 4 V) 4)
    (hbW' : bW ∈ singularChainsIn W (boundary 4 W) 4)
    (hzV : singularChainBoundary V 4 zV =
      singularChainPush 3 iV zM + singularChainBoundary V 4 bV)
    (hzW : singularChainBoundary W 4 zW =
      singularChainPush 3 iW zM + singularChainBoundary W 4 bW)
    (hzV₀ : IsRelativeFundamentalCycle zV) (hzW₀ : IsRelativeFundamentalCycle zW)
    {x : M} {Γ : Type} [Group Γ] {φ : FundamentalGroup M x →* Γ}
    {aV : singularCochain V Γ 1} {aW : singularCochain W Γ 1}
    (haV : IsGroupCocycle aV) (haW : IsGroupCocycle aW)
    (hφV : InducesHom (fun σ => aV ((TopCat.toSSet.map (TopCat.ofHom iV)).app (op ⦋1⦌) σ)) x φ)
    (hφW : InducesHom (fun σ => aW ((TopCat.toSSet.map (TopCat.ofHom iW)).app (op ⦋1⦌) σ)) x φ)
    {sV sW tV tW : ℝ} (hsV : IsEquivariantL2Signature aV zV sV)
    (hsW : IsEquivariantL2Signature aW zW sW)
    (htV : IsEquivariantL2Signature (fun _ => (1 : Unit)) zV tV)
    (htW : IsEquivariantL2Signature (fun _ => (1 : Unit)) zW tW) :
    ∃ (X : Type) (_ : TopologicalSpace X) (eV : C(V, X)) (eW : C(W, X))
      (a : singularCochain X Γ 1),
      (CompactSpace X ∧ IsTopologicalManifold 4 X ∧ boundary 4 X = ∅) ∧
      eV.comp iV = eW.comp iW ∧ IsGroupCocycle a ∧
      IsEquivariantL2Signature a
        (singularChainPush 4 eV (zV - bV) - singularChainPush 4 eW (zW - bW)) (sV - sW) ∧
      IsEquivariantL2Signature (fun _ => (1 : Unit))
        (singularChainPush 4 eV (zV - bV) - singularChainPush 4 eW (zW - bW)) (tV - tW) ∧
      sV - sW = tV - tW := by
  have := TopologicalFour.uniqueProds_of_isPolyTorsionFreeAbelian hsV.1
  have := hV.t2Space
  have := hV.1
  have := compactSpace_of_range_eq_boundary (n := 3) hV hiV hbV
  have : T2Space M := hiV.t2Space
  have : SecondCountableTopology M := hiV.secondCountableTopology
  obtain ⟨X, _, eV, eW, a, hX, ⟨-, -, -, he⟩, ha, -, -, h1, h2, h3⟩ :=
    FurtherTheory.Rho.exists_glued_signatures hsV.1 hV hW hiV hiW hbV hbW hbV' hbW' hzV hzW hzV₀
      hzW₀ (FurtherTheory.Rho.isSeamNondegenerate_of_isFundamentalCycle hsV.1 hzM)
      (FurtherTheory.Rho.isSeamNondegenerate_of_isFundamentalCycle htV.1 hzM) haV haW
      (FarTopology.Rho.apply_ofPath_eq_of_inducesHom hφV hφW) hsV hsW htV htW
  exact ⟨X, _, eV, eW, a, hX, he, ha, h1, h2, h3⟩

/-- **A knot and a homomorphism onto `ℤ`.**  For every `m ≥ 1` some knot has a zero surgery that
bounds a manifold over `ℤ` with twisted signature `v = 2θ/π - 2`, `cos θ = 1 - 1/(4m)`, and
ordinary signature `0`.  So with the orientation of the boundary its rho invariant is `v`, twisted
minus ordinary, a negative number, and with the opposite orientation `-v`. -/
theorem exists_isRhoInvariant_zeroSurgery {m : ℕ} (hm : 1 ≤ m) :
    ∃ (v : ℝ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (T : Knot.Tube K) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M) (x : M)
      (φ : FundamentalGroup M x →* Multiplicative ℤ) (W : Type) (_ : TopologicalSpace W)
      (i : C(M, W)) (zM : singularChain M 3) (z b : singularChain W 4)
      (a : singularCochain W (Multiplicative ℤ) 1),
      v = 2 * Real.arccos (1 - 1 / (4 * (m : ℝ))) / Real.pi - 2 ∧ -2 < v ∧ v < 0 ∧
      T.IsZeroFramed ∧ Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M ∧
      Function.Surjective φ ∧ (IsTopologicalManifold 4 W ∧ CompactSpace W) ∧
      Topology.IsEmbedding i ∧ Set.range i = boundary 4 W ∧ Manifold.IsFundamentalCycle o zM ∧
      IsRelativeFundamentalCycle z ∧ b ∈ singularChainsIn W (boundary 4 W) 4 ∧
      singularChainBoundary W 4 z =
        Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋3⦌)) zM +
          singularChainBoundary W 4 b ∧
      IsGroupCocycle a ∧
      InducesHom (fun σ => a ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋1⦌) σ)) x φ ∧
      IsEquivariantL2Signature a z v ∧ IsEquivariantL2Signature (fun _ => (1 : Unit)) z 0 ∧
      (∀ ρ, IsRhoInvariant o φ ρ ↔ ρ = v) ∧
      IsRhoInvariant (-o) φ (-v) ∧ ¬ IsRhoInvariant (-o) φ v := by
  obtain ⟨K, T, M, _, _, _, o, x, φ, W, _, i, zM, z, b, a, hT, hM, hφ, hW, hi, hr, hzM, hz, hb, hd,
    ha, hx, hs, hs₀, hρ, huniq⟩ := FurtherTheory.Rho.exists_isRhoInvariant_baseKnot hm
  obtain ⟨v, hv⟩ : ∃ v, v = 2 * Real.arccos (1 - 1 / (4 * (m : ℝ))) / Real.pi - 2 := ⟨_, rfl⟩
  rw [← hv] at hs hρ huniq
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 1 / (4 * (m : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hq0 : 0 < 1 / (4 * (m : ℝ)) := by positivity
  have h0 : 0 < Real.arccos (1 - 1 / (4 * (m : ℝ))) := Real.arccos_pos.2 (by linarith)
  have h1 : Real.arccos (1 - 1 / (4 * (m : ℝ))) < Real.pi := Real.arccos_lt_pi.2 (by linarith)
  have hv0 : v < 0 := by
    rw [hv, sub_neg, div_lt_iff₀ Real.pi_pos]
    linarith
  have hv2 : -2 < v := by
    rw [hv]
    linarith [show 0 < 2 * Real.arccos (1 - 1 / (4 * (m : ℝ))) / Real.pi by positivity]
  refine ⟨v, K, T, M, inferInstance, inferInstance, inferInstance, o, x, φ, W, inferInstance, i,
    zM, z, b, a, hv, hv2, hv0, hT, hM, hφ, hW, hi, hr, hzM, hz, hb, hd, ha, hx, hs, hs₀,
    fun ρ => ⟨huniq ρ, fun e => e ▸ hρ⟩, isRhoInvariant_neg hρ, fun h => ?_⟩
  have := isRhoInvariant_unique h (isRhoInvariant_neg hρ)
  linarith

/-- **The rho invariant of a knot.**  For one of its orientations, the zero surgery on a knot with
Seifert matrix `A` has over every homomorphism onto the infinite cyclic group exactly one rho
invariant, the mean over the unit circle of the signatures of `(1 - ω) A + (1 - conj ω) Aᵀ`. -/
theorem exists_isRhoInvariant_iff_signature
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : Knot.IsSphereSeifertMatrix K A) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M) :
    ∃ o : Manifold.Orientation (𝓡 3) M, ∀ (x : M) (φ : FundamentalGroup M x →* Multiplicative ℤ),
      Function.Surjective φ → ∀ ρ : ℝ, IsRhoInvariant o φ ρ ↔ ρ = (∫ θ in -Real.pi..Real.pi,
        ((A.levineTristramForm (Complex.exp (θ * Complex.I))).hermitianSignature : ℝ)) /
          (2 * Real.pi) :=
  FurtherTheory.Rho.exists_isRhoInvariant_iff_levine hT hA hM

/-- **The trefoil.**  The zero surgery on the right-handed trefoil has homomorphisms onto `ℤ`, and
for one of its orientations the rho invariant of each of them is `-4/3` and no other number, for the
opposite orientation `4/3`; that of the trivial homomorphism to `ℤ` is `0` and no other number. -/
theorem exists_isRhoInvariant_trefoil :
    ∃ (T : Knot.Tube Knot.rightTrefoil.toSphere) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M), T.IsZeroFramed ∧
      Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M ∧ ∀ x : M,
        (∃ φ : FundamentalGroup M x →* Multiplicative ℤ, Function.Surjective φ) ∧
        ∀ φ : FundamentalGroup M x →* Multiplicative ℤ, Function.Surjective φ →
          (∀ ρ : ℝ, IsRhoInvariant o φ ρ ↔ ρ = -4 / 3) ∧
          (∀ ρ : ℝ, IsRhoInvariant (-o) φ ρ ↔ ρ = 4 / 3) ∧
          ∀ ρ : ℝ, IsRhoInvariant o (1 : FundamentalGroup M x →* Multiplicative ℤ) ρ ↔ ρ = 0 := by
  obtain ⟨T, M, _, _, _, o, hT, hM, h⟩ := FurtherTheory.Rho.exists_isRhoInvariant_rightTrefoil
  refine ⟨T, M, inferInstance, inferInstance, inferInstance, o, hT, hM, fun x => ⟨(h x).1,
    fun φ hφ => ⟨(h x).2 φ hφ, fun ρ => ?_,
      isRhoInvariant_one_iff Group.PolyTorsionFreeAbelianSanity.isPTFA_int
        ⟨_, ((h x).2 φ hφ _).2 rfl⟩⟩⟩⟩
  have h1 := isRhoInvariant_neg (((h x).2 φ hφ _).2 rfl)
  refine ⟨fun h2 => (isRhoInvariant_unique h2 h1).trans (by norm_num), ?_⟩
  rintro rfl
  convert h1 using 1
  norm_num

open FurtherTheory.RhoInvariant in
/-- **Additivity under infection.**  Let `N` be the zero surgery on a knot `J`, with its new solid
torus `ν`, and `L` the infection of `M` by `J` along the solid torus `η`: the complements of `η` and
`ν`, glued along their tori.  If a homomorphism of `π₁(L)` agrees on the two complements with
homomorphisms of `π₁(M)` and `π₁(N)` that have rho invariants `r` and `s`, then `r + s` is its only
rho invariant. -/
theorem isRhoInvariant_infection_iff {M N L : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    {oL : Manifold.Orientation (𝓡 3) L} {J : Knot.Link (𝓡 3) Knot.CappedTube.Sphere₃ 1}
    (T : Knot.Tube J) (hT : T.IsZeroFramed) (k : T.ZeroSurgerySpace ≃ₜ N) {η : C(Circle × ℂ, M)}
    {ν : C(Circle × ℂ, N)} {f : C(Outside η, L)} {g : C(Outside ν, L)}
    (hν : ∀ u v, ∀ h : ‖v‖ ≤ 1,
      ν (u, v) = k (T.newTorus (⟨v, mem_closedBall_zero_iff.2 h⟩, u)))
    (h : IsSplice η ν f g) (hf : KeepsOrientation oM oL η f) (hg : KeepsOrientation oN oL ν g)
    {Γ : Type} [Group Γ] {φL : FundamentalGroup L (f (rim h.left 1)) →* Γ}
    {φM : FundamentalGroup M (outsideIncl η (rim h.left 1)) →* Γ}
    {φN : FundamentalGroup N (outsideIncl ν (rim h.right 1)) →* Γ}
    (hφM : φL.comp (FundamentalGroup.map f (rim h.left 1)) =
      φM.comp (FundamentalGroup.map (outsideIncl η) (rim h.left 1)))
    (hφN : φL.comp (FundamentalGroup.mapOfEq g (DFunLike.congr_fun h.comp_rim 1).symm) =
      φN.comp (FundamentalGroup.map (outsideIncl ν) (rim h.right 1)))
    {r s : ℝ} (hr : IsRhoInvariant oM φM r) (hs : IsRhoInvariant oN φN s) {ρ : ℝ} :
    IsRhoInvariant oL φL ρ ↔ ρ = r + s :=
  FurtherTheory.RhoInvariant.isRhoInvariant_infection_iff T hT k hν h hf hg hφM hφN hr hs

end TopManifold.RhoInvariantSanity

end
