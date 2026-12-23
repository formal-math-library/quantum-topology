/-
Tests for the modified quantum master equation of a gauge fixing.
-/
import Canon.QuantisationTheory.BVBFV.MasterEquation
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.ConjugationExtension
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.LinearFunctional
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationExample
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.MasterImage
import Canon.Lemmas.QuantisationTheory.BVBFV.SourceFunctional

/-!
# Tests for `SolvesModifiedQME`

For every gauge fixing the forms of `Ω_pert` exist and are smooth, and `Ω` does not involve the
residual fields.  Without residual fields the equation is `Ω F = 0`, and without boundary it is
`Δ F = 0`.  Solutions form a module, which contains all values of `ħ² Δ + Ω` where the theory has no
anomaly, and a change of data takes solutions to solutions.

The state of BF theory of a unimodular Lie algebra is a solution.  Where the Laplacian cancels `Ω₀`,
so is a linear functional of a boundary field with a multiple of dual pairs of residual coordinates,
and where it cancels `Ω_pert` one with the source `A` on the interval; both fix the constants.
-/

namespace QuantisationTheory.BVBFV.MasterEquationSanity

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Manifold ContDiff
open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- **For every gauge fixing the integrals of `Ω_pert` converge to smooth forms**, whatever the
interaction is. -/
theorem boundaryFacesAreSmooth (V : Interaction n P.M ι) (c : ResidualBases gf) :
    BoundaryFacesAreSmooth V c.gaugeData P.boundaryOrientation :=
  boundaryFacesAreSmooth_gaugeData P V gf c

/-- The notion for arbitrary Feynman rules is this one at a gauge fixing. -/
theorem solvesModifiedQME_iff (V : Interaction n P.M ι) (c : ResidualBases gf)
    (F : List (c.gaugeData.variables ι).Point → StateRing) :
    SolvesModifiedQME V c F ↔ SatisfiesModifiedQME V c.gaugeData P.boundaryOrientation F :=
  ⟨funext, congrFun⟩

/-- Without residual fields the equation is `Ω F = 0`. -/
theorem solvesModifiedQME_iff_of_isEmpty_res (V : Interaction n P.M ι) (c : ResidualBases gf)
    [IsEmpty c.gaugeData.Res] (F : List (c.gaugeData.variables ι).Point → StateRing) :
    SolvesModifiedQME V c F ↔
      ∀ l, boundaryOperator V c.gaugeData P.boundaryOrientation F l = 0 := by
  refine forall_congr' fun l => ?_
  simp [boundaryOperator, residualLaplacian]

/-- Without boundary the equation on functionals of the residual fields is `Δ F = 0`, whatever
the interaction is. -/
theorem solvesModifiedQME_iff_of_isEmpty_boundary (V : Interaction n P.M ι) (c : ResidualBases gf)
    [IsEmpty P.N] (F : List (c.gaugeData.variables ι).Point → StateRing)
    (hF : ∀ l, (∃ x ∈ l, ∃ b, CompositeIndex.block? x.1 = some b) → F l = 0) :
    SolvesModifiedQME V c F ↔ ∀ l, residualLaplacian c.gaugeData F l = 0 := by
  have hdR : ∀ l pre, boundaryDeRhamAux c.gaugeData F pre l = 0 := by
    intro l
    induction l with
    | nil => exact fun pre => rfl
    | cons x l ih =>
      intro pre
      rw [boundaryDeRhamAux, ih, add_zero]
      rcases x with ⟨i | ⟨inA, I, q⟩, a⟩
      · simp [boundaryDifferential]
      · rw [boundaryDifferential, List.map_singleton, List.sum_singleton,
          hF _ ⟨_, List.mem_append_right _ List.mem_cons_self, _, rfl⟩, mul_zero]
  have hpert : perturbativeBoundaryOperator V c.gaugeData P.boundaryOrientation F = 0 := by
    have hval : ∀ (inA : Bool) (J : List ι) (q : ℕ)
        (σ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) rest,
        _root_.BVBFV.collapsedValue c.gaugeData P.boundaryOrientation inA J q σ F rest = 0 := by
      intro inA J q σ rest
      have h0 : Manifold.integral (𝓡 n) P.boundaryOrientation σ = 0 := by
        unfold Manifold.integral
        split_ifs
        exacts [finsum_of_isEmpty _, rfl]
      rw [_root_.BVBFV.collapsedValue]
      split_ifs
      · exact hF _ ⟨_, List.mem_cons_self, _, rfl⟩
      · rfl
      · exact finsum_of_isEmpty _
      · simp [h0, constantCoefficient, hbarMonomial]
    funext l
    ext K
    simp [perturbativeBoundaryOperator, collapseTerm, hval]
  have hu : constantCoefficient (1 : ℂ) 2 ≠ 0 := fun h => by
    have h2 := congrArg (PowerSeries.coeff 0) h
    simp [constantCoefficient, hbarMonomial] at h2
    exact (LaurentPolynomial.isUnit_T (R := ℂ) 2).ne_zero h2
  rw [SolvesModifiedQME]
  refine forall_congr' fun l => ?_
  simp [boundaryDeRhamOperator, hdR, hpert, hu]

/-! ### The operator -/

/-- **The boundary operator does not involve the residual fields**: on a functional of residual and
boundary fields `Ω` is `Ω ⊗ 1` for the boundary operator of the boundary fields alone. -/
theorem boundaryOperator_eq_extendToResidual (hn : n ≠ 0) (V : Interaction n P.M ι)
    (c : ResidualBases gf) {F : List (c.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (c.gaugeData.variables ι) StateRing) :
    boundaryOperator V c.gaugeData P.boundaryOrientation F =
      extendToResidual c.gaugeData gf.propagator
        (boundaryOperator V (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation) F :=
  funext (boundaryOperator_eq_extend (G := c.gaugeData) P.isClopen_aPart V P.boundaryOrientation hn
    hF)

/-- **`(ħ² Δ + Ω)² = 0` without anomalies**: every value of `ħ² Δ + Ω` is a solution. -/
theorem solvesModifiedQME_masterOperator [DecidableEq ι] (hn : n ≠ 0) {V : Interaction n P.M ι}
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (c : ResidualBases gf)
    (hhidden : HiddenFacesVanish V c.gaugeData)
    {F : List (c.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (c.gaugeData.variables ι) StateRing)
    (hF' : IsWordSymmetric c.gaugeData F) :
    SolvesModifiedQME V c (masterOperator V c.gaugeData P.boundaryOrientation F) :=
  congrFun (RegularPrimitive.master_master_eq_zero (FieldTheoryResults.BVBFV.ResidualSpace.ofBases c) hn hcme
    hV hhidden ⟨hF, hF'⟩)

/-- Multiples of solutions are solutions. -/
theorem SolvesModifiedQME.smul {V : Interaction n P.M ι} {c : ResidualBases gf}
    {F : List (c.gaugeData.variables ι).Point → StateRing} (z : StateRing)
    (h : SolvesModifiedQME V c F) : SolvesModifiedQME V c (z • F) := by
  refine (solvesModifiedQME_iff V c _).2 ((StateScaling.masterOperator_smul z F).trans ?_)
  rw [(solvesModifiedQME_iff V c F).1 h, smul_zero]

/-- **Solutions can be added.** -/
theorem SolvesModifiedQME.add (hn : n ≠ 0) {V : Interaction n P.M ι} {c : ResidualBases gf}
    {F F' : List (c.gaugeData.variables ι).Point → StateRing} (h : SolvesModifiedQME V c F)
    (h' : SolvesModifiedQME V c F') : SolvesModifiedQME V c (F + F') := by
  refine (solvesModifiedQME_iff V c _).2 ((StatementNotions.BVBFV.masterOperator_add
    (G := c.gaugeData) hn P.isClopen_aPart F F').trans ?_)
  rw [(solvesModifiedQME_iff V c F).1 h, (solvesModifiedQME_iff V c F').1 h', add_zero]

/-- The coordinates on the residual fields with another propagator for the same representatives. -/
def withPropagator (c : ResidualBases gf) {η : P.PairForm n}
    (hη : IsPropagator P gf.repA gf.repB η) :
    ResidualBases { gf with propagator := η, isPropagator := hη } where
  rank := c.rank
  basisA := c.basisA
  basisB := c.basisB
  duality := c.duality

/-- **A change of data takes solutions to solutions**: an operator on functionals of the boundary
fields that conjugates the boundary operator of one propagator into that of another. -/
theorem SolvesModifiedQME.change (hn : n ≠ 0) {V : Interaction n P.M ι} {c : ResidualBases gf}
    {η : P.PairForm n} (hη : IsPropagator P gf.repA gf.repB η)
    {u : (List ((c.gaugeData.boundaryData η).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData η).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation c.gaugeData η V P.boundaryOrientation u)
    {F : List (c.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (c.gaugeData.variables ι) StateRing)
    (hF' : IsWordSymmetric c.gaugeData F) {k : ℤ} (hd : HasDegree k F)
    (h : SolvesModifiedQME V c F) :
    SolvesModifiedQME V (withPropagator c hη) (extendToResidual c.gaugeData η u F) :=
  congrFun (StatementNotions.BVBFV.masterOperator_extendToResidual_eq_zero (G := c.gaugeData) hu hn
    P.isClopen_aPart ⟨hF, hF'⟩ hd ((solvesModifiedQME_iff V c F).1 h))

/-! ### Examples -/

/-- The state of BF theory of a unimodular Lie algebra is a solution for every gauge fixing. -/
theorem solvesModifiedQME_bf [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (c : ResidualBases gf) (b : Module.Basis ι ℝ 𝔤)
    (htr : ∀ u : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 u) = 0) :
    SolvesModifiedQME (Interaction.bf n P.M b) c
      (feynmanState (Interaction.bf n P.M b) c.gaugeData P.orientation P.boundaryOrientation) :=
  (solvesModifiedQME_iff _ _ _).2 (boundaryFacesAreSmooth_and_satisfiesModifiedQME_bf c b htr).2

open Classical in
/-- Without monomials the constant one, which is not zero, is a solution. -/
theorem solvesModifiedQME_constant (c : ResidualBases gf) :
    SolvesModifiedQME (noInteraction (n := n) (M := P.M)) c (fun l => if l = [] then 1 else 0) ∧
      (fun l : List (c.gaugeData.variables Unit).Point => if l = [] then (1 : StateRing) else 0)
        ≠ 0 :=
  ⟨(solvesModifiedQME_iff _ _ _).2 (satisfiesModifiedQME_constant _ _),
    fun h => one_ne_zero ((if_pos rfl).symm.trans (congrFun h []))⟩

open FeynmanDataSanity IntervalModel

/-- **The Laplacian cancels `Ω₀`**: without interaction the functional
`φ(𝔸) + i ħ⁻¹ ∑ r, (-1) ^ (n deg r) κ r z⁺ r z r φ(d𝔸)`, for a linear functional `φ` of one-forms,
is a solution exactly if the `κ r` add up to one or `φ` vanishes on exact forms. -/
theorem solvesModifiedQME_linear_iff (V : Interaction n P.M Unit) [IsEmpty V.Monomial]
    (c : ResidualBases gf) (φ : sideForms n P.N P.aPart 1 →ₗ[ℝ] ℝ) (κ : c.gaugeData.Res → ℝ) :
    SolvesModifiedQME V c (LinearFunctional.mixed c φ κ) ↔
      ∑ r, κ r = 1 ∨ ∀ α, φ (LinearFunctional.derivative α) = 0 := by
  refine (forall_congr' fun l => ?_).trans ((LinearFunctional.exact_eq_zero_iff φ
    ((-1) ^ (n + 1) * Complex.I * ((∑ r, κ r : ℝ) - 1)) 1).trans (or_congr_left ?_))
  · rw [LinearFunctional.residualLaplacian_mixed, LinearFunctional.boundaryDeRhamOperator_mixed,
      BoundaryOperatorSanity.perturbative_of_isEmpty, add_zero,
      LinearFunctional.constantCoefficient_mul_exact]
    refine Eq.congr_left ((LinearFunctional.exact_add φ _ _ 1 l).trans ?_)
    congr 1
    ring
  · rw [mul_eq_zero, or_iff_right (mul_ne_zero (pow_ne_zero _ (by norm_num)) Complex.I_ne_zero),
      sub_eq_zero, Complex.ofReal_eq_one]

/-- On the disc some `φ(𝔸)` is no solution. -/
theorem exists_not_solvesModifiedQME_disc (V : Interaction 1 DiscModel.disc.M Unit)
    [IsEmpty V.Monomial] : ∃ (gf : GaugeFixing DiscModel.disc) (c : ResidualBases gf)
      (φ : sideForms 1 DiscModel.disc.N DiscModel.disc.aPart 1 →ₗ[ℝ] ℝ),
        ¬ SolvesModifiedQME V c (LinearFunctional.mixed c φ 0) := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := DiscModel.disc)
  obtain ⟨c⟩ := nonempty_residualBases gf
  obtain ⟨φ, α, h⟩ := LinearFunctional.exists_derivative_ne_zero
  exact ⟨gf, c, φ, fun H => ((solvesModifiedQME_linear_iff V c φ 0).1 H).elim
    (fun h' => zero_ne_one (Finset.sum_const_zero.symm.trans h')) fun h' => h (h' α)⟩

/-- **The Laplacian cancels `Ω_pert`**: on the interval with the source `A` the functional
`𝔹(0) - i s λ ħ⁻¹ z⁺ z`, where `λ` counts vertices, is a solution exactly for `s = 1`. -/
theorem solvesModifiedQME_source_iff (s : ℝ) :
    SolvesModifiedQME SourceFunctional.source SourceFunctional.intervalBases
      (SourceFunctional.sourceFunctional s) ↔ s = 1 := by
  refine (forall_congr' fun l => ?_).trans
    ((SourceFunctional.vertexConstant_eq_zero_iff (Complex.I * (s - 1)) 1).trans ?_)
  · rw [SourceFunctional.residualLaplacian_sourceFunctional,
      SourceFunctional.boundaryDeRhamOperator_sourceFunctional,
      SourceFunctional.perturbativeBoundaryOperator_sourceFunctional, Pi.zero_apply, zero_add,
      SourceFunctional.constantCoefficient_mul_vertexConstant]
    refine Eq.congr_left ((SourceFunctional.vertexConstant_add _ _ 1 l).trans ?_)
    congr 1
    ring
  · rw [mul_eq_zero, or_iff_right Complex.I_ne_zero, sub_eq_zero, Complex.ofReal_eq_one]

end

end QuantisationTheory.BVBFV.MasterEquationSanity
