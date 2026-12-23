import Canon.RepresentationTheory.Smooth.ShalikaGerm.NiceFunction
import Canon.RepresentationTheory.Smooth.Distribution.TdSpace
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section

open MeasureTheory Topology Filter Polynomial Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace NiceFunctionSanity

instance isHaarMeasure_dirac_one {H : Type*} [Group H] [Subsingleton H] [TopologicalSpace H]
    [MeasurableSpace H] : (Measure.dirac (1 : H)).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  map_mul_left_eq_self g := by
    rw [Subsingleton.elim g 1]; simp only [one_mul]; exact Measure.map_id'
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    rw [Subsingleton.elim x 1] at hx
    rw [Measure.dirac_apply_of_mem hx]; exact one_ne_zero

/-- Integration against a Dirac mass on a subsingleton. -/
theorem integral_dirac_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α] (a : α)
    (φ : α → ℂ) : ∫ x, φ x ∂(Measure.dirac a) = φ a := by
  rw [show φ = fun _ => φ a from funext fun x => by rw [Subsingleton.elim x a], integral_const]
  simp

/-- Quotient Haar data on the trivial group, `dg = ab·δ`, `dt = a·δ`, `dḡ = b·δ`. -/
def scaledHaar (S : Subgroup Unit) (a b : ENNReal) (ha : a ≠ 0) (ha' : a ≠ ⊤) (hb : b ≠ 0)
    (hb' : b ≠ ⊤) : QuotientHaarData Unit S where
  dh := (a * b) • Measure.dirac 1
  isHaarMeasure_dh := .smul _ (mul_ne_zero ha hb) (ENNReal.mul_ne_top ha' hb')
  dt := a • Measure.dirac 1
  isHaarMeasure_dt := .smul _ ha ha'
  quot := b • Measure.dirac (Quotient.mk _ 1)
  weil φ _ _ := by
    simp only [integral_smul_measure, integral_dirac_of_subsingleton, mul_smul]
    exact smul_comm _ _ _

/-- `dg = dt = 2δ`, so `dḡ = δ`. -/
abbrev haarEq (S : Subgroup Unit) : QuotientHaarData Unit S :=
  scaledHaar S 2 1 (by simp) (by simp) (by simp) (by simp)

/-- `dg = 2δ`, `dt = δ`, so `dḡ = 2δ`. -/
abbrev haarTwo (S : Subgroup Unit) : QuotientHaarData Unit S :=
  scaledHaar S 1 2 (by simp) (by simp) (by simp) (by simp)

/-- Over `Unit`, `O_X(f) = b · f(X)`. -/
theorem orbitalIntegral_scaledHaar {V : Type*} {S : Subgroup Unit} {a b : ENNReal} {ha ha' hb hb'}
    (X : V) (f : V → ℂ) :
    (scaledHaar S a b ha ha' hb hb').orbitalIntegral X f = (b.toReal : ℂ) * f X := by
  show ∫ q, f (q.out⁻¹ • X) ∂(b • Measure.dirac _) = _
  rw [integral_smul_measure, integral_dirac_of_subsingleton, Complex.real_smul]
  rfl

/-- Over `Unit`, the orbital integrals converge. -/
theorem integrable_scaledHaar {V : Type*} [TopologicalSpace V] (X : V) {S : Subgroup Unit}
    {a b : ENNReal} {ha ha' hb hb'} : ∀ f ∈ smoothCompactSupport V,
      Integrable (fun q => f (q.out⁻¹ • X)) (scaledHaar S a b ha ha' hb hb').quot := by
  intro f _
  have : IsFiniteMeasure (scaledHaar S a b ha ha' hb hb').quot :=
    ⟨show (b • Measure.dirac (Quotient.mk (QuotientGroup.rightRel S) 1)) Set.univ < ⊤ by
      rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact hb'.lt_top⟩
  exact integrable_const (f X)

/-- `ℚ₂`. -/
abbrev Q2 := ℚ_[2]

instance : Infinite Q2 := Infinite.of_injective Nat.cast Nat.cast_injective

instance : MeasurableSpace Q2 := borel Q2

instance : BorelSpace Q2 := ⟨rfl⟩

theorem ad_Q2 (x : Q2) : LieAlgebra.ad Q2 Q2 x = 0 :=
  LinearMap.ext fun y => by
    rw [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, mul_comm, sub_self]; rfl

theorem charpoly_ad_Q2 (x : Q2) : (LieAlgebra.ad Q2 Q2 x).charpoly = X := by
  rw [ad_Q2, LinearMap.charpoly_zero, Module.finrank_self, pow_one]

theorem rank_Q2 : LieAlgebra.rank Q2 Q2 = 1 := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular Q2 Q2
  rw [LieAlgebra.isRegular_def, charpoly_ad_Q2] at hx
  by_contra h
  exact hx (coeff_X_of_ne_one h)

theorem isRegular_Q2 (x : Q2) : LieAlgebra.IsRegular Q2 x := by
  rw [LieAlgebra.isRegular_def, charpoly_ad_Q2, rank_Q2, coeff_X_one]
  exact one_ne_zero

theorem regularSet_Q2 : {X : Q2 | LieAlgebra.IsRegular Q2 X} = Set.univ :=
  Set.eq_univ_of_forall isRegular_Q2

/-- The indicator of `ℤ₂ = closedBall 0 1`. -/
def ballInd : Q2 → ℂ := (Metric.closedBall (0 : Q2) 1).indicator fun _ => 1

theorem ballInd_mem : ballInd ∈ smoothCompactSupport Q2 :=
  ⟨(LocallyConstant.indicator (LocallyConstant.const Q2 (1 : ℂ))
      (IsUltrametricDist.isClopen_closedBall 0 one_ne_zero)).isLocallyConstant,
    HasCompactSupport.intro (isCompact_closedBall (0 : Q2) 1) fun _ hx =>
      Set.indicator_of_notMem hx _⟩

theorem ballInd_zero : ballInd 0 = 1 :=
  Set.indicator_of_mem (Metric.mem_closedBall_self zero_le_one) _

theorem norm_two_inv : ‖(2 : Q2)⁻¹‖ = 2 := by
  have h := Padic.norm_p (p := 2)
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
  rw [norm_inv, h, inv_inv]

/-- `ρ(X) = X · id` on `ℚ₂`. -/
def rhoQ2 : Q2 →ₗ⁅Q2⁆ Module.End Q2 Q2 := (Algebra.lmul Q2 Q2).toLieHom

/-- The identity chart on `(-1, 1) ⊆ ℝ`. -/
abbrev chartI : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.ofSet (Set.Ioo (-1) 1) isOpen_Ioo

/-- The tori `𝒯 = {G}` of the trivial group, with `dḡ = δ`. -/
abbrev tori : Set (Subgroup Unit) := {⊤}

/-- Their Haar data. -/
abbrev toriHaar : ∀ T : tori, QuotientHaarData Unit (T : Subgroup Unit) := fun _ => haarEq _

/-- Over the trivial group, `O_X(f) = f(X)` on `𝔤_rs`. -/
theorem rsOrbitalIntegral_unit (X : Q2) (f : Q2 → ℂ) :
    MulAction.regularSemisimpleOrbitalIntegral tori toriHaar X f = f X := by
  rw [MulAction.regularSemisimpleOrbitalIntegral,
    dif_pos ⟨⟨⊤, rfl⟩, 1, (Subgroup.eq_top_iff' _).2 fun _ => MulAction.mem_stabilizer_iff.2 rfl⟩,
    orbitalIntegral_scaledHaar, ENNReal.toReal_one, Complex.ofReal_one, one_mul]
  rfl

/-- Germs at `0` of functions on `(𝔤𝔩₁)_rs = ℚ₂`. -/
local notation "GermQ2" =>
  Filter.Germ (𝓝[Set.ofPred fun X : Q2 => LieAlgebra.IsRegular Q2 X] (0 : Q2)) ℂ

/-- The nilpotent orbit `{0}` of `𝔤𝔩₁`. -/
abbrev zeroOrbit : Unit → Q2 := fun _ => 0

/-- Haar data for `μ_0`, with `dḡ = 2δ`, so `μ_0(f) = 2 f(0)`. -/
abbrev zeroHaar : ∀ i, QuotientHaarData Unit (MulAction.stabilizer Unit (zeroOrbit i)) :=
  fun _ => haarTwo _

/-- The constant `1` is a nice invariant function on `𝔤𝔩₁(ℚ₂)` under `ℚ₂ˣ`, for Haar
measure. -/
theorem isNiceInvariantFunction_one :
    LieAlgebra.IsNiceInvariantFunction Q2 Q2ˣ (Measure.addHaar : Measure Q2) fun _ => 1 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => Eventually.of_forall fun _ => rfl, by
    rw [regularSet_Q2, Set.indicator_univ]; exact locallyIntegrable_const 1⟩

/-- Non-instance (invariance): `1_{ℤ₂}` is locally constant and integrable, but not invariant
under `ℚ₂ˣ` acting by multiplication: `1_{ℤ₂}(2⁻¹ · 1) = 0 ≠ 1 = 1_{ℤ₂}(1)`. -/
theorem not_isNiceInvariantFunction_ballInd :
    ¬ LieAlgebra.IsNiceInvariantFunction Q2 Q2ˣ (Measure.addHaar : Measure Q2) ballInd := by
  intro h
  have h1 := h.1 (Units.mk0 (2 : Q2)⁻¹ (inv_ne_zero two_ne_zero)) 1 (isRegular_Q2 1)
    (isRegular_Q2 _)
  rw [Units.smul_def, Units.val_mk0, smul_eq_mul, mul_one] at h1
  have hout : (2 : Q2)⁻¹ ∉ Metric.closedBall (0 : Q2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_two_inv]; norm_num
  have hin : (1 : Q2) ∈ Metric.closedBall (0 : Q2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_one]
  simp only [ballInd, Set.indicator_of_notMem hout, Set.indicator_of_mem hin] at h1
  exact zero_ne_one h1

/-- Non-instance (local constancy on `𝔤_rs`): `1_{0}` is invariant and integrable, but not
locally constant at the regular element `0` of `𝔤𝔩₁(ℚ₂)`. -/
theorem not_isNiceInvariantFunction_indicator_zero :
    ¬ LieAlgebra.IsNiceInvariantFunction Q2 Unit (Measure.addHaar : Measure Q2)
      (({0} : Set Q2).indicator fun _ => 1) := by
  intro h
  have h0 := h.2.1 0 (isRegular_Q2 0)
  rw [regularSet_Q2, nhdsWithin_univ] at h0
  obtain ⟨Y, hY, hY0⟩ :=
    ((h0.filter_mono (nhdsWithin_le_nhds (s := {(0 : Q2)}ᶜ))).and self_mem_nhdsWithin).exists
  rw [Set.indicator_of_mem (Set.mem_singleton (0 : Q2)), Set.indicator_of_notMem hY0] at hY
  exact zero_ne_one hY

/-- Non-instance (local integrability): the constant `1` is invariant and locally constant, but
not locally integrable for the infinite point mass `∞ · δ_0`. -/
theorem not_isNiceInvariantFunction_one_infiniteMass :
    ¬ LieAlgebra.IsNiceInvariantFunction Q2 Unit ((⊤ : ENNReal) • Measure.dirac (0 : Q2))
      fun _ => 1 := by
  intro h
  obtain ⟨s, hs, hint⟩ := h.2.2 0
  rw [regularSet_Q2, Set.indicator_univ] at hint
  rcases (integrableOn_const_iff (C := (1 : ℂ)) (by simp)).1 hint with h1 | h1
  · simp at h1
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_of_mem_nhds hs), smul_eq_mul,
      mul_one] at h1
    exact lt_irrefl _ h1

/-- Characterisation 3: niceness reads only `F|𝔤_rs`. If `F = F'` on `𝔤_rs`, then `F` is nice
iff `F'` is, for any action of `G` on `𝔤` (no hypothesis that it preserves `𝔤_rs`). -/
theorem isNiceInvariantFunction_congr {K : Type*} [Field K] {𝔤 : Type*} [LieRing 𝔤]
    [LieAlgebra K 𝔤] [Module.Finite K 𝔤] [TopologicalSpace 𝔤] {G : Type*} [Group G]
    [MulAction G 𝔤] [MeasurableSpace 𝔤] (dX : Measure 𝔤) {F F' : 𝔤 → ℂ}
    (h : ∀ X, LieAlgebra.IsRegular K X → F X = F' X) :
    LieAlgebra.IsNiceInvariantFunction K G dX F ↔ LieAlgebra.IsNiceInvariantFunction K G dX F' := by
  suffices key : ∀ {F F' : 𝔤 → ℂ}, (∀ X, LieAlgebra.IsRegular K X → F X = F' X) →
      LieAlgebra.IsNiceInvariantFunction K G dX F →
        LieAlgebra.IsNiceInvariantFunction K G dX F' from
    ⟨key h, key fun X hX => (h X hX).symm⟩
  intro F F' h ⟨h1, h2, h3⟩
  refine ⟨fun g X hX hgX => ?_, fun X hX => ?_, ?_⟩
  · rw [← h _ hgX, ← h X hX]
    exact h1 g X hX hgX
  · filter_upwards [h2 X hX, self_mem_nhdsWithin] with Y hY hYr
    rw [← h Y hYr, ← h X hX]
    exact hY
  · rwa [← Set.indicator_congr (s := {X : 𝔤 | LieAlgebra.IsRegular K X}) fun X hX => h X hX]

/-- Test: for `X = 0`, `G_X = G` and the orbit is a point; with the same measure
on `G_X` and `G` (`dg = dt = 2δ`), `O_0 = δ_0`, i.e. `O_0(f) = f(0)`. -/
theorem orbitalDistribution_zero_eq_dirac :
    QuotientHaarData.orbitalDistribution (0 : Q2) (haarEq _) (integrable_scaledHaar 0) =
      TdDistribution.dirac 0 := by
  refine LinearMap.ext fun f => ?_
  show QuotientHaarData.orbitalIntegral _ (0 : Q2) (f : Q2 → ℂ) = _
  rw [orbitalIntegral_scaledHaar, ENNReal.toReal_one, Complex.ofReal_one, one_mul]
  rfl

/-- `O_X` integrates against `dḡ = dg/dt`: with `dg = 2δ` and `dt = δ` on `G = G_0 = Unit`, the
point orbit has mass `2` and `O_0 = 2 δ_0`. -/
theorem orbitalDistribution_zero_eq_two_dirac :
    QuotientHaarData.orbitalDistribution (0 : Q2) (haarTwo _) (integrable_scaledHaar 0) =
      (2 : ℂ) • TdDistribution.dirac 0 := by
  refine LinearMap.ext fun f => ?_
  show QuotientHaarData.orbitalIntegral _ (0 : Q2) (f : Q2 → ℂ) = _
  rw [orbitalIntegral_scaledHaar, LinearMap.smul_apply, smul_eq_mul, ENNReal.toReal_ofNat,
    Complex.ofReal_ofNat]
  rfl

/-- Independence of representatives: `O_X(f)` may be computed with any section `s` of
`G → G_X \ G` in place of `Quotient.out`. -/
theorem orbitalDistribution_eq_integral_section {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {V : Type*} [MulAction G V] [TopologicalSpace V] (X : V)
    (μ : QuotientHaarData G (MulAction.stabilizer G X))
    (hX : ∀ f ∈ smoothCompactSupport V, Integrable (fun q => f (q.out⁻¹ • X)) μ.quot)
    (s : Quotient (QuotientGroup.rightRel (MulAction.stabilizer G X)) → G)
    (hs : ∀ q, Quotient.mk _ (s q) = q) (f : smoothCompactSupport V) :
    QuotientHaarData.orbitalDistribution X μ hX f = ∫ q, (f : V → ℂ) ((s q)⁻¹ • X) ∂μ.quot := by
  show ∫ q, (f : V → ℂ) (q.out⁻¹ • X) ∂μ.quot = _
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have h : s q * q.out⁻¹ ∈ MulAction.stabilizer G X :=
    QuotientGroup.rightRel_apply.1 (Quotient.exact ((Quotient.out_eq q).trans (hs q).symm))
  rw [MulAction.mem_stabilizer_iff, mul_smul] at h
  show (f : V → ℂ) (q.out⁻¹ • X) = (f : V → ℂ) ((s q)⁻¹ • X)
  rw [eq_inv_smul_iff.2 h]

/-- The nilpotent orbital integral of the zero orbit of `𝔤𝔩₁(ℚ₂)` is the Dirac
distribution `μ_0 = δ_0` (for `dg = dt`). -/
theorem nilpotentOrbitalIntegral_zero_eq_dirac :
    LieAlgebra.nilpotentOrbitalIntegral rhoQ2 ⟨0, by rw [map_zero]; exact IsNilpotent.zero⟩
      (haarEq _) (integrable_scaledHaar 0) = TdDistribution.dirac 0 := by
  refine LinearMap.ext fun f => ?_
  show QuotientHaarData.orbitalIntegral _ (0 : Q2) (f : Q2 → ℂ) = _
  rw [orbitalIntegral_scaledHaar, ENNReal.toReal_one, Complex.ofReal_one, one_mul]
  rfl

/-- Agreement with `J(N)`: `μ_0` lies in the span of the nilpotent orbital integrals. -/
theorem nilpotentOrbitalIntegral_mem_nilpotentOrbitalDistributions :
    LieAlgebra.nilpotentOrbitalIntegral rhoQ2 ⟨0, by rw [map_zero]; exact IsNilpotent.zero⟩
      (haarEq _) (integrable_scaledHaar 0) ∈
      MulAction.nilpotentOrbitalDistributions Unit rhoQ2
        fun X => haarEq (MulAction.stabilizer Unit X) :=
  Submodule.subset_span ⟨0, by rw [map_zero]; exact IsNilpotent.zero, fun _ => rfl⟩

/-- On the chart's image, the transport is `F ∘ c⁻¹`: for `F(x) = x` and the identity
chart on `(-1, 1)`, its value at `1/2` is `1/2`. -/
theorem transport_chartI_half : chartI.transport (fun x : ℝ => (x : ℂ)) (1 / 2) = 1 / 2 := by
  rw [OpenPartialHomeomorph.transport,
    Set.indicator_of_mem (show (1 / 2 : ℝ) ∈ chartI.target from ⟨by norm_num, by norm_num⟩)]
  show ((1 / 2 : ℝ) : ℂ) = 1 / 2
  push_cast
  ring

/-- Agreement with `Set.indicator`: through the identity chart on `(-1, 1)`, the transport of `F`
is `F` extended by zero off `(-1, 1)`. -/
theorem transport_chartI_eq_indicator (F : ℝ → ℂ) :
    chartI.transport F = Set.indicator (Set.Ioo (-1) 1) F :=
  rfl

/-- Non-instance: off the chart's image the transport vanishes (`5 ∉ (-1, 1)`). -/
theorem transport_chartI_five : chartI.transport (fun x : ℝ => (x : ℂ)) 5 = 0 :=
  Set.indicator_of_notMem (show (5 : ℝ) ∉ Set.Ioo (-1) 1 by norm_num) _

theorem isProvisionalShalikaGerms_gl1_iff
    (γ : Unit → GermQ2) :
    LieAlgebra.IsProvisionalShalikaGerms Q2 Unit tori toriHaar zeroOrbit zeroHaar γ ↔
      γ = fun _ => ((fun _ => (2 : ℂ)⁻¹ : Q2 → ℂ) : GermQ2) := by
  have hμ : ∀ i f, (zeroHaar i).orbitalIntegral (zeroOrbit i) f = 2 * f 0 := fun i f => by
    rw [orbitalIntegral_scaledHaar, ENNReal.toReal_ofNat, Complex.ofReal_ofNat]
  have hloc : ∀ f ∈ smoothCompactSupport Q2,
      ((fun X => MulAction.regularSemisimpleOrbitalIntegral tori toriHaar X f : Q2 → ℂ) :
        GermQ2) =
        ((fun _ => f 0 : Q2 → ℂ) : GermQ2) := by
    intro f hf
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hf.1.isOpen_fiber (f 0)).mem_nhds rfl)]
      with X hX
    rw [rsOrbitalIntegral_unit]
    exact hX
  constructor
  · intro h
    have h1 := h _ ballInd_mem
    rw [hloc _ ballInd_mem, Fintype.sum_unique, hμ, ballInd_zero, mul_one] at h1
    funext u
    calc γ u = (2 : ℂ)⁻¹ • ((2 : ℂ) • γ default) := by
          rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = (2 : ℂ)⁻¹ • ((fun _ => 1 : Q2 → ℂ) : GermQ2) := by rw [h1]
      _ = _ := by
          rw [← Filter.Germ.coe_smul]
          congr 1
          funext X
          simp
  · rintro rfl f hf
    rw [hloc f hf, Fintype.sum_unique, hμ]
    show _ = (2 * f 0) • ((fun _ => (2 : ℂ)⁻¹ : Q2 → ℂ) : GermQ2)
    rw [← Filter.Germ.coe_smul]
    congr 1
    funext X
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem isProvisionalShalikaGerms_germ {K : Type*} [NormedField K] {𝔤 : Type*} [LieRing 𝔤]
    [LieAlgebra K 𝔤] [Module.Finite K 𝔤] [TopologicalSpace 𝔤] {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MulAction G 𝔤]
    {𝒯 : Set (Subgroup G)} {μ : ∀ T : 𝒯, QuotientHaarData G (T : Subgroup G)} {ι : Type*}
    [Fintype ι] {N : ι → 𝔤} {ν : ∀ i, QuotientHaarData G (MulAction.stabilizer G (N i))}
    (Γ : LieAlgebra.ShalikaGerms K G 𝒯 μ N ν) :
    LieAlgebra.IsProvisionalShalikaGerms K G 𝒯 μ N ν fun i =>
      (Γ.germ i : Filter.Germ (𝓝[{X : 𝔤 | LieAlgebra.IsRegular K X}] (0 : 𝔤)) ℂ) := by
  intro f hf
  have hsum : (∑ i, (ν i).orbitalIntegral (N i) f •
      ((Γ.germ i : 𝔤 → ℂ) : Filter.Germ (𝓝[{X : 𝔤 | LieAlgebra.IsRegular K X}] 0) ℂ)) =
      ((∑ i, (ν i).orbitalIntegral (N i) f • Γ.germ i : 𝔤 → ℂ) :
        Filter.Germ (𝓝[{X : 𝔤 | LieAlgebra.IsRegular K X}] 0) ℂ) := by
    simp only [← Filter.Germ.coe_smul]
    exact (map_sum (Filter.Germ.coeAddHom (𝓝[{X : 𝔤 | LieAlgebra.IsRegular K X}] (0 : 𝔤)) :
      (𝔤 → ℂ) →+ Filter.Germ _ ℂ) _ _).symm
  rw [hsum, Filter.Germ.coe_eq]
  refine eventually_nhdsWithin_iff.2 ((Γ.expansion f hf).mono fun X hX hreg => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact hX hreg

end NiceFunctionSanity
