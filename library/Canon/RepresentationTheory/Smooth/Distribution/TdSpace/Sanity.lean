import Canon.RepresentationTheory.Smooth.Distribution.TdSpace
import Mathlib.Analysis.Distribution.Support
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Separation.Profinite

open MeasureTheory
open scoped Topology

namespace TdSpaceSanity

/-- The delta function `δ_a ∈ C_c^∞(ℤ)`. -/
noncomputable def deltaInt (a : ℤ) : smoothCompactSupport ℤ :=
  ⟨Pi.single a 1, IsLocallyConstant.of_discrete _,
    HasCompactSupport.intro (isCompact_singleton (x := a)) fun x hx => by simp_all⟩

/-- The character `a ↦ (-1)^a` of `ℤ/2`. -/
noncomputable def psi2 : AddChar (ZMod 2) ℂ := AddChar.zmodChar 2 (ζ := (-1 : ℂ)) (by norm_num)

/-- The form `B(X, Y) = XY` on `ℤ/2`. -/
noncomputable def mul2 : LinearMap.BilinForm (ZMod 2) (ZMod 2) := LinearMap.mul (ZMod 2) (ZMod 2)

/-- The `FunLike` structure on `C_c^∞(X)` whose coercion is `Subtype.val`, under which
Mathlib's `Distribution.dsupport` applies to a distribution `T : C_c^∞(X) → ℂ`. Mathlib has no
such instance; it is made a local instance only in the section comparing the two supports. -/
@[reducible] def funLikeSmooth {X : Type*} [TopologicalSpace X] :
    FunLike (smoothCompactSupport X) X ℂ where
  coe f := f.1
  coe_injective := Subtype.val_injective

/-- The delta function `δ_a ∈ C_c^∞(ℤ/3)`. -/
noncomputable def single3 (a : ZMod 3) : smoothCompactSupport (ZMod 3) :=
  ⟨Pi.single a 1, IsLocallyConstant.of_discrete _,
    IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _)⟩

/-- The constant function `1 ∈ C_c^∞(ℤ/3)`. -/
noncomputable def one3 : smoothCompactSupport (ZMod 3) :=
  ⟨1, IsLocallyConstant.of_discrete _,
    IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _)⟩

/-- `ψ(1) = -1` for `ψ(a) = (-1)^a` on `ℤ/2`. -/
theorem psi2_one : psi2 1 = -1 := by
  show (-1 : ℂ) ^ (1 : ZMod 2).val = -1
  rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]

/-- A locally constant function has clopen support, so its closed support is its support. -/
theorem tsupport_eq_support {X : Type*} [TopologicalSpace X] (f : smoothCompactSupport X) :
    tsupport (f : X → ℂ) = Function.support (f : X → ℂ) := by
  refine IsClosed.closure_eq ?_
  have := f.2.1.isOpen_fiber 0
  refine isOpen_compl_iff.1 ?_
  convert this using 1
  ext x
  simp [Function.support]

/-- On a finite discrete space every function is a test function. -/
theorem mem_smoothCompactSupport_of_finite {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [Finite X] (f : X → ℂ) : f ∈ smoothCompactSupport X :=
  ⟨IsLocallyConstant.of_discrete f,
    IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport f) (Set.subset_univ _)⟩

/-- The hypothesis `hF` at `𝕜 = V = ℤ/3` (discrete), `ψ = ZMod.toCircle`, `B(X, Y) = XY`
and the counting measure: every `f̂` lies in `C_c^∞(ℤ/3)`. -/
theorem fourierIntegral_mem_smoothCompactSupport_zmod_three :
    ∀ f ∈ smoothCompactSupport (ZMod 3), VectorFourier.fourierIntegral ZMod.toCircle
      Measure.count (-LinearMap.mul (ZMod 3) (ZMod 3)) f ∈ smoothCompactSupport (ZMod 3) :=
  fun _ _ => mem_smoothCompactSupport_of_finite _

/-- The hypothesis `hF` for the zero measure: every `f̂` is `0`. -/
theorem fourierIntegral_zero_measure_mem {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [TopologicalSpace V] [MeasurableSpace V] (e : AddChar 𝕜 Circle)
    (B : LinearMap.BilinForm 𝕜 V) :
    ∀ f ∈ smoothCompactSupport V,
      VectorFourier.fourierIntegral e (0 : Measure V) (-B) f ∈ smoothCompactSupport V := by
  intro f _
  have : VectorFourier.fourierIntegral e (0 : Measure V) (-B) f = 0 := by
    ext w
    simp [VectorFourier.fourierIntegral]
  rw [this]
  exact Submodule.zero_mem _

/-- `D(∅) = 0`: on the empty space every distribution is zero (`C_c^∞(∅) = 0`). -/
theorem dual_smoothCompactSupport_empty (T : Module.Dual ℂ (smoothCompactSupport Empty)) :
    T = 0 := by
  refine LinearMap.ext fun f => ?_
  have : f = 0 := Subtype.ext (funext fun x => x.elim)
  simp [this]

/-- On an l.c.t.d. space, Mathlib's local integrability is the source's: `F f` is integrable for
every `f ∈ C_c^∞(X)`. -/
theorem locallyIntegrable_iff_integrable_mul_smooth {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (F : X → ℂ) :
    LocallyIntegrable F μ ↔
      ∀ f ∈ smoothCompactSupport X, Integrable (fun x => F x * f x) μ := by
  constructor
  · intro hF f hf
    exact hF.integrable_smul_right_of_hasCompactSupport hf.1.continuous hf.2
  · intro h x
    obtain ⟨s, hs, hxs, -⟩ := exists_compact_subset isOpen_univ (Set.mem_univ x)
    obtain ⟨V, hV : IsClopen V, hxV, hVs⟩ :=
      loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open hxs isOpen_interior
    have hVc : IsCompact V := hs.of_isClosed_subset hV.isClosed (hVs.trans interior_subset)
    have hmem : V.indicator (1 : X → ℂ) ∈ smoothCompactSupport X :=
      ⟨(LocallyConstant.charFn ℂ hV).isLocallyConstant,
        HasCompactSupport.intro hVc fun y hy => Set.indicator_of_notMem hy _⟩
    refine ⟨V, hV.isOpen.mem_nhds hxV, ?_⟩
    rw [← integrable_indicator_iff hV.isOpen.measurableSet]
    have heq : V.indicator F = fun y => F y * V.indicator (1 : X → ℂ) y := by
      ext y
      by_cases hy : y ∈ V <;> simp [hy]
    rw [heq]
    exact h _ hmem

/-- The zero distribution has empty support. -/
theorem support_zero_eq_empty {X : Type*} [TopologicalSpace X] :
    TdDistribution.support (0 : Module.Dual ℂ (smoothCompactSupport X)) = ∅ := by
  refine Set.subset_empty_iff.1 fun x hx => ?_
  obtain ⟨f, -, hf⟩ := hx Set.univ Filter.univ_mem
  exact hf (LinearMap.zero_apply f)

/-- The support of `δ_a` on `ℤ` is `{a}`. -/
theorem support_dirac_int (a : ℤ) : TdDistribution.support (TdDistribution.dirac a) = {a} := by
  ext y
  simp only [TdDistribution.support, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hy
    obtain ⟨f, hf, hf0⟩ := h {a}ᶜ (isOpen_compl_singleton.mem_nhds hy)
    have hfa : (f : ℤ → ℂ) a ≠ 0 := hf0
    exact hf hfa (Set.mem_singleton a)
  · intro hy U hU
    rw [hy] at hU
    refine ⟨deltaInt a, fun z hz => ?_, ?_⟩
    · by_cases hza : z = a
      · rw [hza]
        exact mem_of_mem_nhds hU
      · exact absurd (show (deltaInt a : ℤ → ℂ) z = 0 by simp [deltaInt, hza]) hz
    · show (deltaInt a : ℤ → ℂ) a ≠ 0
      simp [deltaInt]

/-- `δ_0 ∈ J({0})` on `ℤ`. -/
theorem dirac_zero_mem_supportedIn_int :
    TdDistribution.dirac (0 : ℤ) ∈ TdDistribution.supportedIn ({0} : Set ℤ) := by
  show TdDistribution.support (TdDistribution.dirac (0 : ℤ)) ⊆ {0}
  exact (support_dirac_int 0).subset

/-- `δ_1 ∉ J({0})` on `ℤ`. -/
theorem dirac_one_not_mem_supportedIn_int :
    TdDistribution.dirac (1 : ℤ) ∉ TdDistribution.supportedIn ({0} : Set ℤ) := by
  intro h
  have h' : TdDistribution.support (TdDistribution.dirac (1 : ℤ)) ⊆ {0} := h
  rw [support_dirac_int] at h'
  simpa using h' (Set.mem_singleton 1)

/-- Degenerate: `J(∅) = 0` on `ℤ`. A distribution with empty support kills every `δ_a`, and every
test function on `ℤ` is a finite combination of the `δ_a`. -/
theorem supportedIn_empty_int : TdDistribution.supportedIn (∅ : Set ℤ) = ⊥ := by
  refine eq_bot_iff.2 fun T hT => (Submodule.mem_bot ℂ).2 ?_
  have hT' : TdDistribution.support T ⊆ ∅ := hT
  have h : ∀ a, T (deltaInt a) = 0 := by
    intro a
    have ha : a ∉ TdDistribution.support T := fun ha => hT' ha
    simp only [TdDistribution.support, Set.mem_ofPred_eq] at ha
    push Not at ha
    obtain ⟨U, hU, hTU⟩ := ha
    refine hTU _ fun y hy => ?_
    have : y = a := by by_contra hya; simp [deltaInt, hya] at hy
    exact this ▸ mem_of_mem_nhds hU
  refine LinearMap.ext fun f => ?_
  set s := (f.2.2.isCompact.finite_of_discrete).toFinset
  have hf : f = ∑ a ∈ s, (f : ℤ → ℂ) a • deltaInt a := by
    refine Subtype.ext (funext fun x => ?_)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      deltaInt, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hx
    · rfl
    · exact image_eq_zero_of_notMem_tsupport fun h => hx (by simpa [s] using h)
  rw [hf, map_sum]
  simp [h]

/-- `δ_a(δ_a) = 1`: the Dirac distribution evaluates the delta function at its own point. -/
theorem dirac_deltaInt_self (a : ℤ) : TdDistribution.dirac a (deltaInt a) = 1 := by
  show (deltaInt a : ℤ → ℂ) a = 1
  simp [deltaInt]

/-- `δ_a(δ_b) = 0` for `a ≠ b`. -/
theorem dirac_deltaInt_ne {a b : ℤ} (h : a ≠ b) : TdDistribution.dirac a (deltaInt b) = 0 := by
  show (deltaInt b : ℤ → ℂ) a = 0
  simp [deltaInt, h]

section Dsupport

attribute [local instance] funLikeSmooth

/-- Agreement with Mathlib: the support of `T` is Mathlib's `Distribution.dsupport` of `T`, the
intersection of the closed sets on whose complement `T` vanishes, on every topological space `X`
(test functions are locally constant, so `tsupport f = supp f`). -/
theorem support_eq_dsupport {X : Type*} [TopologicalSpace X]
    (T : Module.Dual ℂ (smoothCompactSupport X)) :
    TdDistribution.support T = Distribution.dsupport (T : smoothCompactSupport X → ℂ) := by
  ext x
  rw [← not_iff_not, Distribution.notMem_dsupport_iff_eventually,
    Filter.eventually_smallSets' fun s t hst h => h.mono hst]
  simp only [TdDistribution.support, Set.mem_ofPred_eq, not_forall, not_exists, not_and,
    not_not, exists_prop, Distribution.IsVanishingOn]
  refine exists_congr fun U => and_congr_right fun _ => forall_congr' fun f => ?_
  rw [show tsupport ⇑f = Function.support (f : X → ℂ) from tsupport_eq_support f]
  exact Iff.rfl

end Dsupport

/-- For `ψ(a) = (-1)^a` and `B(X, Y) = XY` on `ℤ/2`, `(ℤ/2)^⊥ = 0`. -/
theorem pontryaginDualLattice_top : mul2.pontryaginDualLattice psi2 ⊤ = ⊥ := by
  refine AddSubgroup.eq_bot_iff_forall _ |>.2 fun Y hY => ?_
  have h : psi2 (mul2 1 Y) = 1 := hY 1 (AddSubgroup.mem_top 1)
  rcases (show ∀ Z : ZMod 2, Z = 0 ∨ Z = 1 by decide) Y with rfl | rfl
  · rfl
  · norm_num [mul2, LinearMap.mul_apply', psi2_one] at h

/-- `0^⊥ = ℤ/2` for the same `ψ` and `B`. -/
theorem pontryaginDualLattice_bot : mul2.pontryaginDualLattice psi2 ⊥ = ⊤ := by
  refine AddSubgroup.eq_top_iff' _ |>.2 fun Y X hX => ?_
  rw [(AddSubgroup.mem_bot).1 hX]
  simp

section Fourier

variable {𝕜 V : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  (e : AddChar 𝕜 Circle) (μ : Measure V) [IsFiniteMeasureOnCompacts μ]
  (B : LinearMap.BilinForm 𝕜 V) (he : Continuous e) (hB : Continuous fun p : V × V => B p.1 p.2)
  (hF : ∀ f ∈ smoothCompactSupport V,
    VectorFourier.fourierIntegral e μ (-B) f ∈ smoothCompactSupport V)

/-- The sign convention: `f̂(Y) = ∫ ψ(B(X, Y)) f(X) dX`, with `+B` in the character. -/
theorem testFunctionFourier_apply (f : smoothCompactSupport V) (Y : V) :
    (TdDistribution.testFunctionFourier e μ B he hB hF f : V → ℂ) Y =
      ∫ x, (e (B x Y) : ℂ) * (f : V → ℂ) x ∂μ := by
  show VectorFourier.fourierIntegral e μ (-B) (f : V → ℂ) Y = _
  simp only [VectorFourier.fourierIntegral, LinearMap.neg_apply, neg_neg, Circle.smul_def,
    smul_eq_mul]

/-- `f̂(0) = ∫ f`. -/
theorem testFunctionFourier_apply_zero (f : smoothCompactSupport V) :
    (TdDistribution.testFunctionFourier e μ B he hB hF f : V → ℂ) 0 =
      ∫ x, (f : V → ℂ) x ∂μ := by
  rw [testFunctionFourier_apply]
  simp

/-- `δ̂_a(f) = f̂(a) = ∫ ψ(B(X, a)) f(X) dX`. -/
theorem fourierTransform_dirac (a : V) (f : smoothCompactSupport V) :
    TdDistribution.fourierTransform e μ B he hB hF (TdDistribution.dirac a) f =
      ∫ x, (e (B x a) : ℂ) * (f : V → ℂ) x ∂μ := by
  show VectorFourier.fourierIntegral e μ (-B) (f : V → ℂ) a = _
  simp only [VectorFourier.fourierIntegral, LinearMap.neg_apply, neg_neg, Circle.smul_def,
    smul_eq_mul]

/-- `Ô_0 = 1`: the Fourier transform of `μ_0 = δ_0` is the distribution
`f ↦ ∫ f` of the constant function `1`. -/
theorem fourierTransform_dirac_zero (f : smoothCompactSupport V) :
    TdDistribution.fourierTransform e μ B he hB hF (TdDistribution.dirac 0) f =
      ∫ x, (f : V → ℂ) x ∂μ := by
  rw [fourierTransform_dirac]
  simp

/-- Degenerate case `μ = 0`, where `hF` holds (`fourierIntegral_zero_measure_mem`): `f̂ = 0` for
every test function `f`. -/
theorem testFunctionFourier_zero_measure :
    TdDistribution.testFunctionFourier e (0 : Measure V) B he hB
      (fourierIntegral_zero_measure_mem e B) = 0 := by
  ext f w
  show VectorFourier.fourierIntegral e (0 : Measure V) (-B) (f : V → ℂ) w = 0
  simp [VectorFourier.fourierIntegral]

end Fourier

/-- Concrete non-degenerate instance: on `𝕜 = V = ℤ/3` (discrete) with `ψ = ZMod.toCircle`,
`B(X, Y) = XY` and the counting measure, `hF` holds
(`fourierIntegral_mem_smoothCompactSupport_zmod_three`), and the transform of the delta function
at `1` is `δ̂_1(Y) = ψ(Y)`, so `δ̂_1(1) = ψ(1)`, a primitive cube root of unity. -/
theorem testFunctionFourier_zmod_three_single_one :
    (TdDistribution.testFunctionFourier ZMod.toCircle Measure.count
        (LinearMap.mul (ZMod 3) (ZMod 3)) continuous_of_discreteTopology
        continuous_of_discreteTopology fourierIntegral_mem_smoothCompactSupport_zmod_three
        (single3 1) : ZMod 3 → ℂ) 1 = (ZMod.toCircle (1 : ZMod 3) : ℂ) := by
  show VectorFourier.fourierIntegral _ _ _ (Pi.single (1 : ZMod 3) (1 : ℂ)) 1 = _
  rw [VectorFourier.fourierIntegral, integral_count,
    Finset.sum_eq_single (1 : ZMod 3) (fun b _ hb => by
      rw [Pi.single_eq_of_ne hb, smul_zero]) (by simp),
    Pi.single_eq_same]
  simp only [LinearMap.neg_apply, neg_neg, LinearMap.mul_apply', Circle.smul_def,
    smul_eq_mul, mul_one]

/-- `Ô_0 = 1` at the same concrete data: `δ̂_0` applied to the constant function `1`
is `∫ 1 = 3`, the number of points of `ℤ/3`. -/
theorem fourierTransform_zmod_three_dirac_zero_one :
    TdDistribution.fourierTransform ZMod.toCircle Measure.count
        (LinearMap.mul (ZMod 3) (ZMod 3)) continuous_of_discreteTopology
        continuous_of_discreteTopology fourierIntegral_mem_smoothCompactSupport_zmod_three
        (TdDistribution.dirac 0) one3 = 3 := by
  show VectorFourier.fourierIntegral _ _ _ (1 : ZMod 3 → ℂ) 0 = _
  rw [VectorFourier.fourierIntegral, integral_count]
  simp

end TdSpaceSanity
