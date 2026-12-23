import Canon.RepresentationTheory.Smooth.InvariantDistribution
import Mathlib.Topology.Instances.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Distribution.Support

noncomputable section

open MeasureTheory Topology Pointwise Filter

namespace InvariantDistributionSanity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On a finite discrete space every function is in `C_c^∞`. -/
def toSmooth {X : Type*} [TopologicalSpace X] [DiscreteTopology X] [Finite X] (f : X → ℂ) :
    smoothCompactSupport X :=
  ⟨f, IsLocallyConstant.of_discrete f, HasCompactSupport.of_compactSpace f⟩

/-- The Dirac distribution `δ_x : f ↦ f(x)`. -/
def delta {X : Type*} [TopologicalSpace X] (x : X) : Module.Dual ℂ (smoothCompactSupport X) :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : X => ℂ) x).comp (smoothCompactSupport X).subtype

/-- `δ_0 + δ_1 : f ↦ f(0) + f(1)` on `𝔽₂`. -/
def deltaSum : Module.Dual ℂ (smoothCompactSupport (ZMod 2)) := delta 0 + delta 1

/-- The elements of `𝔽₂`. -/
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- On a discrete space `supp δ_x ⊆ {x}`. -/
theorem support_delta_subset {X : Type*} [TopologicalSpace X] [DiscreteTopology X] (x : X) :
    SmoothCompactSupport.support (delta x) ⊆ {x} := by
  intro y hy
  by_contra hne
  apply hy
  refine ⟨{y}, (isOpen_discrete _).mem_nhds (Set.mem_singleton y), fun f hf => ?_⟩
  show (f : X → ℂ) x = 0
  by_contra hfx
  exact hne (hf hfx).symm

/-- On a finite discrete space `x ∈ supp δ_x`. -/
theorem mem_support_delta {X : Type*} [TopologicalSpace X] [DiscreteTopology X] [Finite X]
    [DecidableEq X] (x : X) : x ∈ SmoothCompactSupport.support (delta x) := by
  rintro ⟨U, hU, h⟩
  have key := h (toSmooth (Pi.single x 1)) fun y hy => by
    change (Pi.single x 1 : X → ℂ) y ≠ 0 at hy
    have hyx : y = x := by
      by_contra hne
      exact hy (Pi.single_eq_of_ne hne 1)
    exact hyx ▸ mem_of_mem_nhds hU
  change (Pi.single x 1 : X → ℂ) x = 0 at key
  simp at key

/-- A subtype of a subsingleton is a subsingleton. -/
theorem subsingleton_subtype {α : Type*} [Subsingleton α] (p : α → Prop) :
    Subsingleton (Subtype p) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

attribute [local instance] subsingleton_subtype

/-- On a trivial group, the Dirac mass at `1` is a Haar measure. -/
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

/-- Quotient Haar data on the trivial group `Unit`: Dirac masses. -/
def unitHaar (S : Subgroup Unit) : QuotientHaarData Unit S where
  dh := Measure.dirac 1
  isHaarMeasure_dh := inferInstance
  dt := Measure.dirac 1
  isHaarMeasure_dt := inferInstance
  quot := Measure.dirac (Quotient.mk _ 1)
  weil φ _ _ := by
    simp only [integral_dirac_of_subsingleton]

/-- Over the trivial group, `O_X(f) = f(X)`. -/
theorem orbitalIntegral_unitHaar {V : Type*} {S : Subgroup Unit} (X : V) (f : V → ℂ) :
    (unitHaar S).orbitalIntegral X f = f X := by
  show ∫ q, f (q.out⁻¹ • X) ∂(Measure.dirac _) = f X
  rw [integral_dirac_of_subsingleton]
  rfl

/-- The quotient Haar data at each `X ∈ 𝔽₂` for the trivial group. -/
abbrev unitData (X : ZMod 2) : QuotientHaarData Unit (MulAction.stabilizer Unit X) := unitHaar _

/-- `S₂ = Perm 𝔽₂` is discrete. -/
instance : TopologicalSpace (Equiv.Perm (ZMod 2)) := ⊥

instance : DiscreteTopology (Equiv.Perm (ZMod 2)) := ⟨rfl⟩

/-- The discrete σ-algebra on `S₂`. -/
instance : MeasurableSpace (Equiv.Perm (ZMod 2)) := ⊤

instance : BorelSpace (Equiv.Perm (ZMod 2)) := ⟨borel_eq_top_of_discrete.symm⟩

/-- On a finite discrete group the counting measure is a Haar measure. -/
theorem isHaarMeasure_count {H : Type*} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    [MeasurableSpace H] [DiscreteMeasurableSpace H] [Finite H] :
    (Measure.count : Measure H).IsHaarMeasure where
  lt_top_of_isCompact K _ := Measure.count_apply_lt_top.2 K.toFinite
  open_pos _ _ hU := Measure.count_ne_zero_iff.2 hU

/-- The stabilizers of `S₂` on `𝔽₂` are trivial. -/
theorem eq_one_of_mem_stabilizer_perm {X : ZMod 2} {σ : Equiv.Perm (ZMod 2)}
    (hσ : σ ∈ MulAction.stabilizer (Equiv.Perm (ZMod 2)) X) : σ = 1 := by
  have key : ∀ (X : ZMod 2) (σ : Equiv.Perm (ZMod 2)), σ X = X → σ = 1 := by decide
  exact key X σ hσ

/-- With trivial stabilizers, `g ↦ G_X g` is injective. -/
theorem mk_injective_perm (X : ZMod 2) : Function.Injective (Quotient.mk
    (QuotientGroup.rightRel (MulAction.stabilizer (Equiv.Perm (ZMod 2)) X))) := fun _ _ h =>
  (mul_inv_eq_one.1 (eq_one_of_mem_stabilizer_perm
    (QuotientGroup.rightRel_apply.1 (Quotient.exact h)))).symm

/-- Quotient Haar data for `S₂` on `𝔽₂`: counting measures (trivial stabilizers). -/
def permHaar (X : ZMod 2) : QuotientHaarData (Equiv.Perm (ZMod 2))
    (MulAction.stabilizer (Equiv.Perm (ZMod 2)) X) where
  dh := Measure.count
  isHaarMeasure_dh := isHaarMeasure_count
  dt := Measure.count
  isHaarMeasure_dt := isHaarMeasure_count
  quot := Measure.count
  weil φ _ _ := by
    classical
    have := Fintype.ofFinite (Quotient (QuotientGroup.rightRel
      (MulAction.stabilizer (Equiv.Perm (ZMod 2)) X)))
    have := Fintype.ofFinite (MulAction.stabilizer (Equiv.Perm (ZMod 2)) X)
    simp only [integral_count]
    rw [← (Function.Bijective.sum_comp ⟨mk_injective_perm X, Quotient.mk_surjective⟩ _)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single ⟨1, Subgroup.one_mem _⟩]
    · rw [mk_injective_perm X (Quotient.out_eq _)]
      exact congrArg φ (one_mul g).symm
    · exact fun t _ ht => absurd (Subtype.ext (eq_one_of_mem_stabilizer_perm t.2)) ht
    · exact fun h => absurd (Finset.mem_univ _) h

/-- For `S₂` on `𝔽₂` with `permHaar`, every orbital integral is `O_X(f) = f(0) + f(1)`. -/
theorem orbitalIntegral_permHaar (X : ZMod 2) (f : ZMod 2 → ℂ) :
    (permHaar X).orbitalIntegral X f = f 0 + f 1 := by
  classical
  have := Fintype.ofFinite (Quotient (QuotientGroup.rightRel
    (MulAction.stabilizer (Equiv.Perm (ZMod 2)) X)))
  simp only [QuotientHaarData.orbitalIntegral, permHaar, integral_count]
  rw [← (Function.Bijective.sum_comp ⟨mk_injective_perm X, Quotient.mk_surjective⟩ _)]
  simp only [mk_injective_perm X (Quotient.out_eq _)]
  have hbij : ∀ X : ZMod 2,
      Function.Bijective fun g : Equiv.Perm (ZMod 2) => g⁻¹ • X := by decide
  rw [(hbij X).sum_comp f]
  exact Fin.sum_univ_two f

/-- Test (discrete in finite dimension): in the finite topology on `ℂ* = Hom(ℂ, ℂ)` every
singleton is open.
Catalogue: nt-def-weak-finite-topology-on-the-dual-of-a-vector-space. -/
theorem isOpen_singleton_finiteTopology_complex (φ : Module.Dual ℂ ℂ) :
    IsOpen[Module.Dual.finiteTopology ℂ ℂ] {φ} := by
  have hc : Continuous[Module.Dual.finiteTopology ℂ ℂ, ⊥] fun ψ : Module.Dual ℂ ℂ => ψ 1 :=
    continuous_iInf_dom (i := (1 : ℂ)) continuous_induced_dom
  have hpre : ({φ} : Set (Module.Dual ℂ ℂ)) = (fun ψ : Module.Dual ℂ ℂ => ψ 1) ⁻¹' {φ 1} := by
    ext ψ
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h => by rw [h], fun h => LinearMap.ext_ring h⟩
  rw [hpre]
  exact continuous_def.1 hc _ (@isOpen_discrete ℂ ⊥ (discreteTopology_bot ℂ) _)

/-- Non-instance (not discrete in infinite dimension): in the finite topology on the dual of
`ℕ →₀ ℂ`, `{0}` is not open (the coordinate forms `e_n^*` converge to `0`).
Catalogue: nt-def-weak-finite-topology-on-the-dual-of-a-vector-space. -/
theorem not_isOpen_singleton_zero_finiteTopology :
    ¬ IsOpen[Module.Dual.finiteTopology ℂ (ℕ →₀ ℂ)] {0} := by
  intro h
  let φ : ℕ → Module.Dual ℂ (ℕ →₀ ℂ) := fun n => Finsupp.lapply n
  have ht : Tendsto φ atTop (@nhds _ (Module.Dual.finiteTopology ℂ (ℕ →₀ ℂ)) 0) := by
    rw [Module.Dual.finiteTopology, nhds_iInf]
    refine tendsto_iInf.2 fun v => ?_
    rw [nhds_induced (T := ⊥), tendsto_comap_iff, @nhds_discrete ℂ ⊥ (discreteTopology_bot ℂ),
      tendsto_pure, ← Nat.cofinite_eq_atTop]
    exact v.support.eventually_cofinite_notMem.mono fun n hn => Finsupp.notMem_support_iff.1 hn
  have hmem : ({0} : Set (Module.Dual ℂ (ℕ →₀ ℂ))) ∈
      @nhds _ (Module.Dual.finiteTopology ℂ (ℕ →₀ ℂ)) 0 :=
    @IsOpen.mem_nhds _ (Module.Dual.finiteTopology ℂ (ℕ →₀ ℂ)) _ _ h rfl
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 (tendsto_def.1 ht _ hmem)
  have hφ : φ N = 0 := hN N le_rfl
  have := LinearMap.congr_fun hφ (Finsupp.single N 1)
  simp [φ] at this

/-- Non-instance: `δ_0` on `𝔽₂` is not invariant under `S₂` (the swap carries `1_{1}` to `1_{0}`).
Catalogue: nt-def-invariant-distribution-3. -/
theorem not_isInvariantDistribution_delta_zero :
    ¬ MulAction.IsInvariantDistribution (Equiv.Perm (ZMod 2)) (delta (0 : ZMod 2)) := by
  intro h
  have key := h (Equiv.swap 0 1) (toSmooth (Pi.single 1 1)) (toSmooth (Pi.single 0 1))
    fun X => by
      change (Pi.single 0 1 : ZMod 2 → ℂ) X =
        (Pi.single 1 1 : ZMod 2 → ℂ) ((Equiv.swap (0 : ZMod 2) 1) X)
      rcases zmod2_cases X with rfl | rfl
      · rw [Equiv.swap_apply_left, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Equiv.swap_apply_right, Pi.single_eq_of_ne (by decide : (1 : ZMod 2) ≠ 0),
          Pi.single_eq_of_ne (by decide : (0 : ZMod 2) ≠ 1)]
  change (Pi.single 0 1 : ZMod 2 → ℂ) 0 = (Pi.single 1 1 : ZMod 2 → ℂ) 0 at key
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : ZMod 2) ≠ 1)] at key
  exact one_ne_zero key

/-- Instance: `δ_0 + δ_1` on `𝔽₂` is invariant under `S₂`.
Catalogue: nt-def-invariant-distribution-3. -/
theorem isInvariantDistribution_deltaSum :
    MulAction.IsInvariantDistribution (Equiv.Perm (ZMod 2)) deltaSum := by
  intro σ f f' h
  have hne : σ • (0 : ZMod 2) ≠ σ • 1 := fun e => absurd (MulAction.injective σ e) (by decide)
  show (f' : ZMod 2 → ℂ) 0 + (f' : ZMod 2 → ℂ) 1 = (f : ZMod 2 → ℂ) 0 + (f : ZMod 2 → ℂ) 1
  rw [h 0, h 1]
  rcases zmod2_cases (σ • (0 : ZMod 2)) with h0 | h0 <;>
    rcases zmod2_cases (σ • (1 : ZMod 2)) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1]
  · rw [h0, h1, add_comm]
  · exact absurd (h0.trans h1.symm) hne

/-- Degenerate (trivial group): every distribution is invariant, `D(𝔤)^G = D(𝔤)`.
Catalogue: nt-def-d-g-g-and-d-g-orb. -/
theorem invariantDistributions_unit :
    MulAction.invariantDistributions Unit (ZMod 2) = ⊤ := by
  refine eq_top_iff.2 fun T _ => ?_
  rw [MulAction.mem_invariantDistributions]
  intro g f f' h
  exact congrArg T (Subtype.ext (funext h))

/-- Instance: `δ_0 + δ_1 ∈ D(𝔽₂)^{S₂}` while `δ_0 ∉ D(𝔽₂)^{S₂}`.
Catalogue: nt-def-d-g-g-and-d-g-orb. -/
theorem deltaSum_mem_delta_zero_not_mem_invariantDistributions :
    deltaSum ∈ MulAction.invariantDistributions (Equiv.Perm (ZMod 2)) (ZMod 2) ∧
      delta 0 ∉ MulAction.invariantDistributions (Equiv.Perm (ZMod 2)) (ZMod 2) :=
  ⟨isInvariantDistribution_deltaSum, not_isInvariantDistribution_delta_zero⟩

/-- Test (orbital integrals lie in `D(𝔤)_orb`): for the trivial group `O_1 = δ_1` on `𝔽₂`, so
`δ_1 ∈ D(𝔤)_orb`.
Catalogue: nt-def-d-g-g-and-d-g-orb. -/
theorem delta_one_mem_orbitalDistributions :
    delta (1 : ZMod 2) ∈ MulAction.orbitalDistributions Unit unitData := by
  refine Submodule.subset_span ?_
  rw [Set.mem_ofPred_eq]
  exact ⟨1, fun f => (orbitalIntegral_unitHaar _ _).symm⟩

/-- Instance (nontrivial group): for `S₂` on `𝔽₂` with counting measures,
`O_0 = δ_0 + δ_1 ∈ D(𝔽₂)_orb`.
Catalogue: nt-def-d-g-g-and-d-g-orb. -/
theorem deltaSum_mem_orbitalDistributions :
    deltaSum ∈ MulAction.orbitalDistributions (Equiv.Perm (ZMod 2)) permHaar := by
  refine Submodule.subset_span ?_
  rw [Set.mem_ofPred_eq]
  exact ⟨0, fun f => (orbitalIntegral_permHaar 0 f).symm⟩

/-- Non-instance (nontrivial group): for `S₂` on `𝔽₂` with counting measures every `O_X` is
`δ_0 + δ_1`, so `D(𝔽₂)_orb = ℂ (δ_0 + δ_1)` and `δ_0 ∉ D(𝔽₂)_orb`.
Catalogue: nt-def-d-g-g-and-d-g-orb. -/
theorem delta_zero_not_mem_orbitalDistributions :
    delta (0 : ZMod 2) ∉ MulAction.orbitalDistributions (Equiv.Perm (ZMod 2)) permHaar := by
  intro h
  have hle : MulAction.orbitalDistributions (Equiv.Perm (ZMod 2)) permHaar ≤
      Submodule.span ℂ {deltaSum} := by
    refine Submodule.span_mono ?_
    rintro T ⟨X, hT⟩
    exact Set.mem_singleton_iff.2
      (LinearMap.ext fun f => (hT f).trans (orbitalIntegral_permHaar _ _))
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle h)
  have h0 := LinearMap.congr_fun ha (toSmooth (Pi.single 0 1))
  have h1 := LinearMap.congr_fun ha (toSmooth (Pi.single 1 1))
  change a * ((Pi.single 0 1 : ZMod 2 → ℂ) 0 + (Pi.single 0 1 : ZMod 2 → ℂ) 1) =
    (Pi.single 0 1 : ZMod 2 → ℂ) 0 at h0
  change a * ((Pi.single 1 1 : ZMod 2 → ℂ) 0 + (Pi.single 1 1 : ZMod 2 → ℂ) 1) =
    (Pi.single 1 1 : ZMod 2 → ℂ) 0 at h1
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : ZMod 2) ≠ 0), add_zero,
    mul_one] at h0
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : ZMod 2) ≠ 1), zero_add,
    mul_one] at h1
  exact one_ne_zero (h0.symm.trans h1)

section Dsupport

/-- `C_c^∞(X)` as a `FunLike` type (`coe = Subtype.val`), for `Distribution.dsupport`. -/
@[reducible] def funLikeSmooth {X : Type*} [TopologicalSpace X] :
    FunLike (smoothCompactSupport X) X ℂ where
  coe f := f.1
  coe_injective := Subtype.val_injective

attribute [local instance] funLikeSmooth

/-- A locally constant `f` has clopen support, so `tsupport f = supp f`. -/
theorem tsupport_eq_support {X : Type*} [TopologicalSpace X] (f : smoothCompactSupport X) :
    tsupport (⇑f) = Function.support (f : X → ℂ) := by
  refine IsClosed.closure_eq ?_
  have := f.2.1.isOpen_fiber 0
  refine isOpen_compl_iff.1 ?_
  convert this using 1
  ext x
  simp [Function.support]
  rfl

/-- Agreement (Mathlib reuse): the support of `T` is Mathlib's `Distribution.dsupport` of `T`,
the complement of the union of the open sets on which `T` vanishes.
Catalogue: nt-def-j-v-invariant-distributions-supported-in-v. -/
theorem support_eq_dsupport {X : Type*} [TopologicalSpace X]
    (T : Module.Dual ℂ (smoothCompactSupport X)) :
    SmoothCompactSupport.support T = Distribution.dsupport (T : smoothCompactSupport X → ℂ) := by
  ext x
  rw [← not_iff_not, Distribution.notMem_dsupport_iff_eventually,
    Filter.eventually_smallSets' fun s t hst h => h.mono hst]
  simp only [SmoothCompactSupport.support, Set.mem_ofPred_eq, not_not]
  refine exists_congr fun U => and_congr_right fun _ => forall_congr' fun f => ?_
  exact imp_congr_left (by rw [tsupport_eq_support]; exact Iff.rfl)

end Dsupport

/-- Instance: for the trivial group, `δ_0 ∈ J({0})` on `𝔽₂`.
Catalogue: nt-def-j-v-invariant-distributions-supported-in-v. -/
theorem delta_zero_mem_invariantDistributionsSupportedIn :
    delta (0 : ZMod 2) ∈ MulAction.invariantDistributionsSupportedIn Unit {0} := by
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [invariantDistributions_unit]; exact Submodule.mem_top
  · exact support_delta_subset 0

/-- Non-instance: for the trivial group, `δ_1 ∉ J({0})` on `𝔽₂` (its support is `{1}`).
Catalogue: nt-def-j-v-invariant-distributions-supported-in-v. -/
theorem delta_one_not_mem_invariantDistributionsSupportedIn :
    delta (1 : ZMod 2) ∉ MulAction.invariantDistributionsSupportedIn Unit {0} := by
  intro h
  have h1 := (Submodule.mem_inf.1 h).2 (mem_support_delta 1)
  exact absurd (Set.mem_singleton_iff.1 h1) (by decide)

/-- Non-instance: `δ_0 ∉ J(𝔽₂)` for `S₂`, though its support lies in `𝔽₂`: it is not invariant.
Catalogue: nt-def-j-v-invariant-distributions-supported-in-v. -/
theorem delta_zero_not_mem_invariantDistributionsSupportedIn_perm :
    delta (0 : ZMod 2) ∉
      MulAction.invariantDistributionsSupportedIn (Equiv.Perm (ZMod 2)) Set.univ :=
  fun h => not_isInvariantDistribution_delta_zero (Submodule.mem_inf.1 h).1

/-- For `X ∈ ω` the orbital integral `μ_X` lies in `J(ω)`; here the trivial group on
`𝔽₂`, where `μ_X = δ_X`.
Catalogue: nt-def-space-of-invariant-distributions-supported-on-the-closure-of. -/
theorem orbitalIntegral_mem_invariantDistributionsOnSaturation (ω : Set (ZMod 2)) (X : ZMod 2)
    (hX : X ∈ ω) (T : Module.Dual ℂ (smoothCompactSupport (ZMod 2)))
    (hT : ∀ f : smoothCompactSupport (ZMod 2), T f = (unitHaar ⊤).orbitalIntegral X f) :
    T ∈ MulAction.invariantDistributionsOnSaturation Unit ω := by
  have hTX : T = delta X := LinearMap.ext fun f => (hT f).trans (orbitalIntegral_unitHaar _ _)
  subst hTX
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [invariantDistributions_unit]; exact Submodule.mem_top
  · refine (support_delta_subset X).trans ?_
    rw [Set.singleton_subset_iff]
    exact subset_closure (Set.mem_smul.2 ⟨1, Set.mem_univ _, X, hX, one_smul _ X⟩)

/-- Instance (the saturation matters): for `S₂` the saturation of `{0}` is `𝔽₂`, so
`δ_0 + δ_1 ∈ J({0})`, though its support is not contained in `{0}`.
Catalogue: nt-def-space-of-invariant-distributions-supported-on-the-closure-of. -/
theorem deltaSum_mem_invariantDistributionsOnSaturation :
    deltaSum ∈ MulAction.invariantDistributionsOnSaturation (Equiv.Perm (ZMod 2)) {0} := by
  refine Submodule.mem_inf.2 ⟨isInvariantDistribution_deltaSum, fun x _ => subset_closure ?_⟩
  exact Set.mem_smul.2 ⟨Equiv.swap 0 x, Set.mem_univ _, 0, Set.mem_singleton 0,
    Equiv.swap_apply_left 0 x⟩

/-- Non-instance: for the trivial group `J({0}) ∌ δ_1` (the closure of `{0}` is `{0}`).
Catalogue: nt-def-space-of-invariant-distributions-supported-on-the-closure-of. -/
theorem delta_one_not_mem_invariantDistributionsOnSaturation :
    delta (1 : ZMod 2) ∉ MulAction.invariantDistributionsOnSaturation Unit {0} := by
  intro h
  have h1 := (Submodule.mem_inf.1 h).2 (mem_support_delta 1)
  rw [closure_discrete] at h1
  obtain ⟨a, -, b, hb, hab⟩ := Set.mem_smul.1 h1
  rw [Set.mem_singleton_iff.1 hb] at hab
  change (0 : ZMod 2) = 1 at hab
  exact absurd hab (by decide)

/-- `ρ(X) = X · id` on `𝔽₂`, a faithful representation (`ρ(1) = id` is not nilpotent). -/
def rhoZMod2 : ZMod 2 →ₗ⁅ZMod 2⁆ Module.End (ZMod 2) (ZMod 2) :=
  (Algebra.lmul (ZMod 2) (ZMod 2)).toLieHom

/-- Instance: `δ_0 = μ_{0}`, the orbital integral of the nilpotent orbit `{0}`, lies in `J(N)`.
Catalogue: nt-def-space-of-invariant-distributions-spanned-by-nilpotent-orbita. -/
theorem delta_zero_mem_nilpotentOrbitalDistributions :
    delta (0 : ZMod 2) ∈
      MulAction.nilpotentOrbitalDistributions Unit rhoZMod2 unitData := by
  refine Submodule.subset_span ?_
  rw [Set.mem_ofPred_eq]
  refine ⟨0, ?_, fun f => (orbitalIntegral_unitHaar _ _).symm⟩
  rw [rhoZMod2, AlgHom.toLieHom_apply, map_zero]
  exact IsNilpotent.zero

/-- Non-instance: `δ_1 = μ_{1}` is not in `J(N)`: `1` is not nilpotent, and `J(N) = ℂ δ_0`.
Catalogue: nt-def-space-of-invariant-distributions-spanned-by-nilpotent-orbita. -/
theorem delta_one_not_mem_nilpotentOrbitalDistributions :
    delta (1 : ZMod 2) ∉
      MulAction.nilpotentOrbitalDistributions Unit rhoZMod2 unitData := by
  intro h
  have hle : MulAction.nilpotentOrbitalDistributions Unit rhoZMod2 unitData ≤
      Submodule.span ℂ {delta (0 : ZMod 2)} := by
    refine Submodule.span_mono ?_
    rintro T ⟨X, hX, hT⟩
    have hX0 : X = 0 := by
      rcases zmod2_cases X with rfl | rfl
      · rfl
      · rw [rhoZMod2, AlgHom.toLieHom_apply, map_one] at hX
        exact absurd hX not_isNilpotent_one
    subst hX0
    exact Set.mem_singleton_iff.2
      (LinearMap.ext fun f => (hT f).trans (orbitalIntegral_unitHaar _ _))
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle h)
  have key := LinearMap.congr_fun ha (toSmooth (Pi.single 1 1))
  change a * (Pi.single 1 1 : ZMod 2 → ℂ) 0 = (Pi.single 1 1 : ZMod 2 → ℂ) 1 at key
  rw [Pi.single_eq_of_ne (by decide : (0 : ZMod 2) ≠ 1), Pi.single_eq_same, mul_zero] at key
  exact zero_ne_one key

/-- Agreement (the source's sign): `f̂(X) = ∫ Λ(B(Y, X)) f(Y) dY`, Mathlib's kernel being
`Λ(-L(Y, X))`.
Catalogue: nt-con-fourier-transform-lie-algebra-via-an-additive-character. -/
theorem fourierTransform_eq_integral {k 𝔤 : Type*} [CommRing k] [AddCommGroup 𝔤] [Module k 𝔤]
    [MeasurableSpace 𝔤] (Λ : AddChar k Circle) (B : LinearMap.BilinForm k 𝔤) (dY : Measure 𝔤)
    (f : 𝔤 → ℂ) (X : 𝔤) :
    LieAlgebra.fourierTransform Λ B dY f X = ∫ Y, Λ (B Y X) • f Y ∂dY := by
  simp only [LieAlgebra.fourierTransform, VectorFourier.fourierIntegral, LinearMap.neg_apply,
    neg_neg]

/-- Test (concrete): on `𝔽₃` with `B(Y, X) = YX`, `Λ = ZMod.toCircle`, `dY = δ_1`, the constant
`1` has `1̂(1) = Λ(1)` (not `Λ(−1)`).
Catalogue: nt-con-fourier-transform-lie-algebra-via-an-additive-character. -/
theorem fourierTransform_zmod3 :
    LieAlgebra.fourierTransform ZMod.toCircle (LinearMap.mul (ZMod 3) (ZMod 3))
      (Measure.dirac 1) (fun _ => 1) 1 = ZMod.toCircle (1 : ZMod 3) • (1 : ℂ) := by
  simp only [LieAlgebra.fourierTransform, VectorFourier.fourierIntegral]
  rw [integral_dirac]
  simp

/-- Every element of the abelian Lie algebra `𝔽₃` is regular. -/
theorem isRegular_zmod3 (x : ZMod 3) : LieAlgebra.IsRegular (ZMod 3) x := by
  have had : ∀ y : ZMod 3, LieAlgebra.ad (ZMod 3) (ZMod 3) y = 0 := fun y =>
    LinearMap.ext fun z => by simp [LieAlgebra.ad_apply, Ring.lie_def, mul_comm]
  obtain ⟨y, hy⟩ := LieAlgebra.exists_isRegular_of_finrank_le_card (R := ZMod 3) (L := ZMod 3) (by
    rw [Module.finrank_self, Cardinal.mk_fintype, ZMod.card]; exact Nat.cast_le.2 (by norm_num))
  rw [LieAlgebra.isRegular_def] at hy ⊢
  rwa [had x, ← had y]

/-- Test (concrete): for the trivial group on `𝔽₃` (data as above, `𝔥 = 𝔤`),
`μ̂_1(1) = μ_1(1̂) = Λ(1)`.
Catalogue: nt-con-the-map-h-f-h-f-on-h-cc-g. -/
theorem fourierOrbitalIntegral_zmod3_one :
    LieAlgebra.fourierOrbitalIntegral (⊤ : LieSubalgebra (ZMod 3) (ZMod 3)) (unitHaar ⊤)
      ZMod.toCircle (LinearMap.mul (ZMod 3) (ZMod 3)) (Measure.dirac 1)
      ⟨1, LieSubalgebra.mem_top _, isRegular_zmod3 1⟩ (toSmooth fun _ => 1) =
        ZMod.toCircle (1 : ZMod 3) • (1 : ℂ) := by
  simp only [LieAlgebra.fourierOrbitalIntegral, orbitalIntegral_unitHaar,
    LieAlgebra.fourierTransform, VectorFourier.fourierIntegral]
  rw [integral_dirac]
  simp [toSmooth]

/-- Test (concrete, the variable `H`): with the same data `μ̂_2(1) = Λ(2)`.
Catalogue: nt-con-the-map-h-f-h-f-on-h-cc-g. -/
theorem fourierOrbitalIntegral_zmod3_two :
    LieAlgebra.fourierOrbitalIntegral (⊤ : LieSubalgebra (ZMod 3) (ZMod 3)) (unitHaar ⊤)
      ZMod.toCircle (LinearMap.mul (ZMod 3) (ZMod 3)) (Measure.dirac 1)
      ⟨2, LieSubalgebra.mem_top _, isRegular_zmod3 2⟩ (toSmooth fun _ => 1) =
        ZMod.toCircle (2 : ZMod 3) • (1 : ℂ) := by
  simp only [LieAlgebra.fourierOrbitalIntegral, orbitalIntegral_unitHaar,
    LieAlgebra.fourierTransform, VectorFourier.fourierIntegral]
  rw [integral_dirac]
  simp [toSmooth]

/-- Characterisation (depth zero): a character trivial on `1 + ℘` has depth `0`.
Catalogue: nt-def-depth-of-a-character. -/
theorem characterDepth_eq_zero {k : Type*} [Field k] (R : ValuationSubring k) (χ : kˣ →* ℂˣ)
    (h : ∀ u : kˣ, (∃ y ∈ IsLocalRing.maximalIdeal R, (u : k) = 1 + y) → χ u = 1) :
    R.characterDepth χ = 0 := by
  unfold ValuationSubring.characterDepth
  exact le_antisymm (iInf₂_le_of_le 0 (by simpa using h) (by simp)) zero_le

/-- Test (the source's definition, `m = 2`): trivial on `1 + ℘²` but not on `1 + ℘` is depth `1`.
Catalogue: nt-def-depth-of-a-character. -/
theorem characterDepth_eq_one {k : Type*} [Field k] (R : ValuationSubring k) (χ : kˣ →* ℂˣ)
    (h2 : ∀ u : kˣ, (∃ y ∈ IsLocalRing.maximalIdeal R ^ 2, (u : k) = 1 + y) → χ u = 1)
    (h1 : ¬ ∀ u : kˣ, (∃ y ∈ IsLocalRing.maximalIdeal R, (u : k) = 1 + y) → χ u = 1) :
    R.characterDepth χ = 1 := by
  unfold ValuationSubring.characterDepth
  refine le_antisymm (iInf₂_le_of_le 1 h2 (by simp)) (le_iInf₂ fun d hd => ?_)
  rcases d with _ | d
  · exact absurd (by simpa using hd) h1
  · exact_mod_cast Nat.le_add_left 1 d

/-- Degenerate: a character trivial on no `1 + ℘^n` (not smooth) has depth `⊤`.
Catalogue: nt-def-depth-of-a-character. -/
theorem characterDepth_eq_top {k : Type*} [Field k] (R : ValuationSubring k) (χ : kˣ →* ℂˣ)
    (h : ∀ d : ℕ, ¬ ∀ u : kˣ,
      (∃ y ∈ IsLocalRing.maximalIdeal R ^ (d + 1), (u : k) = 1 + y) → χ u = 1) :
    R.characterDepth χ = ⊤ := by
  unfold ValuationSubring.characterDepth
  exact le_antisymm le_top (le_iInf₂ fun d hd => absurd hd (h d))

/-- The discrete σ-algebra on `Multiplicative ℤ`. -/
instance : MeasurableSpace (Multiplicative ℤ) := ⊤

instance : MeasurableSingletonClass (Multiplicative ℤ) := ⟨fun _ => trivial⟩

instance : OpensMeasurableSpace (Multiplicative ℤ) := ⟨le_top⟩

instance : IsFiniteMeasureOnCompacts (Measure.dirac (Multiplicative.ofAdd (1 : ℤ))) :=
  ⟨fun _ _ => measure_lt_top _ _⟩

/-- The character `χ(n) = i^n` of `ℤ`. -/
def chiI : Multiplicative ℤ →* ℂˣ := zpowersHom ℂˣ (Units.mk0 Complex.I Complex.I_ne_zero)

/-- The indicator `1_{1}` of `{1} ⊆ ℤ` in `C_c^∞(ℤ)`. -/
def indicatorOne : smoothCompactSupport (Multiplicative ℤ) :=
  ⟨Pi.single (Multiplicative.ofAdd 1) 1, IsLocallyConstant.of_discrete _,
    HasCompactSupport.intro isCompact_singleton fun _ hx => Pi.single_eq_of_ne hx 1⟩

/-- `Θ_1` is `f ↦ ∫ f(x) dx`.
Catalogue: nt-def-distribution-associated-to-a-multiplicative-character-of-k. -/
theorem characterDistribution_one {M : Type*} [Group M] [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (h1 : Continuous (1 : M →* ℂˣ)) (f : smoothCompactSupport M) :
    MonoidHom.characterDistribution μ 1 h1 f = ∫ x, (f : M → ℂ) x ∂μ := by
  show ∫ x, ((1 : M →* ℂˣ) x : ℂ) * (f : M → ℂ) x ∂μ = _
  simp

/-- Test (concrete, the character enters as `χ`, not `χ⁻¹` or `χ̄`): on `ℤ` with `χ(n) = i^n`
and `dx = δ_1`, `Θ_χ(1_{1}) = i`.
Catalogue: nt-def-distribution-associated-to-a-multiplicative-character-of-k. -/
theorem characterDistribution_chiI :
    MonoidHom.characterDistribution (Measure.dirac (Multiplicative.ofAdd (1 : ℤ))) chiI
      continuous_of_discreteTopology indicatorOne = Complex.I := by
  show ∫ x, (chiI x : ℂ) * (Pi.single (Multiplicative.ofAdd (1 : ℤ)) 1 :
    Multiplicative ℤ → ℂ) x ∂(Measure.dirac _) = Complex.I
  rw [integral_dirac]
  simp [chiI]

end InvariantDistributionSanity
