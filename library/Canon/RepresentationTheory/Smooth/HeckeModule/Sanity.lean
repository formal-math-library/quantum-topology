import Canon.RepresentationTheory.Smooth.HeckeModule
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory Pointwise Multiplicative Representation DihedralGroup

namespace HeckeModuleSanity

/-- Every subset of `ℤ` (written multiplicatively) is measurable. -/
instance : MeasurableSpace (Multiplicative ℤ) := ⊤

instance : MeasurableSingletonClass (Multiplicative ℤ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `D₃` with the discrete topology and every subset measurable. -/
instance : TopologicalSpace (DihedralGroup 3) := ⊥

instance : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩

instance : MeasurableSpace (DihedralGroup 3) := ⊤

instance : MeasurableSingletonClass (DihedralGroup 3 ⧸ Subgroup.center (DihedralGroup 3)) :=
  ⟨fun _ => measurableSet_quotient.mpr MeasurableSpace.measurableSet_top⟩

/-- The character `χ_c(n) = cⁿ` of `ℤ`. -/
noncomputable def chi (c : ℂˣ) : Multiplicative ℤ →* ℂˣ := zpowersHom ℂˣ c

/-- The units `2` and `3` of `ℂ`. -/
noncomputable def two : ℂˣ := Units.mk0 2 two_ne_zero

/-- The unit `3` of `ℂ`. -/
noncomputable def three : ℂˣ := Units.mk0 3 three_ne_zero

/-- `ρ_c = 1 ⊗ χ_c`: `n ∈ ℤ` acts on `ℂ` by `cⁿ`. -/
noncomputable def rhoC (c : ℂˣ) : Representation ℂ (Multiplicative ℤ) ℂ :=
  (trivial ℂ _ ℂ).twist (chi c)

/-- `ω_c = χ_c` restricted to the centre (all of `ℤ`). -/
noncomputable def omegaC (c : ℂˣ) : Subgroup.center (Multiplicative ℤ) →* ℂˣ :=
  (chi c).comp (Subgroup.center _).subtype

/-- The generator `1 ∈ ℤ`, as an element of the centre. -/
def z₁ : Subgroup.center (Multiplicative ℤ) :=
  ⟨ofAdd 1, Subgroup.mem_center_iff.mpr fun g => mul_comm g _⟩

/-- `ρ₂` restricted to the subgroup `⊤`, a representation of `⊤` to induce from. -/
noncomputable def sigmaTwo : Representation ℂ (⊤ : Subgroup (Multiplicative ℤ)) ℂ :=
  (rhoC two).comp (⊤ : Subgroup (Multiplicative ℤ)).subtype

theorem rhoC_apply (c : ℂˣ) (g : Multiplicative ℤ) (v : ℂ) : rhoC c g v = (chi c g : ℂ) * v := by
  simp [rhoC, Representation.twist_apply]

theorem sigmaTwo_apply (h : (⊤ : Subgroup (Multiplicative ℤ))) (v : ℂ) :
    sigmaTwo h v = (chi two h : ℂ) * v :=
  rhoC_apply two h v

theorem chi_ofAdd_one (c : ℂˣ) : ((chi c (ofAdd 1) : ℂˣ) : ℂ) = c := by
  simp [chi, zpowersHom_apply]

theorem chiTwo_z₁ : ((chi two (z₁ : Multiplicative ℤ) : ℂˣ) : ℂ) = 2 := chi_ofAdd_one two

theorem chiThree_z₁ : ((chi three (z₁ : Multiplicative ℤ) : ℂˣ) : ℂ) = 3 := chi_ofAdd_one three

theorem omegaTwo_z₁ : ((omegaC two z₁ : ℂˣ) : ℂ) = 2 := chi_ofAdd_one two

theorem omegaThree_z₁ : ((omegaC three z₁ : ℂˣ) : ℂ) = 3 := chi_ofAdd_one three

theorem norm_chi_negOne (g : Multiplicative ℤ) : ‖((chi (-1) g : ℂˣ) : ℂ)‖ = 1 := by
  rw [chi, zpowersHom_apply, Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_neg, Units.val_one,
    norm_neg, norm_one, one_zpow]

/-- The centre of `D₃` is trivial. -/
theorem dihedral3_center_coe (z : Subgroup.center (DihedralGroup 3)) :
    (z : DihedralGroup 3) = 1 := by
  exact Subgroup.mem_bot.mp
    ((DihedralGroup.center_eq_bot_of_odd_ne_one (n := 3) ⟨1, rfl⟩ (by decide)).le z.2)

/-- A finitely-valued integrand with one nonzero value `φ a`, against the counting measure. -/
theorem finsum_count_fibre {α V : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [AddCommGroup V] [Module ℂ V] (φ : α → V) (a : α) (ha : φ a ≠ 0) (h : ∀ x, x ≠ a → φ x = 0) :
    ∑ᶠ w : V, ((Measure.count.real (φ ⁻¹' {w}) : ℝ) : ℂ) • w = φ a := by
  have hfib : φ ⁻¹' {φ a} = {a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx => ?_, fun hx => by rw [hx]⟩
    by_contra hne
    exact ha (hx.symm.trans (h x hne))
  rw [finsum_eq_single _ (φ a), hfib, measureReal_def, Measure.count_singleton, ENNReal.toReal_one,
    Complex.ofReal_one, one_smul]
  intro w hw
  by_cases h0 : w = 0
  · rw [h0, smul_zero]
  · have : φ ⁻¹' {w} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      by_cases hxa : x = a
      · exact hw (by rw [← hx, hxa])
      · exact h0 (hx.symm.trans (h x hxa))
    rw [this, measureReal_def, measure_empty, ENNReal.toReal_zero, Complex.ofReal_zero, zero_smul]

/-- `D_∞ = DihedralGroup 0` with the discrete topology and every subset measurable. -/
instance : TopologicalSpace (DihedralGroup 0) := ⊥

instance : DiscreteTopology (DihedralGroup 0) := ⟨rfl⟩

instance : MeasurableSpace (DihedralGroup 0) := ⊤

instance : MeasurableSingletonClass (DihedralGroup 0 ⧸ Subgroup.center (DihedralGroup 0)) :=
  ⟨fun _ => measurableSet_quotient.mpr MeasurableSpace.measurableSet_top⟩

/-- The centre of `D_∞` is trivial: `r i` commutes with `sr 0` only for `i = -i`, and `sr i`
never commutes with `r 1`. -/
theorem dihedral0_center_coe (z : Subgroup.center (DihedralGroup 0)) :
    (z : DihedralGroup 0) = 1 := by
  obtain ⟨z, hz⟩ := z
  rw [Subgroup.mem_center_iff] at hz
  rcases z with i | i
  · have h := hz (sr 0)
    rw [sr_mul_r, r_mul_sr, sr.injEq, zero_add, zero_sub] at h
    have hi : i = 0 := (show ∀ j : ℤ, j = -j → j = 0 from fun j hj => by omega) i h
    change r i = 1
    rw [hi]
    rfl
  · have h := hz (r 1)
    rw [r_mul_sr, sr_mul_r, sr.injEq] at h
    exact ((show ∀ j : ℤ, j - 1 = j + 1 → False from fun j hj => by omega) i h).elim

/-- `D_∞ / Z = D_∞` is infinite. -/
instance : Infinite (DihedralGroup 0 ⧸ Subgroup.center (DihedralGroup 0)) :=
  Infinite.of_injective QuotientGroup.mk fun a b h => by
    have := dihedral0_center_coe ⟨_, QuotientGroup.eq.mp h⟩
    rw [inv_mul_eq_one] at this
    exact this

/-- `ℤ/2` written multiplicatively, with the indiscrete topology: its only open subgroup is `⊤`. -/
def IndiscreteZ2 : Type := Multiplicative (ZMod 2)

instance : Group IndiscreteZ2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : DecidableEq IndiscreteZ2 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

instance : TopologicalSpace IndiscreteZ2 := ⊤

/-- The generator of `IndiscreteZ2`. -/
def IndiscreteZ2.gen : IndiscreteZ2 := ofAdd (1 : ZMod 2)

/-- An open subgroup of `IndiscreteZ2` contains everything. -/
theorem IndiscreteZ2.mem_of_isOpen (K : Subgroup IndiscreteZ2) (hK : IsOpen (K : Set IndiscreteZ2))
    (k : IndiscreteZ2) : k ∈ K := by
  rcases (TopologicalSpace.isOpen_top_iff _).mp hK with h | h
  · exact absurd (h ▸ K.one_mem : (1 : IndiscreteZ2) ∈ (∅ : Set IndiscreteZ2)) id
  · exact (h ▸ Set.mem_univ k : k ∈ (K : Set IndiscreteZ2))

/-- A function with the two values `0` and `a` on `s`, integrated as a finitely-valued function
whose fibres are measured after a map `π`: the value is `μ(π s) · a`. -/
theorem finsum_image_indicator {α β V : Type*} [MeasurableSpace β] [AddCommGroup V] [Module ℂ V]
    (ν : Measure β) (π : α → β) (s : Set α) (a : V) (ha : a ≠ 0) :
    ∑ᶠ w : V, ((ν.real (π '' ((s.indicator fun _ => a) ⁻¹' {w})) : ℝ) : ℂ) • w =
      ((ν.real (π '' s) : ℝ) : ℂ) • a := by
  have hfib : (s.indicator fun _ => a) ⁻¹' {a} = s := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx, Ne.symm ha]
  rw [finsum_eq_single _ a, hfib]
  intro w hw
  by_cases h0 : w = 0
  · rw [h0, smul_zero]
  · have : (s.indicator fun _ => a) ⁻¹' {w} = ∅ := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx, Ne.symm hw, Ne.symm h0]
    rw [this, Set.image_empty, measureReal_def, measure_empty, ENNReal.toReal_zero,
      Complex.ofReal_zero, zero_smul]

/-- The same without the map: `Σ_w μ{s.indicator a = w} · w = μ(s) · a`. -/
theorem finsum_indicator {α V : Type*} [MeasurableSpace α] [AddCommGroup V] [Module ℂ V]
    (μ : Measure α) (s : Set α) (a : V) (ha : a ≠ 0) :
    ∑ᶠ w : V, ((μ.real ((s.indicator fun _ => a) ⁻¹' {w}) : ℝ) : ℂ) • w =
      ((μ.real s : ℝ) : ℂ) • a := by
  simpa only [Set.image_id] using finsum_image_indicator μ id s a ha

/-- The counting measure of a two-point set is `2`. -/
theorem count_real_pair {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {x y : α}
    (h : x ≠ y) : (Measure.count.real ({x, y} : Set α) : ℝ) = 2 := by
  rw [measureReal_def, Measure.count_apply (Set.toFinite _).measurableSet, Set.encard_pair h]
  rfl

/-- The trivial integrand: `ch_S(g) · 1 = ch_S(g)` for the trivial representation on `ℂ`. -/
theorem indicator_smul_trivial {G : Type*} [Group G] (S : Set G) :
    (fun g => S.indicator (1 : G → ℂ) g • trivial ℂ G ℂ g 1) = S.indicator fun _ => 1 := by
  funext g
  by_cases hg : g ∈ S <;> simp [hg]

/-- A discrete group is in Casselman's regime: `{1}` is a compact open subgroup. -/
theorem compactOpenBasis_of_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : Subgroup.CompactOpenBasis G := by
  rw [Subgroup.CompactOpenBasis, nhds_discrete]
  refine ⟨fun t => ⟨fun ht => ⟨⊥, ⟨isOpen_discrete _, ?_⟩, ?_⟩, fun ⟨K, _, hK⟩ => hK K.one_mem⟩⟩
  · simp
  · simpa using ht

/-- Any `f : D₃ → ℂ`, as an element of `H_1(D₃, {1})` (trivial centre, finite group). -/
noncomputable def d3Hecke (f : DihedralGroup 3 → ℂ) :
    heckeAlgebraCentral (1 : Subgroup.center (DihedralGroup 3) →* ℂˣ) ⊥ :=
  ⟨f, ⟨fun z g => by rw [dihedral3_center_coe z]; simp, fun k₁ h₁ k₂ h₂ g => by
    rw [Subgroup.mem_bot.1 h₁, Subgroup.mem_bot.1 h₂, one_mul, mul_one], Set.univ, isCompact_univ,
    fun x _ => ⟨1, Subgroup.one_mem _, x, Set.mem_univ x, one_mul x⟩⟩⟩

/-- `χ₂ ∈ Ind_ℤ^ℤ ρ₂` (right-invariant under the compact open subgroup `{0}`). -/
theorem chiTwo_mem_smoothInducedSpace :
    (fun g => (chi two g : ℂ)) ∈ (⊤ : Subgroup (Multiplicative ℤ)).smoothInductionSpace sigmaTwo :=
  Submodule.mem_iSup_of_mem ⟨⊥, by rw [Subgroup.coe_bot]; exact isCompact_singleton,
    isOpen_discrete _⟩ ⟨fun h g => by simp only [sigmaTwo_apply, map_mul, Units.val_mul],
      fun g k hk => by rw [Subgroup.mem_bot.1 hk, mul_one]⟩

/-- `δ_0 ∈ Ind_{0}^ℤ 1`. -/
theorem delta_mem_smoothInducedSpace :
    Set.indicator {1} 1 ∈ (⊥ : Subgroup (Multiplicative ℤ)).smoothInductionSpace
    (trivial ℂ (⊥ : Subgroup (Multiplicative ℤ)) ℂ) :=
  Submodule.mem_iSup_of_mem ⟨⊥, by rw [Subgroup.coe_bot]; exact isCompact_singleton,
    isOpen_discrete _⟩ ⟨fun h g => by rw [Subgroup.mem_bot.1 h.2, one_mul, trivial_apply],
      fun g k hk => by rw [Subgroup.mem_bot.1 hk, mul_one]⟩

/-- `χ₂ ∈ c-Ind_ℤ^ℤ ρ₂` (support `ℤ · {0}`). -/
theorem chiTwo_mem_inducedSpace :
    (fun g => (chi two g : ℂ)) ∈ (⊤ : Subgroup (Multiplicative ℤ)).inducedSpace sigmaTwo :=
  ⟨fun p g => by simp only [sigmaTwo_apply, map_mul, Units.val_mul],
    ⟨⊥, isOpen_discrete _, fun g k hk => by rw [Subgroup.mem_bot.1 hk, mul_one]⟩, {1},
    isCompact_singleton, fun x _ => ⟨x, Subgroup.mem_top x, 1, rfl, mul_one x⟩⟩

/-- `δ_0 ∈ c-Ind_{0}^ℤ 1`. -/
theorem delta_mem_inducedSpace :
    Set.indicator {1} 1 ∈ (⊥ : Subgroup (Multiplicative ℤ)).inducedSpace
    (trivial ℂ (⊥ : Subgroup (Multiplicative ℤ)) ℂ) :=
  ⟨fun h g => by rw [Subgroup.mem_bot.1 h.2, one_mul, trivial_apply],
    ⟨⊥, isOpen_discrete _, fun g k hk => by rw [Subgroup.mem_bot.1 hk, mul_one]⟩, {1},
    isCompact_singleton, fun x hx => by
      have : x = 1 := by
        by_contra hne
        exact hx (Set.indicator_of_notMem (s := ({1} : Set (Multiplicative ℤ))) hne _)
      subst this
      exact ⟨1, Subgroup.one_mem _, 1, rfl, mul_one 1⟩⟩

/-- `f(n) = 2⁻ⁿ` lies in `H_{ω₂}(ℤ, {0})`: `f(z⁻¹g) = ω₂(z) f(g)`. -/
theorem chiInv_mem_heckeAlgebraCentral :
    (fun g => ((chi two g : ℂ))⁻¹) ∈ heckeAlgebraCentral (omegaC two) ⊥ := by
  refine ⟨fun z g => ?_, fun k₁ h₁ k₂ h₂ g => ?_, {1}, isCompact_singleton, fun x _ =>
    ⟨x, Subgroup.mem_center_iff.mpr fun g => mul_comm g x, 1, rfl, mul_one x⟩⟩
  · have h : chi two ((z : Multiplicative ℤ)⁻¹ * g) = (chi two z)⁻¹ * chi two g := by
      rw [map_mul, map_inv]
    simp only [h, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
    rfl
  · simp only [Subgroup.mem_bot.1 h₁, Subgroup.mem_bot.1 h₂, one_mul, mul_one]

/-- The constant `1` is not in `H_{ω₂}(ℤ, {0})`: it fails `f(z⁻¹g) = ω₂(z) f(g)`. -/
theorem one_notMem_heckeAlgebraCentral :
    (fun _ => (1 : ℂ)) ∉ heckeAlgebraCentral (omegaC two) ⊥ := by
  intro h
  have := h.1 z₁ 1
  rw [omegaTwo_z₁] at this
  norm_num at this

/-- `δ_1 ∉ H_1(D₃, D₃)`: it is not bi-invariant under `D₃`. -/
theorem delta_notMem_heckeAlgebraCentral_top :
    Set.indicator {1} 1 ∉ heckeAlgebraCentral (1 : Subgroup.center (DihedralGroup 3) →* ℂˣ) ⊤ := by
  intro h
  have := h.2.1 (r 1) (Subgroup.mem_top _) 1 (Subgroup.mem_top _) 1
  rw [Set.indicator_of_notMem (s := ({1} : Set (DihedralGroup 3)))
      (by decide : (r 1 : DihedralGroup 3) * 1 * 1 ≠ 1),
    Set.indicator_of_mem (Set.mem_singleton 1)] at this
  simp at this

/-- `δ_1 ∈ H_1(D₃)`, through the compact open subgroup `{1}` (not through `D₃` itself). -/
theorem delta_mem_heckeAlgebraCentralUnion :
    Set.indicator {1} 1 ∈ heckeAlgebraCentralUnion (1 : Subgroup.center (DihedralGroup 3) →* ℂˣ) :=
  Submodule.mem_iSup_of_mem ⟨⊥, (Set.toFinite _).isCompact, isOpen_discrete _⟩
    (d3Hecke (Set.indicator {1} 1)).2

/-- `f(n) = 2⁻ⁿ` lies in `H_{ω₂}(ℤ)`. -/
theorem chiInv_mem_heckeAlgebraCentralUnion :
    (fun g => ((chi two g : ℂ))⁻¹) ∈ heckeAlgebraCentralUnion (omegaC two) :=
  Submodule.mem_iSup_of_mem ⟨⊥, by rw [Subgroup.coe_bot]; exact isCompact_singleton,
    isOpen_discrete _⟩ chiInv_mem_heckeAlgebraCentral

/-- The constant `1` is not in `H_1(D_∞, {1})`: `Z = 1`, so compact support modulo `Z` means
finite support, and `D_∞` is infinite. This fails through the compact-support conjunct only. -/
theorem one_notMem_heckeAlgebraCentral_dihedral0 :
    (fun _ => (1 : ℂ)) ∉ heckeAlgebraCentral (1 : Subgroup.center (DihedralGroup 0) →* ℂˣ) ⊥ := by
  rintro ⟨-, -, C, hC, hsupp⟩
  refine Set.infinite_univ (α := DihedralGroup 0) (hC.finite_of_discrete.subset fun x _ => ?_)
  obtain ⟨z, hz, c, hc, e⟩ := Set.mem_mul.mp
    (hsupp (show x ∈ Function.support fun _ : DihedralGroup 0 => (1 : ℂ) from one_ne_zero))
  rw [show z = 1 from dihedral0_center_coe ⟨z, hz⟩, one_mul] at e
  exact e ▸ hc

/-- The constant `1` is not in `H_{ω₂}(ℤ)`: every element of the union satisfies
`f(z⁻¹g) = ω₂(z) f(g)`. -/
theorem one_notMem_heckeAlgebraCentralUnion :
    (fun _ => (1 : ℂ)) ∉ heckeAlgebraCentralUnion (omegaC two) := by
  intro hf
  have key := Submodule.iSup_induction _ (motive := fun f : Multiplicative ℤ → ℂ =>
    ∀ (z : Subgroup.center (Multiplicative ℤ)) g, f ((z : Multiplicative ℤ)⁻¹ * g) =
      (omegaC two z : ℂ) * f g) hf (fun K f hf => hf.1)
    (fun _ _ => by simp only [Pi.zero_apply, mul_zero])
    (fun f₁ f₂ h₁ h₂ z g => by simp only [Pi.add_apply, h₁ z g, h₂ z g, mul_add])
  have := key z₁ 1
  rw [omegaTwo_z₁] at this
  norm_num at this

/-- In `D₃` (trivial centre), against `δ_{sr 0}`:
`(δ_{r 1} * δ_{sr 0})(sr 2) = δ_{r 1}(sr 2 · sr 0⁻¹) = 1` (`sr 2 · sr 0 = r 1`). -/
theorem centralHeckeConvolution_dihedral_sr2 :
    centralHeckeConvolution (Measure.dirac (QuotientGroup.mk (sr 0)))
      (d3Hecke (Set.indicator {r 1} 1)) (d3Hecke (Set.indicator {sr 0} 1)) (sr 2) = 1 := by
  rw [centralHeckeConvolution, integral_dirac]
  show Set.indicator {r 1} 1 (sr 2 * (sr 0)⁻¹) * Set.indicator {sr 0} 1 (sr 0) = (1 : ℂ)
  rw [Set.indicator_of_mem (s := ({r 1} : Set (DihedralGroup 3)))
      (by decide : (sr 2 * (sr 0)⁻¹ : DihedralGroup 3) = r 1),
    Set.indicator_of_mem (Set.mem_singleton _)]
  simp

/-- `(δ_{r 1} * δ_{sr 0})(sr 1) = δ_{r 1}(sr 1 · sr 0⁻¹) = δ_{r 1}(r 2) = 0`. -/
theorem centralHeckeConvolution_dihedral_sr1 :
    centralHeckeConvolution (Measure.dirac (QuotientGroup.mk (sr 0)))
      (d3Hecke (Set.indicator {r 1} 1)) (d3Hecke (Set.indicator {sr 0} 1)) (sr 1) = 0 := by
  rw [centralHeckeConvolution, integral_dirac]
  show Set.indicator {r 1} 1 (sr 1 * (sr 0)⁻¹) * Set.indicator {sr 0} 1 (sr 0) = (0 : ℂ)
  rw [Set.indicator_of_notMem (s := ({r 1} : Set (DihedralGroup 3)))
      (by decide : (sr 1 * (sr 0)⁻¹ : DihedralGroup 3) ≠ r 1), zero_mul]

/-- Trivial representation: `π(f) 1 = (∫ f) · 1 = 3` for `f = 3 δ_0` and the counting measure. -/
theorem smoothingOperator_trivial :
    (trivial ℂ (Multiplicative ℤ) ℂ).smoothingOperator Measure.count
      (Set.indicator {1} fun _ => 3) 1 = 3 := by
  unfold Representation.smoothingOperator
  refine (finsum_count_fibre _ 1 (by simp) fun x hx => ?_).trans (by simp)
  simp [Set.indicator_of_notMem (show x ∉ ({1} : Set (Multiplicative ℤ)) from hx)]

/-- `ρ₂(δ_1) 1 = ρ₂(1) 1 = 2`. -/
theorem smoothingOperator_rhoTwo_delta :
    (rhoC two).smoothingOperator Measure.count (Set.indicator {ofAdd 1} 1) 1 = 2 := by
  unfold Representation.smoothingOperator
  refine (finsum_count_fibre _ (ofAdd 1) ?_ fun x hx => ?_).trans ?_
  · simp [rhoC_apply, chi_ofAdd_one, two]
  · simp [Set.indicator_of_notMem (show x ∉ ({ofAdd 1} : Set (Multiplicative ℤ)) from hx)]
  · simp [rhoC_apply, chi_ofAdd_one, two]

/-- `ρ₂({1}) 1 = 2`. -/
theorem heckeSetOperator_rhoTwo : (rhoC two).heckeSetOperator Measure.count {ofAdd 1} 1 = 2 :=
  smoothingOperator_rhoTwo_delta

/-- Trivial representation, `f = ch_{{0, 1}}`, counting measure: `π(f) 1 = (∫ f) · 1 = 2`, one fibre
of measure `2`. -/
theorem smoothingOperator_trivial_pair :
    (trivial ℂ (Multiplicative ℤ) ℂ).smoothingOperator Measure.count
      (Set.indicator {1, ofAdd 1} 1) 1 = 2 := by
  unfold Representation.smoothingOperator
  rw [indicator_smul_trivial, finsum_indicator _ _ _ one_ne_zero,
    count_real_pair (by decide : (1 : Multiplicative ℤ) ≠ ofAdd 1)]
  norm_num

/-- `π(K) v = meas(K) v` at `K = {0, 1} ⊂ ℤ`, counting measure, trivial representation: the
value is `2`, not the normalised `1`. -/
theorem heckeSetOperator_trivial_pair :
    (trivial ℂ (Multiplicative ℤ) ℂ).heckeSetOperator Measure.count {1, ofAdd 1} 1 = 2 :=
  smoothingOperator_trivial_pair

/-- `π(∅) = 0`. -/
theorem heckeSetOperator_empty {G V : Type*} [Group G] [MeasurableSpace G] [AddCommGroup V]
    [Module ℂ V] (μ : Measure G) (ρ : Representation ℂ G V) (v : V) :
    ρ.heckeSetOperator μ ∅ v = 0 := by
  unfold Representation.heckeSetOperator Representation.smoothingOperator
  refine (finsum_eq_single _ 0 fun w hw => ?_).trans (smul_zero _)
  have : (fun g => (∅ : Set G).indicator (1 : G → ℂ) g • ρ g v) ⁻¹' {w} = ∅ := by
    ext g; simp [Ne.symm hw]
  rw [this, measureReal_def, measure_empty, ENNReal.toReal_zero, Complex.ofReal_zero, zero_smul]

/-- `f(n) = 2⁻ⁿ ∈ H_{ω₂}(ℤ)` acts on the `ω₂`-representation `ρ₂` by `1`, against the point mass
of the point `ℤ/ℤ`. -/
theorem centralHeckeOperator_rhoTwo :
    (rhoC two).centralHeckeOperator (Measure.dirac (QuotientGroup.mk 1))
      (fun g => ((chi two g : ℂ))⁻¹) 1 = 1 := by
  have hφ : ∀ g : Multiplicative ℤ, ((chi two g : ℂ))⁻¹ • rhoC two g 1 = 1 := fun g => by
    rw [rhoC_apply, smul_eq_mul, mul_one, inv_mul_cancel₀ (chi two g).ne_zero]
  unfold Representation.centralHeckeOperator
  simp_rw [hφ]
  rw [finsum_eq_single _ 1]
  · have hmem : (QuotientGroup.mk 1 : Multiplicative ℤ ⧸ Subgroup.center _) ∈
        QuotientGroup.mk '' ((fun _ : Multiplicative ℤ => (1 : ℂ)) ⁻¹' {1}) := ⟨1, rfl, rfl⟩
    rw [measureReal_def, Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one,
      Complex.ofReal_one, one_smul]
  · intro w hw
    have : (fun _ : Multiplicative ℤ => (1 : ℂ)) ⁻¹' {w} = ∅ := by ext; simp [Ne.symm hw]
    rw [this, Set.image_empty, measureReal_def, measure_empty, ENNReal.toReal_zero,
      Complex.ofReal_zero, zero_smul]

/-- On `D₃` (trivial centre, `G/Z` has six points), trivial representation, counting measure on
`G/Z`, `f = ch_{{r 1, r 2}}`: `π(f) 1 = 2`, the fibre's image being two points. -/
theorem centralHeckeOperator_dihedral_pair :
    (trivial ℂ (DihedralGroup 3) ℂ).centralHeckeOperator Measure.count
      (Set.indicator {r 1, r 2} 1) 1 = 2 := by
  unfold Representation.centralHeckeOperator
  have hne : (QuotientGroup.mk (r 1) : DihedralGroup 3 ⧸ Subgroup.center (DihedralGroup 3)) ≠
      QuotientGroup.mk (r 2) := fun h => by
    have : (r 1)⁻¹ * r 2 = (1 : DihedralGroup 3) := dihedral3_center_coe ⟨_, QuotientGroup.eq.mp h⟩
    exact absurd this (by decide)
  rw [indicator_smul_trivial, finsum_image_indicator _ _ _ _ one_ne_zero, Set.image_pair,
    count_real_pair hne]
  norm_num

/-- `π(0) = 0` for the `H_ω(G)`-action. -/
theorem centralHeckeOperator_zero {G V : Type*} [Group G] [MeasurableSpace G] [AddCommGroup V]
    [Module ℂ V] (μ : Measure (G ⧸ Subgroup.center G)) (ρ : Representation ℂ G V) (v : V) :
    ρ.centralHeckeOperator μ 0 v = 0 := by
  unfold Representation.centralHeckeOperator
  refine (finsum_eq_single _ 0 fun w hw => ?_).trans (smul_zero _)
  have : (fun g => (0 : G → ℂ) g • ρ g v) ⁻¹' {w} = ∅ := by
    ext g; simp [Ne.symm hw]
  rw [this, Set.image_empty, measureReal_def, measure_empty, ENNReal.toReal_zero,
    Complex.ofReal_zero, zero_smul]

/-- `1 ∈ V_{ω₂,1}` for `ρ₂`: `ℤ` acts on `ℂ` through `ω₂`. -/
theorem one_mem_centralGenEigenspace_rhoTwo :
    (1 : ℂ) ∈ (rhoC two).centralGenEigenspace (omegaC two) 1 := by
  refine (Submodule.mem_iInf _).mpr fun z => ?_
  rw [Module.End.mem_genEigenspace_nat, pow_one, LinearMap.mem_ker, LinearMap.sub_apply,
    rhoC_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero, smul_eq_mul]
  rfl

/-- `1 ∉ V_{ω₃,1}` for `ρ₂`. -/
theorem one_notMem_centralGenEigenspace_three :
    (1 : ℂ) ∉ (rhoC two).centralGenEigenspace (omegaC three) 1 := by
  intro h
  have := (Submodule.mem_iInf _).mp h z₁
  rw [Module.End.mem_genEigenspace_nat, pow_one, LinearMap.mem_ker, LinearMap.sub_apply,
    rhoC_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero, smul_eq_mul,
    chiTwo_z₁, omegaThree_z₁] at this
  norm_num at this

/-- `V_{ω,0} = 0`. -/
theorem centralGenEigenspace_zero {G F W : Type*} [Group G] [CommRing F] [AddCommGroup W]
    [Module F W] (ρ : Representation F G W) (ω : Subgroup.center G →* Fˣ) :
    ρ.centralGenEigenspace ω 0 = ⊥ := by
  refine eq_bot_iff.mpr fun v hv => (Submodule.mem_bot F).mpr ?_
  have := (Submodule.mem_iInf _).mp hv 1
  rwa [Module.End.mem_genEigenspace_nat, pow_zero, LinearMap.mem_ker, Module.End.one_apply] at this

/-- `1 ∈ V_{ω₂,∞}` for `ρ₂`. -/
theorem one_mem_centralMaxGenEigenspace_rhoTwo :
    (1 : ℂ) ∈ (rhoC two).centralMaxGenEigenspace (omegaC two) :=
  Submodule.mem_iSup_of_mem 1 one_mem_centralGenEigenspace_rhoTwo

/-- `V_{ω₃,∞} = 0` for `ρ₂`: `(ρ₂(1) - 3)ⁿ = (-1)ⁿ` kills no nonzero vector. -/
theorem one_notMem_centralMaxGenEigenspace_three :
    (1 : ℂ) ∉ (rhoC two).centralMaxGenEigenspace (omegaC three) := by
  have key : ∀ n : ℕ, ∀ v ∈ (rhoC two).centralGenEigenspace (omegaC three) n, v = 0 := by
    intro n v hv
    have := (Submodule.mem_iInf _).mp hv z₁
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at this
    have hE : rhoC two (z₁ : Multiplicative ℤ) - ((omegaC three z₁ : ℂˣ) : ℂ) • 1 =
        (-1 : ℂ) • (1 : Module.End ℂ ℂ) := by
      ext
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, rhoC_apply,
        chiTwo_z₁, omegaThree_z₁, smul_eq_mul]
      norm_num
    rw [hE, smul_pow, one_pow, LinearMap.smul_apply, Module.End.one_apply] at this
    exact (smul_eq_zero.mp this).resolve_left (pow_ne_zero _ (by norm_num))
  have hle : ⨆ n : ℕ, (rhoC two).centralGenEigenspace (omegaC three) n ≤ ⊥ :=
    iSup_le fun n v hv => (Submodule.mem_bot ℂ).mpr (key n v hv)
  exact fun h => one_ne_zero ((Submodule.mem_bot ℂ).mp (hle h))

/-- `ρ_c` is an `ω_c`-representation. -/
theorem isCentralCharRep_rhoC (c : ℂˣ) : (rhoC c).IsCentralCharRep (omegaC c) :=
  eq_top_iff.mpr fun v _ => (Submodule.mem_iInf _).mpr fun z => by
    rw [Module.End.mem_genEigenspace_nat, pow_one, LinearMap.mem_ker, LinearMap.sub_apply,
      rhoC_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero, smul_eq_mul]
    rfl

/-- `ρ₂ ⊕ ρ₃`, on which `Z` acts by the two characters `ω₂ ≠ ω₃`, is an `ω`-representation for
neither. -/
theorem not_isCentralCharRep_prod :
    ¬ ((rhoC two).prod (rhoC three)).IsCentralCharRep (omegaC two) ∧
      ¬ ((rhoC two).prod (rhoC three)).IsCentralCharRep (omegaC three) := by
  constructor
  · intro h
    have hm : ((0 : ℂ), (1 : ℂ)) ∈ ((rhoC two).prod (rhoC three)).centralGenEigenspace
        (omegaC two) 1 := by rw [show _ = ⊤ from h]; exact Submodule.mem_top
    have := (Submodule.mem_iInf _).mp hm z₁
    rw [Module.End.mem_genEigenspace_nat, pow_one, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
    have h2 := congrArg Prod.snd this
    simp [rhoC_apply, chiThree_z₁, omegaTwo_z₁] at h2
  · intro h
    have hm : ((1 : ℂ), (0 : ℂ)) ∈ ((rhoC two).prod (rhoC three)).centralGenEigenspace
        (omegaC three) 1 := by rw [show _ = ⊤ from h]; exact Submodule.mem_top
    have := (Submodule.mem_iInf _).mp hm z₁
    rw [Module.End.mem_genEigenspace_nat, pow_one, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
    have h2 := congrArg Prod.fst this
    simp [rhoC_apply, chiTwo_z₁, omegaThree_z₁] at h2

/-- `f(n) = 2⁻ⁿ` is not in `Ind_ℤ^ℤ ρ₂` (`χ₂` is): `f(hg) ≠ ρ₂(h) f(g)`. -/
theorem chiInv_notMem_smoothInducedSpace :
    (fun g => (chi two g : ℂ)⁻¹) ∉
      (⊤ : Subgroup (Multiplicative ℤ)).smoothInductionSpace sigmaTwo := by
  intro hf
  have key := Submodule.iSup_induction _ (motive := fun f : Multiplicative ℤ → ℂ =>
    ∀ (h : (⊤ : Subgroup (Multiplicative ℤ))) g, f (h * g) = sigmaTwo h (f g)) hf
    (fun K f hf => hf.1) (fun _ _ => by simp) (fun f₁ f₂ h₁ h₂ h g => by simp [h₁, h₂])
  have := key ⟨ofAdd 1, Subgroup.mem_top _⟩ 1
  simp only [mul_one, sigmaTwo_apply, map_one, Units.val_one, inv_one] at this
  rw [chi_ofAdd_one] at this
  norm_num [two] at this

/-- On `ℤ/2` with the indiscrete topology (only open subgroup `⊤`), `δ_1 ∉ Ind_1^G 1`: it
satisfies `f(hg) = f(g)` for `h ∈ {1}` but is not right-invariant under any compact open
subgroup. -/
theorem indicator_notMem_smoothInducedSpace_indiscrete :
    Set.indicator {1} 1 ∉ (⊥ : Subgroup IndiscreteZ2).smoothInductionSpace
      (trivial ℂ (⊥ : Subgroup IndiscreteZ2) ℂ) := by
  intro hf
  have key := Submodule.iSup_induction _ (motive := fun f : IndiscreteZ2 → ℂ =>
    ∀ g k, f (g * k) = f g) hf
    (fun K f hf g k => hf.2 g k (IndiscreteZ2.mem_of_isOpen K.1 K.2.2 k))
    (fun _ _ => rfl) (fun f₁ f₂ h₁ h₂ g k => by simp only [Pi.add_apply, h₁ g k, h₂ g k])
  have := key 1 IndiscreteZ2.gen
  rw [one_mul, Set.indicator_of_notMem (s := ({1} : Set IndiscreteZ2))
      (by decide : IndiscreteZ2.gen ∉ ({1} : Set IndiscreteZ2)),
    Set.indicator_of_mem (Set.mem_singleton 1)] at this
  exact zero_ne_one this

/-- `(R_1 χ₂)(0) = χ₂(1) = 2` on `Ind_ℤ^ℤ ρ₂`. -/
theorem smoothInducedRep_chiTwo :
    ((⊤ : Subgroup (Multiplicative ℤ)).smoothInducedRep sigmaTwo (ofAdd 1)
      ⟨_, chiTwo_mem_smoothInducedSpace⟩ : Multiplicative ℤ → ℂ) 1 = 2 := by
  show ((chi two (1 * ofAdd 1) : ℂˣ) : ℂ) = 2
  rw [one_mul, chi_ofAdd_one]
  rfl

/-- `(R_1 δ_0)(-1) = δ_0(0) = 1` on `Ind_{0}^ℤ 1`. -/
theorem smoothInducedRep_delta :
    ((⊥ : Subgroup (Multiplicative ℤ)).smoothInducedRep (trivial ℂ _ ℂ) (ofAdd 1)
      ⟨_, delta_mem_smoothInducedSpace⟩ : Multiplicative ℤ → ℂ) (ofAdd (-1)) = 1 := by
  show Set.indicator {1} 1 (ofAdd (-1) * ofAdd 1 : Multiplicative ℤ) = (1 : ℂ)
  rw [Set.indicator_of_mem (s := ({1} : Set (Multiplicative ℤ)))
    (by decide : (ofAdd (-1) * ofAdd 1 : Multiplicative ℤ) = 1)]
  rfl

/-- `(R_1 χ₂)(0) = χ₂(1) = 2` on `c-Ind_ℤ^ℤ ρ₂`. -/
theorem compactInducedRep_chiTwo :
    ((⊤ : Subgroup (Multiplicative ℤ)).compactInducedRep sigmaTwo (ofAdd 1)
      ⟨_, chiTwo_mem_inducedSpace⟩ : Multiplicative ℤ → ℂ) 1 = 2 := by
  show ((chi two (1 * ofAdd 1) : ℂˣ) : ℂ) = 2
  rw [one_mul, chi_ofAdd_one]
  rfl

/-- `(R_1 δ_0)(-1) = δ_0(0) = 1` on `c-Ind_{0}^ℤ 1`. -/
theorem compactInducedRep_delta :
    ((⊥ : Subgroup (Multiplicative ℤ)).compactInducedRep (trivial ℂ _ ℂ) (ofAdd 1)
      ⟨_, delta_mem_inducedSpace⟩ : Multiplicative ℤ → ℂ) (ofAdd (-1)) = 1 := by
  show Set.indicator {1} 1 (ofAdd (-1) * ofAdd 1 : Multiplicative ℤ) = (1 : ℂ)
  rw [Set.indicator_of_mem (s := ({1} : Set (Multiplicative ℤ)))
    (by decide : (ofAdd (-1) * ofAdd 1 : Multiplicative ℤ) = 1)]
  rfl

/-- The unitary character `ρ_{-1}` of `ℤ` (compact modulo its centre) is square-integrable
modulo `Z`. -/
theorem isSquareIntegrableModCenter_negOne :
    (rhoC (-1)).IsSquareIntegrableModCenter (omegaC (-1)) (Measure.dirac (QuotientGroup.mk 1)) :=
  ⟨⟨⟨compactOpenBasis_of_discrete, fun v => ⟨⊥, isOpen_discrete _, fun k hk => by
      rw [Subgroup.mem_bot.1 hk, map_one, Module.End.one_apply]⟩⟩, fun K _ _ => inferInstance⟩,
    isCentralCharRep_rhoC (-1), fun z => norm_chi_negOne z,
    fun v l => ⟨fun _ => ‖(l : Module.Dual ℂ ℂ) v‖, fun g => by
      simp only [Representation.smoothMatrixCoeff, Representation.smoothPairing_apply]
      rw [rhoC_apply, ← smul_eq_mul, map_smul, norm_smul, norm_chi_negOne, one_mul],
      memLp_const _⟩⟩

/-- The zero representation with the non-unitary central character `ω₂` is not
square-integrable modulo `Z` (`|ω₂(1)| = 2 ≠ 1`), although all its matrix coefficients vanish. -/
theorem not_isSquareIntegrableModCenter_zero :
    ¬ (trivial ℂ (Multiplicative ℤ) PUnit).IsSquareIntegrableModCenter (omegaC two)
      (Measure.dirac (QuotientGroup.mk 1)) := fun h => by
  have := h.2.2.1 z₁
  rw [omegaTwo_z₁, Complex.norm_two] at this
  norm_num at this

/-- The trivial representation of `D_∞` (trivial centre, `ω = 1`) is not square-integrable
modulo `Z` for the counting measure on the infinite `G/Z`: the coefficient `c_{1,id}` is the
constant `1`, not in `L²`. This fails through the `L²` conjunct only. -/
theorem not_isSquareIntegrableModCenter_dihedral0 :
    ¬ (trivial ℂ (DihedralGroup 0) ℂ).IsSquareIntegrableModCenter 1 Measure.count := by
  intro h
  let l : (trivial ℂ (DihedralGroup 0) ℂ).smoothDual :=
    ⟨LinearMap.id, ⊥, isOpen_discrete _, fun k hk => by
      rw [Subgroup.mem_bot.1 hk, map_one, Module.End.one_apply]⟩
  obtain ⟨φ, hφ, hL⟩ := h.2.2.2 1 l
  have h1 : φ = fun _ => 1 := funext fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hφ g]
    simp [Representation.smoothMatrixCoeff, Representation.smoothPairing_apply, l]
  rw [h1, memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top,
    Measure.count_apply_infinite Set.infinite_univ] at hL
  simp at hL

end HeckeModuleSanity
