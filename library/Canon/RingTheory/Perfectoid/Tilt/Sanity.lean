import Canon.RingTheory.Perfectoid.Tilt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Instances.ZMod

open CategoryTheory Filter Topology

namespace PerfectoidTiltSanity

/-- Where `addSeq x y` is `p`-power compatible, the sum has coordinates `addSeq x y`. -/
theorem coeff_add_of_compat {R : Type*} [CommRing R] [TopologicalSpace R] {p : ℕ} [Fact p.Prime]
    (x y : PerfectoidTilt R p)
    (hc : ∀ j, PerfectoidTilt.addSeq x y (j + 1) ^ p = PerfectoidTilt.addSeq x y j) (i : ℕ) :
    PerfectoidTilt.coeff i (x + y) = PerfectoidTilt.addSeq x y i := by
  have h : PerfectoidTilt.add x y = (⟨PerfectoidTilt.addSeq x y, hc⟩ : Perfection R p) :=
    dif_pos hc
  show PerfectoidTilt.coeff i (PerfectoidTilt.add x y) = _
  rw [h]
  rfl

/-- `(x⁽ᵐ⁺ⁿ⁾)^{pⁿ} = x⁽ᵐ⁾`. -/
theorem coeff_pow_p_pow {R : Type*} [CommRing R] {p : ℕ} (x : PerfectoidTilt R p) (m n : ℕ) :
    PerfectoidTilt.coeff (m + n) x ^ p ^ n = PerfectoidTilt.coeff m x :=
  Perfection.coeffMonoidHom_pow_p_pow' (M := R) x m n

/-- `(x⁽ⁿ⁺¹⁾)ᵖ = x⁽ⁿ⁾`. -/
theorem coeff_pow_p {R : Type*} [CommRing R] {p : ℕ} (x : PerfectoidTilt R p) (n : ℕ) :
    PerfectoidTilt.coeff (n + 1) x ^ p = PerfectoidTilt.coeff n x :=
  Perfection.coeffMonoidHom_pow_p' (M := R) x n

/-- In characteristic `p` (with a Hausdorff topology) the tilt sum is coordinatewise, i.e. the
tilt is Mathlib's perfection ring. -/
theorem coeff_add_of_charP {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (x y : PerfectoidTilt R p) (i : ℕ) :
    PerfectoidTilt.coeff i (x + y) = PerfectoidTilt.coeff i x + PerfectoidTilt.coeff i y := by
  have key : ∀ j, PerfectoidTilt.addSeq x y j =
      PerfectoidTilt.coeff j x + PerfectoidTilt.coeff j y := by
    intro j
    have hseq : (fun n => (PerfectoidTilt.coeff (j + n) x + PerfectoidTilt.coeff (j + n) y) ^ p ^ n)
        = fun _ => PerfectoidTilt.coeff j x + PerfectoidTilt.coeff j y := by
      funext n
      rw [add_pow_char_pow, coeff_pow_p_pow, coeff_pow_p_pow]
    unfold PerfectoidTilt.addSeq
    rw [hseq]
    exact tendsto_const_nhds.limUnder_eq
  have hc : ∀ j, PerfectoidTilt.addSeq x y (j + 1) ^ p = PerfectoidTilt.addSeq x y j := by
    intro j
    rw [key, key, add_pow_char, coeff_pow_p, coeff_pow_p]
  rw [coeff_add_of_compat x y hc, key]

/-- `2^(3^(n+1)) = 8` in `ℤ/9ℤ`. -/
theorem two_pow_three_pow (n : ℕ) : (2 : ZMod 9) ^ 3 ^ (n + 1) = 8 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ 3 (n + 1), pow_mul, ih]; decide

/-- The tilt sum `1 + 1` in `(ℤ/9ℤ)♭` is computed by the limits `2^(3ⁿ) → 8`. -/
theorem addSeq_one_one (j : ℕ) : PerfectoidTilt.addSeq (1 : PerfectoidTilt (ZMod 9) 3) 1 j = 8 := by
  unfold PerfectoidTilt.addSeq
  simp only [map_one]
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [one_add_one_eq_two, two_pow_three_pow]

/-- In the tilt of discrete `ℤ/9ℤ` at `p = 3`, `1 + 1` is the constant sequence `-1`, not the
coordinatewise sum `2` (which is not even `3`-power compatible). -/
theorem coeff_one_add_one (i : ℕ) :
    PerfectoidTilt.coeff i ((1 : PerfectoidTilt (ZMod 9) 3) + 1) = -1 := by
  rw [coeff_add_of_compat _ _ (fun j => by rw [addSeq_one_one, addSeq_one_one]; decide),
    addSeq_one_one]
  decide

/-- The tilt of discrete `ℤ/9ℤ` at `p = 3` has characteristic `3`: `1 + 1 + 1 = 0`. -/
theorem coeff_one_add_one_add_one (i : ℕ) :
    PerfectoidTilt.coeff i ((1 + 1 : PerfectoidTilt (ZMod 9) 3) + 1) = 0 := by
  have h : ∀ j, PerfectoidTilt.addSeq (1 + 1 : PerfectoidTilt (ZMod 9) 3) 1 j = 0 := by
    intro j
    unfold PerfectoidTilt.addSeq
    simp only [coeff_one_add_one, map_one, neg_add_cancel]
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (zero_pow (pow_ne_zero _ three_ne_zero)).symm
  rw [coeff_add_of_compat _ _ (fun j => by rw [h, h]; decide), h]

/-- The compatible system of cube roots `(8, 2, 8^{1/9}, …)` in `ℝ`. -/
noncomputable def cubeRootsOfEight : PerfectoidTilt ℝ 3 :=
  (⟨fun n => (8 : ℝ) ^ ((1 : ℝ) / 3 ^ n), fun n => by
    show ((8 : ℝ) ^ ((1 : ℝ) / 3 ^ (n + 1))) ^ 3 = (8 : ℝ) ^ ((1 : ℝ) / 3 ^ n)
    rw [← Real.rpow_natCast ((8 : ℝ) ^ ((1 : ℝ) / 3 ^ (n + 1))) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp⟩ : Perfection ℝ 3)

/-- The sharp map is the zeroth coordinate: `(8, 2, 8^{1/9}, …)♯ = 8`. -/
theorem sharp_cubeRootsOfEight : PerfectoidTilt.sharp cubeRootsOfEight = 8 := by
  show (8 : ℝ) ^ ((1 : ℝ) / 3 ^ 0) = 8
  simp only [pow_zero, ne_eq, one_ne_zero, not_false_eq_true, div_self, Real.rpow_one]

/-- The sharp map is not additive: in the tilt of discrete `ℤ/9ℤ`, `(1 + 1)♯ = -1 ≠ 1♯ + 1♯`. -/
theorem sharp_one_add_one_ne :
    PerfectoidTilt.sharp ((1 : PerfectoidTilt (ZMod 9) 3) + 1) ≠
      PerfectoidTilt.sharp (1 : PerfectoidTilt (ZMod 9) 3) +
        PerfectoidTilt.sharp (1 : PerfectoidTilt (ZMod 9) 3) := by
  rw [PerfectoidTilt.sharp, coeff_one_add_one, map_one]
  decide

/-- The ideal `(p) ⊆ W(A)` is primitive of degree 1 as soon as `A` contains a pseudo-uniformizer
(`ξ = p + [ϖ]·0`; the trivial untilt). -/
theorem isPrimitiveOfDegreeOne_span_p {R : Type*} [CommRing R] [TopologicalSpace R] (p : ℕ)
    [Fact p.Prime] (A : Subring R) (ϖ : R) (hϖ : IsPseudoUniformizer ϖ) (hA : ϖ ∈ A) :
    (Ideal.span {(p : WittVector p A)}).IsPrimitiveOfDegreeOne A :=
  ⟨⟨ϖ, hA⟩, hϖ, 0, by rw [mul_zero, add_zero]⟩

/-- Over a nontrivial discrete ring (no pseudo-uniformizer) no ideal is primitive of degree 1. -/
theorem not_isPrimitiveOfDegreeOne_of_discrete {R : Type*} [CommRing R] [Nontrivial R]
    [TopologicalSpace R] [DiscreteTopology R] (p : ℕ) [Fact p.Prime] (A : Subring R)
    (I : Ideal (WittVector p A)) : ¬ I.IsPrimitiveOfDegreeOne A := by
  rintro ⟨ϖ, hϖ, -⟩
  unfold IsPseudoUniformizer IsTopologicallyNilpotent at hϖ
  obtain ⟨hu, hn⟩ := hϖ
  rw [nhds_discrete, tendsto_pure] at hn
  obtain ⟨n, hn⟩ := hn.exists
  exact (hu.pow n).ne_zero hn

/-- A pseudo-uniformizer of `ℚ_p` has norm `< 1`. -/
theorem norm_lt_one_of_isPseudoUniformizer {p : ℕ} [Fact p.Prime] {ϖ : ℚ_[p]}
    (hϖ : IsPseudoUniformizer ϖ) : ‖ϖ‖ < 1 := by
  unfold IsPseudoUniformizer IsTopologicallyNilpotent at hϖ
  obtain ⟨n, hn⟩ := (hϖ.2.norm.eventually
    (gt_mem_nhds (by simp only [norm_zero, zero_lt_one] : ‖(0 : ℚ_[p])‖ < 1))).exists
  have hn' : ‖ϖ‖ ^ n < 1 := by simpa only [norm_pow] using hn
  exact lt_of_not_ge fun h1 => absurd hn' (not_lt.2 (one_le_pow₀ h1))

/-- The residue field `ℤ_p/p` of `ℚ_p` is almost zero as a `ℤ_p`-module. -/
theorem isAlmostZero_residueField (p : ℕ) [hp : Fact p.Prime] :
    Module.IsAlmostZero (PadicInt.subring p)
      (PadicInt.subring p ⧸ Ideal.span {(p : PadicInt.subring p)}) := by
  intro ϖ hϖ m
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hle : ‖(ϖ : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    have := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (ϖ : ℚ_[p]) 0).1
      (by simpa only [zpow_ofNat, pow_zero] using norm_lt_one_of_isPseudoUniformizer hϖ)
    simpa only [ge_iff_le, zero_sub, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one] using this
  have hmem : ϖ ∈ Ideal.span {(p : PadicInt.subring p)} := by
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨(ϖ : ℚ_[p]) / p, ?_⟩, ?_⟩
    · rw [PadicInt.mem_subring_iff, norm_div, Padic.norm_p, div_inv_eq_mul]
      calc ‖(ϖ : ℚ_[p])‖ * p ≤ (p : ℝ)⁻¹ * p := by gcongr
        _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hp.out.ne_zero)
    · apply Subtype.ext
      show (ϖ : ℚ_[p]) / p * (p : ℚ_[p]) = ϖ
      exact div_mul_cancel₀ _ hp0
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Ideal.mul_mem_right a _ hmem

/-- `ℤ_p/p²` is not almost zero: the pseudo-uniformizer `p` does not kill it. -/
theorem not_isAlmostZero_quotient_sq (p : ℕ) [hp : Fact p.Prime] :
    ¬ Module.IsAlmostZero (PadicInt.subring p)
      (PadicInt.subring p ⧸ Ideal.span {(p : PadicInt.subring p) ^ 2}) := by
  intro h
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpu : IsPseudoUniformizer ((p : PadicInt.subring p) : ℚ_[p]) := by
    rw [Subring.coe_natCast]
    unfold IsPseudoUniformizer IsTopologicallyNilpotent
    refine ⟨isUnit_iff_ne_zero.2 hp0, tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_⟩
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have h1 := h _ hpu (Submodule.Quotient.mk 1)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
    at h1
  obtain ⟨a, ha⟩ := h1
  have h2 : (a : ℚ_[p]) * p ^ 2 = p := by
    have := congrArg Subtype.val ha
    simpa only [Subring.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast, smul_eq_mul,
      mul_one] using this
  have h3 : (a : ℚ_[p]) * p = 1 := mul_right_cancel₀ hp0 (by linear_combination h2)
  have h4 := congrArg norm h3
  rw [norm_mul, Padic.norm_p, norm_one, mul_inv_eq_one₀ (by exact_mod_cast hp.out.ne_zero)] at h4
  have h5 : ‖(a : ℚ_[p])‖ ≤ 1 := a.2
  have h6 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  linarith

/-- An almost zero module becomes zero in the almost category: `M → 0` is inverted. -/
theorem isIso_almostification_map_toZero {R : Type*} [CommRing R] [TopologicalSpace R]
    (A : Subring R) (M : ModuleCat.{0} A) (hM : Module.IsAlmostZero A M) :
    IsIso ((AlmostModuleCat.almostification A).map (0 : M ⟶ ModuleCat.of A PUnit)) := by
  refine MorphismProperty.Q_inverts _ _ ⟨fun ϖ hϖ m => Subtype.ext (hM ϖ hϖ m), fun ϖ _ m => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, show ϖ • x = 0 from rfl, Submodule.Quotient.mk_zero]

/-- `0 → A` is not an almost isomorphism when `A` contains a pseudo-uniformizer (its cokernel
`A` is not almost zero): the almost category does not kill everything with zero kernel. -/
theorem not_almostIsomorphisms_zero {R : Type*} [CommRing R] [Nontrivial R] [TopologicalSpace R]
    (A : Subring R) (ϖ : A) (hϖ : IsPseudoUniformizer (ϖ : R)) :
    ¬ ModuleCat.almostIsomorphisms A (0 : ModuleCat.of A PUnit ⟶ ModuleCat.of A A) := by
  intro hW
  have h1 := hW.2 ϖ hϖ (Submodule.Quotient.mk (1 : A))
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
  simp only [ModuleCat.hom_zero, LinearMap.range_zero, smul_eq_mul, mul_one, Submodule.mem_bot]
    at h1
  unfold IsPseudoUniformizer at hϖ
  exact hϖ.1.ne_zero (by simp only [h1, ZeroMemClass.coe_zero])

/-- A finitely generated module is almost finitely generated (`N = M`, maps `id` and `ε`). -/
theorem almostFinite_of_finite {R : Type*} [CommRing R] [TopologicalSpace R] (A : Subring R)
    (B : Type*) [CommRing B] [Algebra A B] (M : Type*) [AddCommGroup M] [Module B M]
    [Module.Finite B M] : Module.AlmostFinite A B M :=
  fun ε _ => ⟨ModuleCat.of B M, inferInstanceAs (Module.Finite B M), LinearMap.id,
    algebraMap A B ε • LinearMap.id, LinearMap.comp_id _, LinearMap.id_comp _⟩

/-- A finitely presented module is almost finitely presented (`N = M`, maps `id` and `ε`). -/
theorem almostFinitePresentation_of_finitePresentation {R : Type*} [CommRing R]
    [TopologicalSpace R] (A : Subring R) (B : Type*) [CommRing B] [Algebra A B] (M : Type*)
    [AddCommGroup M] [Module B M] [Module.FinitePresentation B M] :
    Module.AlmostFinitePresentation A B M :=
  fun ε _ => ⟨ModuleCat.of B M, inferInstanceAs (Module.FinitePresentation B M), LinearMap.id,
    algebraMap A B ε • LinearMap.id, LinearMap.comp_id _, LinearMap.id_comp _⟩

/-- If every pseudo-uniformizer of `A` acts by `0` on `B` (e.g. `B = ℤ_p/p`), every `B`-module,
finitely generated or not, is almost finitely generated (`N = 0`). -/
theorem almostFinite_of_forall_algebraMap_eq_zero {R : Type*} [CommRing R] [TopologicalSpace R]
    (A : Subring R) (B : Type*) [CommRing B] [Algebra A B]
    (h : ∀ ε : A, IsPseudoUniformizer (ε : R) → algebraMap A B ε = 0) (M : Type*)
    [AddCommGroup M] [Module B M] : Module.AlmostFinite A B M :=
  fun ε hε => ⟨ModuleCat.of B PUnit, inferInstanceAs (Module.Finite B PUnit), 0, 0,
    by rw [h ε hε, zero_smul, LinearMap.zero_comp], by rw [h ε hε, zero_smul, LinearMap.zero_comp]⟩

/-- `p ∈ ℤ_p` is a pseudo-uniformizer of `ℚ_p`. -/
theorem isPseudoUniformizer_p (p : ℕ) [hp : Fact p.Prime] :
    IsPseudoUniformizer ((p : PadicInt.subring p) : ℚ_[p]) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [Subring.coe_natCast]
  unfold IsPseudoUniformizer IsTopologicallyNilpotent
  refine ⟨isUnit_iff_ne_zero.2 hp0, tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_⟩
  rw [Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- The `ℚ_p`-vector space `ℕ →₀ ℚ_p` is not finite dimensional. -/
theorem not_finite_finsupp (p : ℕ) [Fact p.Prime] : ¬ Module.Finite ℚ_[p] (ℕ →₀ ℚ_[p]) :=
  fun _ => Module.Finite.not_linearIndependent_of_infinite _
    (Finsupp.basisSingleOne : Module.Basis ℕ ℚ_[p] (ℕ →₀ ℚ_[p])).linearIndependent

/-- If `g ∘ f = p` with `N` finite, then `g` is surjective (`p` is invertible in `ℚ_p`),
so `ℕ →₀ ℚ_p` would be finite. -/
theorem finite_of_comp_eq_p (p : ℕ) [hp : Fact p.Prime] (N : ModuleCat.{0} ℚ_[p])
    [Module.Finite ℚ_[p] N] (f : (ℕ →₀ ℚ_[p]) →ₗ[ℚ_[p]] N) (g : N →ₗ[ℚ_[p]] (ℕ →₀ ℚ_[p]))
    (h : g ∘ₗ f = algebraMap (PadicInt.subring p) ℚ_[p] (p : PadicInt.subring p) •
      LinearMap.id) :
    Module.Finite ℚ_[p] (ℕ →₀ ℚ_[p]) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine Module.Finite.of_surjective g fun m => ⟨f ((p : ℚ_[p])⁻¹ • m), ?_⟩
  have := LinearMap.congr_fun h ((p : ℚ_[p])⁻¹ • m)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_natCast,
    smul_smul, mul_inv_cancel₀ hp0, one_smul] at this
  exact this

/-- Over `ℤ_p ⊆ ℚ_p` with `B = ℚ_p`, the infinite-dimensional `ℕ →₀ ℚ_p` is not almost finitely
generated: for `ε = p`, `g ∘ f = p` is bijective, so `g` is onto from a finite module. -/
theorem not_almostFinite_finsupp (p : ℕ) [Fact p.Prime] :
    ¬ Module.AlmostFinite (PadicInt.subring p) ℚ_[p] (ℕ →₀ ℚ_[p]) := by
  intro h
  obtain ⟨N, hN, f, g, hgf, -⟩ := h _ (isPseudoUniformizer_p p)
  exact not_finite_finsupp p (finite_of_comp_eq_p p N f g hgf)

/-- Over `ℤ_p ⊆ ℚ_p` with `B = ℚ_p`, `ℕ →₀ ℚ_p` is not almost finitely presented: for `ε = p`,
`g ∘ f = p` is bijective, so `g` is onto from a finitely presented module. -/
theorem not_almostFinitePresentation_finsupp (p : ℕ) [Fact p.Prime] :
    ¬ Module.AlmostFinitePresentation (PadicInt.subring p) ℚ_[p] (ℕ →₀ ℚ_[p]) := by
  intro h
  obtain ⟨N, hN, f, g, hgf, -⟩ := h _ (isPseudoUniformizer_p p)
  exact not_finite_finsupp p (finite_of_comp_eq_p p N f g hgf)

/-- A perfectoid Tate ring is sousperfectoid (`R̃ = R`, `ι = id`). -/
theorem isSousperfectoid_of_perfectoid (R : Type) [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [IsTateRing R] [IsUniformHuberRing R]
    (p : ℕ)
    (h : ∃ ϖ : R, IsPseudoUniformizer ϖ ∧ (∃ c ∈ powerBounded R, (p : R) = ϖ ^ p * c) ∧
      (∀ x ∈ powerBounded R, ∃ y ∈ powerBounded R, ∃ c ∈ powerBounded R, x = y ^ p + ϖ ^ p * c) ∧
      (∀ y ∈ powerBounded R, (∃ c ∈ powerBounded R, y ^ p = ϖ ^ p * c) →
        ∃ d ∈ powerBounded R, y = ϖ * d)) :
    IsSousperfectoid R p :=
  ⟨{ carrier := R, exists_pseudoUniformizer := h, ι := RingHom.id R,
     continuous_ι := continuous_id, retraction := AddMonoidHom.id R,
     retraction_mul := fun _ _ => rfl, continuous_retraction := continuous_id,
     retraction_ι := fun _ => rfl }⟩

/-- Discrete `ℤ` is not sousperfectoid: `p` would be topologically nilpotent. -/
theorem not_isSousperfectoid_int (p : ℕ) [hp : Fact p.Prime] : ¬ IsSousperfectoid ℤ p := by
  rintro ⟨w⟩
  obtain ⟨ϖ, hϖ, ⟨c, hc, hpc⟩, -⟩ := w.exists_pseudoUniformizer
  unfold IsPseudoUniformizer IsTopologicallyNilpotent at hϖ
  have h0 : Tendsto (fun n : ℕ => (p : w.carrier) ^ n) atTop (𝓝 0) := by
    intro U hU
    obtain ⟨V, hV, hVU⟩ := hc U hU
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hϖ.2.eventually_mem hV)
    refine mem_map.2 (mem_atTop_sets.2 ⟨N, fun n hn => ?_⟩)
    have hNn : N ≤ p * n := hn.trans (Nat.le_mul_of_pos_left n hp.out.pos)
    show (p : w.carrier) ^ n ∈ U
    rw [hpc, mul_pow, ← pow_mul]
    exact hVU _ (hN _ hNn) _ ⟨n, rfl⟩
  have h1 := (w.continuous_retraction.tendsto 0).comp h0
  have h2 : ∀ n : ℕ, w.retraction ((p : w.carrier) ^ n) = (p : ℤ) ^ n := fun n => by
    rw [← map_natCast w.ι p, ← map_pow, w.retraction_ι]
  rw [map_zero] at h1
  simp only [Function.comp_def, h2] at h1
  rw [nhds_discrete, tendsto_pure] at h1
  obtain ⟨n, hn⟩ := h1.exists
  exact pow_ne_zero n (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0) hn

/-- A nonzero ring with the indiscrete topology is not sousperfectoid: `ι` is continuous from an
indiscrete space into the Hausdorff `R̃`, hence constant, so `0 = r(ι 0) = r(ι 1) = 1`. -/
theorem not_isSousperfectoid_of_indiscrete {R : Type*} [CommRing R] [Nontrivial R]
    [TopologicalSpace R] [IndiscreteTopology R] (p : ℕ) : ¬ IsSousperfectoid R p := by
  rintro ⟨w⟩
  have h : w.ι 0 = w.ι 1 := ((Inseparable.all (0 : R) 1).map w.continuous_ι).eq
  apply zero_ne_one (α := R)
  rw [← w.retraction_ι 0, ← w.retraction_ι 1, h]

section NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
/-- Subsets of norm `≤ 1` of a normed field are bounded. -/
theorem isBounded_of_norm_le_one {S : Set K} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) :
    TopologicalRing.IsBounded S := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun v hv s hs => hball ?_⟩
  rw [mem_ball_zero_iff] at hv ⊢
  rw [norm_mul]
  calc ‖v‖ * ‖s‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left (hS s hs) (norm_nonneg v)
    _ < ε := by rwa [mul_one]

omit [IsUltrametricDist K] in
/-- Given `π` with `0 < ‖π‖ < 1`, an element of norm `> 1` is not power-bounded. -/
theorem not_isPowerBounded_of_one_lt {π : K} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) {x : K}
    (hx : 1 < ‖x‖) : ¬ IsPowerBounded x := by
  intro h
  obtain ⟨V, hV, hVS⟩ := h (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ1).eventually hV).exists
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖π‖ ^ m)⁻¹ hx
  have h' := hVS (π ^ m) hm (x ^ n) ⟨n, rfl⟩
  have hpos : 0 < ‖π‖ ^ m := pow_pos (norm_pos_iff.mpr hπ0) m
  rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_pow] at h'
  rw [inv_lt_iff_one_lt_mul₀' hpos] at hn
  exact lt_asymm hn h'

omit [IsUltrametricDist K] in
/-- Given `π` with `0 < ‖π‖ < 1`, `x` is power-bounded iff `‖x‖ ≤ 1`. -/
theorem isPowerBounded_iff {π : K} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) (x : K) :
    IsPowerBounded x ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => not_lt.mp fun hx => not_isPowerBounded_of_one_lt hπ0 hπ1 hx h, fun hx => ?_⟩
  apply isBounded_of_norm_le_one
  rintro _ ⟨n, rfl⟩
  show ‖x ^ n‖ ≤ 1
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg x) hx

variable (K) in
/-- The closed unit ball `K° = {‖x‖ ≤ 1}` of an ultrametric normed field, a subring. -/
def unitBall : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg b) hb
  one_mem' := by show ‖(1 : K)‖ ≤ 1; rw [norm_one]
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by show ‖(0 : K)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
  neg_mem' {a} ha := by show ‖-a‖ ≤ 1; rw [norm_neg]; exact ha

/-- For `π ∈ K°`, `(π)ⁿ ⊆ K°` is the closed ball of radius `‖π‖ⁿ`. -/
theorem mem_span_pow_iff {π : unitBall K} (hπ0 : (π : K) ≠ 0) (n : ℕ) (x : unitBall K) :
    x ∈ Ideal.span {π} ^ n ↔ ‖(x : K)‖ ≤ ‖(π : K)‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) a.2
  · intro hx
    have hpn : (π : K) ^ n ≠ 0 := pow_ne_zero n hπ0
    refine ⟨⟨(x : K) / (π : K) ^ n, ?_⟩, ?_⟩
    · show ‖(x : K) / (π : K) ^ n‖ ≤ 1
      rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.mpr hπ0) n)]
      exact hx
    · apply Subtype.ext
      rw [Subring.coe_mul, Subring.coe_pow]
      exact div_mul_cancel₀ _ hpn

/-- An ultrametric normed field with an element `0 < ‖π‖ < 1` is a Huber ring, with ring
of definition `K°` and ideal of definition `(π)`. -/
theorem isHuberRing_of_norm_lt_one {π : K} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) : IsHuberRing K := by
  let π' : unitBall K := ⟨π, hπ1.le⟩
  refine ⟨unitBall K, ?_, Ideal.span {π'}, Submodule.fg_span_singleton _, ?_⟩
  · show IsOpen {x : K | ‖x‖ ≤ 1}
    simpa only [Metric.closedBall, dist_eq_norm_sub, sub_zero] using
      IsUltrametricDist.isOpen_closedBall (0 : K) one_ne_zero
  · refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩
    · have hset : ((Ideal.span {π'} ^ n : Ideal (unitBall K)) : Set (unitBall K)) =
          Subtype.val ⁻¹' Metric.closedBall (0 : K) (‖π‖ ^ n) := by
        ext x
        rw [SetLike.mem_coe, mem_span_pow_iff (π := π') hπ0, Set.mem_preimage,
          mem_closedBall_zero_iff]
      rw [hset]
      exact (IsUltrametricDist.isOpen_closedBall _
        (pow_ne_zero n (norm_ne_zero_iff.mpr hπ0))).preimage continuous_subtype_val
    · obtain ⟨u, hu, hus⟩ := (mem_nhds_induced Subtype.val _ s).mp hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hπ1
      refine ⟨n, fun x hx => hus (hball ?_)⟩
      show dist (x : K) 0 < ε
      rw [dist_zero_right]
      exact ((mem_span_pow_iff (π := π') hπ0 n x).mp hx).trans_lt hn

omit [IsUltrametricDist K] in
/-- An element with `0 < ‖π‖ < 1` is a pseudo-uniformizer. -/
theorem isPseudoUniformizer_of_norm_lt_one {π : K} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) :
    IsPseudoUniformizer π :=
  ⟨isUnit_iff_ne_zero.mpr hπ0, tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ1⟩

/-- An ultrametric normed field with an element `0 < ‖π‖ < 1` is a Tate ring. -/
theorem isTateRing_of_norm_lt_one {π : K} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) : IsTateRing K :=
  have : IsHuberRing K := isHuberRing_of_norm_lt_one hπ0 hπ1
  ⟨π, isPseudoUniformizer_of_norm_lt_one hπ0 hπ1⟩

/-- An ultrametric normed field with an element `0 < ‖π‖ < 1` is a uniform Huber ring
(`K°` is the closed unit ball, bounded). -/
theorem isUniformHuberRing_of_norm_lt_one {π : K} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) :
    IsUniformHuberRing K :=
  have : IsHuberRing K := isHuberRing_of_norm_lt_one hπ0 hπ1
  ⟨isBounded_of_norm_le_one fun x hx => (isPowerBounded_iff hπ0 hπ1 x).mp hx⟩

omit [IsUltrametricDist K] in
/-- An algebraically closed ultrametric normed field with `0 < ‖p‖ < 1` satisfies the perfectoid
condition (Definition 6.1.1) with `ϖ = p^{1/p}`: `ϖᵖ = p`, Frobenius on `K°/p` is onto since
every element of `K°` has a `p`-th root in `K°`, and `yᵖ ∈ ϖᵖK°` forces `y ∈ ϖK°`. -/
theorem perfectoid_of_isAlgClosed [IsAlgClosed K] (p : ℕ) [hp : Fact p.Prime]
    (hp0 : (p : K) ≠ 0) (hp1 : ‖(p : K)‖ < 1) :
    ∃ ϖ : K, IsPseudoUniformizer ϖ ∧ (∃ c ∈ powerBounded K, (p : K) = ϖ ^ p * c) ∧
      (∀ x ∈ powerBounded K, ∃ y ∈ powerBounded K, ∃ c ∈ powerBounded K,
        x = y ^ p + ϖ ^ p * c) ∧
      (∀ y ∈ powerBounded K, (∃ c ∈ powerBounded K, y ^ p = ϖ ^ p * c) →
        ∃ d ∈ powerBounded K, y = ϖ * d) := by
  have hpos : 0 < p := hp.out.pos
  have hpb : ∀ x : K, x ∈ powerBounded K ↔ ‖x‖ ≤ 1 := isPowerBounded_iff hp0 hp1
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (p : K) hpos
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; exact hp0 (by rw [← hϖ, zero_pow hpos.ne'])
  have hϖ1 : ‖ϖ‖ < 1 := by
    rw [← hϖ, norm_pow] at hp1
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg ϖ) hpos.ne').mp hp1
  refine ⟨ϖ, isPseudoUniformizer_of_norm_lt_one hϖ0 hϖ1,
    ⟨1, (hpb 1).mpr norm_one.le, by rw [mul_one, hϖ]⟩, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hpos
    refine ⟨y, (hpb y).mpr ?_, 0, (hpb 0).mpr (norm_zero.le.trans zero_le_one), ?_⟩
    · have hx' := (hpb x).mp hx
      rw [← hy, norm_pow] at hx'
      exact (pow_le_one_iff_of_nonneg (norm_nonneg y) hpos.ne').mp hx'
    · rw [mul_zero, add_zero, hy]
  · rintro ⟨c, hc, hyc⟩
    have hle : ‖y‖ ≤ ‖ϖ‖ := by
      have h1 : ‖y‖ ^ p ≤ ‖ϖ‖ ^ p := by
        rw [← norm_pow, ← norm_pow, hyc, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) ((hpb c).mp hc)
      exact (pow_le_pow_iff_left₀ (norm_nonneg y) (norm_nonneg ϖ) hpos.ne').mp h1
    refine ⟨y / ϖ, (hpb _).mpr ?_, (mul_div_cancel₀ y hϖ0).symm⟩
    rw [norm_div, div_le_one (norm_pos_iff.mpr hϖ0)]
    exact hle

end NormedField

section PadicComplex

variable (p : ℕ) [hp : Fact p.Prime]

/-- `‖p‖ = p⁻¹ < 1` in `ℂ_p`. -/
theorem norm_p_padicComplex : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]

/-- `p ≠ 0` in `ℂ_p`. -/
theorem p_ne_zero_padicComplex : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

/-- `‖p‖ < 1` in `ℂ_p`. -/
theorem norm_p_lt_one_padicComplex : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_p_padicComplex]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- `ℂ_p` is a Tate ring (pseudo-uniformizer `p`). -/
theorem isTateRing_padicComplex : IsTateRing ℂ_[p] :=
  isTateRing_of_norm_lt_one (p_ne_zero_padicComplex p) (norm_p_lt_one_padicComplex p)

/-- `ℂ_p` is a uniform Huber ring (`ℂ_p° = 𝒪_{ℂ_p}` is bounded). -/
theorem isUniformHuberRing_padicComplex : IsUniformHuberRing ℂ_[p] :=
  isUniformHuberRing_of_norm_lt_one (p_ne_zero_padicComplex p) (norm_p_lt_one_padicComplex p)

/-- Inhabitant: the perfectoid field `ℂ_p` (complete, algebraically closed, `ϖ = p^{1/p}`) with
its identity splitting `ℂ_p → ℂ_p → ℂ_p` (Definition 6.3.1: perfectoid Tate rings are
sousperfectoid, `R̃ = R`). -/
noncomputable def padicComplexSplitting : SousperfectoidSplitting ℂ_[p] p where
  carrier := ℂ_[p]
  isTateRing := isTateRing_padicComplex p
  isUniformHuberRing := isUniformHuberRing_padicComplex p
  exists_pseudoUniformizer :=
    perfectoid_of_isAlgClosed p (p_ne_zero_padicComplex p) (norm_p_lt_one_padicComplex p)
  ι := RingHom.id ℂ_[p]
  continuous_ι := continuous_id
  retraction := AddMonoidHom.id ℂ_[p]
  retraction_mul _ _ := rfl
  continuous_retraction := continuous_id
  retraction_ι _ := rfl

/-- `ℂ_p` is sousperfectoid. -/
theorem isSousperfectoid_padicComplex : IsSousperfectoid ℂ_[p] p :=
  ⟨padicComplexSplitting p⟩

end PadicComplex

end PerfectoidTiltSanity
