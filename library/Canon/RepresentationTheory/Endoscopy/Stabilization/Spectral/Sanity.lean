import Canon.Lemmas.ComplementaryLemmas.StableEllipticBasis
import Canon.Lemmas.ComplementaryLemmas.StableMultiplicity
import Canon.RepresentationTheory.Endoscopy.Stabilization.Spectral

noncomputable section

open MeasureTheory ComplexConjugate Polynomial Representation TraceFormula Endoscopy

namespace StabilizationSpectralSanity

/-- The coordinate characters on `ℂ²`. -/
abbrev b2 : Module.Basis (Fin 2) ℂ (Module.Dual ℂ (Fin 2 → ℂ)) :=
  (Pi.basisFun ℂ (Fin 2)).dualBasis

/-- Central characters `ζ`, `ζ⁻¹` on `ℂˣ`. -/
abbrev ωex : Fin 2 → ℂˣ →* ℂˣ := ![MonoidHom.id ℂˣ, (MonoidHom.id ℂˣ)⁻¹]

/-- All representations with central character `ζ`. -/
abbrev ωc : Fin 2 → ℂˣ →* ℂˣ := fun _ => MonoidHom.id ℂˣ

/-- Character functions `x ↦ x`, `x ↦ x²` on `ℂˣ`. -/
abbrev θex : Fin 2 → ℂˣ → ℂ := ![fun x => (x : ℂ), fun x => (x : ℂ) ^ 2]

local notation "γ₀" => ((0 : Module.End ℝ ℝ) - (3 : ℝ) • (1 : Module.End ℝ ℝ))

local notation "vS" => ![![(1 : ℂ), Complex.I], ![1, -Complex.I]]

local notation "Fc" =>
  Submodule.span ℂ (Set.range fun π : centralCharacterFiber ωc (MonoidHom.id ℂˣ) => b2 π)

local notation "wS" => ![![(1 : ℂ), 0], ![1, 1]]

local notation "eS" => ![fun x : ℝ => (Real.exp x : ℂ), fun x : ℝ => (Real.exp (-x) : ℂ)]

theorem pi_b2 (f : Fin 2 → ℂ) : LinearMap.pi b2 f = f :=
  funext fun i => by simp

theorem ker_pi_b2 : LinearMap.ker (LinearMap.pi b2) = ⊥ := by
  ext f
  rw [LinearMap.mem_ker, pi_b2, Submodule.mem_bot]

theorem inv_id_ne : (MonoidHom.id ℂˣ)⁻¹ ≠ MonoidHom.id ℂˣ := by
  intro h
  have := congrArg (fun χ : ℂˣ →* ℂˣ => ((χ (Units.mk0 2 two_ne_zero) : ℂˣ) : ℂ)) h
  simp only [MonoidHom.inv_apply, MonoidHom.id_apply, Units.val_inv_eq_inv_val,
    Units.val_mk0] at this
  norm_num at this

theorem vS_linearIndependent : LinearIndependent ℂ vS := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  have ht : t = -s := by linear_combination h0
  subst ht
  have hs : s * (2 * Complex.I) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 hs with hs | hs
  · exact ⟨hs, by simp [hs]⟩
  · exact absurd hs (mul_ne_zero two_ne_zero Complex.I_ne_zero)

theorem invariantFourierTransform_apply {H 𝓘 : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup 𝓘] [Module ℂ 𝓘] (fG : H →ₗ[ℂ] 𝓘) (hfG : Function.Surjective fG)
    (I : Module.Dual ℂ H) (hI : LinearMap.ker fG ≤ LinearMap.ker I) (f : H) :
    invariantFourierTransform fG hfG I hI (fG f) = I f := by
  rw [invariantFourierTransform, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ f).symm,
    Submodule.liftQ_apply]

theorem exp_mul_conj_exp_neg (x : ℝ) : Complex.exp ↑x * conj (Complex.exp (-↑x)) = 1 := by
  rw [← Complex.exp_conj, map_neg, Complex.conj_ofReal, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero]

theorem not_integrable_one_volume : ¬ Integrable (fun _ : ℝ => (1 : ℂ)) volume := by
  rw [integrable_const_iff]
  simp only [one_ne_zero, false_or]
  intro h
  have := h.measure_univ_lt_top
  rw [Real.volume_univ] at this
  exact lt_irrefl _ this

/-- Of a representation with central character `ζ` and one with `ζ⁻¹`, only the first is in
`Π(G, ζ)`. -/
theorem centralCharacterFiber_example : centralCharacterFiber ωex (MonoidHom.id ℂˣ) = {0} := by
  ext π
  fin_cases π
  · simp [centralCharacterFiber]
  · simp [centralCharacterFiber, inv_id_ne]

/-- `F(G, ζ)` contains the character of `π ∈ Π(G, ζ)` and not that of `π` of central character
`ζ⁻¹`. -/
theorem characterDistributions_example :
    b2 0 ∈ characterDistributions b2 ωex (MonoidHom.id ℂˣ) ∧
      b2 1 ∉ characterDistributions b2 ωex (MonoidHom.id ℂˣ) := by
  refine ⟨Submodule.subset_span ⟨⟨0, rfl⟩, rfl⟩, fun h => ?_⟩
  have hle : characterDistributions b2 ωex (MonoidHom.id ℂˣ) ≤
      LinearMap.ker (Module.Dual.eval ℂ (Fin 2 → ℂ) (Pi.single 1 1)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨π, hπ⟩, rfl⟩
    have h' : π ∈ centralCharacterFiber ωex (MonoidHom.id ℂˣ) := hπ
    rw [centralCharacterFiber_example, Set.mem_singleton_iff] at h'
    subst h'
    simp
  have := hle h
  simp at this

/-- Degenerate: no representation has central character `ζ`, so `F(G, ζ) = span ∅ = 0`. -/
theorem characterDistributions_degenerate :
    characterDistributions b2 (fun _ => (MonoidHom.id ℂˣ)⁻¹) (MonoidHom.id ℂˣ) =
      Submodule.span ℂ ∅ := by
  unfold characterDistributions
  congr 1
  exact Set.range_eq_empty_iff.2 ⟨fun π => inv_id_ne π.2⟩

theorem hΘc : LinearIndependent ℂ fun π : centralCharacterFiber ωc (MonoidHom.id ℂˣ) => b2 π :=
  b2.linearIndependent.comp _ Subtype.val_injective

theorem mem_b2_zero : b2 0 ∈ Fc :=
  Submodule.subset_span ⟨⟨0, rfl⟩, rfl⟩

/-- The virtual character of an irreducible character `Θ_π` is its character function `θ_π`. -/
theorem virtualCharacter_single :
    virtualCharacter hΘc θex ⟨b2 0, mem_b2_zero⟩ =
      Finsupp.linearCombination ℂ (fun π : centralCharacterFiber ωc (MonoidHom.id ℂˣ) => θex π)
        (Finsupp.single ⟨0, rfl⟩ 1) := by
  simp only [virtualCharacter, LinearMap.comp_apply]
  rw [hΘc.repr_eq_single ⟨0, rfl⟩ _ rfl]

/-- `Θ(Θ_0 - 2Θ_1, 2) = 2 - 2 · 2² = -6`. -/
theorem virtualCharacter_example
    (hD : b2 0 - (2 : ℂ) • b2 1 ∈ Fc) :
    virtualCharacter hΘc θex ⟨_, hD⟩ (Units.mk0 2 two_ne_zero) = -6 := by
  simp only [virtualCharacter, LinearMap.comp_apply]
  rw [hΘc.repr_eq (l := Finsupp.single ⟨0, rfl⟩ 1 - Finsupp.single ⟨1, rfl⟩ 2) (by simp)]
  simp
  norm_num

/-- `f_G(D) = D(f)`: the pairing at `f_G` is `D` at `f`. -/
theorem invariantPairing_apply {H Pt : Type*} [AddCommGroup H] [Module ℂ H]
    (Θ : Pt → Module.Dual ℂ H) (D : Module.Dual ℂ H)
    (hD : LinearMap.ker (LinearMap.pi Θ) ≤ LinearMap.ker D) (f : H) :
    invariantPairing Θ D hD ((LinearMap.pi Θ).rangeRestrict f) = D f :=
  invariantFourierTransform_apply _ _ _ _ f

/-- For `D = Θ_0 + 3Θ_1` and `f = (1, 1)`: `f_G(D) = 4`. -/
theorem invariantPairing_example :
    invariantPairing b2 (b2 0 + (3 : ℂ) • b2 1) (by rw [ker_pi_b2]; exact bot_le)
      ((LinearMap.pi b2).rangeRestrict fun _ => 1) = 4 := by
  rw [invariantPairing_apply]
  simp
  norm_num

theorem weylDiscriminant_γ₀ :
    Representation.weylDiscriminant (MonoidHom.id (Module.End ℝ ℝ)) γ₀ = 4 := by
  simp only [Representation.weylDiscriminant, MonoidHom.id_apply, LinearMap.charpoly_sub_smul,
    LinearMap.charpoly_zero, Module.finrank_self, pow_one, X_comp, add_comp, C_comp]
  rw [trailingCoeff_eq_coeff_zero] <;> norm_num [coeff_add, coeff_X_zero, coeff_one_zero,
    coeff_C_zero]

/-- `I(D, γ₀) = |D(γ₀)|^{1/2} Θ(D, γ₀) = √4 · 1 = 2`. -/
theorem normalizedCharacter_γ₀ :
    normalizedCharacter (MonoidHom.id (Module.End ℝ ℝ)) Real.nnabs (fun _ => 1) γ₀ =
        ((NNReal.sqrt 4 : ℝ) : ℂ) ∧
      normalizedCharacter (MonoidHom.id (Module.End ℝ ℝ)) Real.nnabs (fun _ => 1) γ₀ = 2 := by
  have h4 : Real.nnabs 4 = 4 := NNReal.eq (by rw [Real.coe_nnabs]; norm_num)
  have hs : NNReal.sqrt 4 = 2 := by
    rw [show (4 : NNReal) = 2 ^ 2 by norm_num, NNReal.sqrt_sq]
  simp only [normalizedCharacter, weylDiscriminant_γ₀, h4, mul_one, hs]
  norm_num

/-- `I_ell(D, ·)` with elliptic set `{γ₀}` is `2` at `γ₀` and `0` elsewhere. -/
theorem ellipticNormalizedCharacter_example :
    ellipticNormalizedCharacter (MonoidHom.id (Module.End ℝ ℝ)) Real.nnabs {γ₀} (fun _ => 1) =
      Set.indicator {γ₀} fun _ => 2 := by
  funext γ
  by_cases h : γ = γ₀
  · subst h
    rw [ellipticNormalizedCharacter, Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), normalizedCharacter_γ₀.2]
  · rw [ellipticNormalizedCharacter, Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 h),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 h)]

/-- With two classes carrying the same stable orbital integral `f_0 + f_1`, `SI` is the diagonal. -/
theorem stableInvariantSpace_example :
    stableInvariantSpace (fun _ : Fin 2 => b2 0 + b2 1) =
        LinearMap.range (LinearMap.pi fun _ : Fin 2 => b2 0 + b2 1) ∧
      (fun _ => 1 : Fin 2 → ℂ) ∈ stableInvariantSpace (fun _ : Fin 2 => b2 0 + b2 1) ∧
      (Pi.single 0 1 : Fin 2 → ℂ) ∉ stableInvariantSpace (fun _ : Fin 2 => b2 0 + b2 1) := by
  refine ⟨rfl, LinearMap.mem_range.2 ⟨Pi.single 0 1, funext fun i => by simp⟩, ?_⟩
  intro h
  obtain ⟨f, hf⟩ := LinearMap.mem_range.1 h
  have h0 := congrFun hf 0
  have h1 := congrFun hf 1
  simp at h0 h1
  have := h0.symm.trans h1
  norm_num at this

/-- `f_0 + f_1` is stable, the character `f_0` is not. -/
theorem stableSubspace_example :
    b2 0 + b2 1 ∈ stableSubspace (fun _ : Unit => b2 0 + b2 1) ⊤ ∧
      b2 0 ∉ stableSubspace (fun _ : Unit => b2 0 + b2 1) ⊤ := by
  simp only [stableSubspace, Submodule.mem_inf, Submodule.mem_top, true_and,
    Submodule.mem_dualAnnihilator]
  refine ⟨fun f hf => by simpa using congrFun (LinearMap.mem_ker.1 hf) (), fun h => ?_⟩
  have := h ![1, -1] (LinearMap.mem_ker.2 (funext fun _ => by simp))
  simp at this

/-- A stable form outside the ambient space `W` is not in `SD`/`SF`. -/
theorem stableSubspace_not_mem_of_not_mem :
    b2 0 + b2 1 ∉ stableSubspace (fun _ : Unit => b2 0 + b2 1) (Submodule.span ℂ {b2 0}) := by
  intro h
  simp only [stableSubspace, Submodule.mem_inf, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h.1
  have := LinearMap.congr_fun hc (Pi.single 1 1)
  simp at this

/-- With elliptic set `{0}`: `δ_0 ∈ I_cusp`, `δ_1 ∉ I_cusp`. -/
theorem cuspidalInvariantSpace_example :
    cuspidalInvariantSpace b2 {0} ≤ LinearMap.range (LinearMap.pi b2) ∧
      (Pi.single 0 1 : Fin 2 → ℂ) ∈ cuspidalInvariantSpace b2 {0} ∧
      (Pi.single 1 1 : Fin 2 → ℂ) ∉ cuspidalInvariantSpace b2 {0} := by
  refine ⟨inf_le_left, Submodule.mem_inf.2 ⟨LinearMap.mem_range.2 ⟨Pi.single 0 1, pi_b2 _⟩, ?_⟩,
    fun h => ?_⟩
  · rw [LinearMap.mem_ker]
    funext ⟨i, hi⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hi
    simp [LinearMap.funLeft_apply, hi]
  · have := congrFun (LinearMap.mem_ker.1 (Submodule.mem_inf.1 h).2) ⟨1, by simp⟩
    simp [LinearMap.funLeft_apply] at this

/-- `H_cusp` with elliptic set `{0}`: `f = (1, 0)` is cuspidal, `f = (0, 1)` is not. -/
theorem cuspidalHeckeSpace_example :
    (Pi.single 0 1 : Fin 2 → ℂ) ∈ cuspidalHeckeSpace b2 {0} ∧
      (Pi.single 1 1 : Fin 2 → ℂ) ∉ cuspidalHeckeSpace b2 {0} := by
  simp only [cuspidalHeckeSpace, Submodule.mem_comap, pi_b2]
  exact ⟨cuspidalInvariantSpace_example.2.1, cuspidalInvariantSpace_example.2.2⟩

/-- `SI_cusp` is the image of the cuspidal functions only: `f^G = f_1` kills `H_cusp`, while
`f^G = f_0` does not; `SI` itself contains `1` in both cases. -/
theorem cuspidalStableSpace_example :
    (fun _ => 1 : Unit → ℂ) ∈ cuspidalStableSpace b2 (fun _ : Unit => b2 0) {0} ∧
      (fun _ => 1 : Unit → ℂ) ∉ cuspidalStableSpace b2 (fun _ : Unit => b2 1) {0} ∧
      (fun _ => 1 : Unit → ℂ) ∈ stableInvariantSpace (fun _ : Unit => b2 1) := by
  refine ⟨Submodule.mem_map.2 ⟨Pi.single 0 1, cuspidalHeckeSpace_example.1,
    funext fun _ => by simp⟩, fun h => ?_,
    LinearMap.mem_range.2 ⟨Pi.single 1 1, funext fun _ => by simp⟩⟩
  obtain ⟨f, hf, hf1⟩ := Submodule.mem_map.1 h
  have h1 : f 1 = 0 := by
    have := congrFun (LinearMap.mem_ker.1 (Submodule.mem_inf.1 (Submodule.mem_comap.1 hf)).2)
      ⟨1, by simp⟩
    simpa [LinearMap.funLeft_apply, pi_b2] using this
  have := congrFun hf1 ()
  simp [h1] at this

/-- `(1, i)`, `(1, -i)` (with `n = 1`, counting measure) are an orthogonal basis of their span. -/
theorem stableEllipticBasis_nonempty :
    Nonempty (StableEllipticBasis (Submodule.span ℂ (Set.range vS)) 1 Measure.count (Fin 2)) :=
  ⟨{ S := vS
     basis := Module.Basis.span vS_linearIndependent
     basis_apply := fun φ => by funext δ; simp [Module.Basis.span_apply]
     memLp := fun φ => by simp
     orthogonal := by
       intro φ φ' h
       fin_cases φ <;> fin_cases φ' <;>
         first | exact absurd rfl h | simp [integral_count, Fin.sum_univ_two] }⟩

/-- Non-instance: `(1, 0)`, `(1, 1)` is a basis of `ℂ²` but not orthogonal. -/
theorem stableEllipticBasis_S_ne
    (B : StableEllipticBasis (Submodule.span ℂ (Set.range wS)) 1 Measure.count (Fin 2)) :
    B.S ≠ wS := by
  intro h
  have := B.orthogonal (show (0 : Fin 2) ≠ 1 by decide)
  rw [h] at this
  simp [integral_count, Fin.sum_univ_two] at this

/-- Non-instance: `(e^x, e^{-x})` on `ℝ` with Lebesgue measure (`n = 1`) is not the family of a
`StableEllipticBasis`. The pointwise product `e^x · conj(e^{-x}) = 1` makes the Bochner integral in
`orthogonal` vanish for want of integrability, but the two functions are not square-integrable. -/
theorem stableEllipticBasis_S_ne_exp
    (B : StableEllipticBasis (Submodule.span ℂ (Set.range eS)) 1 volume (Fin 2)) :
    B.S ≠ eS := by
  intro h
  have h0 := B.memLp 0
  have h1 := (B.memLp 1).star
  rw [h] at h0 h1
  refine not_integrable_one_volume ((h0.integrable_mul h1).congr
    (Filter.Eventually.of_forall fun x => ?_))
  simp [exp_mul_conj_exp_neg]

/-- `f^G(φ_0)` for `f^G = (0, 1)`: `∫ f^G S_ell(φ_0, ·) = 0 · 1 + 1 · i = i` (no conjugation). -/
theorem stableTransform_example
    (B : StableEllipticBasis (Submodule.span ℂ (Set.range vS)) 1 Measure.count (Fin 2))
    (hB : B.S = vS) :
    B.stableTransform Set.univ b2 (Pi.single 1 1) 0 = Complex.I := by
  simp [StableEllipticBasis.stableTransform, hB, integral_count, Fin.sum_univ_two]

/-- Degenerate: no elliptic classes, `f^G(φ) = 0`. -/
theorem stableTransform_empty
    (B : StableEllipticBasis (Submodule.span ℂ (Set.range vS)) 1 Measure.count (Fin 2))
    (f : Fin 2 → ℂ) (φ : Fin 2) : B.stableTransform ∅ b2 f φ = 0 := by
  simp [StableEllipticBasis.stableTransform]

theorem mem_trx : Complex.I • b2 0 + b2 1 ∈ Fc :=
  add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, rfl⟩, rfl⟩))
    (Submodule.subset_span ⟨⟨1, rfl⟩, rfl⟩)

/-- `f'(φ') = i Θ_0 + Θ_1` gives `Δ(φ', π_0) = i`. -/
theorem characterTransferFactor_example :
    characterTransferFactor hΘc (fun _ : Unit => Complex.I • b2 0 + b2 1) (fun _ => mem_trx) ()
      ⟨0, rfl⟩ = Complex.I := by
  unfold characterTransferFactor spectralTransferFactor
  rw [hΘc.repr_eq (l := Finsupp.single ⟨0, rfl⟩ Complex.I + Finsupp.single ⟨1, rfl⟩ 1)
    (by simp)]
  simp [Subtype.ext_iff]

/-- (28.4): `f'(φ') = Σ_π Δ(φ', π) f_G(π)`. -/
theorem characterTransferFactor_expansion {V Φ' Rep Z : Type*} [AddCommGroup V] [Module ℂ V]
    [Group Z] {Θ : Rep → Module.Dual ℂ V} {ω : Rep → Z →* ℂˣ} {ζ : Z →* ℂˣ}
    (hΘ : LinearIndependent ℂ fun π : centralCharacterFiber ω ζ => Θ π)
    (tr : Φ' → Module.Dual ℂ V)
    (htr : ∀ φ', tr φ' ∈ Submodule.span ℂ (Set.range fun π : centralCharacterFiber ω ζ => Θ π))
    (φ' : Φ') :
    Finsupp.linearCombination ℂ (fun π : centralCharacterFiber ω ζ => Θ π)
      (characterTransferFactor hΘ tr htr φ') = tr φ' :=
  hΘ.linearCombination_repr ⟨tr φ', htr φ'⟩

/-- For characters with the values `(0, 2)`, `(1, 0)` and multiplicities `1`, `2`, the function
`S_ell(φ, ·)` with the elliptic set `{1}` is `1 · 2 + 2 · 0 = 2` at `1` and `0` at `0`, where
`S(φ, 0) = 2`. -/
theorem ellipticStableCharacter_example (φ) :
    ComplementaryLemmas.StableMultiplicity.pair.ellipticStableCharacter {1} φ =
      Set.indicator {1} fun _ => 2 := by
  funext γ
  fin_cases γ <;>
    simp [StableMultiplicity.ellipticStableCharacter, ComplementaryLemmas.StableMultiplicity.pair,
      Finsupp.sum_fintype]

/-- Degenerate: with no elliptic classes `S_ell(φ, ·) = 0`. -/
theorem ellipticStableCharacter_empty (φ) :
    ComplementaryLemmas.StableMultiplicity.pair.ellipticStableCharacter ∅ φ = 0 := by
  funext γ
  simp [StableMultiplicity.ellipticStableCharacter]

end StabilizationSpectralSanity

namespace ComplementaryLemmas.StableEllipticBasis

/-- The functions `S_ell(φ, ·)` are orthogonal on the conjugacy classes: if `c` sends a conjugacy
class to its stable class and the measure `dγ = ν` has the image `n(δ) dδ`, then the integral of
`S_ell(φ, c γ)` times the conjugate of `S_ell(φ', c γ)` is `0`. -/
theorem integral_conjugacyClasses {Γ Δ Φ : Type*} [MeasurableSpace Γ] [MeasurableSpace Δ]
    {SIcusp : Submodule ℂ (Δ → ℂ)} {n : Δ → ℕ+} {μ : Measure Δ} {ν : Measure Γ} {c : Γ → Δ}
    (B : StableEllipticBasis SIcusp n μ Φ) (hc : Measurable c) (hn : Measurable fun δ => (n δ : ℕ))
    (hν : ν.map c = μ.withDensity fun δ => ((n δ : ℕ) : NNReal)) {φ φ' : Φ} (h : φ ≠ φ') :
    ∫ γ, B.S φ (c γ) * conj (B.S φ' (c γ)) ∂ν = 0 := by
  have hn' : Measurable fun δ => ((n δ : ℕ) : NNReal) := measurable_from_nat.comp hn
  have hS : ∀ φ, AEStronglyMeasurable (B.S φ) μ := fun φ => by
    have h1 : Measurable fun δ => (((√(n δ : ℕ) : ℝ) : ℂ))⁻¹ :=
      (measurable_from_nat (f := fun m : ℕ => (((√(m : ℝ) : ℝ) : ℂ))⁻¹)).comp hn
    refine (h1.aestronglyMeasurable.mul (B.memLp φ).1).congr (.of_forall fun δ => ?_)
    have : (√(n δ : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Pi.mul_apply]
    rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 this)]
  rw [← integral_map (f := fun δ => B.S φ δ * conj (B.S φ' δ)) hc.aemeasurable, hν,
    integral_withDensity_eq_integral_smul hn']
  · simpa [NNReal.smul_def] using B.orthogonal h
  · rw [hν]
    exact ((hS φ).mul (Complex.continuous_conj.comp_aestronglyMeasurable (hS φ'))).mono_ac
      (withDensity_absolutelyContinuous _ _)

/-- For the points `T` of an anisotropic torus over a non-archimedean local field, the smooth
characters are the functions `S_ell(φ, ·)`. -/
theorem exists_compactTorus {T : Type*} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
    [CompactSpace T] [TotallyDisconnectedSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : Measure T) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] :
    ∃ B : StableEllipticBasis (cuspidalSpace T) 1 μ (SmoothCharacter T),
      B.S = fun χ t => (χ.1 t : ℂ) :=
  ⟨compactTorus μ, rfl⟩

/-- In the group of order three let `g` and `g⁻¹` be stably conjugate, as they are in `S₃`. The
stable classes `{1}` and `{g, g⁻¹}` hold `n = 1, 2` conjugacy classes, and the stable characters are
`1` and the sum of the two others, with the values `2, -1`. They are functions `S_ell(φ, ·)`. -/
theorem exists_orderThree :
    ∃ B : StableEllipticBasis (⊤ : Submodule ℂ (Fin 2 → ℂ)) ![1, 2] Measure.count (Fin 2),
      B.S = ![![1, 1], ![2, -1]] := by
  have hli : LinearIndependent ℂ ![![(1 : ℂ), 2], ![2, -2]] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    have ht : t = 0 := by linear_combination (1 / 3 : ℂ) * h0 - (1 / 6 : ℂ) * h1
    exact ⟨by linear_combination h0 - 2 * ht, ht⟩
  refine ⟨{ S := ![![1, 1], ![2, -1]]
            basis := (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).map
              Submodule.topEquiv.symm
            basis_apply := fun φ => ?_
            memLp := fun φ => by simp
            orthogonal := fun φ φ' h => ?_ }, rfl⟩
  · funext δ
    fin_cases φ <;> fin_cases δ <;> simp
  · fin_cases φ <;> fin_cases φ' <;>
      first | exact absurd rfl h | simp [integral_count, Fin.sum_univ_two, map_ofNat]

/-- The function `S_ell(φ, ·)` itself need not lie in `SI_cusp(G, ζ)`. -/
theorem exists_notMem :
    ∃ (I : Submodule ℂ (Fin 2 → ℂ)) (B : StableEllipticBasis I ![1, 2] Measure.count Unit),
      B.S () ∉ I := by
  let v : Unit → Fin 2 → ℂ := fun _ => ![1, 2]
  have hv : LinearIndependent ℂ v :=
    LinearIndependent.of_subsingleton () fun h => by simpa [v] using congrFun h 0
  refine ⟨Submodule.span ℂ (Set.range v), ⟨fun _ _ => 1, .span hv, fun φ => ?_, fun φ => by simp,
    fun φ φ' h => (h rfl).elim⟩, fun h => ?_⟩
  · funext δ
    fin_cases δ <;> simp [Module.Basis.span_apply, v]
  · have h' : (fun _ : Fin 2 => (1 : ℂ)) ∈ Submodule.span ℂ (Set.range v) := h
    rw [show Set.range v = {![1, 2]} from Set.range_const] at h'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h'
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
    rw [h0] at h1
    norm_num at h1

end ComplementaryLemmas.StableEllipticBasis
