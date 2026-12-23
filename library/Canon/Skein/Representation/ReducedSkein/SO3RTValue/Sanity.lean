import Canon.Skein.Representation.ReducedSkein.SO3RTValue
import Canon.Models.EmptyCable
import Canon.Models.MirrorObstruction.TameBalls
import Canon.Models.SurgeryPresentation

noncomputable section

namespace SO3RTValueTests

open Set LaurentPolynomial QuadraticMap EmptyCableModel SurgeryPresentationModel
open scoped Manifold TensorProduct

local notation "δ" => (-T 2 - T (-2) : ℤ[T;T⁻¹])

/-- ABSOLUTE, every `N`: `ω_N = Σ_{i<(N-1)/2} Δ_i S_i`, `Δ_i = S_i(-A² - A⁻²)`, is a half Kirby
colour (the bracket values of the round unknot coloured `S_i`, from its built cables).
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem isHalfKirbyColor_eval (N : ℕ) :
    Kauffman.IsHalfKirbyColor N (∑ i ∈ Finset.range ((N - 1) / 2),
      Polynomial.C ((Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)).eval δ) *
        Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)) :=
  ⟨_, fun _ _ => isUnknotBracketValue_eval _, rfl⟩

/-- `N = 5`: `ω_5 = 1 + (-A² - A⁻²) z` (`S_0 = 1`, `S_1 = z`, `⟨S_1⟩ = -A² - A⁻²`).
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem isHalfKirbyColor_five :
    Kauffman.IsHalfKirbyColor 5 (1 + Polynomial.C δ * Polynomial.X) := by
  convert isHalfKirbyColor_eval 5 using 1
  simp [Finset.sum_range_succ]

/-- `N = 3` (the printed regime, `N` odd): `ω` is a half Kirby colour for `N = 3`
iff `ω = 1` (`ω_3 = ⟨S_0⟩ S_0`, `⟨S_0⟩ = ⟨1⟩_U = 1`, the empty cable). So the standing junk value
`0` and the reading `⟨S_0⟩ = -A² - A⁻²` (one circle for `S_0`) are both refused.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem isHalfKirbyColor_three_iff (w : Polynomial ℤ[T;T⁻¹]) :
    Kauffman.IsHalfKirbyColor 3 w ↔ w = 1 := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    have h0 := hd 0 (by simp)
    simp only [Nat.cast_zero, Polynomial.Chebyshev.S_zero] at h0
    rw [Kauffman.IsUnknotBracketValue, isMultiBracketValue_one_iff] at h0
    simp [h0]
  · rintro rfl
    refine ⟨fun _ => 1, fun i hi => ?_, by simp⟩
    rw [show i = 0 by simpa using hi, Nat.cast_zero, Polynomial.Chebyshev.S_zero,
      Kauffman.IsUnknotBracketValue, isMultiBracketValue_one_iff]

/-- `N = 1`: the printed sum `Σ_{i=0}^{(N-3)/2}` is empty, `ω_1 = 0`, and nothing
else is a half Kirby colour for `N = 1`.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem isHalfKirbyColor_one_iff (w : Polynomial ℤ[T;T⁻¹]) :
    Kauffman.IsHalfKirbyColor 1 w ↔ w = 0 := by
  constructor
  · rintro ⟨d, -, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun _ => 0, by simp, by simp⟩

/-- A non-example: the reading with `(N - 3)/2 + 1` terms truncated in `ℕ`
(one term `⟨S_0⟩ S_0 = 1` at `N = 1`) is not the relation: `1` is not a half Kirby colour for
`N = 1`.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem not_isHalfKirbyColor_one_one : ¬ Kauffman.IsHalfKirbyColor 1 1 := by
  rw [isHalfKirbyColor_one_iff]
  exact one_ne_zero

/-- For every `ζ`: `RT^ζ(S³) = 1` at the empty presentation: every
value is `1` (the numerator is the bracket of the empty link, and `n_± = 0`).
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem empty_value_eq_one {ζ : ℂˣ} {v : ℂ}
    (hv : (FramedLink.empty (ℝ × ℝ × ℝ)).IsSO3ReshetikhinTuraevValueAt ∅ emptyLinkingMatrix ζ v) :
    v = 1 := by
  obtain ⟨w, c, cp, cn, -, hc, -, -, rfl⟩ := hv
  rw [(empty_isMultiBracketValue_iff _ c).1 hc]
  have h0 : emptyLinkingMatrix.1 = 0 := rfl
  simp only [h0, toQuadraticForm'_map_zero, sigPos_zero, sigNeg_zero, pow_zero, mul_one,
    map_one, div_one]

/-- For `N = 3`: at every `ζ` with `ord(ζ²) = 3`, `RT^ζ(S³) = 1` is THE value of the
empty presentation: `v` is a value iff `v = 1` (`ω_3 = 1`, and `U_±` coloured `1` have the value
`1`). A wrong value (`0`, the standing function's where `c ↦ c · [∅]` is not bijective) is refused.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem empty_value_iff_of_three {ζ : ℂˣ} (hζ : orderOf ((ζ : ℂ) ^ 2) = 3) (v : ℂ) :
    (FramedLink.empty (ℝ × ℝ × ℝ)).IsSO3ReshetikhinTuraevValueAt ∅ emptyLinkingMatrix ζ v ↔
      v = 1 := by
  refine ⟨empty_value_eq_one, ?_⟩
  rintro rfl
  refine ⟨1, 1, 1, 1, ?_, (empty_isMultiBracketValue_iff _ 1).2 rfl,
    (isMultiBracketValue_one_iff _ 1).2 rfl, (isMultiBracketValue_one_iff _ 1).2 rfl, ?_⟩
  · rw [hζ]
    exact (isHalfKirbyColor_three_iff 1).2 rfl
  · simp

/-- At the named root `ζ₃ = e^{2πi/3}` (`N = 3`): `RT^{ζ₃}(S³)` has the value `1`
and no other; `0` and `2` are refused.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem empty_value_zeta3 :
    (FramedLink.empty (ℝ × ℝ × ℝ)).IsSO3ReshetikhinTuraevValueAt ∅ emptyLinkingMatrix zeta3 1 ∧
      ¬ (FramedLink.empty (ℝ × ℝ × ℝ)).IsSO3ReshetikhinTuraevValueAt ∅ emptyLinkingMatrix
        zeta3 0 ∧
      ¬ (FramedLink.empty (ℝ × ℝ × ℝ)).IsSO3ReshetikhinTuraevValueAt ∅ emptyLinkingMatrix
        zeta3 2 := by
  refine ⟨(empty_value_iff_of_three orderOf_zeta3_sq 1).2 rfl, fun h => ?_, fun h => ?_⟩
  · exact zero_ne_one (empty_value_eq_one h)
  · have := empty_value_eq_one h
    norm_num at this

/-- See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem empty_value_of_exists (hE : Kauffman.BracketValueExists) (ζ : ℂˣ) :
    (FramedLink.empty (ℝ × ℝ × ℝ)).IsSO3ReshetikhinTuraevValueAt ∅ emptyLinkingMatrix ζ 1 := by
  obtain ⟨v, hv⟩ := FramedLink.exists_isSO3ReshetikhinTuraevValueAt hE _ ∅ emptyLinkingMatrix ζ
  rwa [empty_value_eq_one hv] at hv

/-- `N = 3`: `RT^ζ(S¹ × S²) = 1` for the `0`-framed round unknot, all of it
surgered (linking matrix `(0)`), at every `ζ` with `ord(ζ²) = 3`: `v` is a value iff `v = 1`
(`⟨U, 1⟩ = 1`).
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem unknot_value_iff_of_three {ζ : ℂˣ} (hζ : orderOf ((ζ : ℂ) ^ 2) = 3) (v : ℂ) :
    FramedLink.unknot.IsSO3ReshetikhinTuraevValueAt univ unknotLinkingMatrix ζ v ↔ v = 1 := by
  constructor
  · rintro ⟨w, c, cp, cn, hw, hc, hcp, hcn, rfl⟩
    rw [hζ, isHalfKirbyColor_three_iff] at hw
    subst hw
    simp only [mem_univ, if_true] at hc
    rw [isMultiBracketValue_one_iff] at hc
    rw [isMultiBracketValue_one_iff] at hcp hcn
    simp [hc, hcp, hcn]
  · rintro rfl
    refine ⟨1, 1, 1, 1, ?_, ?_, (isMultiBracketValue_one_iff _ 1).2 rfl,
      (isMultiBracketValue_one_iff _ 1).2 rfl, by simp⟩
    · rw [hζ]
      exact (isHalfKirbyColor_three_iff 1).2 rfl
    · simp only [mem_univ, if_true]
      exact (isMultiBracketValue_one_iff _ 1).2 rfl

/-- See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem unknot_value_of_exists (hE : Kauffman.BracketValueExists) (ζ : ℂˣ) :
    FramedLink.unknot.IsSO3ReshetikhinTuraevValueAt univ unknotLinkingMatrix ζ
      (eval₂ (Int.castRingHom ℂ) ζ (∑ i ∈ Finset.range ((orderOf ((ζ : ℂ) ^ 2) - 1) / 2),
        ((Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)).eval δ) ^ 2)) := by
  set w := ∑ i ∈ Finset.range ((orderOf ((ζ : ℂ) ^ 2) - 1) / 2),
    Polynomial.C ((Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)).eval δ) *
      Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ) with hw
  obtain ⟨cp, hcp⟩ := Kauffman.exists_isMultiBracketValue hE FramedLink.positiveUnknot
    (⨂ₜ[ℤ[T;T⁻¹]] _, w)
  obtain ⟨cn, hcn⟩ := Kauffman.exists_isMultiBracketValue hE FramedLink.negativeUnknot
    (⨂ₜ[ℤ[T;T⁻¹]] _, w)
  have hs : w.eval δ = ∑ i ∈ Finset.range ((orderOf ((ζ : ℂ) ^ 2) - 1) / 2),
      ((Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)).eval δ) ^ 2 := by
    simp only [hw, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, _root_.sq]
  have hc := isUnknotBracketValue_eval w
  rw [Kauffman.IsUnknotBracketValue, hs] at hc
  refine ⟨w, ∑ i ∈ Finset.range ((orderOf ((ζ : ℂ) ^ 2) - 1) / 2),
    ((Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)).eval δ) ^ 2, cp, cn, isHalfKirbyColor_eval _, ?_,
    hcp, hcn, ?_⟩
  · simpa only [mem_univ, if_true] using hc
  · have h0 : unknotLinkingMatrix.1 = 0 := rfl
    simp only [h0, toQuadraticForm'_map_zero, sigPos_zero, sigNeg_zero, pow_zero, mul_one,
      div_one]

/-- See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem unknot_value_five (hE : Kauffman.BracketValueExists) {ζ : ℂˣ}
    (hζ : orderOf ((ζ : ℂ) ^ 2) = 5) :
    FramedLink.unknot.IsSO3ReshetikhinTuraevValueAt univ unknotLinkingMatrix ζ
      (eval₂ (Int.castRingHom ℂ) ζ (T 4 + 3 + T (-4))) := by
  convert unknot_value_of_exists hE ζ using 3
  have h : (T 2 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have h4 : (T 4 : ℤ[T;T⁻¹]) = T 2 ^ 2 := by rw [T_pow]; norm_num
  have h4' : (T (-4) : ℤ[T;T⁻¹]) = T (-2) ^ 2 := by rw [T_pow]; norm_num
  rw [hζ]
  simp only [show (5 - 1) / 2 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_zero, Nat.cast_one, Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_one,
    Polynomial.eval_one, Polynomial.eval_X, h4, h4']
  linear_combination (-2 : ℤ[T;T⁻¹]) * h

section Maps

open unitInterval
open scoped ContDiff

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
variable {P : FramedLink (ℝ × ℝ × ℝ)} {M : Type*}
  [TopologicalSpace M] {e : M ≃ₜ P.surgery} [ChartedSpace HM M] [FiniteDimensional ℝ EM]
  [IsManifold IM ∞ M] [SecondCountableTopology M] [Fact (Module.finrank ℝ EM = 3)]
  {o : ManifoldOrientation IM M} {ζ : ℂˣ}

/-- `RT0` exercised: at `N = 3`, every `RT0` `f` of `M ≅ S³_P` sends the class of a link `L₀`
presented by the `0`-framed round unknot, all of it surgered (`M ≅ S¹ × S²`), to `1`. CONDITIONAL
on the presentation `hL` (no closed 3-manifold with its charts is built here).
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-the-map-rt0-s-m-c. -/
theorem isSO3RTMap_apply_of_unknot {f : Kauffman.skeinModule M o ℂ ζ →ₗ[ℂ] ℂ}
    (hf : Kauffman.IsSO3RTMap P e o ζ f) (hζ : orderOf ((ζ : ℂ) ^ 2) = 3) {L₀ : FramedLink M}
    (hL : P.IsSurgeryImage e FramedLink.unknot univ L₀) :
    f (Submodule.Quotient.mk (.single (Quot.mk _ L₀) 1)) = 1 :=
  (unknot_value_iff_of_three hζ _).1 (hf.2 _ _ unknotLinkingMatrix L₀ hL)

/-- `RTc` exercised: at `N = 3`, every twisted map `g` of an `RT0` sends the class of a link `L₀`
presented by the round unknot, all of it surgered, to the sign `(-1)^{c(L₀)}`. CONDITIONAL on the
presentation `hL`.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-the-maps-rtc-s-m-c-and-identification-of-central-characters. -/
theorem isSO3RTTwistedMap_apply_of_unknot [PathConnectedSpace M]
    {c : Additive (PathConnectedSpace.FundamentalGroup M) →+ ZMod 2}
    {f g : Kauffman.skeinModule M o ℂ ζ →ₗ[ℂ] ℂ} (hg : Kauffman.IsSO3RTTwistedMap P e o ζ f c g)
    (hζ : orderOf ((ζ : ℂ) ^ 2) = 3) {L₀ : FramedLink M}
    (hL : P.IsSurgeryImage e FramedLink.unknot univ L₀) :
    g (Submodule.Quotient.mk (.single (Quot.mk _ L₀) 1)) =
      (-1) ^ (∑ k, c (.ofMul (FundamentalGroup.Concat.mk (((PathConnectedSpace.somePath _ _).trans
        ((L₀.toFun k).comp ⟨fun θ => (θ, ⟨1 / 2, by norm_num, by norm_num⟩,
          ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩).circleLoop).trans
        (PathConnectedSpace.somePath _ _).symm)))).val := by
  rw [hg.2, isSO3RTMap_apply_of_unknot hg.1 hζ hL, mul_one]

/-- Some positively oriented ball of space lies outside the solid tori of a link.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-the-map-rt0-s-m-c. -/
theorem exists_mem_isotopicBalls_exterior (P : FramedLink (ℝ × ℝ × ℝ)) :
    ∃ β ∈ isotopicBalls (ℝ × ℝ × ℝ) euclideanChart, ∀ x, β x ∈ P.exterior := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ k x, ‖P.toFun k x‖ ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_iUnion fun k =>
      isCompact_range (P.toFun k).continuous).isBounded.exists_norm_le
    exact ⟨R, fun k x => hR _ (mem_iUnion.2 ⟨k, mem_range_self x⟩)⟩
  let v : ℝ × ℝ × ℝ := (|R| + 2, 0, 0)
  refine ⟨⟨fun x => x.1 + v, by fun_prop⟩, ⟨⟨fun q => q.2.1 + (q.1 : ℝ) • v, by fun_prop⟩,
    fun t => ⟨⟨fun x => (2 : ℝ) • x.1 + (t : ℝ) • v, by fun_prop⟩, ?_, ?_⟩, fun x => ?_,
    fun x => ?_⟩, fun x hx => ?_⟩
  · exact ((Homeomorph.addRight ((t : ℝ) • v)).isEmbedding.comp
      (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isEmbedding).comp
        Topology.IsEmbedding.subtypeVal
  · ext1 x
    show x.1 + (t : ℝ) • v = (2 : ℝ) • ((1 / 2 : ℝ) • x.1) + (t : ℝ) • v
    rw [smul_smul]
    norm_num
  · show x.1 + ((0 : I) : ℝ) • v = x.1
    simp
  · show x.1 + ((1 : I) : ℝ) • v = x.1 + v
    simp
  · obtain ⟨k, y, -, hy⟩ := mem_iUnion.1 hx
    have h1 := hR k y
    rw [hy] at h1
    have h2 : |x.1.1 + (|R| + 2)| ≤ R := (norm_fst_le (x.1 + v)).trans h1
    have h3 : -1 ≤ x.1.1 := x.2.1.1
    have h4 := le_abs_self R
    have h5 := le_abs_self (x.1.1 + (|R| + 2))
    linarith

/-- The orientation of `M` enters: of two orientations without a common ball chart up to isotopy,
such as two opposite ones, at most one has an `RT0` for a given presentation of `M` by surgery.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-the-map-rt0-s-m-c. -/
theorem not_isSO3RTMap_and {o' : ManifoldOrientation IM M}
    (h : ∀ β ∈ SkeinCube.orientedCharts o, ∀ β' ∈ SkeinCube.orientedCharts o',
      β' ∉ isotopicBalls M β) :
    ¬ ((∃ f, Kauffman.IsSO3RTMap P e o ζ f) ∧ ∃ f, Kauffman.IsSO3RTMap P e o' ζ f) := by
  rintro ⟨⟨f, hf, -⟩, g, hg, -⟩
  obtain ⟨β, hβ, hP⟩ := exists_mem_isotopicBalls_exterior P
  have hc : Continuous fun x => (Quot.mk P.SurgeryGlue (.inl ⟨β x, hP x⟩) : P.surgery) :=
    OnePoint.continuous_coe.comp (continuous_quot_mk.comp
      (continuous_inl.comp (β.continuous.subtype_mk hP)))
  let β' : C(SkeinCube, M) := ⟨_, e.symm.continuous.comp hc⟩
  have hβ' : ∀ x, ∃ h, e (β' x) = (Quot.mk P.SurgeryGlue (.inl ⟨β x, h⟩) : P.surgery) :=
    fun x => ⟨hP x, e.apply_symm_apply _⟩
  obtain ⟨β₁, h₁, hi₁⟩ := hf β hβ β' hβ'
  obtain ⟨β₂, h₂, hi₂⟩ := hg β hβ β' hβ'
  exact h β₁ h₁ β₂ h₂ (SkeinCube.isotopicBalls_trans hi₁ (SphereDiscSizing.isotopicBalls_symm hi₂))

end Maps

end SO3RTValueTests
