/-
Tests and examples for the framing relations with the parameter `s = e^{h/2}`.
-/
import Canon.Skein.SeriesFramingRelation
import Canon.Skein.SkeinRelation
import Canon.Skein.Module.Sanity
import Canon.Lemmas.Skein.BallExistence
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Tests for `Skein.IsSeriesFramingRelation`

* The relation of a union with a trivial framed knot is a framing relation; in a Hausdorff
  oriented 3-manifold every framed link has one; in `ℝ³` the standard flat annulus `O` gives the
  framing relation `O + (s + s⁻¹) ∅`.
* The scalar: the coefficients `((1/2) ^ n + (-1/2) ^ n) / n!` are those of `s + s⁻¹` for the
  exponential series `s = e^{h/2}`, and `s * s⁻¹ = 1`.
* The first coefficients of a framing relation are `L ⊔ O + 2 L`, `0`, `(1/4) L`, `0`; its
  constant term is the Kauffman bracket skein relation `L ⊔ O + (A² + A⁻²) L` at `A = -1`; the
  sums of the coefficients of its first three terms are `3`, `0` and `1/4`.
* What is not a framing relation: the zero series; the constant series `L ⊔ O + 2 L`; the series
  with `L` and `L ⊔ O` exchanged, and the series `L + (s + s⁻¹) L` without a new component, in a
  Hausdorff manifold; any series, outside dimension three.
* The two links of a framing relation differ by one component.
-/

namespace Skein.SeriesFramingRelationSanity

open scoped Manifold ContDiff
open Skein.ModuleSanity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Helpers: the first coefficients of `s + s⁻¹` -/

/-- The coefficients of `1`, `h`, `h ^ 2` and `h ^ 3` in `s + s⁻¹` are `2`, `0`, `1/4` and
`0`. -/
theorem scalar_values :
    ((1 / 2 : ℂ) ^ 0 + (-1 / 2 : ℂ) ^ 0) / ((0 : ℕ).factorial : ℂ) = 2 ∧
      ((1 / 2 : ℂ) ^ 1 + (-1 / 2 : ℂ) ^ 1) / ((1 : ℕ).factorial : ℂ) = 0 ∧
      ((1 / 2 : ℂ) ^ 2 + (-1 / 2 : ℂ) ^ 2) / ((2 : ℕ).factorial : ℂ) = 1 / 4 ∧
      ((1 / 2 : ℂ) ^ 3 + (-1 / 2 : ℂ) ^ 3) / ((3 : ℕ).factorial : ℂ) = 0 := by
  norm_num [Nat.factorial]

/-- The first four coefficients of the series `a + (s + s⁻¹) b`, for elements `a` and `b`
of a complex vector space, are `a + 2 b`, `0`, `(1/4) b` and `0`. -/
theorem series_values {V : Type*} [AddCommGroup V] [Module ℂ V] (a b : V) :
    ((if (0 : ℕ) = 0 then a else 0) +
        (((1 / 2 : ℂ) ^ 0 + (-1 / 2 : ℂ) ^ 0) / ((0 : ℕ).factorial : ℂ)) • b = a + (2 : ℂ) • b) ∧
      ((if (1 : ℕ) = 0 then a else 0) +
        (((1 / 2 : ℂ) ^ 1 + (-1 / 2 : ℂ) ^ 1) / ((1 : ℕ).factorial : ℂ)) • b = 0) ∧
      ((if (2 : ℕ) = 0 then a else 0) +
        (((1 / 2 : ℂ) ^ 2 + (-1 / 2 : ℂ) ^ 2) / ((2 : ℕ).factorial : ℂ)) • b =
          (1 / 4 : ℂ) • b) ∧
      ((if (3 : ℕ) = 0 then a else 0) +
        (((1 / 2 : ℂ) ^ 3 + (-1 / 2 : ℂ) ^ 3) / ((3 : ℕ).factorial : ℂ)) • b = 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := scalar_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [if_pos rfl, h0]
  · rw [if_neg one_ne_zero, zero_add, h1, zero_smul]
  · rw [if_neg (by norm_num), zero_add, h2]
  · rw [if_neg (by norm_num), zero_add, h3, zero_smul]

section General

variable (o : Manifold.Orientation I M)

/-! ### Examples -/

/-- For a framed link `L` and its union `L'` with a trivial framed knot, the series
`L' + (s + s⁻¹) L` is a framing relation. -/
theorem isSeriesFramingRelation_of_isTrivialUnion {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') :
    IsSeriesFramingRelation o fun n =>
      (if n = 0 then (Finsupp.single (Quotient.mk _ L') 1 : LinkClass I M →₀ ℂ)
        else 0) +
        (((1 / 2 : ℂ) ^ n + (-1 / 2 : ℂ) ^ n) / (n.factorial : ℂ)) •
          (Finsupp.single (Quotient.mk _ L) 1 : LinkClass I M →₀ ℂ) :=
  ⟨L, L', h, fun _ => rfl⟩

/-- In a Hausdorff oriented manifold of dimension three with an interior point every framed link
`L` has a framing relation: a series whose constant term is `L ⊔ O + 2 L` for a union `L ⊔ O` of
`L` with a trivial framed knot. -/
theorem exists_isSeriesFramingRelation [T2Space M] (hE : Module.finrank ℝ E = 3)
    (L : FramedLink I M) {p : M} (hp : I.IsInteriorPoint p) :
    ∃ (x : ℕ → LinkClass I M →₀ ℂ) (L' : FramedLink I M), IsSeriesFramingRelation o x ∧
      IsTrivialUnion o L L' ∧
      x 0 = (Finsupp.single (Quotient.mk _ L') 1 : LinkClass I M →₀ ℂ) +
        (2 : ℂ) • (Finsupp.single (Quotient.mk _ L) 1 : LinkClass I M →₀ ℂ) := by
  obtain ⟨L', h⟩ := exists_isTrivialUnion o hE L hp
  exact ⟨_, L', isSeriesFramingRelation_of_isTrivialUnion o h, h, (series_values _ _).1⟩

/-! ### The scalar `s + s⁻¹` -/

/-- The coefficients of the definition are those of `s + s⁻¹`, where `s = e^{h/2}` is the
exponential series rescaled by `1/2` and `s⁻¹ = e^{-h/2}`; the product of the two series is
`1`. -/
theorem coeff_exp_half_add_exp_neg_half (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ)) =
      ((1 / 2 : ℂ) ^ n + (-1 / 2 : ℂ) ^ n) / (n.factorial : ℂ) ∧
    PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) *
        PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) = 1 := by
  constructor
  · rw [map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [map_div₀, map_one, map_natCast]
    ring
  · rw [PowerSeries.exp_mul_exp_eq_exp_add, show (1 / 2 : ℂ) + -1 / 2 = 0 by ring,
      PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one]

/-- A series is a framing relation exactly when it is `L ⊔ O + (s + s⁻¹) L` with the scalar
`s + s⁻¹ = e^{h/2} + e^{-h/2}` written with the exponential series. -/
theorem isSeriesFramingRelation_iff_exp (x : ℕ → LinkClass I M →₀ ℂ) :
    IsSeriesFramingRelation o x ↔
      ∃ L L' : FramedLink I M, IsTrivialUnion o L L' ∧ ∀ n : ℕ, x n =
        (if n = 0 then (Finsupp.single (Quotient.mk _ L') 1 : LinkClass I M →₀ ℂ)
          else 0) +
          PowerSeries.coeff n (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) +
            PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ)) •
            (Finsupp.single (Quotient.mk _ L) 1 : LinkClass I M →₀ ℂ) := by
  simp only [(coeff_exp_half_add_exp_neg_half _).1]
  rfl

/-! ### Coefficients -/

/-- The first coefficients of a framing relation `L ⊔ O + (s + s⁻¹) L`: the constant term is
`L ⊔ O + 2 L`, the coefficients of `h` and `h ^ 3` vanish and the coefficient of `h ^ 2` is
`(1/4) L`. -/
theorem coeff_of_isSeriesFramingRelation {x : ℕ → LinkClass I M →₀ ℂ}
    (h : IsSeriesFramingRelation o x) :
    ∃ L L' : FramedLink I M, IsTrivialUnion o L L' ∧
      x 0 = (Finsupp.single (Quotient.mk _ L') 1 : LinkClass I M →₀ ℂ) +
        (2 : ℂ) • (Finsupp.single (Quotient.mk _ L) 1 : LinkClass I M →₀ ℂ) ∧
      x 1 = 0 ∧
      x 2 = (1 / 4 : ℂ) • (Finsupp.single (Quotient.mk _ L) 1 : LinkClass I M →₀ ℂ) ∧
      x 3 = 0 := by
  obtain ⟨L, L', hL, hx⟩ := h
  exact ⟨L, L', hL, (hx 0).trans (series_values _ _).1, (hx 1).trans (series_values _ _).2.1,
    (hx 2).trans (series_values _ _).2.2.1, (hx 3).trans (series_values _ _).2.2.2⟩

/-- At `h = 0` a framing relation is a Kauffman bracket skein relation at `A = -1`: its constant
term `L ⊔ O + 2 L` is the relation `L ⊔ O + (A² + A⁻²) L` of `Skein.IsSkeinRelation`. -/
theorem isSkeinRelation_coeff_zero {x : ℕ → LinkClass I M →₀ ℂ}
    (h : IsSeriesFramingRelation o x) : IsSkeinRelation o ℂ (-1) (x 0) := by
  obtain ⟨L, L', hL, h0, -⟩ := coeff_of_isSeriesFramingRelation o h
  refine Or.inr ⟨L, L', hL, h0.trans ?_⟩
  congr 2
  norm_num

/-- The sums of the coefficients of the first three terms of a framing relation are `3`, `0` and
`1/4`: those of `1 + s + s⁻¹ = 3 + h ^ 2 / 4 + ⋯`.  The sum of the coefficients is the value of
the linear form on the free module which is `1` on every basis element. -/
theorem sum_coeff_of_isSeriesFramingRelation {x : ℕ → LinkClass I M →₀ ℂ}
    (h : IsSeriesFramingRelation o x) :
    Finsupp.linearCombination ℂ (fun _ : LinkClass I M => (1 : ℂ)) (x 0) = 3 ∧
      Finsupp.linearCombination ℂ (fun _ : LinkClass I M => (1 : ℂ)) (x 1) = 0 ∧
      Finsupp.linearCombination ℂ (fun _ : LinkClass I M => (1 : ℂ)) (x 2) = 1 / 4 := by
  obtain ⟨L, L', -, h0, h1, h2, -⟩ := coeff_of_isSeriesFramingRelation o h
  have e : ∀ (K : FramedLink I M) (r : ℂ),
      Finsupp.linearCombination ℂ (fun _ : LinkClass I M => (1 : ℂ))
        (Finsupp.single (Quotient.mk _ K) r : LinkClass I M →₀ ℂ) = r :=
    fun K r => (Finsupp.linearCombination_single ℂ r _).trans (by rw [smul_eq_mul, mul_one])
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, map_add, map_smul, e, e, smul_eq_mul, mul_one]
    norm_num
  · rw [h1, map_zero]
  · rw [h2, map_smul, e, smul_eq_mul, mul_one]

/-! ### What is not a framing relation -/

/-- The zero series is not a framing relation. -/
theorem not_isSeriesFramingRelation_zero : ¬IsSeriesFramingRelation o 0 := by
  intro h
  have h0 := (sum_coeff_of_isSeriesFramingRelation o h).1
  rw [Pi.zero_apply, map_zero] at h0
  norm_num at h0

/-- The constant series `L ⊔ O + 2 L`, the relation at `h = 0` alone, is not a framing relation:
the coefficient of `h ^ 2` in `s + s⁻¹` does not vanish. -/
theorem not_isSeriesFramingRelation_const (a b : LinkClass I M) :
    ¬IsSeriesFramingRelation o fun n =>
      if n = 0 then Finsupp.single b (1 : ℂ) + (2 : ℂ) • Finsupp.single a 1 else 0 := by
  intro h
  have h2 := (sum_coeff_of_isSeriesFramingRelation o h).2.2
  rw [if_neg (by norm_num), map_zero] at h2
  norm_num at h2

/-- The two links of a framing relation cannot be exchanged: in a Hausdorff manifold, for a
framed link `L` and its union `L'` with a trivial framed knot the series `L + (s + s⁻¹) L'` is
not a framing relation. -/
theorem not_isSeriesFramingRelation_swapped [T2Space M] {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') :
    ¬IsSeriesFramingRelation o fun n =>
      (if n = 0 then (Finsupp.single (Quotient.mk _ L) 1 : LinkClass I M →₀ ℂ)
        else 0) +
        (((1 / 2 : ℂ) ^ n + (-1 / 2 : ℂ) ^ n) / (n.factorial : ℂ)) •
          (Finsupp.single (Quotient.mk _ L') 1 : LinkClass I M →₀ ℂ) := by
  rintro ⟨L₁, L₁', h₁, hx⟩
  have h0 := (series_values _ _).1.symm.trans ((hx 0).trans (series_values _ _).1)
  let cnt : LinkClass I M → ℂ := Quotient.lift (fun K : FramedLink I M => (K.numComponentsB : ℂ))
    fun K K' hK => congrArg (Nat.cast : ℕ → ℂ) (FramedLink.IsotopicB.numComponents_eq hK)
  have hcnt : ∀ K : FramedLink I M,
      cnt (Quotient.mk (FramedLink.isotopySetoid I M) K) = (K.numComponentsB : ℂ) := fun _ => rfl
  have e : ∀ (K : FramedLink I M) (r : ℂ), Finsupp.linearCombination ℂ cnt
      (Finsupp.single (Quotient.mk _ K) r : LinkClass I M →₀ ℂ) = r * (K.numComponentsB : ℂ) :=
    fun K r => Finsupp.linearCombination_single ℂ r _
  have h1 := congrArg (Finsupp.linearCombination ℂ cnt) h0
  rw [map_add, map_add, map_smul, map_smul, e, e, e, e, h.numComponentsB, h₁.numComponentsB,
    smul_eq_mul, smul_eq_mul, one_mul, one_mul, one_mul, one_mul] at h1
  have h2 : (L.numComponentsB : ℂ) + 2 * ((L.numComponentsB + 1 : ℕ) : ℂ) =
      ((L₁.numComponentsB + 1 : ℕ) : ℂ) + 2 * (L₁.numComponentsB : ℂ) := h1
  have h3 : L.numComponentsB + 2 * (L.numComponentsB + 1) =
      L₁.numComponentsB + 1 + 2 * L₁.numComponentsB := by
    exact_mod_cast h2
  omega

/-- The trivial framed knot is a component of its own: in a Hausdorff manifold, for a framed link
`L` the series `L + (s + s⁻¹) L`, in which no component is added, is not a framing relation. -/
theorem not_isSeriesFramingRelation_self [T2Space M] (L : FramedLink I M) :
    ¬IsSeriesFramingRelation o fun n =>
      (if n = 0 then (Finsupp.single (Quotient.mk _ L) 1 : LinkClass I M →₀ ℂ)
        else 0) +
        (((1 / 2 : ℂ) ^ n + (-1 / 2 : ℂ) ^ n) / (n.factorial : ℂ)) •
          (Finsupp.single (Quotient.mk _ L) 1 : LinkClass I M →₀ ℂ) := by
  rintro ⟨L₁, L₁', h₁, hx⟩
  have h0 := (series_values _ _).1.symm.trans ((hx 0).trans (series_values _ _).1)
  let cnt : LinkClass I M → ℂ := Quotient.lift (fun K : FramedLink I M => (K.numComponentsB : ℂ))
    fun K K' hK => congrArg (Nat.cast : ℕ → ℂ) (FramedLink.IsotopicB.numComponents_eq hK)
  have e : ∀ (K : FramedLink I M) (r : ℂ), Finsupp.linearCombination ℂ cnt
      (Finsupp.single (Quotient.mk _ K) r : LinkClass I M →₀ ℂ) = r * (K.numComponentsB : ℂ) :=
    fun K r => Finsupp.linearCombination_single ℂ r _
  have h1 := congrArg (Finsupp.linearCombination ℂ cnt) h0
  rw [map_add, map_add, map_smul, map_smul, e, e, e, h₁.numComponentsB,
    smul_eq_mul, smul_eq_mul, one_mul, one_mul, one_mul] at h1
  have h2 : (L.numComponentsB : ℂ) + 2 * (L.numComponentsB : ℂ) =
      ((L₁.numComponentsB + 1 : ℕ) : ℂ) + 2 * (L₁.numComponentsB : ℂ) := h1
  have h3 : L.numComponentsB + 2 * L.numComponentsB =
      L₁.numComponentsB + 1 + 2 * L₁.numComponentsB := by
    exact_mod_cast h2
  omega

/-- In a Hausdorff manifold the two links of a framing relation differ by one component: the
constant term is `L' + 2 L` and the coefficient of `h ^ 2` is `(1/4) L` for framed links `L` and
`L'` of which `L'` has exactly one component more than `L`. -/
theorem exists_card_connectedComponents_of_isSeriesFramingRelation [T2Space M]
    {x : ℕ → LinkClass I M →₀ ℂ} (h : IsSeriesFramingRelation o x) :
    ∃ L L' : FramedLink I M,
      Nat.card (ConnectedComponents (L' : Set M)) =
        Nat.card (ConnectedComponents (L : Set M)) + 1 ∧
      x 0 = (Finsupp.single (Quotient.mk _ L') 1 : LinkClass I M →₀ ℂ) +
        (2 : ℂ) • (Finsupp.single (Quotient.mk _ L) 1 : LinkClass I M →₀ ℂ) ∧
      x 2 = (1 / 4 : ℂ) • (Finsupp.single (Quotient.mk _ L) 1 : LinkClass I M →₀ ℂ) := by
  obtain ⟨L, L', hL, h0, -, h2, -⟩ := coeff_of_isSeriesFramingRelation o h
  exact ⟨L, L', hL.numComponentsB, h0, h2⟩

/-- Outside dimension three nothing is a framing relation: there are no coordinate balls of the
standard three-dimensional kind, hence no trivial framed knots. -/
theorem not_isSeriesFramingRelation_of_finrank_ne (h : Module.finrank ℝ E ≠ 3)
    (x : ℕ → LinkClass I M →₀ ℂ) : ¬IsSeriesFramingRelation o x := by
  rintro ⟨L, L', ⟨φ, hφ, -⟩, -⟩
  exact h (finrank_eq_three_of_isOrientedBall hφ)

end General

/-! ### The trivial framed knot of `ℝ³` -/

/-- A framing relation in `ℝ³`: the standard flat annulus is a framed link `O`, the trivial
framed knot, and `O + (s + s⁻¹) ∅` is a framing relation. -/
theorem exists_isSeriesFramingRelation_annulus_euclidean :
    ∃ O : Link3, (O : Set E3) = standardAnnulus ∧
      IsSeriesFramingRelation (Manifold.Orientation.euclidean 3) fun n =>
        (if n = 0 then (Finsupp.single (Quotient.mk _ O) 1 : LinkClass (𝓡 3) E3 →₀ ℂ)
          else 0) +
          (((1 / 2 : ℂ) ^ n + (-1 / 2 : ℂ) ^ n) / (n.factorial : ℂ)) •
            (Finsupp.single (Quotient.mk _ ∅) 1 : LinkClass (𝓡 3) E3 →₀ ℂ) := by
  obtain ⟨O, hO, h, -⟩ := exists_isTrivialUnion_euclidean ℂ 1
  exact ⟨O, hO, isSeriesFramingRelation_of_isTrivialUnion _ h⟩

end

end Skein.SeriesFramingRelationSanity
