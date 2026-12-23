import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic.KirbyValue
import Canon.Models.UnknotCable
import Canon.Models.EmptyCable
import Canon.Models.KinkedUnknotTie

noncomputable section

namespace KirbyValueTests

open Set LaurentPolynomial unitInterval Real RoundUnknotModel ConcentricCirclesModel
  UnknotCableModel EmptyCableModel
open scoped Manifold TensorProduct

local notation "δ" => (-T 2 - T (-2) : ℤ[T;T⁻¹])

local notation "e" i => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((i : ℕ) : ℤ)

/-- ABSOLUTE, every `r`: `ω_r = Σ_{i=0}^{r-2} Δ_i e_i`, `Δ_i = e_i(-A² - A⁻²)`, is a Kirby
colouring, and `⟨ω_r⟩_U = Σ_{i=0}^{r-2} Δ_i²` is a value at the standing `0`-framed round unknot
`U`. The coloured cables `U(zⁿ)` are `n` flat round annuli whose blackboard diagrams are `n`
concentric circles, so `⟨P⟩_U` has the value `P(-A² - A⁻²)` for every `P`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem unknot_isKirbyBracketValue (r : ℕ) :
    Kauffman.IsKirbyColor r
        (∑ i ∈ Finset.range (r - 1), Polynomial.C ((e i).eval δ) * (e i)) ∧
      FramedLink.unknot.IsKirbyBracketValue r (∑ i ∈ Finset.range (r - 1), ((e i).eval δ) ^ 2) := by
  have hU : ∀ P : Polynomial ℤ[T;T⁻¹], Kauffman.IsUnknotBracketValue P (P.eval δ) := by
    intro P
    have : Unique FramedLink.unknot.ι := inferInstanceAs (Unique Unit)
    have key := FramedLink.isMultiBracketValue_tprod_of_unique (L := FramedLink.unknot) P
      (fun n => δ ^ n) fun n _ => ⟨_, ⟨_, ⟨ContinuousMap.id _,
        ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩, image_id _⟩,
        unknot_cable_isBlackboardRibbon n⟩, concentricDiagram_kauffmanBracket⟩
    rwa [← Polynomial.eval_eq_sum] at key
  have hω : Kauffman.IsKirbyColor r
      (∑ i ∈ Finset.range (r - 1), Polynomial.C ((e i).eval δ) * (e i)) :=
    ⟨_, fun i _ => hU _, rfl⟩
  have hs : (∑ i ∈ Finset.range (r - 1), Polynomial.C ((e i).eval δ) * (e i)).eval δ =
      ∑ i ∈ Finset.range (r - 1), ((e i).eval δ) ^ 2 := by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, sq]
  refine ⟨hω, _, hω, ?_⟩
  rw [← hs]
  exact hU _

/-- ABSOLUTE, every `r`: the SO(3) colouring `ω'_r = Σ_{i<m} Δ_{2i} e_{2i}` is an SO(3) Kirby
colouring, and `⟨ω'_r⟩_U = Σ_{i<m} Δ_{2i}²` is a value at the round unknot, `m = (r - 1) / 2`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem unknot_isSO3KirbyBracketValue (r : ℕ) :
    Kauffman.IsSO3KirbyColor r
        (∑ i ∈ Finset.range ((r - 1) / 2), Polynomial.C ((e (2 * i)).eval δ) * (e (2 * i))) ∧
      FramedLink.unknot.IsSO3KirbyBracketValue r
        (∑ i ∈ Finset.range ((r - 1) / 2), ((e (2 * i)).eval δ) ^ 2) := by
  have hU : ∀ P : Polynomial ℤ[T;T⁻¹], Kauffman.IsUnknotBracketValue P (P.eval δ) := by
    intro P
    have : Unique FramedLink.unknot.ι := inferInstanceAs (Unique Unit)
    have key := FramedLink.isMultiBracketValue_tprod_of_unique (L := FramedLink.unknot) P
      (fun n => δ ^ n) fun n _ => ⟨_, ⟨_, ⟨ContinuousMap.id _,
        ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩, image_id _⟩,
        unknot_cable_isBlackboardRibbon n⟩, concentricDiagram_kauffmanBracket⟩
    rwa [← Polynomial.eval_eq_sum] at key
  have hω : Kauffman.IsSO3KirbyColor r
      (∑ i ∈ Finset.range ((r - 1) / 2), Polynomial.C ((e (2 * i)).eval δ) * (e (2 * i))) :=
    ⟨_, fun i _ => hU _, rfl⟩
  have hs : (∑ i ∈ Finset.range ((r - 1) / 2),
        Polynomial.C ((e (2 * i)).eval δ) * (e (2 * i))).eval δ =
      ∑ i ∈ Finset.range ((r - 1) / 2), ((e (2 * i)).eval δ) ^ 2 := by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, sq]
  refine ⟨hω, _, hω, ?_⟩
  rw [← hs]
  exact hU _

/-- `r = 3`: `⟨ω_3⟩_U = Δ_0² + Δ_1² = 1 + (A² + A⁻²)² = A⁴ + 3 + A⁻⁴`
(`= [1]² + [2]²` at `q = A²`) is a value at the round unknot.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem unknot_isKirbyBracketValue_three :
    FramedLink.unknot.IsKirbyBracketValue 3 (T 4 + 3 + T (-4)) := by
  convert (unknot_isKirbyBracketValue 3).2 using 1
  have h : (T 2 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have h4 : (T 4 : ℤ[T;T⁻¹]) = T 2 ^ 2 := by rw [T_pow]; norm_num
  have h4' : (T (-4) : ℤ[T;T⁻¹]) = T (-2) ^ 2 := by rw [T_pow]; norm_num
  simp only [show 3 - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_zero, Nat.cast_one, Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_one,
    Polynomial.eval_one, Polynomial.eval_X, h4, h4']
  linear_combination (-2 : ℤ[T;T⁻¹]) * h

/-- `r = 4`: `⟨ω_4⟩_U = Δ_0² + Δ_1² + Δ_2² = A⁸ + 3A⁴ + 6 + 3A⁻⁴ + A⁻⁸`
(`= [1]² + [2]² + [3]²` at `q = A²`, `Δ_2 = e_2(δ) = δ² - 1`) is a value at the round unknot.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem unknot_isKirbyBracketValue_four :
    FramedLink.unknot.IsKirbyBracketValue 4 (T 8 + 3 * T 4 + 6 + 3 * T (-4) + T (-8)) := by
  convert (unknot_isKirbyBracketValue 4).2 using 1
  have h : (T 2 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have h4 : (T 4 : ℤ[T;T⁻¹]) = T 2 ^ 2 := by rw [T_pow]; norm_num
  have h4' : (T (-4) : ℤ[T;T⁻¹]) = T (-2) ^ 2 := by rw [T_pow]; norm_num
  have h8 : (T 8 : ℤ[T;T⁻¹]) = T 2 ^ 4 := by rw [T_pow]; norm_num
  have h8' : (T (-8) : ℤ[T;T⁻¹]) = T (-2) ^ 4 := by rw [T_pow]; norm_num
  simp only [show 4 - 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Polynomial.Chebyshev.S_zero,
    Polynomial.Chebyshev.S_one, Polynomial.Chebyshev.S_two, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow, h4, h4', h8, h8']
  linear_combination (-(4 * (T 2 ^ 2 + T (-2) ^ 2) + 6 * (T 2 * T (-2)) + 4) : ℤ[T;T⁻¹]) * h

/-- Degenerate `r = 2`: `ω` is a Kirby colouring for `r = 2` iff `ω = 1`
(`ω_2 = ⟨e_0⟩ e_0` with `⟨e_0⟩ = ⟨1⟩_U = 1`, the empty cable). So the standing junk value `0`
and the reading `⟨e_0⟩ = -A² - A⁻²` (one circle for `e_0`) are both refused.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem isKirbyColor_two_iff (ω : Polynomial ℤ[T;T⁻¹]) : Kauffman.IsKirbyColor 2 ω ↔ ω = 1 := by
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

/-- `r = 3` (in the printed regime, `r` odd, `m = 1`): `ω` is an SO(3) Kirby
colouring for `r = 3` iff `ω = 1`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem isSO3KirbyColor_three_iff (ω : Polynomial ℤ[T;T⁻¹]) :
    Kauffman.IsSO3KirbyColor 3 ω ↔ ω = 1 := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    have h0 := hd 0 (by simp)
    simp only [mul_zero, Nat.cast_zero, Polynomial.Chebyshev.S_zero] at h0
    rw [Kauffman.IsUnknotBracketValue, isMultiBracketValue_one_iff] at h0
    simp [h0]
  · rintro rfl
    refine ⟨fun _ => 1, fun i hi => ?_, by simp⟩
    rw [show i = 0 by simpa using hi, mul_zero, Nat.cast_zero, Polynomial.Chebyshev.S_zero,
      Kauffman.IsUnknotBracketValue, isMultiBracketValue_one_iff]

/-- A non-example: the zero polynomial (the standing colouring's value where
`c ↦ c · [∅]` is not bijective) is not a Kirby colouring for `r = 2`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem not_isKirbyColor_two_zero : ¬ Kauffman.IsKirbyColor 2 0 := by
  rw [isKirbyColor_two_iff]
  exact zero_ne_one

/-- At `U_+` (`r = 2`, degenerate): `⟨ω_2⟩_{U_+} = ⟨1⟩_{U_+} = 1` and no other
value, and `κ_2 = η_2` exactly, at every `A`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem isKirbyNormalizationValue_two_iff (A : ℂˣ) (κ : ℂ) :
    (∀ c, FramedLink.positiveUnknot.IsKirbyBracketValue 2 c ↔ c = 1) ∧
      (Kauffman.IsKirbyNormalizationValue 2 A κ ↔ κ = TuraevViro.eta 2 (A ^ 2)) := by
  have hc : ∀ c, FramedLink.positiveUnknot.IsKirbyBracketValue 2 c ↔ c = 1 := by
    intro c
    constructor
    · rintro ⟨ω, hω, hc⟩
      rw [(isKirbyColor_two_iff ω).1 hω, isMultiBracketValue_one_iff] at hc
      exact hc
    · rintro rfl
      exact ⟨1, (isKirbyColor_two_iff 1).2 rfl, (isMultiBracketValue_one_iff _ 1).2 rfl⟩
  refine ⟨hc, ?_⟩
  constructor
  · rintro ⟨c, h, rfl⟩
    rw [(hc c).1 h, map_one, mul_one]
  · rintro rfl
    exact ⟨1, (hc 1).2 rfl, by rw [map_one, mul_one]⟩

/-- At `U_+`, `r = 3` (in the printed regime): `⟨ω'_3⟩_{U_+} = 1` and no other
value, and `κ'_3 = η'_3` exactly, at every `A`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem isSO3KirbyNormalizationValue_three_iff (A : ℂˣ) (κ : ℂ) :
    (∀ c, FramedLink.positiveUnknot.IsSO3KirbyBracketValue 3 c ↔ c = 1) ∧
      (Kauffman.IsSO3KirbyNormalizationValue 3 A κ ↔ κ = TuraevViro.so3Eta 3 (A ^ 2)) := by
  have hc : ∀ c, FramedLink.positiveUnknot.IsSO3KirbyBracketValue 3 c ↔ c = 1 := by
    intro c
    constructor
    · rintro ⟨ω, hω, hc⟩
      rw [(isSO3KirbyColor_three_iff ω).1 hω, isMultiBracketValue_one_iff] at hc
      exact hc
    · rintro rfl
      exact ⟨1, (isSO3KirbyColor_three_iff 1).2 rfl, (isMultiBracketValue_one_iff _ 1).2 rfl⟩
  refine ⟨hc, ?_⟩
  constructor
  · rintro ⟨c, h, rfl⟩
    rw [(hc c).1 h, map_one, mul_one]
  · rintro rfl
    exact ⟨1, (hc 1).2 rfl, by rw [map_one, mul_one]⟩

/-- TOLD APART: where `c ↦ c · [∅]` is not bijective, the standing `Kauffman.kirbyColor o 2` is
the junk value `0`, which the relation refuses; and the standing `κ'_3` is `0` while `η'_3` is a
value of the relation (the two differ where `η'_3(A²) ≠ 0`, which is not proved here).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem kirbyColor_two_of_not_bijective (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (h : ¬ Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (Kauffman.skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ))))) (A : ℂˣ) :
    Kauffman.kirbyColor o 2 = 0 ∧ ¬ Kauffman.IsKirbyColor 2 (Kauffman.kirbyColor o 2) ∧
      Kauffman.so3KirbyNormalization o 3 A = 0 ∧
      Kauffman.IsSO3KirbyNormalizationValue 3 A (TuraevViro.so3Eta 3 (A ^ 2)) := by
  have hb : Kauffman.bracket o = 0 := by
    rw [Kauffman.bracket, dif_neg h]
  have h2 : Kauffman.kirbyColor o 2 = 0 := by
    simp [Kauffman.kirbyColor, Kauffman.unknotBracket, Kauffman.multiBracket, hb]
  refine ⟨h2, h2 ▸ not_isKirbyColor_two_zero, ?_,
    ((isSO3KirbyNormalizationValue_three_iff A _).2).2 rfl⟩
  simp [Kauffman.so3KirbyNormalization, Kauffman.multiBracket, hb]

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem kirbyColor_eq_of_agrees (hA : Kauffman.BracketValueAgrees)
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (ho : euclideanChart ∈ SkeinCube.orientedCharts o)
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (Kauffman.skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ))))) (r : ℕ) :
    Kauffman.kirbyColor o r =
      ∑ i ∈ Finset.range (r - 1), Polynomial.C ((e i).eval δ) * (e i) :=
  Kauffman.kirbyColor_eq_of_isKirbyColor o hA ho h (unknot_isKirbyBracketValue r).1

/-- The twist eigenvalue computed: `μ_1 = -A³` (the factor of a `+1` kink) and `μ_2 = A⁸`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem twistEigenvalue_one_two :
    Kauffman.twistEigenvalue 1 = -T 3 ∧ Kauffman.twistEigenvalue 2 = T 8 := by
  constructor <;> norm_num [Kauffman.twistEigenvalue]

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem positiveTwistOnDiagrams_zero (D : Khovanov.PlaneDiagram)
    (E : ℕ → Khovanov.PlaneDiagram) (hDE : ∀ n, D.IsBlackboardCable n (E n)) :
    (e 0).sum (fun n a => a * (E n).kauffmanBracket) =
      Kauffman.twistEigenvalue 0 * (e 0).eval δ := by
  obtain ⟨_, _, f, _⟩ := hDE 0
  have hE : IsEmpty (Fin (E 0).n) := ⟨fun k => Fin.elim0 (f k).2⟩
  rw [Nat.cast_zero, Polynomial.Chebyshev.S_zero, ← Polynomial.C_1,
    Polynomial.sum_C_index (by simp), Khovanov.PlaneDiagram.kauffmanBracket_of_isEmpty _ hE]
  simp [Kauffman.twistEigenvalue]

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem positiveUnknot_isKirbyBracketValue_of_twist (hT : Kauffman.BlackboardCableTie)
    (hE : Kauffman.PositiveTwistOnDiagrams) {D : Khovanov.PlaneDiagram}
    {E : ℕ → Khovanov.PlaneDiagram} (hD : FramedLink.positiveUnknot.IsBlackboardLinkOf D)
    (hDE : ∀ n, D.IsBlackboardCable n (E n)) (r : ℕ) (A : ℂˣ) :
    FramedLink.positiveUnknot.IsKirbyBracketValue r
        (∑ i ∈ Finset.range (r - 1), Kauffman.twistEigenvalue i * ((e i).eval δ) ^ 2) ∧
      Kauffman.IsKirbyNormalizationValue r A (TuraevViro.eta r (A ^ 2) *
        eval₂ (Int.castRingHom ℂ) A
          (∑ i ∈ Finset.range (r - 1), Kauffman.twistEigenvalue i * ((e i).eval δ) ^ 2)) := by
  have key := Kauffman.positiveUnknot_isMultiBracketValue_of_twist hT hE hD hDE
    (Finset.range (r - 1)) (fun i => (e i).eval δ) id
  have hs : ∑ i ∈ Finset.range (r - 1), Kauffman.twistEigenvalue i * ((e i).eval δ) ^ 2 =
      ∑ i ∈ Finset.range (r - 1), (e i).eval δ * (Kauffman.twistEigenvalue i * (e i).eval δ) :=
    Finset.sum_congr rfl fun i _ => by ring
  have hv : FramedLink.positiveUnknot.IsKirbyBracketValue r
      (∑ i ∈ Finset.range (r - 1), Kauffman.twistEigenvalue i * ((e i).eval δ) ^ 2) := by
    rw [hs]
    exact ⟨_, (unknot_isKirbyBracketValue r).1, key⟩
  exact ⟨hv, _, hv, rfl⟩

/-- CONDITIONAL, `r = 3` (same hypotheses): `⟨ω_3⟩_{U_+} = 1 + μ_1 Δ_1² = 1 - A³ (A² + A⁻²)²`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem positiveUnknot_isKirbyBracketValue_three_of_twist (hT : Kauffman.BlackboardCableTie)
    (hE : Kauffman.PositiveTwistOnDiagrams) {D : Khovanov.PlaneDiagram}
    {E : ℕ → Khovanov.PlaneDiagram} (hD : FramedLink.positiveUnknot.IsBlackboardLinkOf D)
    (hDE : ∀ n, D.IsBlackboardCable n (E n)) :
    FramedLink.positiveUnknot.IsKirbyBracketValue 3 (1 - T 3 * (T 2 + T (-2)) ^ 2) := by
  convert (positiveUnknot_isKirbyBracketValue_of_twist hT hE hD hDE 3 1).1 using 1
  have h1 := twistEigenvalue_one_two.1
  simp only [show 3 - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_zero, Nat.cast_one, Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_one,
    Polynomial.eval_one, Polynomial.eval_X, h1]
  simp [Kauffman.twistEigenvalue]
  ring

/-- CONDITIONAL, SO(3), every `r` (same hypotheses): `⟨ω'_r⟩_{U_+} = Σ_{i<m} μ_{2i} Δ_{2i}²`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem positiveUnknot_isSO3KirbyBracketValue_of_twist (hT : Kauffman.BlackboardCableTie)
    (hE : Kauffman.PositiveTwistOnDiagrams) {D : Khovanov.PlaneDiagram}
    {E : ℕ → Khovanov.PlaneDiagram} (hD : FramedLink.positiveUnknot.IsBlackboardLinkOf D)
    (hDE : ∀ n, D.IsBlackboardCable n (E n)) (r : ℕ) :
    FramedLink.positiveUnknot.IsSO3KirbyBracketValue r
      (∑ i ∈ Finset.range ((r - 1) / 2),
        Kauffman.twistEigenvalue (2 * i) * ((e (2 * i)).eval δ) ^ 2) := by
  have key := Kauffman.positiveUnknot_isMultiBracketValue_of_twist hT hE hD hDE
    (Finset.range ((r - 1) / 2)) (fun i => (e (2 * i)).eval δ) (fun i => 2 * i)
  have hs : ∑ i ∈ Finset.range ((r - 1) / 2),
        Kauffman.twistEigenvalue (2 * i) * ((e (2 * i)).eval δ) ^ 2 =
      ∑ i ∈ Finset.range ((r - 1) / 2),
        (e (2 * i)).eval δ * (Kauffman.twistEigenvalue (2 * i) * (e (2 * i)).eval δ) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hs]
  exact ⟨_, (unknot_isSO3KirbyBracketValue r).1, key⟩

end KirbyValueTests

namespace KinkedKirbyTests

open Set LaurentPolynomial Real KinkedUnknotModel KinkedUnknotTie
open scoped TensorProduct

local notation "δ" => (-T 2 - T (-2) : ℤ[T;T⁻¹])

local notation "e" i => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((i : ℕ) : ℤ)

/-- Both cables that `ω_3` needs exist at the kinks: the empty diagram is a blackboard `0`-cable of
`posKink`, and each kink is a blackboard `1`-cable of itself.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem kink_cables_exist :
    posKink.IsBlackboardCable 0 (UnknotCableModel.unknotCableDiagram 0) ∧
      posKink.IsBlackboardCable 1 posKink ∧ negKink.IsBlackboardCable 1 negKink :=
  ⟨isBlackboardCable_zero_empty _, isBlackboardCable_one_self _, isBlackboardCable_one_self _⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem posKink_twist_le_one (E : ℕ → Khovanov.PlaneDiagram)
    (h0 : posKink.IsBlackboardCable 0 (E 0)) (h1 : posKink.IsBlackboardCable 1 (E 1))
    (i : ℕ) (hi : i ≤ 1) :
    (e i).sum (fun n a => a * (E n).kauffmanBracket) =
      Kauffman.twistEigenvalue i * (e i).eval δ := by
  interval_cases i
  · obtain ⟨_, _, f, _⟩ := h0
    have hE : IsEmpty (Fin (E 0).n) := ⟨fun k => Fin.elim0 (f k).2⟩
    rw [Nat.cast_zero, Polynomial.Chebyshev.S_zero, ← Polynomial.C_1,
      Polynomial.sum_C_index (by simp), Khovanov.PlaneDiagram.kauffmanBracket_of_isEmpty _ hE]
    simp [Kauffman.twistEigenvalue]
  · rw [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.sum_X_index (by simp),
      eq_of_isBlackboardCable_one rfl h1, posKink_kauffmanBracket]
    simp [Kauffman.twistEigenvalue]

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem positiveTwistOnDiagrams_posKink_le_one :
    ∀ E : ℕ → Khovanov.PlaneDiagram, FramedLink.positiveUnknot.IsBlackboardLinkOf posKink →
      (∀ n, posKink.IsBlackboardCable n (E n)) → ∀ i : ℕ, i ≤ 1 →
      (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)).sum (fun n a => a * (E n).kauffmanBracket) =
        Kauffman.twistEigenvalue i *
          (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)).eval (-T 2 - T (-2)) :=
  fun E _ hDE i hi => posKink_twist_le_one E (hDE 0) (hDE 1) i hi

/-- The twist at the negative kink, `i = 1`, ABSOLUTE: every blackboard `1`-cable of `negKink` gives
`μ_1⁻¹ ⟨e_1⟩ = -A⁻³ (-A² - A⁻²)`, the factor of a `-1` twist.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem negKink_twist_one (E : ℕ → Khovanov.PlaneDiagram)
    (h1 : negKink.IsBlackboardCable 1 (E 1)) :
    (e 1).sum (fun n a => a * (E n).kauffmanBracket) = -T (-3) * (e 1).eval δ := by
  rw [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.sum_X_index (by simp),
    eq_of_isBlackboardCable_one rfl h1, negKink_kauffmanBracket, Polynomial.eval_X, one_mul]

/-- The three Laurent polynomials `-A³ δ`, `-A⁻³ δ` and `δ = -A² - A⁻²` are pairwise distinct, and
so are the values `1 - A³ (A² + A⁻²)²`, `1 - A⁻³ (A² + A⁻²)²` and `A⁴ + 3 + A⁻⁴` (checked at
`A = 2`).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem kink_values_ne :
    (-T 3 * δ : ℤ[T;T⁻¹]) ≠ δ ∧ (-T 3 * δ : ℤ[T;T⁻¹]) ≠ -T (-3) * δ ∧
      (1 - T 3 * (T 2 + T (-2)) ^ 2 : ℤ[T;T⁻¹]) ≠ T 4 + 3 + T (-4) ∧
      (1 - T 3 * (T 2 + T (-2)) ^ 2 : ℤ[T;T⁻¹]) ≠ 1 - T (-3) * (T 2 + T (-2)) ^ 2 ∧
      (1 - T (-3) * (T 2 + T (-2)) ^ 2 : ℤ[T;T⁻¹]) ≠ T 4 + 3 + T (-4) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
      (Units.mk0 (2 : ℚ) two_ne_zero)) h
    simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_one, map_ofNat,
      LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0] at key
    norm_num at key

/-- At the positive kink the twist does work. Every blackboard `1`-cable of `posKink` has
the bracket `-A³ δ`, which is NOT the untwisted `⟨e_1⟩ = δ` (a reading of the twist as the identity,
as at every crossing-free diagram, fails), and `μ_1 ≠ 1`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem posKink_twist_one_ne_untwisted (E₁ : Khovanov.PlaneDiagram)
    (h1 : posKink.IsBlackboardCable 1 E₁) :
    E₁.kauffmanBracket = -T 3 * δ ∧ E₁.kauffmanBracket ≠ (e 1).eval δ ∧
      Kauffman.twistEigenvalue 1 ≠ 1 := by
  have hE : E₁.kauffmanBracket = -T 3 * δ := by
    rw [eq_of_isBlackboardCable_one rfl h1, posKink_kauffmanBracket]
  refine ⟨hE, ?_, ?_⟩
  · rw [hE, Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X]
    exact kink_values_ne.1
  · rw [KirbyValueTests.twistEigenvalue_one_two.1]
    intro h
    have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
      (Units.mk0 (2 : ℚ) two_ne_zero)) h
    simp only [map_neg, map_one, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
      Units.val_mk0] at key
    norm_num at key

/-- The near-miss: the negative kink (the same picture, heights mirrored; every clause of
a one-crossing blackboard diagram met) FAILS the positive twist at `i = 1`: with its own `0`- and
`1`-cables, `Σ_n (e_1)_n ⟨E n⟩ = -A⁻³ δ ≠ μ_1 δ`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem negKink_not_positiveTwist_one :
    ¬ ∀ E : ℕ → Khovanov.PlaneDiagram, negKink.IsBlackboardCable 0 (E 0) →
      negKink.IsBlackboardCable 1 (E 1) →
      (e 1).sum (fun n a => a * (E n).kauffmanBracket) =
        Kauffman.twistEigenvalue 1 * (e 1).eval δ := by
  intro h
  let E : ℕ → Khovanov.PlaneDiagram := fun n =>
    if n = 0 then UnknotCableModel.unknotCableDiagram 0 else negKink
  have h0 : negKink.IsBlackboardCable 0 (E 0) := by
    show negKink.IsBlackboardCable 0 (if (0 : ℕ) = 0 then _ else _)
    rw [if_pos rfl]
    exact isBlackboardCable_zero_empty _
  have h1 : negKink.IsBlackboardCable 1 (E 1) := by
    show negKink.IsBlackboardCable 1 (if (1 : ℕ) = 0 then _ else _)
    rw [if_neg one_ne_zero]
    exact isBlackboardCable_one_self _
  have key := h E h0 h1
  rw [negKink_twist_one E h1, KirbyValueTests.twistEigenvalue_one_two.1, Nat.cast_one,
    Polynomial.Chebyshev.S_one, Polynomial.eval_X] at key
  exact kink_values_ne.2.1 key.symm

/-- `r = 3`: the Kirby colouring at the framed kinked unknots. `⟨ω_3⟩` has the value
`1 + μ_1 Δ_1² = 1 - A³ (A² + A⁻²)²` at `posKinkBand` and `1 + μ_1⁻¹ Δ_1² = 1 - A⁻³ (A² + A⁻²)²` at
`negKinkBand`, with `ω_3 = e_0 + Δ_1 e_1` the Kirby colouring of the round unknot's values.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem kink_isKirbyBracketValue_three :
    posKinkBand.IsKirbyBracketValue 3 (1 + Kauffman.twistEigenvalue 1 * ((e 1).eval δ) ^ 2) ∧
      posKinkBand.IsKirbyBracketValue 3 (1 - T 3 * (T 2 + T (-2)) ^ 2) ∧
      negKinkBand.IsKirbyBracketValue 3 (1 - T (-3) * (T 2 + T (-2)) ^ 2) ∧
      (FramedLink.positiveUnknot.IsBlackboardLinkOf posKink →
        FramedLink.positiveUnknot.IsKirbyBracketValue 3 (1 - T 3 * (T 2 + T (-2)) ^ 2)) := by
  have row : ∀ (L : FramedLink (ℝ × ℝ × ℝ)) (_ : Unique L.ι) (D : Khovanov.PlaneDiagram),
      L.IsBlackboardLinkOf D → L.IsKirbyBracketValue 3 (1 + δ * D.kauffmanBracket) := by
    intro L _ D hL
    set ω := ∑ i ∈ Finset.range (3 - 1), Polynomial.C ((e i).eval δ) * (e i) with hωd
    have hω : ω = Polynomial.C δ * Polynomial.X + Polynomial.C 1 := by
      rw [hωd]
      simp only [show 3 - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.cast_zero, Nat.cast_one, Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_one,
        Polynomial.eval_one, Polynomial.eval_X, zero_add, mul_one]
      ring
    let v : ℕ → ℤ[T;T⁻¹] := fun n => if n = 0 then 1 else D.kauffmanBracket
    have hv : ∀ n ∈ ω.support, (L.cable fun _ => n).IsBracketValue (v n) := by
      intro n hn
      have hn1 : n ≤ 1 := by
        have := Polynomial.le_natDegree_of_mem_supp n hn
        rw [hω] at this
        exact this.trans Polynomial.natDegree_linear_le
      interval_cases n
      · exact (cable_zero_isBracketValue_iff L 1).2 rfl
      · exact ⟨D, blackboardCableTie_le_one L D D 1 le_rfl hL (isBlackboardCable_one_self D),
          rfl⟩
    have key := FramedLink.isMultiBracketValue_tprod_of_unique ω v hv
    have hsum : ω.sum (fun n a => a * v n) = 1 + δ * D.kauffmanBracket := by
      rw [hωd, Kauffman.sum_C_mul_sum_mul]
      simp only [show 3 - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.cast_zero, Nat.cast_one, Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_one,
        Polynomial.eval_one, Polynomial.eval_X, zero_add]
      rw [← Polynomial.C_1, Polynomial.sum_C_index (by simp), Polynomial.sum_X_index (by simp)]
      simp [v]
    rw [hsum] at key
    exact ⟨ω, (KirbyValueTests.unknot_isKirbyBracketValue 3).1, key⟩
  have hδ : ∀ x : ℤ[T;T⁻¹], 1 + δ * (-x * δ) = 1 - x * (T 2 + T (-2)) ^ 2 := fun x => by ring
  have hp := row posKinkBand (inferInstanceAs (Unique Unit)) posKink
    posKinkBand_isBlackboardLinkOf
  rw [posKink_kauffmanBracket, hδ] at hp
  have hn := row negKinkBand (inferInstanceAs (Unique Unit)) negKink
    negKinkBand_isBlackboardLinkOf
  rw [negKink_kauffmanBracket, hδ] at hn
  refine ⟨?_, hp, hn, fun hD => ?_⟩
  · convert hp using 1
    rw [KirbyValueTests.twistEigenvalue_one_two.1, Nat.cast_one, Polynomial.Chebyshev.S_one,
      Polynomial.eval_X]
    ring
  · have hu := row FramedLink.positiveUnknot (inferInstanceAs (Unique Unit)) posKink hD
    rwa [posKink_kauffmanBracket, hδ] at hu

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem posKinkBand_kirbyValue_ne_untwisted :
    posKinkBand.IsKirbyBracketValue 3 (1 - T 3 * (T 2 + T (-2)) ^ 2) ∧
      (1 - T 3 * (T 2 + T (-2)) ^ 2 : ℤ[T;T⁻¹]) ≠ T 4 + 3 + T (-4) ∧
      (1 - T 3 * (T 2 + T (-2)) ^ 2 : ℤ[T;T⁻¹]) ≠ 1 - T (-3) * (T 2 + T (-2)) ^ 2 ∧
      (Kauffman.BracketValueUnique →
        ¬ posKinkBand.IsKirbyBracketValue 3 (T 4 + 3 + T (-4))) :=
  ⟨kink_isKirbyBracketValue_three.2.1, kink_values_ne.2.2.1, kink_values_ne.2.2.2.1,
    fun hU h => kink_values_ne.2.2.1
      (FramedLink.isKirbyBracketValue_unique hU kink_isKirbyBracketValue_three.2.1 h)⟩

/-- Catalogue: qt-con-kirby-coloring. -/
theorem positiveUnknot_isKirbyNormalizationValue_three
    (hD : FramedLink.positiveUnknot.IsBlackboardLinkOf posKink) (A : ℂˣ) :
    Kauffman.IsKirbyNormalizationValue 3 A (TuraevViro.eta 3 (A ^ 2) *
      (1 - (A : ℂ) ^ 3 * ((A : ℂ) ^ 2 + ((A : ℂ) ^ 2)⁻¹) ^ 2)) := by
  refine ⟨_, kink_isKirbyBracketValue_three.2.2.2 hD, ?_⟩
  simp [LaurentPolynomial.eval₂_T, zpow_neg]
  left
  ring

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-con-kirby-coloring. -/
theorem posKinkBand_cables :
    (posKinkBand.cable fun _ => 1).IsBracketValue (-T 3 * δ) ∧
      (∀ c, (posKinkBand.cable fun _ => 0).IsBracketValue c ↔ c = 1) ∧
      (Kauffman.BracketValueUnique → ¬ (posKinkBand.cable fun _ => 1).IsBracketValue δ) := by
  have h1 : (posKinkBand.cable fun _ => 1).IsBracketValue (-T 3 * δ) :=
    ⟨posKink, blackboardCableTie_le_one _ _ _ 1 le_rfl posKinkBand_isBlackboardLinkOf
      (isBlackboardCable_one_self _), posKink_kauffmanBracket⟩
  exact ⟨h1, cable_zero_isBracketValue_iff _, fun hU h => kink_values_ne.1 (hU _ _ _ h1 h)⟩

end KinkedKirbyTests

