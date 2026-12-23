import Canon.Topology.Knot.ColoredJones.Murakami
import Canon.Topology.Knot.VolumeConjecture
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Circle

noncomputable section

open Complex
open scoped Real MatrixGroups Topology
open Filter

/-- A polynomial vanishing on all peripheral eigenvalue pairs vanishes on the curve. -/
theorem eval_eq_zero_of_mem_aPolynomialCurve {Γ : Type*} [Group Γ] {γl γm : Γ}
    {f : MvPolynomial (Fin 2) ℂ}
    (hf : ∀ ρ : Γ →* SL(2, ℂ), ∀ q ∈ ChernSimons.peripheralEigenvalues γl γm ρ,
      MvPolynomial.eval ![(q.1 : ℂ), q.2] f = 0)
    {p : ℂˣ × ℂˣ} (hp : p ∈ aPolynomialCurve γl γm) :
    MvPolynomial.eval ![(p.1 : ℂ), p.2] f = 0 := by
  obtain ⟨P, hP, -, -, hz⟩ := hp
  refine (MvPolynomial.mem_zeroLocus_iff.1 hz) f (hP.1.2 ?_)
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro z ⟨ρ, q, hq, rfl⟩
  exact hf ρ q hq

theorem eq_one_of_smul_eq {v : Fin 2 → ℂ} (hv : v ≠ 0) {c : ℂ} (h : (1 : SL(2, ℂ)) • v = c • v) :
    c = 1 := by
  have h0 : (c - 1) • v = 0 := by rw [sub_smul, ← h, one_smul, one_smul, sub_self]
  rcases smul_eq_zero.1 h0 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hv

/-- With a trivial longitude class every point of the curve has `l = 1`. -/
theorem knotAPolynomialCurve_one_left {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (f : C(Y, X)) (y : Y) (γm : FundamentalGroup Y y) :
    knotAPolynomialCurve f y 1 γm ⊆ {p | p.1 = 1} := by
  intro p hp
  have := eval_eq_zero_of_mem_aPolynomialCurve (f := MvPolynomial.X 0 - 1) ?_ hp
  · simpa [sub_eq_zero, Units.val_eq_one] using this
  rintro ρ q ⟨v, hv, h1, -⟩
  rw [map_one, map_one] at h1
  simp [eq_one_of_smul_eq hv h1]

/-- With a trivial meridian class every point of the curve has `m = 1`. -/
theorem knotAPolynomialCurve_one_right {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (f : C(Y, X)) (y : Y) (γl : FundamentalGroup Y y) :
    knotAPolynomialCurve f y γl 1 ⊆ {p | p.2 = 1} := by
  intro p hp
  have := eval_eq_zero_of_mem_aPolynomialCurve (f := MvPolynomial.X 1 - 1) ?_ hp
  · simpa [sub_eq_zero, Units.val_eq_one] using this
  rintro ρ q ⟨v, hv, -, h1⟩
  rw [map_one, map_one] at h1
  simp [eq_one_of_smul_eq hv h1]

/-- The curve of the unknot (group `ℤ`, longitude `1`, meridian the generator) is empty: the
eigenvalue pairs fill the abelian line `l = 1`, which is excluded (the A-polynomial is `1`). -/
theorem aPolynomialCurve_unknot :
    aPolynomialCurve (1 : Multiplicative ℤ) (Multiplicative.ofAdd 1) = ∅ := by
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![1, Polynomial.X]
  have hker : ∀ J : Ideal (MvPolynomial (Fin 2) ℂ), MvPolynomial.X 0 - 1 ∈ J →
      RingHom.ker φ ≤ J := by
    intro J hJ f hf
    have h : Ideal.Quotient.mkₐ ℂ J =
        (Ideal.Quotient.mkₐ ℂ J).comp ((Polynomial.aeval (MvPolynomial.X 1)).comp φ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simpa [φ] using Ideal.Quotient.eq.2 hJ
      · simp [φ]
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, h]
    simp [(RingHom.mem_ker).1 hf]
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨P, hP, -, hne, -⟩
  have hIker : MvPolynomial.vanishingIdeal ℂ
      {z | ∃ ρ : Multiplicative ℤ →* SL(2, ℂ), ∃ q ∈ ChernSimons.peripheralEigenvalues
        (1 : Multiplicative ℤ) (Multiplicative.ofAdd 1) ρ, z = ![(q.1 : ℂ), q.2]} ≤
        RingHom.ker φ := by
    intro f hf
    rw [RingHom.mem_ker]
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine ((Set.finite_singleton (0 : ℂ)).infinite_compl).mono fun m hm ↦ ?_
    have hm : m ≠ 0 := hm
    have hz := (MvPolynomial.mem_vanishingIdeal_iff.1 hf) ![1, m]
      ⟨zpowersHom _ (Matrix.SpecialLinearGroup.diag2 m hm), (1, Units.mk0 m hm),
        ⟨Pi.single 0 1, fun h ↦ by simpa using congrFun h 0, by simp,
          by simpa using Matrix.SpecialLinearGroup.diag2_smul_single_i₁ hm⟩, by simp⟩
    have he : (Polynomial.aeval m).comp φ = MvPolynomial.aeval ![1, m] := by
      rw [MvPolynomial.comp_aeval]
      congr 1
      funext i
      fin_cases i <;> simp
    have := congrArg (fun g ↦ g f) he
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval]
      at this
    simpa [Polynomial.IsRoot, this] using hz
  have hX : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℂ) ∈ P := by
    apply hP.1.2
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro z ⟨ρ, q, ⟨v, hv, h1, -⟩, rfl⟩
    rw [map_one] at h1
    simp [eq_one_of_smul_eq hv h1]
  have hkP := hker P hX
  have heq : P = RingHom.ker φ := le_antisymm (hP.2 ⟨RingHom.ker_isPrime _, hIker⟩ hkP) hkP
  apply hne
  rw [heq]
  refine le_antisymm (hker _ (Ideal.subset_span rfl)) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  simp [φ]

/-- `ω = e^{2πi/3}`. -/
def rileyOmega : ℂ := exp (2 * π * I / (3 : ℕ))

theorem rileyOmega_sq_add : rileyOmega ^ 2 + rileyOmega + 1 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at h
  unfold rileyOmega
  linear_combination h

/-- Riley's `ρ(x₁)`. -/
def rileyA : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- Riley's `ρ(x₂)`. -/
def rileyB : SL(2, ℂ) := ⟨!![1, 0; -rileyOmega, 1], by simp [Matrix.det_fin_two_of]⟩

theorem coe_rileyA : (rileyA : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1] := rfl

theorem coe_rileyB : (rileyB : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; -rileyOmega, 1] := rfl

/-- The word `w = x₁⁻¹ x₂ x₁ x₂⁻¹`. -/
def figureEightWord : FreeGroup (Fin 2) :=
  (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹

/-- The relation `w x₁ w⁻¹ x₂⁻¹` of the figure-eight knot group. -/
def figureEightRels : Set (FreeGroup (Fin 2)) :=
  {figureEightWord * FreeGroup.of 0 * figureEightWord⁻¹ * (FreeGroup.of 1)⁻¹}

/-- The figure-eight knot group. -/
abbrev FigureEightGroup : Type := PresentedGroup figureEightRels

/-- The meridian `x₁`. -/
def figureEightMeridian : FigureEightGroup := PresentedGroup.of 0

/-- The longitude `x₂⁻¹ x₁ x₂ x₁⁻¹ x₁⁻¹ x₂ x₁ x₂⁻¹` (the reversed word of `w`, then `w`). -/
def figureEightLongitude : FigureEightGroup :=
  (PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 1 * (PresentedGroup.of 0)⁻¹ *
    (PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹

theorem rileyA_rel : rileyA⁻¹ * rileyB * rileyA * rileyB⁻¹ * rileyA =
    rileyB * (rileyA⁻¹ * rileyB * rileyA * rileyB⁻¹) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_rileyA,
    coe_rileyB, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | ring1 | (right; linear_combination rileyOmega_sq_add) |
      linear_combination rileyOmega_sq_add

theorem rileyRel : ∀ r ∈ figureEightRels, FreeGroup.lift ![rileyA, rileyB] r = 1 := by
  intro r hr
  rw [figureEightRels, Set.mem_singleton_iff] at hr
  subst hr
  simp only [figureEightWord, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [rileyA_rel]
  group

/-- Riley's representation of the figure-eight knot group. -/
def rileyRep : FigureEightGroup →* SL(2, ℂ) := PresentedGroup.toGroup rileyRel

theorem rileyRep_longitude : (rileyRep figureEightLongitude : Matrix (Fin 2) (Fin 2) ℂ) =
    !![-1, 4 * rileyOmega + 2; 0, -1] := by
  simp only [rileyRep, figureEightLongitude, map_mul, map_inv, PresentedGroup.toGroup.of,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, coe_rileyA, coe_rileyB,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (2 - 2 * rileyOmega) * rileyOmega_sq_add
  · linear_combination -2 * rileyOmega_sq_add
  · linear_combination -2 * rileyOmega ^ 2 * rileyOmega_sq_add
  · linear_combination (2 - 2 * rileyOmega) * rileyOmega_sq_add

/-- The relation of the figure-eight knot group, for two elements of `SL(2, ℂ)`. -/
theorem figureEightRel_of {A B : SL(2, ℂ)}
    (h : A⁻¹ * B * A * B⁻¹ * A = B * (A⁻¹ * B * A * B⁻¹)) :
    ∀ r ∈ figureEightRels, FreeGroup.lift ![A, B] r = 1 := by
  intro r hr
  rw [figureEightRels, Set.mem_singleton_iff] at hr
  subst hr
  simp only [figureEightWord, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [h]
  group

theorem figureEight_rel : (PresentedGroup.of 0 : FigureEightGroup)⁻¹ * PresentedGroup.of 1 *
    PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0 =
    PresentedGroup.of 1 * ((PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 0 *
      (PresentedGroup.of 1)⁻¹) := by
  have h := PresentedGroup.one_of_mem (rels := figureEightRels) (Set.mem_singleton _)
  simp only [figureEightWord, map_mul, map_inv] at h
  rw [← mul_inv_eq_one, ← h]
  rfl

/-- The longitude word in two elements of a group. -/
def longitudeWord {G : Type*} [Group G] (A B : G) : G :=
  B⁻¹ * A * B * A⁻¹ * A⁻¹ * B * A * B⁻¹

theorem map_figureEightLongitude {G : Type*} [Group G] (φ : FigureEightGroup →* G) :
    φ figureEightLongitude = longitudeWord (φ (PresentedGroup.of 0)) (φ (PresentedGroup.of 1)) := by
  simp [figureEightLongitude, longitudeWord]

theorem map_longitudeWord {G H : Type*} [Group G] [Group H] (φ : G →* H) (a b : G) :
    φ (longitudeWord a b) = longitudeWord (φ a) (φ b) := by
  simp [longitudeWord]

/-- The normal form `x₁ ↦ (M α; 0 M⁻¹)`. -/
def normA (M α : ℂ) (hM : M ≠ 0) : SL(2, ℂ) :=
  ⟨!![M, α; 0, M⁻¹], by simp [Matrix.det_fin_two_of, hM]⟩

/-- The normal form `x₂ ↦ (0 -1; 1 M + M⁻¹)`. -/
def normB (M : ℂ) : SL(2, ℂ) := ⟨!![0, -1; 1, M + M⁻¹], by simp [Matrix.det_fin_two_of]⟩

theorem coe_normA (M α : ℂ) (hM : M ≠ 0) :
    (normA M α hM : Matrix (Fin 2) (Fin 2) ℂ) = !![M, α; 0, M⁻¹] := rfl

theorem coe_normB (M : ℂ) : (normB M : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, M + M⁻¹] := rfl

/-- Riley's polynomial in the normal form coordinates. -/
def rileyPoly (M α : ℂ) : ℂ := α ^ 2 - (M ^ 2 + 1 - M⁻¹ ^ 2) * α + M ^ 2

/-- The `(0, 0)` entry of the longitude in the normal form. -/
def lamFn (M α : ℂ) : ℂ :=
  M ^ 6 * α - M ^ 6 + 2 * M ^ 5 * M⁻¹ * α + 2 * M ^ 4 * M⁻¹ ^ 2 - 2 * M ^ 4 * α ^ 2 + M ^ 4 * α -
    2 * M ^ 3 * M⁻¹ ^ 3 * α - 4 * M ^ 3 * M⁻¹ * α ^ 2 - M ^ 3 * M⁻¹ * α - M ^ 2 * M⁻¹ ^ 4 * α -
    M ^ 2 * M⁻¹ ^ 4 - M ^ 2 * M⁻¹ ^ 2 * α ^ 2 - 2 * M ^ 2 * M⁻¹ ^ 2 * α + M ^ 2 * α ^ 3 +
    2 * M * M⁻¹ ^ 3 * α ^ 2 + 2 * M * M⁻¹ ^ 3 * α + 2 * M * M⁻¹ * α ^ 3 + M * M⁻¹ * α ^ 2 +
    M⁻¹ ^ 4 * α ^ 2 + 2 * M⁻¹ ^ 4 * α + M⁻¹ ^ 4 + M⁻¹ ^ 2 * α ^ 3 + M⁻¹ ^ 2 * α ^ 2

theorem normA_relation_entry {M α : ℂ} (hM : M ≠ 0)
    (h : (normA M α hM)⁻¹ * normB M * normA M α hM * (normB M)⁻¹ * normA M α hM =
      normB M * ((normA M α hM)⁻¹ * normB M * normA M α hM * (normB M)⁻¹)) :
    rileyPoly M α = 0 := by
  have hmb : M * M⁻¹ = 1 := mul_inv_cancel₀ hM
  have h10 := congrArg (fun S : SL(2, ℂ) ↦ (S : Matrix (Fin 2) (Fin 2) ℂ) 1 0) h
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_normA,
    coe_normB, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two] at h10
  simp at h10
  unfold rileyPoly
  linear_combination -h10 + (-M ^ 2 + M⁻¹ ^ 2 + α) * hmb

theorem normA_relation {M α : ℂ} (hM : M ≠ 0) (hR : rileyPoly M α = 0) :
    (normA M α hM)⁻¹ * normB M * normA M α hM * (normB M)⁻¹ * normA M α hM =
      normB M * ((normA M α hM)⁻¹ * normB M * normA M α hM * (normB M)⁻¹) := by
  have hmb : M * M⁻¹ = 1 := mul_inv_cancel₀ hM
  unfold rileyPoly at hR
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_normA,
    coe_normB, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination M * hR
  · linear_combination (α + 1) * hR - α * hmb
  · linear_combination -hR + (-M ^ 2 + M⁻¹ ^ 2 + α) * hmb
  · linear_combination -M * hR - M * hmb

theorem longitudeWord_norm {M α : ℂ} (hM : M ≠ 0) :
    ((longitudeWord (normA M α hM) (normB M) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      lamFn M α := by
  simp only [longitudeWord, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    coe_normA, coe_normB, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  simp [lamFn]
  ring

theorem longitudeWord_norm_one_zero {M α : ℂ} (hM : M ≠ 0) (hR : rileyPoly M α = 0) :
    ((longitudeWord (normA M α hM) (normB M) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  have hmb : M * M⁻¹ = 1 := mul_inv_cancel₀ hM
  unfold rileyPoly at hR
  simp only [longitudeWord, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    coe_normA, coe_normB, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  simp
  linear_combination (M ^ 3 + M ^ 2 * M⁻¹ - M * α - M - M⁻¹ * α - M⁻¹) * hR +
    (-M ^ 3 - M ^ 2 * M⁻¹ + M * α + M⁻¹ * α) * hmb

/-- In the normal form the longitude eigenvalue `l` satisfies the figure-eight A-polynomial
`l + l⁻¹ = M⁴ + M⁻⁴ - M² - M⁻² - 2`, cleared of denominators. -/
theorem longitudeWord_norm_aPoly {M α l : ℂ} (hM : M ≠ 0) (hR : rileyPoly M α = 0)
    (hl : ((longitudeWord (normA M α hM) (normB M) : SL(2, ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0 = l)
    (hdet : l * ((longitudeWord (normA M α hM) (normB M) : SL(2, ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1) :
    M ^ 4 * l ^ 2 - (M ^ 8 - M ^ 6 - 2 * M ^ 4 - M ^ 2 + 1) * l + M ^ 4 = 0 := by
  have hmb : M * M⁻¹ = 1 := mul_inv_cancel₀ hM
  unfold rileyPoly at hR
  simp only [longitudeWord, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    coe_normA, coe_normB, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two] at hl hdet
  simp at hl hdet
  linear_combination (-M ^ 4 * l) * hl + (M ^ 4 * l * (-M ^ 4 - 2 * M ^ 3 * M⁻¹ -
    M ^ 2 * M⁻¹ ^ 2 + M ^ 2 * α + 2 * M ^ 2 + 2 * M * M⁻¹ * α + 4 * M * M⁻¹ + M⁻¹ ^ 2 * α +
    2 * M⁻¹ ^ 2)) * hR - M ^ 4 * hdet + (2 * M ^ 8 * l + 3 * M ^ 7 * M⁻¹ * l -
    2 * M ^ 6 * α * l - M ^ 6 * l - M ^ 5 * M⁻¹ ^ 3 * l - 4 * M ^ 5 * M⁻¹ * α * l -
    2 * M ^ 5 * M⁻¹ * l - 2 * M ^ 4 * M⁻¹ ^ 2 * α * l - M ^ 4 * M⁻¹ ^ 2 * l - 2 * M ^ 4 * l +
    M ^ 3 * M⁻¹ ^ 3 * l - M ^ 3 * M⁻¹ * l + M ^ 2 * M⁻¹ ^ 2 * l - M ^ 2 * l + M * M⁻¹ * l + l) *
    hmb

/-- `(l - 1)` times the figure-eight A-polynomial `l + l⁻¹ - (m⁴ + m⁻⁴ - m² - m⁻² - 2)` (Gukov
(5.24)), cleared of denominators: it vanishes on every peripheral eigenvalue pair. -/
def figureEightAPoly : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 ^ 4 * MvPolynomial.X 0 ^ 2 -
    (MvPolynomial.X 1 ^ 8 - MvPolynomial.X 1 ^ 6 - 2 * MvPolynomial.X 1 ^ 4 -
      MvPolynomial.X 1 ^ 2 + 1) * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 4)

theorem smul_smul_eq_of_smul_eq {X : SL(2, ℂ)} {v : Fin 2 → ℂ} {e : ℂ} (h : X • v = e • v)
    (s : ℂ) : X • (s • v) = (s * e) • v := by
  rw [smul_comm, h, smul_smul]

theorem inv_smul_eq_of_smul_eq {X : SL(2, ℂ)} {v : Fin 2 → ℂ} {e : ℂ} (he : e ≠ 0)
    (h : X • v = e • v) : X⁻¹ • v = e⁻¹ • v := by
  rw [inv_smul_eq_iff, smul_smul_eq_of_smul_eq h, inv_mul_cancel₀ he, one_smul]

theorem trace_conj_units {G : Type*} [Group G] (φ : G →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (g h : G) : Matrix.trace (φ (g * h * g⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (φ h : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]

open Matrix in
/-- Every peripheral eigenvalue pair of the figure-eight knot group lies on
`(l - 1) A(l, m) = 0`: either the meridian eigenvector is also one of `ρ(x₂)` (then `l = 1`),
or in the basis `(v, ρ(x₂) v)` the representation is in the normal form. -/
theorem figureEight_eigen (ρ : FigureEightGroup →* SL(2, ℂ)) (q : ℂˣ × ℂˣ)
    (hq : q ∈ ChernSimons.peripheralEigenvalues figureEightLongitude figureEightMeridian ρ) :
    MvPolynomial.eval ![(q.1 : ℂ), q.2] figureEightAPoly = 0 := by
  obtain ⟨v, hv, hl, hm⟩ := hq
  have hM : (q.2 : ℂ) ≠ 0 := q.2.ne_zero
  suffices key : ((q.1 : ℂ) - 1) * ((q.2 : ℂ) ^ 4 * (q.1 : ℂ) ^ 2 - ((q.2 : ℂ) ^ 8 -
      (q.2 : ℂ) ^ 6 - 2 * (q.2 : ℂ) ^ 4 - (q.2 : ℂ) ^ 2 + 1) * (q.1 : ℂ) + (q.2 : ℂ) ^ 4) = 0 by
    simpa [figureEightAPoly] using key
  set l : ℂ := (q.1 : ℂ)
  set M : ℂ := (q.2 : ℂ)
  set A := ρ (PresentedGroup.of 0)
  set B := ρ (PresentedGroup.of 1)
  have hA : A • v = M • v := hm
  set w := B • v with hw
  by_cases hd : v 0 * w 1 - v 1 * w 0 = 0
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, B • v = c • v := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
        refine ⟨w 1 / v 1, funext fun i ↦ ?_⟩
        fin_cases i
        · change w 0 = w 1 / v 1 * v 0
          rw [h0] at hd ⊢
          field_simp
          linear_combination -hd
        · change w 1 = w 1 / v 1 * v 1
          field_simp
      · refine ⟨w 0 / v 0, funext fun i ↦ ?_⟩
        fin_cases i
        · change w 0 = w 0 / v 0 * v 0
          field_simp
        · change w 1 = w 0 / v 0 * v 1
          field_simp
          linear_combination hd
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hv
      have := congrArg (B⁻¹ • ·) hc
      simpa using this
    have hBi := inv_smul_eq_of_smul_eq hc0 hc
    have hAi := inv_smul_eq_of_smul_eq hM hA
    have hlv : ρ figureEightLongitude • v = (1 : ℂ) • v := by
      rw [map_figureEightLongitude]
      change longitudeWord A B • v = _
      have hcomm : ∀ (X : SL(2, ℂ)) (s : ℂ) (u : Fin 2 → ℂ), X • s • u = s • X • u :=
        fun X s u ↦ smul_comm X s u
      simp only [longitudeWord, mul_smul, hcomm, hA, hc, hAi, hBi]
      simp only [smul_smul]
      congr 1
      field_simp
    have hl1 : l = 1 := smul_left_injective ℂ hv (hl.symm.trans hlv)
    rw [hl1]
    ring
  · have hA0 : A 0 0 * v 0 + A 0 1 * v 1 = M * v 0 := by
      simpa [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        using congrFun hA 0
    have hA1 : A 1 0 * v 0 + A 1 1 * v 1 = M * v 1 := by
      simpa [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        using congrFun hA 1
    have hw0 : w 0 = B 0 0 * v 0 + B 0 1 * v 1 := by
      simp [hw, Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hw1 : w 1 = B 1 0 * v 0 + B 1 1 * v 1 := by
      simp [hw, Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    set d := v 0 * w 1 - v 1 * w 0 with hd_def
    let Pm : Matrix (Fin 2) (Fin 2) ℂ := !![v 0, w 0; v 1, w 1]
    have hPdet : Pm.det = d := by simp [Pm, Matrix.det_fin_two_of, hd_def]; ring
    let Pu : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      Matrix.nonsingInvUnit Pm (by rw [hPdet]; exact isUnit_iff_ne_zero.2 hd)
    have hPu : (Pu : Matrix (Fin 2) (Fin 2) ℂ) = Pm := rfl
    let α := ((A 0 0 * w 0 + A 0 1 * w 1) * w 1 - (A 1 0 * w 0 + A 1 1 * w 1) * w 0) / d
    let β := (v 0 * (A 1 0 * w 0 + A 1 1 * w 1) - v 1 * (A 0 0 * w 0 + A 0 1 * w 1)) / d
    let γ := ((B 0 0 * w 0 + B 0 1 * w 1) * w 1 - (B 1 0 * w 0 + B 1 1 * w 1) * w 0) / d
    let δ := (v 0 * (B 1 0 * w 0 + B 1 1 * w 1) - v 1 * (B 0 0 * w 0 + B 0 1 * w 1)) / d
    have hAP : (A : Matrix (Fin 2) (Fin 2) ℂ) * Pm = Pm * !![M, α; 0, β] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Pm, α, β, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hA0
      · field_simp
        ring
      · linear_combination hA1
      · field_simp
        ring
    have hBP : (B : Matrix (Fin 2) (Fin 2) ℂ) * Pm = Pm * !![0, γ; 1, δ] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Pm, γ, δ, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -hw0
      · field_simp
        ring
      · linear_combination -hw1
      · field_simp
        ring
    let ρ' : FigureEightGroup →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      (MulAut.conj Pu⁻¹).toMonoidHom.comp (Matrix.SpecialLinearGroup.toGL.comp ρ)
    have hρ' : ∀ g, (ρ' g : Matrix (Fin 2) (Fin 2) ℂ) =
        ((Pu⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) *
          (ρ g : Matrix (Fin 2) (Fin 2) ℂ) * (Pu : Matrix (Fin 2) (Fin 2) ℂ) := fun g ↦ rfl
    have hconj : ∀ (g : FigureEightGroup) (N : Matrix (Fin 2) (Fin 2) ℂ),
        (ρ g : Matrix (Fin 2) (Fin 2) ℂ) * Pm = Pm * N → (ρ' g : Matrix (Fin 2) (Fin 2) ℂ) = N := by
      intro g N h
      rw [hρ', mul_assoc, hPu, h, ← mul_assoc, ← hPu, Units.inv_mul, one_mul]
    have hA' := hconj _ _ hAP
    have hB' := hconj _ _ hBP
    have hdetA : M * β = 1 := by
      have := Matrix.det_units_conj' Pu (A : Matrix (Fin 2) (Fin 2) ℂ)
      rw [← hρ', hA', Matrix.det_fin_two_of, Matrix.SpecialLinearGroup.det_coe] at this
      linear_combination this
    have hdetB : γ = -1 := by
      have := Matrix.det_units_conj' Pu (B : Matrix (Fin 2) (Fin 2) ℂ)
      rw [← hρ', hB', Matrix.det_fin_two_of, Matrix.SpecialLinearGroup.det_coe] at this
      linear_combination -this
    have htr : δ = M + β := by
      have hx : (PresentedGroup.of 1 : FigureEightGroup) =
          ((PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 0 *
            (PresentedGroup.of 1)⁻¹) * PresentedGroup.of 0 *
          ((PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 0 *
            (PresentedGroup.of 1)⁻¹)⁻¹ :=
        (mul_inv_eq_of_eq_mul figureEight_rel).symm
      have := congrArg (fun g ↦ Matrix.trace (ρ' g : Matrix (Fin 2) (Fin 2) ℂ)) hx
      rw [trace_conj_units, hA', hB', Matrix.trace_fin_two_of, Matrix.trace_fin_two_of] at this
      linear_combination this
    have hβ : β = M⁻¹ := eq_inv_of_mul_eq_one_right hdetA
    have hA'' : ρ' (PresentedGroup.of 0) = Matrix.SpecialLinearGroup.toGL (normA M α hM) :=
      Units.ext (by rw [hA', hβ]; rfl)
    have hB'' : ρ' (PresentedGroup.of 1) = Matrix.SpecialLinearGroup.toGL (normB M) :=
      Units.ext (by rw [hB', hdetB, htr, hβ]; rfl)
    have hR : rileyPoly M α = 0 := by
      apply normA_relation_entry hM
      apply Matrix.SpecialLinearGroup.toGL_injective
      have := congrArg ρ' figureEight_rel
      simpa only [map_mul, map_inv, hA'', hB''] using this
    have hlam : (ρ' figureEightLongitude : Matrix (Fin 2) (Fin 2) ℂ) =
        ((longitudeWord (normA M α hM) (normB M) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [map_figureEightLongitude, hA'', hB'', ← map_longitudeWord]
      rfl
    have hPe : Pm *ᵥ Pi.single 0 1 = v := by
      ext i
      fin_cases i <;> simp [Pm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hev : (ρ' figureEightLongitude : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single 0 1 =
        l • Pi.single 0 1 := by
      rw [hρ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPu, hPe]
      change ((Pu⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        (ρ figureEightLongitude • v) = _
      rw [hl, Matrix.mulVec_smul, ← hPe, ← hPu, Matrix.mulVec_mulVec, Units.inv_mul,
        Matrix.one_mulVec]
    rw [hlam] at hev
    have h00 := congrFun hev 0
    have h10 := congrFun hev 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h00 h10
    have hdet : l * ((longitudeWord (normA M α hM) (normB M) : SL(2, ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
      have := (longitudeWord (normA M α hM) (normB M)).2
      rw [Matrix.det_fin_two, h00, h10] at this
      linear_combination this
    linear_combination (l - 1) * longitudeWord_norm_aPoly hM hR h00 hdet

/-- A root `α(M)` of `rileyPoly M` for real `M` near `1`. -/
def alphaFn (M : ℝ) : ℂ :=
  (((M ^ 2 + 1 - M⁻¹ ^ 2 : ℝ) : ℂ) + I * Real.sqrt (4 * M ^ 2 - (M ^ 2 + 1 - M⁻¹ ^ 2) ^ 2)) / 2

theorem rileyPoly_alphaFn {M : ℝ} (h : 0 ≤ 4 * M ^ 2 - (M ^ 2 + 1 - M⁻¹ ^ 2) ^ 2) :
    rileyPoly M (alphaFn M) = 0 := by
  set s := Real.sqrt (4 * M ^ 2 - (M ^ 2 + 1 - M⁻¹ ^ 2) ^ 2)
  have hs : (s : ℂ) ^ 2 = 4 * (M : ℂ) ^ 2 - ((M : ℂ) ^ 2 + 1 - (M : ℂ)⁻¹ ^ 2) ^ 2 := by
    exact_mod_cast Real.sq_sqrt h
  unfold rileyPoly alphaFn
  push_cast
  linear_combination (-(1 : ℂ) / 4) * hs + ((s : ℂ) ^ 2 / 4) * Complex.I_sq

/-- The normal form at a root of `rileyPoly` is a representation, and `(lamFn M α, M)` is one of
its peripheral eigenvalue pairs. -/
theorem mem_eigenvalues_normal {M α : ℂ} (hM : M ≠ 0) (hR : rileyPoly M α = 0) :
    ∃ ρ : FigureEightGroup →* SL(2, ℂ), ∃ q ∈ ChernSimons.peripheralEigenvalues
      figureEightLongitude figureEightMeridian ρ, ![lamFn M α, M] = ![(q.1 : ℂ), q.2] := by
  let ρ := PresentedGroup.toGroup (figureEightRel_of (normA_relation hM hR))
  have hρ0 : ρ (PresentedGroup.of 0) = normA M α hM := PresentedGroup.toGroup.of _
  have hρ1 : ρ (PresentedGroup.of 1) = normB M := PresentedGroup.toGroup.of _
  have h10 := longitudeWord_norm_one_zero hM hR
  have h00 := longitudeWord_norm (α := α) hM
  have hl0 : lamFn M α ≠ 0 := by
    intro h
    have := (longitudeWord (normA M α hM) (normB M)).2
    rw [Matrix.det_fin_two, h00, h10, h] at this
    simp at this
  refine ⟨ρ, (Units.mk0 _ hl0, Units.mk0 M hM), ⟨Pi.single 0 1, ?_, ?_, ?_⟩, rfl⟩
  · intro h
    simpa using congrFun h 0
  · rw [map_figureEightLongitude, hρ0, hρ1, Matrix.SpecialLinearGroup.smul_def]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h10]
  · rw [figureEightMeridian, hρ0, Matrix.SpecialLinearGroup.smul_def, coe_normA]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The complete hyperbolic structure of the figure-eight knot complement (Riley's
representation) lies on the curve at `(l, m) = (-1, 1)`, on a one-dimensional component (the
normal form gives eigenvalue pairs `(l(M), M)` tending to `(-1, 1)` as `M → 1`) other than
the abelian line. -/
theorem aPolynomialCurve_figureEight_complete :
    ((-1, 1) : ℂˣ × ℂˣ) ∈ aPolynomialCurve figureEightLongitude figureEightMeridian := by
  set E : Set (Fin 2 → ℂ) := {z | ∃ ρ : FigureEightGroup →* SL(2, ℂ), ∃ q ∈
    ChernSimons.peripheralEigenvalues figureEightLongitude figureEightMeridian ρ,
      z = ![(q.1 : ℂ), q.2]} with hE
  set I := MvPolynomial.vanishingIdeal ℂ E with hI
  set m0 := RingHom.ker (MvPolynomial.eval (![-1, 1] : Fin 2 → ℂ)) with hm0
  have hm0p : m0.IsPrime := RingHom.ker_isPrime _
  have hEpt : ![(((-1 : ℂˣ)) : ℂ), ((1 : ℂˣ) : ℂ)] ∈ E := by
    refine ⟨rileyRep, ((-1, 1) : ℂˣ × ℂˣ), ⟨![1, 0], fun h ↦ by simpa using congrFun h 0, ?_, ?_⟩,
      rfl⟩
    · rw [Matrix.SpecialLinearGroup.smul_def, rileyRep_longitude]
      ext k
      fin_cases k <;> simp
    · rw [Matrix.SpecialLinearGroup.smul_def, figureEightMeridian, rileyRep,
        PresentedGroup.toGroup.of]
      ext k
      fin_cases k <;> simp [coe_rileyA]
  have hIm0 : I ≤ m0 := fun f hf ↦ by
    rw [RingHom.mem_ker]
    simpa using (MvPolynomial.mem_vanishingIdeal_iff.1 hf) _ hEpt
  obtain ⟨P, hP, hPm0⟩ := Ideal.exists_minimalPrimes_le hIm0
  have hFI : figureEightAPoly ∈ I := by
    rw [hI, MvPolynomial.mem_vanishingIdeal_iff]
    rintro z ⟨ρ, q, hq, rfl⟩
    exact figureEight_eigen ρ q hq
  have hF0 : figureEightAPoly ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval ![(2 : ℂ), 1]) h
    simp [figureEightAPoly] at this
    norm_num at this
  have hPne : P ≠ m0 := by
    intro hPeq
    rw [hPeq] at hP
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    set S := hfin.toFinset.erase m0
    have hnle : ¬ S.inf id ≤ m0 := by
      rw [hm0p.inf_le']
      rintro ⟨Q, hQ, hQle⟩
      rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
      exact hQ.1 (le_antisymm hQle (hP.2 hQ.2.1 hQle))
    obtain ⟨g, hgS, hgm⟩ := SetLike.not_le_iff_exists.1 hnle
    have hgI : g * (MvPolynomial.X 1 - 1) ∈ I := by
      have hrad : g * (MvPolynomial.X 1 - 1) ∈ I.radical := by
        rw [← Ideal.sInf_minimalPrimes]
        refine Submodule.mem_sInf.2 fun Q hQ ↦ ?_
        by_cases hQm : Q = m0
        · subst hQm
          exact Ideal.mul_mem_left _ _ (by simp [hm0])
        · have hmem : Q ∈ S := by
            rw [Finset.mem_erase, Set.Finite.mem_toFinset]
            exact ⟨hQm, hQ⟩
          exact Ideal.mul_mem_right _ _ (SetLike.le_def.1 (Finset.inf_le (f := id) hmem) hgS)
      obtain ⟨n, hn⟩ := hrad
      rw [hI, MvPolynomial.mem_vanishingIdeal_iff] at hn ⊢
      intro z hz
      exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow]; exact hn z hz⟩
    have hfam : ∀ M : ℝ, M ≠ 0 → M ≠ 1 → 0 ≤ 4 * M ^ 2 - (M ^ 2 + 1 - M⁻¹ ^ 2) ^ 2 →
        MvPolynomial.eval ![lamFn M (alphaFn M), (M : ℂ)] g = 0 := by
      intro M hM0 hM1 hdisc
      have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
      obtain ⟨ρ, q, hq, hzq⟩ := mem_eigenvalues_normal hMc (rileyPoly_alphaFn hdisc)
      have h := (MvPolynomial.mem_vanishingIdeal_iff.1 hgI) _ ⟨ρ, q, hq, hzq⟩
      rw [map_mul] at h
      rcases mul_eq_zero.1 h with h | h
      · simpa using h
      · simp at h
        exact absurd h (sub_ne_zero.2 (by exact_mod_cast hM1))
    have hcont : ContinuousAt
        (fun M : ℝ ↦ MvPolynomial.eval ![lamFn M (alphaFn M), (M : ℂ)] g) 1 := by
      refine (MvPolynomial.continuous_eval (p := g)).continuousAt.comp (f := fun M : ℝ ↦
        ![lamFn M (alphaFn M), (M : ℂ)]) ?_
      refine continuousAt_pi.2 fun i ↦ ?_
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        unfold lamFn alphaFn
        fun_prop (disch := norm_num)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        fun_prop
    have hval : lamFn ((1 : ℝ) : ℂ) (alphaFn 1) = -1 := by
      have hr := rileyPoly_alphaFn (M := 1) (by norm_num)
      unfold rileyPoly at hr
      unfold lamFn
      simp only [Complex.ofReal_one, inv_one, one_pow, mul_one, one_mul] at hr ⊢
      linear_combination (4 * alphaFn 1 + 2) * hr
    have hev : ∀ᶠ M : ℝ in 𝓝[>] 1,
        MvPolynomial.eval ![lamFn (M : ℂ) (alphaFn M), (M : ℂ)] g = 0 := by
      have hd : ∀ᶠ M in 𝓝 (1 : ℝ), 0 < 4 * M ^ 2 - (M ^ 2 + 1 - M⁻¹ ^ 2) ^ 2 := by
        have : ContinuousAt (fun M : ℝ ↦ 4 * M ^ 2 - (M ^ 2 + 1 - M⁻¹ ^ 2) ^ 2) 1 := by
          fun_prop (disch := norm_num)
        exact continuousAt_const.eventually_lt this (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hd, self_mem_nhdsWithin] with M hM hM1
      exact hfam M (ne_of_gt (lt_trans zero_lt_one hM1)) (ne_of_gt hM1) hM.le
    have h0 : MvPolynomial.eval ![lamFn ((1 : ℝ) : ℂ) (alphaFn 1), ((1 : ℝ) : ℂ)] g = 0 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hev.mono fun M h ↦ h.symm))
    rw [hval, Complex.ofReal_one] at h0
    exact hgm (by rw [hm0, RingHom.mem_ker]; exact h0)
  refine ⟨P, hP, le_antisymm ?_ ?_, ?_, ?_⟩
  · have hFP : Ideal.span {figureEightAPoly} ≤ P := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hP.1.2 hFI
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hF0)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
    refine (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hFP)
      (Ideal.Quotient.factor_surjective hFP)).trans ?_
    have h2 : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {figureEightAPoly}) + 1 ≤
        ((2 : ℕ∞) : WithBot ℕ∞) := by simpa using h1
    revert h2
    generalize ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {figureEightAPoly}) = x
    intro h2
    induction x using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe x =>
      rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe] at h2
      rw [← WithBot.coe_one, WithBot.coe_le_coe]
      induction x using ENat.recTopCoe with
      | top => simp at h2
      | coe k =>
        norm_cast at h2 ⊢
        omega
  · rw [ringKrullDim_quotient, Order.one_le_krullDim_iff]
    exact ⟨⟨⟨P, hP.1.1⟩, by simp [PrimeSpectrum.mem_zeroLocus]⟩,
      ⟨⟨m0, hm0p⟩, by simpa [PrimeSpectrum.mem_zeroLocus] using hPm0⟩,
      lt_of_le_of_ne hPm0 fun h ↦ hPne (congrArg (fun x ↦ x.1.asIdeal) h)⟩
  · intro h
    have := hPm0 (h ▸ Ideal.subset_span rfl : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℂ) ∈ P)
    rw [hm0, RingHom.mem_ker] at this
    norm_num at this
  · rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    have := hPm0 hf
    rw [hm0, RingHom.mem_ker] at this
    simpa using this

theorem lobachevsky_neg (x : ℝ) : Real.lobachevsky (-x) = -Real.lobachevsky x := by
  unfold Real.lobachevsky
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    (f := fun t ↦ Real.log |2 * Real.sin t|)
  simp only [Real.sin_neg, mul_neg, abs_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-x)] at h
  rw [h]
  ring

/-- `θ(0) = arccos(1/2) = π/3`. -/
theorem figureEightTheta_zero : figureEightTheta 0 = π / 3 := by
  rw [figureEightTheta, mul_zero, Real.cos_zero,
    show (1 : ℝ) - 1 / 2 = Real.cos (π / 3) by rw [Real.cos_pi_div_three]; norm_num,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- `V(0) = Λ(π/6) - Λ(-π/6) = 2Λ(π/6)`. -/
theorem figureEightVolumeFunction_zero :
    figureEightVolumeFunction 0 = 2 * Real.lobachevsky (π / 6) := by
  rw [figureEightVolumeFunction, figureEightTheta_zero, zero_mul, zero_add, zero_sub,
    show π / 3 / 2 = π / 6 by ring, lobachevsky_neg]
  ring

/-- `θ(1/6) = arccos 0 = π/2`, so `V(1/6) = Λ(5π/12) + Λ(π/12)`. -/
theorem figureEightVolumeFunction_one_sixth :
    figureEightVolumeFunction (1 / 6) =
      Real.lobachevsky (5 * π / 12) + Real.lobachevsky (π / 12) := by
  have hθ : figureEightTheta (1 / 6) = π / 2 := by
    rw [figureEightTheta, show 2 * π * (1 / 6) = π / 3 by ring, Real.cos_pi_div_three, sub_self,
      Real.arccos_zero]
  rw [figureEightVolumeFunction, hθ, show 1 / 6 * π + π / 2 / 2 = 5 * π / 12 by ring,
    show 1 / 6 * π - π / 2 / 2 = -(π / 12) by ring, lobachevsky_neg]
  ring

/-- `V` is even. -/
theorem figureEightVolumeFunction_neg (a : ℝ) :
    figureEightVolumeFunction (-a) = figureEightVolumeFunction a := by
  have hθ : figureEightTheta (-a) = figureEightTheta a := by
    rw [figureEightTheta, figureEightTheta, mul_neg, Real.cos_neg]
  rw [figureEightVolumeFunction, figureEightVolumeFunction, hθ,
    show -a * π + figureEightTheta a / 2 = -(a * π - figureEightTheta a / 2) by ring,
    show -a * π - figureEightTheta a / 2 = -(a * π + figureEightTheta a / 2) by ring,
    lobachevsky_neg, lobachevsky_neg]
  ring

/-- The 2-braid `σ₁`. -/
def posCrossing : List (Fin (2 - 1) × Bool) := [(⟨0, by decide⟩, true)]

/-- The 2-braid `σ₁⁻¹`. -/
def negCrossing : List (Fin (2 - 1) × Bool) := [(⟨0, by decide⟩, false)]

theorem isClosedBraidLabeling_one_crossing (b : Bool) {z : Fin 2 → Fin 2 → ℂ}
    (h0 : ∀ t p, z t p ≠ 0) (hz : z 1 = z 0) :
    ColoredJones.IsClosedBraidLabeling (n := 2) [(⟨0, by decide⟩, b)] z := by
  refine ⟨h0, fun t ↦ ⟨?_, fun p hpa hpb ↦ ?_⟩, hz⟩
  · fin_cases t
    change z 0 0 * z 0 1 = z 1 0 * z 1 1
    rw [hz]
  · exfalso
    fin_cases t
    fin_cases p
    exacts [hpa rfl, hpb rfl]

/-- On three strands with the single letter `σ₁`, strand 3 does not meet the crossing, so a
labelling that changes its label across the letter is not a closed-braid labelling. -/
theorem not_isClosedBraidLabeling_passing_strand :
    ¬ ColoredJones.IsClosedBraidLabeling (n := 3) [(0, true)]
      (fun t p ↦ if t = 0 ∧ p = 2 then 2 else 1) := by
  rintro ⟨-, h, -⟩
  have := (h 0).2 2 (by decide) (by decide)
  simp at this

/-- On three strands with the word `σ₁σ₁`, a labelling that moves strand 3 to `2` across the first
letter and back to `1` across the second agrees at top and bottom, and is still not a closed-braid
labelling: only the passing-strand condition rejects it. -/
theorem not_isClosedBraidLabeling_passing_strand_closed :
    ¬ ColoredJones.IsClosedBraidLabeling (n := 3) [(0, true), (0, true)]
      (fun t p ↦ if t = 1 ∧ p = 2 then 2 else 1) := by
  rintro ⟨-, h, -⟩
  have := (h 0).2 2 (by decide) (by decide)
  simp at this

/-- The labels `1, 2` above and `2, 1` below the crossing of the 2-braid `σ₁` are not those of a
closed braid: the closure identifies the two levels. -/
theorem not_isClosedBraidLabeling_open :
    ¬ ColoredJones.IsClosedBraidLabeling posCrossing ![![1, 2], ![2, 1]] := by
  rintro ⟨-, -, h⟩
  have h0 := congrFun h 0
  change (2 : ℂ) = 1 at h0
  norm_num at h0

/-- Mirror symmetry: the potential of `σ₁` at `z⁻¹` is that of `σ₁⁻¹` at `z` (`ξ_N ↦ ξ_N⁻¹`), for
every labelling of the arcs of the closure. -/
theorem potentialFunction_mirror (z : Fin 2 → Fin 2 → ℂ) (h0 : ∀ t p, z t p ≠ 0)
    (hz : z 1 = z 0) :
    ColoredJones.potentialFunction posCrossing
        ⟨fun t p ↦ (z t p)⁻¹,
          isClosedBraidLabeling_one_crossing true (fun t p ↦ inv_ne_zero (h0 t p)) (by simp [hz])⟩ =
      ColoredJones.potentialFunction negCrossing
        ⟨z, isClosedBraidLabeling_one_crossing false h0 hz⟩ := by
  unfold ColoredJones.potentialFunction
  erw [Fin.sum_univ_one, Fin.sum_univ_one]
  simp [posCrossing, negCrossing, inv_mul_eq_div]

/-- At the labels `z ≡ 1` (`ξ_N^0`) a crossing contributes five terms `Li₂(1)`. -/
theorem potentialFunction_posCrossing_one :
    ColoredJones.potentialFunction posCrossing
      ⟨fun _ _ ↦ 1, isClosedBraidLabeling_one_crossing true (fun _ _ ↦ one_ne_zero) rfl⟩ =
      5 * dilog 1 := by
  unfold ColoredJones.potentialFunction
  erw [Fin.sum_univ_one]
  simp [posCrossing]
  ring

/-- With both strands of `σ₁` carrying the same label `c` the crossing index is `1` and the two
strands contribute `Li₂(c)` and `Li₂(c⁻¹)` twice each. -/
theorem potentialFunction_posCrossing_const (c : ℂ) (hc : c ≠ 0) :
    ColoredJones.potentialFunction posCrossing
      ⟨fun _ _ ↦ c, isClosedBraidLabeling_one_crossing true (fun _ _ ↦ hc) rfl⟩ =
      dilog 1 + 2 * dilog c + 2 * dilog c⁻¹ := by
  unfold ColoredJones.potentialFunction
  erw [Fin.sum_univ_one]
  simp [posCrossing, div_self hc]
  ring

/-- The braid with no letters has no crossing, so its potential vanishes. -/
theorem potentialFunction_nil (z : {z : Fin ([] : List (Fin (2 - 1) × Bool)).length.succ →
    Fin 2 → ℂ // ColoredJones.IsClosedBraidLabeling (n := 2) [] z}) :
    ColoredJones.potentialFunction (n := 2) [] z = 0 := by
  simp [ColoredJones.potentialFunction]

namespace ComplementaryLemmas.ClosedBraidLabeling

/-- The inverse of a matrix whose entries vanish where a grading of the indices changes has the
same property. -/
theorem inv_apply_eq_zero {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (g : ι → ℕ)
    {M : Matrix ι ι K} (hM : ∀ i j, g i ≠ g j → M i j = 0) {i j : ι} (h : g i ≠ g j) :
    M⁻¹ i j = 0 := by
  by_cases hu : IsUnit M.det
  · have := M.invertibleOfIsUnitDet hu
    rcases h.lt_or_gt with hlt | hlt
    · have hb : M.BlockTriangular fun x ↦ OrderDual.toDual (g x) := fun a b hab ↦
        hM a b (ne_of_lt (OrderDual.toDual_lt_toDual.1 hab))
      exact Matrix.blockTriangular_inv_of_blockTriangular hb (OrderDual.toDual_lt_toDual.2 hlt)
    · have hb : M.BlockTriangular g := fun a b hab ↦ hM a b (ne_of_gt hab)
      exact Matrix.blockTriangular_inv_of_blockTriangular hb hlt
  · rw [Matrix.nonsing_inv_apply_not_isUnit M hu, Matrix.zero_apply]

/-- An entry of the `R`-matrix of the source, or of its inverse, in row `(i, j)` and column
`(k, l)` is zero unless `i + j = k + l`. -/
theorem add_eq_add_of_murakamiRMatrix_ne_zero {N : ℕ} (r : ℂˣ) (b : Bool) {i j k l : Fin N}
    (h : (if b then ColoredJones.murakamiRMatrix r N else (ColoredJones.murakamiRMatrix r N)⁻¹)
      (i, j) (k, l) ≠ 0) : (i : ℕ) + j = k + l := by
  have hR : ∀ p s : Fin N × Fin N, ((p.1 : ℕ) + p.2) ≠ (s.1 : ℕ) + s.2 →
      ColoredJones.murakamiRMatrix r N p s = 0 := fun p s hps ↦
    if_neg fun hc ↦ hps hc.2
  by_contra hne
  cases b
  · exact h (inv_apply_eq_zero (fun p : Fin N × Fin N ↦ (p.1 : ℕ) + p.2) hR hne)
  · exact h (hR (i, j) (k, l) hne)

/-- Every labelling of the arcs of a closed braid by basis vectors `e_i` that contributes to the
coloured Jones polynomial, because no entry of the `R`-matrix or its inverse at a crossing is zero,
gives through the powers `exp (2πi/N) ^ i` a labelling on which the potential function is
defined. -/
theorem isClosedBraidLabeling_of_murakamiWordMatrix_ne_zero {N n : ℕ} (r : ℂˣ)
    (w : List (Fin (n - 1) × Bool)) (x : Fin (w.length + 1) → Fin n → Fin N)
    (hx : x (Fin.last _) = x 0) (h : ∀ t : Fin w.length,
      ColoredJones.murakamiWordMatrix r N n [w.get t] (x t.castSucc) (x t.succ) ≠ 0) :
    ColoredJones.IsClosedBraidLabeling w fun t p ↦ exp (2 * π * I / N) ^ (x t p : ℕ) := by
  refine ⟨fun t p ↦ pow_ne_zero _ (exp_ne_zero _), fun t ↦ ?_, by simp only [hx]⟩
  have ht := h t
  simp only [ColoredJones.murakamiWordMatrix, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Matrix.of_apply] at ht
  have hp : ∀ p : Fin n, (p : ℕ) ≠ (w.get t).1 → (p : ℕ) ≠ (w.get t).1 + 1 →
      x t.castSucc p = x t.succ p := by
    by_contra hc
    exact ht (if_neg hc)
  rw [if_pos hp] at ht
  dsimp only
  refine ⟨?_, fun p ha hb ↦ ?_⟩
  · rw [← pow_add, ← pow_add, add_eq_add_of_murakamiRMatrix_ne_zero r _ ht]
  · rw [hp p (fun e ↦ ha (Fin.ext e)) fun e ↦ hb (Fin.ext e)]

/-- Across the letters of `σ₁σ₁` the labels `1, 1` go to `2, 3` and back. No label is zero, no
strand misses a crossing and the ends agree: only the rule for the products rejects this
labelling. -/
theorem not_isClosedBraidLabeling_products :
    ¬ ColoredJones.IsClosedBraidLabeling (n := 2) [(0, true), (0, true)]
      ![![1, 1], ![2, 3], ![1, 1]] := by
  rintro ⟨-, h, -⟩
  have h0 := (h 0).1
  change (1 : ℂ) * 1 = 2 * 3 at h0
  norm_num at h0

/-- The label `0` is no power of a root of unity. -/
theorem not_isClosedBraidLabeling_zero :
    ¬ ColoredJones.IsClosedBraidLabeling (n := 2) [(0, true)] fun _ _ ↦ 0 :=
  fun h ↦ h.1 0 0 rfl

/-- The labels of the source's diagram of the figure-eight knot, the closure of `σ₁σ₂⁻¹σ₁σ₂⁻¹`: the
open strand carries `a`, the two others `b` and `c`. -/
theorem isClosedBraidLabeling_figureEight {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ColoredJones.IsClosedBraidLabeling (n := 3) [(0, true), (1, false), (0, true), (1, false)]
      ![![a, b, c], ![b, a, c], ![b, a, c], ![a, b, c], ![a, b, c]] := by
  refine ⟨fun t p ↦ ?_, fun t ↦ ⟨?_, fun p hpa hpb ↦ ?_⟩, rfl⟩
  · fin_cases t <;> fin_cases p <;> assumption
  · fin_cases t
    exacts [mul_comm a b, rfl, mul_comm b a, rfl]
  · fin_cases t <;> fin_cases p <;> first | rfl | exact absurd rfl hpa | exact absurd rfl hpb

/-- At a crossing of a labelled closed braid the two joined pairs of labels have the same ratio. For
labels `exp (2πi/N) ^ i` it is the power of `exp (2πi/N)` with exponent `±m`, `m` the summation
index of the `R`-matrix. -/
theorem div_eq_div_of_isClosedBraidLabeling {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {z : Fin (w.length + 1) → Fin n → ℂ} (hz : ColoredJones.IsClosedBraidLabeling w z)
    (t : Fin w.length) {a b : Fin n} (ha : (a : ℕ) = (w.get t).1)
    (hb : (b : ℕ) = (w.get t).1 + 1) :
    z t.castSucc b / z t.succ a = z t.succ b / z t.castSucc a := by
  obtain ⟨h0, h, -⟩ := hz
  have ht := (h t).1
  rw [show (⟨(w.get t).1, by omega⟩ : Fin n) = a from Fin.ext ha.symm,
    show (⟨(w.get t).1 + 1, by omega⟩ : Fin n) = b from Fin.ext hb.symm] at ht
  rw [div_eq_div_iff (h0 _ _) (h0 _ _)]
  linear_combination ht

/-- The potential function of the figure-eight knot at the labels of
`isClosedBraidLabeling_figureEight`. -/
theorem potentialFunction_figureEight {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ColoredJones.potentialFunction _ ⟨_, isClosedBraidLabeling_figureEight ha hb hc⟩ =
      2 * dilog 1 + dilog (a / c) + dilog (b / c) + 2 * dilog a + 4 * dilog a⁻¹ + 2 * dilog b +
        4 * dilog b⁻¹ + 4 * dilog c := by
  unfold ColoredJones.potentialFunction
  erw [Fin.sum_univ_four]
  change dilog (b / b) + dilog b + dilog a + dilog a⁻¹ + dilog b⁻¹ +
    (dilog (a / c) + dilog a⁻¹ + dilog a⁻¹ + dilog c + dilog c) +
    (dilog (a / a) + dilog a + dilog b + dilog b⁻¹ + dilog a⁻¹) +
    (dilog (b / c) + dilog b⁻¹ + dilog b⁻¹ + dilog c + dilog c) = _
  rw [div_self ha, div_self hb]
  ring

end ComplementaryLemmas.ClosedBraidLabeling

/-- The `n`-th term `|ev n|^{−s}` of the spectral zeta function of a spectrum `ev` (`0` for a
zero mode). -/
def spectralZetaTerm (ev : ℕ → ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  if ev n = 0 then 0 else ((|ev n| : ℝ) : ℂ) ^ (-s)

/-- Each spectral zeta term is entire. -/
theorem spectralZetaTerm_analyticAt (ev : ℕ → ℝ) (n : ℕ) (s : ℂ) :
    AnalyticAt ℂ (spectralZetaTerm ev n) s := by
  by_cases h0 : ev n = 0
  · have e : spectralZetaTerm ev n = fun _ ↦ 0 :=
      funext fun s ↦ by simp [spectralZetaTerm, h0]
    rw [e]; exact analyticAt_const
  · have e : spectralZetaTerm ev n = fun s ↦ ((|ev n| : ℝ) : ℂ) ^ (-s) :=
      funext fun s ↦ by simp [spectralZetaTerm, h0]
    rw [e]
    exact analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.2 (abs_pos.2 h0))

/-- The derivative of a spectral zeta term at `0` is `−log |ev n|`. -/
theorem hasDerivAt_spectralZetaTerm (ev : ℕ → ℝ) (n : ℕ) :
    HasDerivAt (spectralZetaTerm ev n) (if ev n = 0 then 0 else -(Real.log |ev n| : ℂ)) 0 := by
  by_cases h0 : ev n = 0
  · have e : spectralZetaTerm ev n = fun _ ↦ 0 :=
      funext fun s ↦ by simp [spectralZetaTerm, h0]
    rw [e, if_pos h0]; exact hasDerivAt_const _ _
  · have hpos : (0 : ℝ) < |ev n| := abs_pos.2 h0
    have e : spectralZetaTerm ev n = fun s ↦ ((|ev n| : ℝ) : ℂ) ^ (-s) :=
      funext fun s ↦ by simp [spectralZetaTerm, h0]
    rw [e, if_neg h0]
    convert (hasDerivAt_neg' (0 : ℂ)).const_cpow (c := ((|ev n| : ℝ) : ℂ))
      (Or.inl (ofReal_ne_zero.2 hpos.ne')) using 1
    simp only [neg_zero, cpow_zero, one_mul, ofReal_log hpos.le, mul_neg, mul_one]

/-- `|∏ (if c then 1 else x)| = ∏ (if c then 1 else |x|)`. -/
theorem abs_prod_ite_one (f : ℕ → ℝ) (N : ℕ) :
    |∏ n ∈ Finset.range N, if f n = 0 then 1 else f n| =
      ∏ n ∈ Finset.range N, if f n = 0 then 1 else |f n| := by
  rw [Finset.abs_prod]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  split_ifs <;> simp

/-- For a spectrum with finitely many nonzero eigenvalues the ζ-regularised determinant is the
product of their absolute values (the finite-dimensional determinant `det' |T|`).
Catalogue: qt-not-ray-singer-analytic-torsion-sl-2-c-twisted. -/
theorem zetaRegularizedDet_eq_prod_of_finite (ev : ℕ → ℝ) (N : ℕ)
    (h : ∀ n, N ≤ n → ev n = 0) :
    zetaRegularizedDet ev = ∏ n ∈ Finset.range N, if ev n = 0 then 1 else |ev n| := by
  set Z : ℂ → ℂ := fun s ↦ ∑ n ∈ Finset.range N, spectralZetaTerm ev n s with hZ
  have hZa : AnalyticOnNhd ℂ Z Set.univ := fun s _ ↦
    Finset.analyticAt_fun_sum _ fun n _ ↦ spectralZetaTerm_analyticAt ev n s
  have hZs (s : ℂ) :
      HasSum (fun n ↦ if ev n = 0 then 0 else ((|ev n| : ℝ) : ℂ) ^ (-s)) (Z s) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [h n (by simpa using hn), if_true]
  have hex : ∃ (ζ : ℂ → ℂ) (U : Set ℂ) (s₀ : ℝ), IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ ζ U ∧ {s : ℂ | s₀ < s.re} ⊆ U ∧ ∀ s : ℂ, s₀ < s.re →
        HasSum (fun n ↦ if ev n = 0 then 0 else ((|ev n| : ℝ) : ℂ) ^ (-s)) (ζ s) :=
    ⟨Z, Set.univ, 0, isOpen_univ, isPreconnected_univ, Set.mem_univ _, hZa,
      Set.subset_univ _, fun s _ ↦ hZs s⟩
  rw [zetaRegularizedDet, dif_pos hex]
  obtain ⟨U, s₀, hUo, hUc, h0U, hζa, hHU, hζs⟩ := hex.choose_spec
  have hmem : ((s₀ + 1 : ℝ) : ℂ) ∈ {s : ℂ | s₀ < s.re} := by simp
  have heq : Set.EqOn hex.choose Z U := by
    refine hζa.eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ hZa z (Set.mem_univ z)) hUc
      (hHU hmem) ?_
    have ho : IsOpen {s : ℂ | s₀ < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds hmem] with s hs
    exact (hζs s hs).unique (hZs s)
  have hd : deriv hex.choose 0 = deriv Z 0 :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hUo.mem_nhds h0U) heq)
  have hZd : HasDerivAt Z
      (∑ n ∈ Finset.range N, if ev n = 0 then 0 else -(Real.log |ev n| : ℂ)) 0 :=
    HasDerivAt.fun_sum fun n _ ↦ hasDerivAt_spectralZetaTerm ev n
  rw [hd, hZd.deriv, re_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  by_cases h0 : ev n = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0, neg_re, ofReal_re, neg_neg, Real.exp_log (abs_pos.2 h0)]

/-- Agreement of `zetaRegularizedDet` and `ChernSimons.rayTorsion` with the source's torsion
`T(A) = (det' Δ)² / |det' L₋|` (Gukov (3.37), which prints the square root,
⸢√T(A^(α)) = det(Δ)/√|det(L_−)|⸣, printed p. 28; at `A = A^{(hyperb)}` in (6.26)): when the
twisted Laplacian `Δ` (nonnegative spectrum `specΔ`) and the odd-form operator `L₋` (spectrum
`specL`) have finitely many nonzero modes, the ζ-regularised determinants are the ordinary
determinants `det' Δ = ∏ λ`, `det' L₋ = ∏ μ` over the nonzero eigenvalues, and the torsion is
`(∏ λ)² / |∏ μ|`.
Catalogue: qt-not-ray-singer-analytic-torsion-sl-2-c-twisted. -/
theorem zetaRegularizedDet_rayTorsion_agreement (specΔ specL : ℕ → ℝ) (N : ℕ)
    (hΔ : ∀ n, N ≤ n → specΔ n = 0) (hL : ∀ n, N ≤ n → specL n = 0)
    (hΔnonneg : ∀ n, 0 ≤ specΔ n) :
    zetaRegularizedDet specΔ = (∏ n ∈ Finset.range N, if specΔ n = 0 then 1 else specΔ n) ∧
      |zetaRegularizedDet specL| = |∏ n ∈ Finset.range N, if specL n = 0 then 1 else specL n| ∧
      ChernSimons.rayTorsion specΔ specL =
        (∏ n ∈ Finset.range N, if specΔ n = 0 then 1 else specΔ n) ^ 2 /
          |∏ n ∈ Finset.range N, if specL n = 0 then 1 else specL n| := by
  have hdΔ : zetaRegularizedDet specΔ =
      ∏ n ∈ Finset.range N, if specΔ n = 0 then 1 else specΔ n := by
    rw [zetaRegularizedDet_eq_prod_of_finite specΔ N hΔ]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp [abs_of_nonneg (hΔnonneg n)]
  have hdL : |zetaRegularizedDet specL| =
      |∏ n ∈ Finset.range N, if specL n = 0 then 1 else specL n| := by
    rw [zetaRegularizedDet_eq_prod_of_finite specL N hL, abs_prod_ite_one]
    refine abs_of_nonneg (Finset.prod_nonneg fun n _ ↦ ?_)
    split_ifs <;> positivity
  exact ⟨hdΔ, hdL, by rw [ChernSimons.rayTorsion, hdΔ, hdL]⟩

/-- Test instance of the agreement: `Δ` with the modes `1, 9` and `L₋` with the single mode
`−3` give `T = (1 · 9)² / |−3| = 27`.
Catalogue: qt-not-ray-singer-analytic-torsion-sl-2-c-twisted. -/
theorem rayTorsion_two_modes :
    ChernSimons.rayTorsion (fun n ↦ if n = 0 then 1 else if n = 1 then 9 else 0)
      (fun n ↦ if n = 0 then -3 else 0) = 27 := by
  obtain ⟨-, -, h⟩ := zetaRegularizedDet_rayTorsion_agreement
    (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else if n = 1 then 9 else 0)
    (fun n : ℕ ↦ if n = 0 then (-3 : ℝ) else 0) 2
    (fun n hn ↦ by simp [show n ≠ 0 by omega, show n ≠ 1 by omega])
    (fun n hn ↦ by simp [show n ≠ 0 by omega])
    (fun n ↦ by split_ifs <;> norm_num)
  rw [h]
  norm_num [Finset.prod_range_succ]

/-- Mirror symmetry with the braid words `σ₁`, `σ₁⁻¹` written out: for labellings `z` of `σ₁` and
`z'` of `σ₁⁻¹` with `z = z'⁻¹`, the two potentials agree. A negative crossing given the
positive-crossing terms, or `ξ^m = z_i/z_l` at a positive crossing, breaks it at
`z' = (1, -2)`, where it would force `Li₂(-2) = Li₂(-1/2)`.
Catalogue: qt-def-potential-function-v. -/
theorem potentialFunction_mirror_explicit
    (z : {z : Fin 2 → Fin 2 → ℂ //
      ColoredJones.IsClosedBraidLabeling (n := 2) [(⟨0, by decide⟩, true)] z})
    (z' : {z : Fin 2 → Fin 2 → ℂ //
      ColoredJones.IsClosedBraidLabeling (n := 2) [(⟨0, by decide⟩, false)] z})
    (h : ∀ t p, z.1 t p = (z'.1 t p)⁻¹) :
    ColoredJones.potentialFunction (n := 2) [(⟨0, by decide⟩, true)] z =
      ColoredJones.potentialFunction (n := 2) [(⟨0, by decide⟩, false)] z' := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨z', hz'⟩ := z'
  obtain rfl : z = fun t p ↦ (z' t p)⁻¹ := funext fun t ↦ funext fun p ↦ h t p
  exact potentialFunction_mirror z' hz'.1 hz'.2.2

/-- On the circle, with the identity as boundary map and the trivial class as longitude, every
point of the curve has `l = 1`, whatever the meridian class (`knotAPolynomialCurve_one_left` on a
concrete space). With longitude and meridian exchanged, the winding-number representations of
`π₁(S¹)` put the whole line `m = 1` on the curve, `(-1, 1)` among its points.
Catalogue: qt-con-character-variety-of-a-knot-complement-as-the-a-polynomial-c. -/
theorem knotAPolynomialCurve_circle_one_left :
    ∀ γm : FundamentalGroup Circle 1,
      knotAPolynomialCurve (ContinuousMap.id Circle) 1 1 γm ⊆ {p | p.1 = 1} :=
  fun γm ↦ knotAPolynomialCurve_one_left (ContinuousMap.id Circle) 1 γm

end
