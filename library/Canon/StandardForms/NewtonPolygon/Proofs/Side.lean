/-
What the ideal point of a side knows about the side.
-/
import Canon.Algebra.Slope
import Canon.StandardForms.NewtonPolygon
import Canon.StandardForms.NewtonPolygon.Proofs.Place

/-!
# The ideal point of a side, and the slope

At the ideal point of a side the largest monomials are those on the side, so the side is the only
one that holds them all, and the peripheral traces are regular exactly in its direction.

## Main results

* `StandardForms.NewtonPolygon.exists_idealPoint_of_isNewtonSide`.
-/

noncomputable section

open MvPolynomial

namespace StandardForms.NewtonPolygon

/-- A point on the segment between two lattice points is in the direction of their difference. -/
theorem mul_eq_mul_of_mem_segment {u v : ℤ × ℤ} {a b : ℕ}
    (h : (((a : ℝ), (b : ℝ)) : ℝ × ℝ) ∈
      segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ))) :
    ((a : ℤ) - u.1) * (v.2 - u.2) = ((b : ℤ) - u.2) * (v.1 - u.1) := by
  obtain ⟨c, d, -, -, hcd, he⟩ := h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have : ((((a : ℤ) - u.1) * (v.2 - u.2) : ℤ) : ℝ) =
      ((((b : ℤ) - u.2) * (v.1 - u.1) : ℤ) : ℝ) := by
    push_cast
    obtain rfl : c = 1 - d := by linarith
    rw [← h1, ← h2]
    ring
  exact_mod_cast this

/-- A side has a slope `p / q` in lowest terms, and the vectors in its direction are the multiples
of `(q, p)`. -/
theorem exists_slope_of_ne {u v : ℤ × ℤ} (huv : u ≠ v) :
    ∃ p q : ℤ, IsCoprime p q ∧ Slope.ofSegment (0, 0) (q, p) = Slope.ofSegment u v ∧
      ∀ i j : ℤ, i * (v.2 - u.2) = j * (v.1 - u.1) ↔ i * p = j * q := by
  have hgcd : 0 < Int.gcd (v.1 - u.1) (v.2 - u.2) := Nat.pos_of_ne_zero fun h0 => by
    rw [Int.gcd_eq_zero_iff] at h0
    exact huv (Prod.ext (by omega) (by omega))
  obtain ⟨n, q, p, hn, hcop, hq, hp⟩ := Int.exists_gcd_one' hgcd
  have hn0 : (n : ℤ) ≠ 0 := by omega
  refine ⟨p, q, (Int.isCoprime_iff_gcd_eq_one.2 hcop).symm, ?_, fun i j => ?_⟩
  · simp only [Slope.ofSegment, Slope.ofPair, sub_zero, hq, hp, mul_eq_zero, hn0, or_false]
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [if_neg hq0, if_neg hq0]
      refine congrArg _ ?_
      push_cast
      rw [mul_div_mul_right _ _ (by exact_mod_cast hn0)]
  · rw [hp, hq, ← mul_assoc, ← mul_assoc]
    exact mul_left_inj' hn0

/-- The sum of a non-zero element and its inverse lies in a valuation subring exactly when the
element has value one. -/
theorem add_inv_mem_iff_valuation_eq_one {K : Type*} [Field K] (O : ValuationSubring K) {z : K}
    (hz : z ≠ 0) : z + z⁻¹ ∈ O ↔ O.valuation z = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hne
    rw [← O.valuation_le_one_iff] at h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1 < O.valuation z⁻¹ := by
        rw [map_inv₀]
        exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hz)).2 hlt
      rw [Valuation.map_add_eq_of_lt_right _ (hlt.trans h1)] at h
      exact h1.not_ge h
    · have h1 : O.valuation z⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
      rw [Valuation.map_add_eq_of_lt_left _ (h1.trans hgt)] at h
      exact hgt.not_ge h
  · exact add_mem ((valuation_eq_one_iff_mem O hz).1 h).1 ((valuation_eq_one_iff_mem O hz).1 h).2

/-- Where the units among the monomials are those in the direction of a side, and the monomial of
an end of the side is the largest, strictly off the side, a monomial is one of the largest exactly
when it lies on the side, and the side is the only one that holds all the largest ones. -/
theorem dominant_iff_mem_segment {K : Type*} [Field K] {O : ValuationSubring K} {l m : K}
    (hO : ∀ c : ℤ, c ≠ 0 → O.valuation (c : K) = 1) (hl : l ≠ 0) (hm : m ≠ 0)
    {A : MvPolynomial (Fin 2) ℤ} {u v : ℤ × ℤ} (h : A.IsNewtonSide u v)
    (hunit : ∀ i j : ℤ, O.valuation (l ^ i * m ^ j) = 1 ↔ i * (v.2 - u.2) = j * (v.1 - u.1))
    (hmax : ∀ e ∈ A.support,
      O.valuation (l ^ ((e 0 : ℤ) - u.1) * m ^ ((e 1 : ℤ) - u.2)) ≤ 1 ∧
        (O.valuation (l ^ ((e 0 : ℤ) - u.1) * m ^ ((e 1 : ℤ) - u.2)) = 1 →
          (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ) ∈
            segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ)))) :
    (∀ e ∈ A.support,
        IsDominantExponent O A l m e ↔
          (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ) ∈
            segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ))) ∧
      ∀ u' v' : ℤ × ℤ, A.IsNewtonSide u' v' →
        (∀ e, IsDominantExponent O A l m e →
          (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ) ∈
            segment ℝ (((u'.1 : ℝ), (u'.2 : ℝ)) : ℝ × ℝ) ((v'.1 : ℝ), (v'.2 : ℝ))) →
          segment ℝ (((u'.1 : ℝ), (u'.2 : ℝ)) : ℝ × ℝ) ((v'.1 : ℝ), (v'.2 : ℝ)) =
            segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ)) := by
  set R' : (Fin 2 →₀ ℕ) → K := fun e => l ^ ((e 0 : ℤ) - u.1) * m ^ ((e 1 : ℤ) - u.2) with hR'
  have hscale : ∀ e : Fin 2 →₀ ℕ,
      O.valuation (l ^ e 0 * m ^ e 1) = O.valuation (R' e) * O.valuation (l ^ u.1 * m ^ u.2) :=
    fun e => by
      rw [← map_mul]
      simp only [hR', zpow_sub₀ hl, zpow_sub₀ hm, zpow_natCast]
      congr 1
      field_simp
  have hpos : 0 < O.valuation (l ^ u.1 * m ^ u.2) :=
    (Valuation.pos_iff _).2 (mul_ne_zero (zpow_ne_zero _ hl) (zpow_ne_zero _ hm))
  have hterm : ∀ e ∈ A.support, O.valuation (A.coeff e * (l ^ e 0 * m ^ e 1)) =
      O.valuation (R' e) * O.valuation (l ^ u.1 * m ^ u.2) := fun e he => by
    rw [map_mul, hO _ (mem_support_iff.1 he), one_mul, hscale]
  have hdom : ∀ e ∈ A.support, IsDominantExponent O A l m e ↔
      ∀ e' ∈ A.support, O.valuation (R' e') ≤ O.valuation (R' e) := fun e he => by
    simp only [IsDominantExponent, he, true_and, hterm e he]
    exact forall₂_congr fun e' he' => by rw [hterm e' he', mul_le_mul_iff_left₀ hpos]
  have hon : ∀ e ∈ A.support, ((((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ) ∈
      segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ))) →
      IsDominantExponent O A l m e := fun e he hseg =>
    (hdom e he).2 fun e' he' => by
      have : O.valuation (R' e) = 1 := (hunit _ _).2 (mul_eq_mul_of_mem_segment hseg)
      rw [this]
      exact (hmax e' he').1
  obtain ⟨eu, heu, heu0, heu1⟩ := exists_support_eq_of_isNewtonSide h
  obtain ⟨ev, hev, hev0, hev1⟩ := exists_support_eq_of_isNewtonSide (isNewtonSide_symm h)
  have hRu : O.valuation (R' eu) = 1 := by simp [hR', heu0, heu1]
  refine ⟨fun e he => ⟨fun hd => (hmax e he).2 (le_antisymm (hmax e he).1 ?_), hon e he⟩, ?_⟩
  · exact hRu ▸ (hdom e he).1 hd eu heu
  · intro u' v' h' hall
    have hcast : ∀ {e : Fin 2 →₀ ℕ} {z : ℤ × ℤ}, (e 0 : ℤ) = z.1 → (e 1 : ℤ) = z.2 →
        (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ) = ((z.1 : ℝ), (z.2 : ℝ)) := fun h1 h2 => by
      rw [← h1, ← h2]
      simp
    have hu := hall eu (hon eu heu (hcast heu0 heu1 ▸ left_mem_segment ℝ _ _))
    have hv := hall ev (hon ev hev (hcast hev0 hev1 ▸ right_mem_segment ℝ _ _))
    rw [hcast heu0 heu1] at hu
    rw [hcast hev0 hev1] at hv
    exact segment_eq_of_isNewtonSide h h' hu hv

variable {G : Type*} [Group G]

/-- A side of the Newton polygon of a factor `A` of an A-polynomial gives a component of `A = 0`,
a curve of triangular representations over it and an ideal point at which the largest monomials
are those on the side, which is the only side with all of them, and at which the peripheral traces
are regular exactly in the direction of the slope of the side. -/
theorem exists_idealPoint_of_isNewtonSide [Group.FG G] {ℓ μ : G}
    {A B : MvPolynomial (Fin 2) ℤ} (hB : IsAPolynomial G ℓ μ B) (hAB : A ∣ B) {u v : ℤ × ℤ}
    (h : A.IsNewtonSide u v) :
    ∃ (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G)) (f : MvPolynomial (Fin 2) ℂ)
      (y : AlgebraicSet.Place ℂ D.functionField) (p q : ℤ),
      ((∀ ρ ∈ D.carrier, (ρ ℓ).1 1 0 = 0 ∧ (ρ μ).1 1 0 = 0) ∧
        Irreducible f ∧ f ∣ MvPolynomial.map (Int.castRingHom ℂ) A ∧
        MvPolynomial.vanishingIdeal ℂ
            ((fun ρ => (![(ρ ℓ).1 0 0, (ρ μ).1 0 0] : Fin 2 → ℂ)) '' D.carrier) =
          Ideal.span {f}) ∧
      (let l := (CharacterVariety.curveTautologicalRep D ℓ).1 0 0
        let m := (CharacterVariety.curveTautologicalRep D μ).1 0 0
        let plane := fun e : Fin 2 →₀ ℕ => (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ)
        let side := fun u v : ℤ × ℤ =>
          segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) (((v.1 : ℝ), (v.2 : ℝ)) : ℝ × ℝ)
        D.IsIdealPoint y ∧ l ≠ 0 ∧ m ≠ 0 ∧
          ¬ (l ∈ y.ring ∧ l⁻¹ ∈ y.ring ∧ m ∈ y.ring ∧ m⁻¹ ∈ y.ring) ∧
          (∀ e ∈ A.support, IsDominantExponent y.ring A l m e ↔ plane e ∈ side u v) ∧
          ∀ u' v' : ℤ × ℤ, A.IsNewtonSide u' v' →
            (∀ e, IsDominantExponent y.ring A l m e → plane e ∈ side u' v') →
              side u' v' = side u v) ∧
      IsCoprime p q ∧ Slope.ofSegment (0, 0) (q, p) = Slope.ofSegment u v ∧
      ∀ i j : ℤ, (CharacterVariety.curveTautologicalRep D (ℓ ^ i * μ ^ j)).1.trace ∈ y.ring ↔
        i * p = j * q := by
  obtain ⟨D, f, y, htri, hf, hfA, hid, hunit, hmax⟩ := exists_curve_place_of_isNewtonSide hB hAB h
  obtain ⟨p, q, hpq, hslope, hdir⟩ := exists_slope_of_ne h.1
  have hl := eigenFunction_ne_zero D fun r hr => (htri r hr).1
  have hm := eigenFunction_ne_zero D fun r hr => (htri r hr).2
  have hne : ¬ (eigenFunction D ℓ ∈ y.ring ∧ (eigenFunction D ℓ)⁻¹ ∈ y.ring ∧
      eigenFunction D μ ∈ y.ring ∧ (eigenFunction D μ)⁻¹ ∈ y.ring) := by
    rintro ⟨h1, h2, h3, h4⟩
    have e1 := (hunit 1 0).1 (by
      simpa using (valuation_eq_one_iff_mem y.ring hl).2 ⟨h1, h2⟩)
    have e2 := (hunit 0 1).1 (by
      simpa using (valuation_eq_one_iff_mem y.ring hm).2 ⟨h3, h4⟩)
    exact h.1 (Prod.ext (by omega) (by omega))
  obtain ⟨hdom, huniq⟩ := dominant_iff_mem_segment (fun c hc => by
    rw [← map_intCast (algebraMap ℂ D.functionField)]
    exact valuation_algebraMap_eq_one _ y.algebraMap_mem (Int.cast_ne_zero.2 hc)) hl hm h hunit hmax
  refine ⟨D, f, y, p, q, ⟨htri, hf, hfA, hid⟩,
    ⟨isIdealPoint_of_not_units D htri y hne, hl, hm, hne, hdom, huniq⟩, hpq, hslope,
    fun i j => ?_⟩
  rw [trace_zpow_mul_zpow D htri i j, add_inv_mem_iff_valuation_eq_one _
    (mul_ne_zero (zpow_ne_zero i hl) (zpow_ne_zero j hm)), hunit, hdir]

end StandardForms.NewtonPolygon
