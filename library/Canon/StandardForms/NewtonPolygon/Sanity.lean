/-
Tests for zero loci in the torus and dominant monomials.
-/
import Canon.StandardForms.NewtonPolygon
import Canon.AlgebraicSet.Curve
import Canon.Lemmas.AlgebraicSet.Line
import Canon.Lemmas.AlgebraicSet.LineCurve
import Canon.Lemmas.StandardForms.NewtonPolygon.LineEquation
import Canon.Lemmas.StandardForms.NewtonPolygon.SidePlace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Tests for zero loci in the torus and dominant monomials

The points of a zero locus are the solutions with both coordinates non-zero; its regular
functions are exactly the Laurent polynomials; the line `m = 1` in the torus is an irreducible
component of itself, a curve with an ideal point.  A monomial is dominant exactly when the
quotients by its term are integral, and at a zero at least two are.  At the 2-adic valuation the
coefficients count, at a place over `ℂ` they do not: where `t` is large the dominant exponents for
`(t, 1)`, `(1, t)`, `(t, t)` and `(t⁻¹, 1)` are those with largest first, second or total and
with least first exponent.
-/

namespace StandardForms.NewtonPolygon.Sanity

open MvPolynomial AlgebraicSet
open scoped Topology

variable {A : MvPolynomial (Fin 2) ℤ}

/-- The points of the zero locus in the torus, in coordinates, are the solutions of the equation
with both coordinates non-zero. -/
theorem range_coord (A : MvPolynomial (Fin 2) ℤ) :
    (Set.range fun (z : (torusZeroLocus A).Point) i => (torusZeroLocus.coord A i).1 z) =
      {x : Fin 2 → ℂ | x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ aeval x A = 0} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z.1 0).ne_zero, (z.1 1).ne_zero, z.2⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨⟨![Units.mk0 _ h0, Units.mk0 _ h1], ?_⟩, funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)⟩
    convert h using 2
    congr 1
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- A non-zero constant has no zeros. -/
theorem isEmpty_point_one : IsEmpty (torusZeroLocus 1).Point :=
  ⟨fun z => one_ne_zero (α := ℂ) ((map_one _).symm.trans z.2)⟩

/-- The axis `l = 0` is outside the torus. -/
theorem isEmpty_point_X : IsEmpty (torusZeroLocus (X 0)).Point :=
  ⟨fun z => (z.1 0).ne_zero ((aeval_X _ 0).symm.trans z.2)⟩

/-- The equation `l - 1` cuts out the line `l = 1`, with `m` free. -/
theorem exists_point_X_sub_one :
    ∃ z : (torusZeroLocus (X 0 - 1)).Point,
      (torusZeroLocus.coord (X 0 - 1) 0).1 z = 1 ∧
        (torusZeroLocus.coord (X 0 - 1) 1).1 z = 2 := by
  obtain ⟨z, hz⟩ := (range_coord (X 0 - 1)).symm.subset
    (show (![1, 2] : Fin 2 → ℂ) ∈ {x : Fin 2 → ℂ | x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ _} by simp)
  exact ⟨z, congrFun hz 0, congrFun hz 1⟩

/-- The A-polynomial `l * m ^ 6 + 1` of a trefoil without `l - 1` vanishes at `(-1, 1)`. -/
theorem exists_point_trefoil :
    (![-1, 1] : Fin 2 → ℂ) ∈ Set.range fun (z : (torusZeroLocus (X 0 * X 1 ^ 6 + 1)).Point) i =>
      (torusZeroLocus.coord (X 0 * X 1 ^ 6 + 1) i).1 z := by
  rw [range_coord]
  simp

/-- The inverses of the coordinates are regular. -/
theorem inv_coord_mem (A : MvPolynomial (Fin 2) ℤ) (i : Fin 2) :
    (fun z => ((torusZeroLocus.coord A i).1 z)⁻¹) ∈ (torusZeroLocus A).regularFunctions := by
  refine Algebra.subset_adjoin (R := ℂ) (A := TorusZeros A → ℂ) ⟨.inr i, funext fun z => ?_⟩
  exact Units.val_inv_eq_inv_val _

/-- The regular functions are exactly the Laurent polynomials in the two coordinates. -/
theorem mem_regularFunctions_iff (f : TorusZeros A → ℂ) :
    f ∈ (torusZeroLocus A).regularFunctions ↔
      ∃ (p : MvPolynomial (Fin 2) ℂ) (n : ℕ), ∀ z : TorusZeros A,
        f z * ((z.1 0 : ℂ) * (z.1 1 : ℂ)) ^ n = eval (fun i => (z.1 i : ℂ)) p := by
  change f ∈ Algebra.adjoin ℂ (Set.range (torusGenerator A)) ↔ _
  constructor
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨i | i, rfl⟩ := hf
      · exact ⟨X i, 0, fun z => by simp [torusGenerator]⟩
      · exact ⟨X (1 - i), 1, fun z => by
          fin_cases i
          · simp [torusGenerator]
          · simp [torusGenerator, mul_comm (z.1 0 : ℂ)]⟩
    | algebraMap r => exact ⟨C r, 0, fun z => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨p, n, hp⟩ := hf
      obtain ⟨q, k, hq⟩ := hg
      refine ⟨p * (X 0 * X 1) ^ k + q * (X 0 * X 1) ^ n, n + k, fun z => ?_⟩
      simp only [Pi.add_apply, map_add, map_mul, map_pow, eval_X, ← hp z, ← hq z]
      ring
    | mul f g _ _ hf hg =>
      obtain ⟨p, n, hp⟩ := hf
      obtain ⟨q, k, hq⟩ := hg
      refine ⟨p * q, n + k, fun z => ?_⟩
      simp only [Pi.mul_apply, map_mul, ← hp z, ← hq z]
      ring
  · rintro ⟨p, n, hp⟩
    have hf : f = fun z : TorusZeros A =>
        eval (fun i => (z.1 i : ℂ)) p *
          (((torusGenerator A (.inr 0) * torusGenerator A (.inr 1)) ^ n) z) := by
      funext z
      rw [← hp z]
      simp [torusGenerator, mul_pow]
      field_simp
    rw [hf]
    refine mul_mem ?_ (pow_mem (mul_mem (Algebra.subset_adjoin (Set.mem_range_self _))
      (Algebra.subset_adjoin (Set.mem_range_self _))) n)
    clear hp hf
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [eval_C]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      simp only [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      simp only [map_mul, eval_X]
      exact mul_mem hp (Algebra.subset_adjoin ⟨.inl i, rfl⟩)

/-! ### The line `m = 1` -/

theorem snd_eq_one (z : (torusZeroLocus lineEq).Point) : (z.1 1 : ℂ) = 1 := by
  simpa [lineEq, sub_eq_zero] using z.2

theorem point_ext {z w : (torusZeroLocus lineEq).Point} (h : (z.1 0 : ℂ) = w.1 0) : z = w :=
  Subtype.ext (funext (Fin.forall_fin_two.2
    ⟨Units.ext h, Units.ext ((snd_eq_one z).trans (snd_eq_one w).symm)⟩))

theorem exists_point {t : ℂ} (ht : t ≠ 0) :
    ∃ z : (torusZeroLocus lineEq).Point, (z.1 0 : ℂ) = t :=
  ⟨⟨![Units.mk0 t ht, 1], by simp [lineEq]⟩, rfl⟩

theorem infinite_univ : (Set.univ : Set (torusZeroLocus lineEq).Point).Infinite := by
  intro h
  refine (Set.finite_singleton (0 : ℂ)).infinite_compl
    ((h.image fun z => (z.1 0 : ℂ)).subset fun t ht => ?_)
  obtain ⟨z, hz⟩ := exists_point ht
  exact ⟨z, trivial, hz⟩

theorem exists_polynomial (f : (torusZeroLocus lineEq).regularFunctions) :
    ∃ (p : Polynomial ℂ) (n : ℕ), ∀ z,
      f.1 z * (z.1 0 : ℂ) ^ n = p.eval (z.1 0 : ℂ) := by
  obtain ⟨p, n, hp⟩ := (mem_regularFunctions_iff f.1).1 f.2
  refine ⟨aeval ![Polynomial.X, 1] p, n, fun z => ?_⟩
  have h := hp z
  rw [snd_eq_one, mul_one] at h
  rw [h, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, aeval_eq_eval]
  exact congrArg (fun x => eval x p)
    (funext (Fin.forall_fin_two.2 ⟨by simp, by simp [snd_eq_one]⟩))

theorem finite_zeros (f : (torusZeroLocus lineEq).regularFunctions) (hf : f ≠ 0) :
    (zeroLocus (torusZeroLocus lineEq).regularFunctions {f}).Finite := by
  obtain ⟨p, n, hp⟩ := exists_polynomial f
  have h0 : p ≠ 0 := by
    rintro rfl
    refine hf (Subtype.ext (funext fun z => ?_))
    exact (mul_eq_zero.1 ((hp z).trans Polynomial.eval_zero)).resolve_right
      (pow_ne_zero _ (z.1 0).ne_zero)
  refine Set.Finite.of_finite_image ((Polynomial.finite_setOfPred_isRoot h0).subset ?_)
    (f := fun z => (z.1 0 : ℂ)) fun z _ w _ h => point_ext h
  rintro _ ⟨z, hz, rfl⟩
  have h := hp z
  rw [show f.1 z = 0 from hz f rfl, zero_mul] at h
  exact h.symm

/-- The function that is `1` at `(1, 1)` and `0` elsewhere on the line `m = 1` is not regular. -/
theorem indicator_notMem :
    (fun z : (torusZeroLocus lineEq).Point => if (z.1 0 : ℂ) = 1 then (1 : ℂ) else 0) ∉
      (torusZeroLocus lineEq).regularFunctions := by
  intro h
  obtain ⟨p, n, hp⟩ := exists_polynomial ⟨_, h⟩
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      (((Set.finite_singleton (0 : ℂ)).insert 1).infinite_compl.mono fun t ht => ?_)
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    obtain ⟨z, hz⟩ := exists_point ht.2
    have h1 := hp z
    simp only [hz, if_neg ht.1, zero_mul] at h1
    exact h1.symm
  obtain ⟨z, hz⟩ := exists_point (one_ne_zero (α := ℂ))
  simpa [hz, hp0] using hp z

/-- The line `m = 1` in the torus is a curve, the only irreducible component of its zero locus,
and has an ideal point, where `l` has a pole. -/
theorem exists_curve_isIdealPoint :
    ∃ (C : Curve (torusZeroLocus lineEq).regularFunctions) (x : Place ℂ C.functionField),
      C.carrier = Set.univ ∧
      C.carrier ∈ AlgebraicSet.irreducibleComponents (torusZeroLocus lineEq).regularFunctions ∧
      C.restrict (torusZeroLocus.coord lineEq 0) ∉ x.ring ∧ C.IsIdealPoint x := by
  set R := (torusZeroLocus lineEq).regularFunctions
  have hft : Algebra.FiniteType ℂ R := ⟨(Subalgebra.fg_top _).2 (torusZeroLocus lineEq).fg⟩
  have hev := (torusZeroLocus lineEq).bijective_eval
  have hfin := fun f (hf : f ∉ vanishingIdeal R Set.univ) =>
    inter_zeroLocus_finite_of_ne_zero R finite_zeros f hf
  have hsep : ∀ z w, (∀ f : R, f.1 z = f.1 w) → z = w := fun z w h => hev.1 (AlgHom.ext h)
  have hirr := isIrreducible_of_infinite R infinite_univ hfin
  let C : Curve R :=
    { carrier := Set.univ
      isClosed := @isClosed_univ _ (zariskiTopology R)
      isIrreducible := hirr
      dim_eq_one := dim_eq_one_of_infinite R infinite_univ hfin fun z _ => by
        refine (AlgebraicSet.isClosed_iff R _).2
          ⟨Set.range fun f : R => f - algebraMap ℂ R (f.1 z), ?_⟩
        ext w
        simp only [Set.mem_singleton_iff, zeroLocus, Set.forall_mem_range]
        exact ⟨fun h f => by subst h; exact sub_self _,
          fun h => hsep w z fun f => sub_eq_zero.1 (h f)⟩
      finiteType := finiteType_quotient _ _
      existsUnique_eval := existsUnique_eval_of_isClosed R hsep
        (fun φ => let ⟨z, hz⟩ := hev.2 φ; ⟨z, fun f => (DFunLike.congr_fun hz f).symm⟩)
        (@isClosed_univ _ (zariskiTopology R)) }
  let φ : Polynomial ℂ →ₐ[ℂ] R := Polynomial.aeval (torusZeroLocus.coord lineEq 0)
  have hφ : ∀ p z, (φ p).1 z = p.eval (z.1 0 : ℂ) := fun p z => by
    refine (Polynomial.aeval_algHom_apply
      ((Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp R.val) (torusZeroLocus.coord lineEq 0) p).symm.trans ?_
    exact congrFun (Polynomial.coe_aeval_eq_eval _) p
  have hinj : ∀ p, (∀ z ∈ C.carrier, (φ p).1 z = 0) → p = 0 := fun p h =>
    Polynomial.eq_zero_of_infinite_isRoot p <|
      (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => by
        obtain ⟨z, hz⟩ := exists_point ht
        exact (congrArg p.eval hz).symm.trans ((hφ p z).symm.trans (h z trivial))
  have hsurj : ∀ f : R, ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      ∀ z ∈ C.carrier, (φ q).1 z * f.1 z = (φ p).1 z := fun f => by
    obtain ⟨p, n, hp⟩ := exists_polynomial f
    exact ⟨p, Polynomial.X ^ n, pow_ne_zero _ Polynomial.X_ne_zero, fun z _ => by
      rw [hφ, hφ, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      exact hp z⟩
  let x := C.placeOfRatFunc φ hinj hsurj (placeInfty ℂ)
  have hl : C.restrict (torusZeroLocus.coord lineEq 0) ∉ x.ring := by
    have h := C.ratFuncEquiv_algebraMap φ hinj hsurj Polynomial.X
    rw [show φ Polynomial.X = torusZeroLocus.coord lineEq 0 from Polynomial.aeval_X _] at h
    unfold Curve.restrict
    rw [← h, C.ratFuncEquiv_mem_placeOfRatFunc_iff]
    rw [RatFunc.algebraMap_X]
    exact RatFunc.X_notMem_ringAtInfty
  refine ⟨C, x, rfl, ⟨hirr, fun _ _ _ => Set.subset_univ _⟩, hl, _, hl⟩

/-! ### Dominant monomials -/

section Dominant

variable {F : Type*} [Field F] {O : ValuationSubring F} {l m t : F} {e : Fin 2 →₀ ℕ}

/-- A non-zero polynomial has a dominant monomial. -/
theorem exists_isDominantExponent (hA : A ≠ 0) : ∃ e, IsDominantExponent O A l m e := by
  obtain ⟨e, he, h⟩ := A.support.exists_max_image
    (fun e => O.valuation (A.coeff e * (l ^ e 0 * m ^ e 1))) (support_nonempty.2 hA)
  exact ⟨e, he, h⟩

section CharZero

variable [CharZero F]

theorem term_ne_zero (hl : l ≠ 0) (hm : m ≠ 0) (he : e ∈ A.support) :
    (A.coeff e * (l ^ e 0 * m ^ e 1) : F) ≠ 0 :=
  mul_ne_zero (Int.cast_ne_zero.2 (mem_support_iff.1 he))
    (mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hm))

/-- Dominance is integrality of the quotients of the terms by the one term. -/
theorem isDominantExponent_iff_div_mem (hl : l ≠ 0) (hm : m ≠ 0) :
    IsDominantExponent O A l m e ↔ e ∈ A.support ∧ ∀ e' ∈ A.support,
      A.coeff e' * (l ^ e' 0 * m ^ e' 1) / (A.coeff e * (l ^ e 0 * m ^ e 1)) ∈ O := by
  refine and_congr_right fun he => forall₂_congr fun e' _ => ?_
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀]
  exact zero_lt_iff.2 (O.valuation.ne_zero_iff.2 (term_ne_zero hl hm he))

/-- At the trivial valuation every monomial of `A` is dominant. -/
theorem isDominantExponent_top (hl : l ≠ 0) (hm : m ≠ 0) :
    IsDominantExponent ⊤ A l m e ↔ e ∈ A.support := by
  rw [isDominantExponent_iff_div_mem hl hm]
  exact ⟨And.left, fun h => ⟨h, fun _ _ => ValuationSubring.mem_top _⟩⟩

/-- **At a zero of `A` at least two monomials are dominant**, as the largest terms cancel. -/
theorem exists_isDominantExponent_pair (hA : A ≠ 0) (hl : l ≠ 0) (hm : m ≠ 0)
    (h : aeval ![l, m] A = 0) :
    ∃ e e', e ≠ e' ∧ IsDominantExponent O A l m e ∧ IsDominantExponent O A l m e' := by
  classical
  obtain ⟨e, he, hmax⟩ := exists_isDominantExponent (O := O) (l := l) (m := m) hA
  by_contra! hne
  have hsum : ∑ e' ∈ A.support, (A.coeff e' * (l ^ e' 0 * m ^ e' 1) : F) = 0 := by
    rw [← h, aeval_def, eval₂_eq']
    exact Finset.sum_congr rfl fun e' _ => by simp [Fin.prod_univ_two]
  have key := O.valuation.map_sum_eq_of_lt he fun e' he' => by
    obtain ⟨he', hee'⟩ := Finset.mem_sdiff.1 he'
    exact lt_of_le_of_ne (hmax e' he') fun heq => hne e e'
      (fun h => hee' (Finset.mem_singleton.2 h.symm)) ⟨he, hmax⟩
      ⟨he', fun e'' h'' => (hmax e'' h'').trans_eq heq.symm⟩
  rw [hsum, map_zero] at key
  exact O.valuation.ne_zero_iff.2 (term_ne_zero hl hm he) key.symm

end CharZero

/-- At the 2-adic valuation of `ℚ` only `m` is dominant in `2 l + m` at `(1, 1)`: the coefficient
makes the other term smaller. -/
theorem isDominantExponent_padicValuation :
    IsDominantExponent (Rat.padicValuation 2).valuationSubring (2 * X 0 + X 1) 1 1 e ↔
      e = Finsupp.single 1 1 := by
  classical
  have h2 : (Rat.padicValuation 2).valuationSubring.valuation 2 < 1 :=
    (Rat.padicValuation 2).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.1
      ((Rat.padicValuation_self 2).trans_lt (by decide))
  have h01 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    simp [Finsupp.single_eq_single_iff]
  have hc : ∀ e : Fin 2 →₀ ℕ, (2 * X 0 + X 1 : MvPolynomial (Fin 2) ℤ).coeff e =
      (if Finsupp.single 0 1 = e then 2 else 0) + if Finsupp.single 1 1 = e then 1 else 0 :=
    fun e => by
      rw [coeff_add, show (2 : MvPolynomial (Fin 2) ℤ) = C 2 from rfl, coeff_C_mul, coeff_X,
        coeff_X, mul_ite, mul_one, mul_zero]
  have hs : ∀ e : Fin 2 →₀ ℕ, e ∈ (2 * X 0 + X 1 : MvPolynomial (Fin 2) ℤ).support ↔
      e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := fun e => by
    rw [mem_support_iff, hc]
    grind
  simp only [IsDominantExponent, hs, forall_eq_or_imp, forall_eq, hc, one_pow, mul_one]
  constructor
  · rintro ⟨rfl | rfl, -, h⟩
    · exact absurd h (by simpa [h01, h01.symm] using h2)
    · rfl
  · rintro rfl
    simp [h01, h01.symm]

/-! At a place of a field over `ℂ`, such as a point of a complex curve, the coefficients make no
difference. -/

section Place

variable [Algebra ℂ F] {y : Place ℂ F}

/-- At a point of a complex curve the monomials may be compared without their coefficients. -/
theorem isDominantExponent_iff_valuation_le :
    IsDominantExponent y.ring A l m e ↔ e ∈ A.support ∧ ∀ e' ∈ A.support,
      y.ring.valuation (l ^ e' 0 * m ^ e' 1) ≤ y.ring.valuation (l ^ e 0 * m ^ e 1) := by
  have h : ∀ e ∈ A.support, ∀ z : F,
      y.ring.valuation (A.coeff e * z) = y.ring.valuation z := fun e he z => by
    rw [map_mul, ← map_intCast (algebraMap ℂ F), valuation_algebraMap_eq_one _ y.algebraMap_mem
      (Int.cast_ne_zero.2 (mem_support_iff.1 he)), one_mul]
  refine and_congr_right fun he => forall₂_congr fun e' he' => ?_
  rw [h e he, h e' he']

theorem one_lt_valuation (ht : t ∉ y.ring) : 1 < y.ring.valuation t :=
  not_le.1 fun h => ht ((y.ring.valuation_le_one_iff t).1 h)

/-- Where `l` is large and `m = 1`, the largest exponent of `l` dominates. -/
theorem isDominantExponent_fst (ht : t ∉ y.ring) :
    IsDominantExponent y.ring A t 1 e ↔ e ∈ A.support ∧ ∀ e' ∈ A.support, e' 0 ≤ e 0 := by
  rw [isDominantExponent_iff_valuation_le]
  refine and_congr_right fun _ => forall₂_congr fun e' _ => ?_
  simp [pow_le_pow_iff_right₀ (one_lt_valuation ht)]

/-- Where `m` is large and `l = 1`, the largest exponent of `m` dominates. -/
theorem isDominantExponent_snd (ht : t ∉ y.ring) :
    IsDominantExponent y.ring A 1 t e ↔ e ∈ A.support ∧ ∀ e' ∈ A.support, e' 1 ≤ e 1 := by
  rw [isDominantExponent_iff_valuation_le]
  refine and_congr_right fun _ => forall₂_congr fun e' _ => ?_
  simp [pow_le_pow_iff_right₀ (one_lt_valuation ht)]

/-- Where `l = m` is large, the monomials of largest total exponent dominate, a whole side. -/
theorem isDominantExponent_total (ht : t ∉ y.ring) :
    IsDominantExponent y.ring A t t e ↔
      e ∈ A.support ∧ ∀ e' ∈ A.support, e' 0 + e' 1 ≤ e 0 + e 1 := by
  rw [isDominantExponent_iff_valuation_le]
  refine and_congr_right fun _ => forall₂_congr fun e' _ => ?_
  simp [← pow_add, pow_le_pow_iff_right₀ (one_lt_valuation ht)]

/-- Where `l` is small and `m = 1`, the least exponent of `l` dominates. -/
theorem isDominantExponent_fst_inv (ht : t ∉ y.ring) :
    IsDominantExponent y.ring A t⁻¹ 1 e ↔ e ∈ A.support ∧ ∀ e' ∈ A.support, e 0 ≤ e' 0 := by
  rw [isDominantExponent_iff_valuation_le]
  refine and_congr_right fun _ => forall₂_congr fun e' _ => ?_
  have h := one_lt_valuation ht
  simp [inv_le_inv₀ (pow_pos (zero_lt_one.trans h) _) (pow_pos (zero_lt_one.trans h) _),
    pow_le_pow_iff_right₀ h]

end Place

/-- At the infinite place of `ℂ(T)`, with `(l, m) = (T, 1)`, the dominant monomial of `l + 1` is
`l` and not `1`. -/
theorem isDominantExponent_X_add_one :
    IsDominantExponent (RatFunc.ringAtInfty ℂ) (X 0 + 1) RatFunc.X 1 (Finsupp.single 0 1) ∧
      ¬ IsDominantExponent (RatFunc.ringAtInfty ℂ) (X 0 + 1) RatFunc.X 1 0 := by
  classical
  change IsDominantExponent (placeInfty ℂ).ring _ _ _ _ ∧
    ¬ IsDominantExponent (placeInfty ℂ).ring _ _ _ _
  simp only [isDominantExponent_fst (y := placeInfty ℂ) RatFunc.X_notMem_ringAtInfty,
    mem_support_iff, coeff_add, coeff_X, coeff_one]
  have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  constructor
  · refine ⟨by simp [h01], fun e he => ?_⟩
    by_cases h : Finsupp.single 0 1 = e
    · subst h; rfl
    · by_cases h' : 0 = e
      · subst h'; simp
      · simp [h, h'] at he
  · rintro ⟨-, h⟩
    simpa using h (Finsupp.single 0 1) (by simp [h01])

/-- A monomial that does not occur is not dominant, however large. -/
theorem not_isDominantExponent_of_notMem_support :
    ¬ IsDominantExponent (RatFunc.ringAtInfty ℂ) (X 0 + 1) RatFunc.X 1 (Finsupp.single 0 2) := by
  classical
  intro h
  have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := (Finsupp.single_ne_zero.2 two_ne_zero).symm
  simpa [coeff_X, coeff_one, Finsupp.single_eq_single_iff, h02] using mem_support_iff.1 h.1

/-- At the infinite place of `ℂ(T)`, with `l = m = T`, both monomials of `l + m` are dominant. -/
theorem isDominantExponent_X_add_X :
    IsDominantExponent (RatFunc.ringAtInfty ℂ) (X 0 + X 1) RatFunc.X RatFunc.X
        (Finsupp.single 0 1) ∧
      IsDominantExponent (RatFunc.ringAtInfty ℂ) (X 0 + X 1) RatFunc.X RatFunc.X
        (Finsupp.single 1 1) := by
  classical
  have hs : ∀ e : Fin 2 →₀ ℕ, e ∈ (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).support →
      e 0 + e 1 = 1 := fun e he => by
    by_cases h : Finsupp.single 0 1 = e
    · subst h; simp
    · by_cases h' : Finsupp.single 1 1 = e
      · subst h'; simp
      · simp [coeff_X, h, h'] at he
  change IsDominantExponent (placeInfty ℂ).ring _ _ _ _ ∧
    IsDominantExponent (placeInfty ℂ).ring _ _ _ _
  simp only [isDominantExponent_total (y := placeInfty ℂ) RatFunc.X_notMem_ringAtInfty]
  exact ⟨⟨by simp [coeff_X, Finsupp.single_eq_single_iff],
      fun e he => by rw [hs e he]; simp⟩,
    ⟨by simp [coeff_X, Finsupp.single_eq_single_iff],
      fun e he => by rw [hs e he]; simp⟩⟩

end Dominant

end StandardForms.NewtonPolygon.Sanity
