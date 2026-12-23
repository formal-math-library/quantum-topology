import Canon.Models.GridConcordance.TrefoilComplex
import Canon.Published2.KnotComplex.Column
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Tests for the column of a knot complex

* The generators of the column are those of the knot complex, with their Maslov and Alexander
  gradings, and its differential consists of the terms without the variable `U`.
* The column is the quotient of the complex over `F₂[U]` by the multiples of `U`.
* For the right-handed trefoil the column is its filtered hat complex, with three generators at the
  levels `1`, `0` and `-1`; its graded Euler characteristic is the Alexander polynomial.
-/

noncomputable section

namespace Published2.KnotComplex.ColumnSanity

open Finsupp

/-- The column has the generators of the knot complex, each with its Maslov grading and with its
Alexander grading as the level; the coefficients of its differential are the constant terms. -/
theorem exists_equiv {G : Type} (C : KnotFloer.KnotComplex G) :
    ∃ e : G ≃ (column C).Generator, (∀ x, (column C).maslov (e x) = C.maslov x) ∧
      (∀ x, (column C).level (e x) = C.alexander x) ∧
      ∀ x y, (column C).d (single (e x) 1) (e y) = (C.differential (single x 1) y).coeff 0 := by
  refine ⟨⟨fun x => ⟨(x, 0), rfl⟩, fun p => p.1.1, fun _ => rfl, fun p => ?_⟩,
    fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · exact Subtype.ext (Prod.ext rfl (Eq.symm p.2))
  · exact add_zero (C.maslov x)
  · exact zero_add (C.alexander x)
  · refine (KnotFloer.projection_apply_single _ _ _ _ _).trans ?_
    change KnotFloer.infinityDifferential C.differential (single (x, 0) 1) (y, 0) = _
    rw [KnotFloer.infinityDifferential_single]
    generalize C.differential (single x 1) = v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [hv, hw]
    | single z f =>
      induction f using MvPolynomial.induction_on' with
      | monomial m c =>
        rw [KnotFloer.toInfinity_single_monomial]
        by_cases hz : z = y <;> by_cases hm : m = 0
        · subst hz hm
          simp
        · subst hz
          have h : m 0 ≠ 0 := fun h => hm (Finsupp.ext fun i => by
            rw [Subsingleton.elim i 0, h]
            rfl)
          simp [MvPolynomial.coeff_monomial, hm, h]
        · simp [hz]
        · simp [hz]
      | add f g hf hg => simp [single_add, hf, hg]

/-- A polynomial in one variable without constant term is a multiple of the variable. -/
private theorem dvd_of_coeff_zero {f : MvPolynomial (Fin 1) (ZMod 2)} (hf : f.coeff 0 = 0) :
    MvPolynomial.X 0 ∣ f := by
  rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero]
  ext m
  by_cases hm : single 0 1 ≤ m
  · rw [MvPolynomial.coeff_modMonomial_of_le _ hm, MvPolynomial.coeff_zero]
  · rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm, MvPolynomial.coeff_zero]
    have h : m = 0 := Finsupp.ext fun i => by
      rw [Subsingleton.elim i 0]
      simpa using hm
    rw [h, hf]

/-- The column is the quotient of the complex over `F₂[U]` by the multiples of `U`. -/
theorem exists_quotientMap {G : Type} (C : KnotFloer.KnotComplex G) :
    ∃ Φ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →+ ((column C).Generator →₀ ZMod 2),
      Function.Surjective Φ ∧
        (∀ v, Φ v = 0 ↔ ∃ w, v = (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • w) ∧
        ∀ v, Φ (C.differential v) = (column C).d (Φ v) := by
  obtain ⟨e, -, -, he⟩ := exists_equiv C
  let Φ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →+ ((column C).Generator →₀ ZMod 2) :=
    (Finsupp.domCongr e).toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom MvPolynomial.constantCoeff.toAddMonoidHom)
  have hΦ : ∀ v x, Φ v (e x) = (v x).coeff 0 := fun v x => by
    simp [Φ, MvPolynomial.constantCoeff_eq]
  refine ⟨Φ, fun u => ⟨equivMapDomain e.symm (u.mapRange MvPolynomial.C (map_zero _)), ?_⟩,
    fun v => ⟨fun hv => ?_, ?_⟩, fun v => ?_⟩
  · refine Finsupp.ext fun p => ?_
    obtain ⟨x, rfl⟩ := e.surjective p
    rw [hΦ]
    simp
  · have h : ∀ x, ∃ f, v x = MvPolynomial.X 0 * f := fun x =>
      dvd_of_coeff_zero (by rw [← hΦ, hv, Finsupp.zero_apply])
    choose f hf using h
    refine ⟨Finsupp.onFinset v.support (fun x => if v x = 0 then 0 else f x) fun x hx => ?_,
      Finsupp.ext fun x => ?_⟩
    · simp_all
    · by_cases h : v x = 0
      · simp [h]
      · simp [h, ← hf]
  · rintro ⟨w, rfl⟩
    refine Finsupp.ext fun p => ?_
    obtain ⟨x, rfl⟩ := e.surjective p
    rw [hΦ, Finsupp.smul_apply, smul_eq_mul, ← MvPolynomial.constantCoeff_eq, map_mul,
      MvPolynomial.constantCoeff_X, zero_mul, Finsupp.zero_apply]
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]
    | single x f =>
      have h1 : Φ (single x f) = f.coeff 0 • single (e x) 1 := by
        refine Finsupp.ext fun p => ?_
        obtain ⟨y, rfl⟩ := e.surjective p
        rw [hΦ]
        by_cases h : x = y
        · subst h
          simp
        · simp [h]
      refine Finsupp.ext fun p => ?_
      obtain ⟨y, rfl⟩ := e.surjective p
      rw [hΦ, h1, map_smul, Finsupp.smul_apply, he, ← smul_single_one, map_smul,
        Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← MvPolynomial.constantCoeff_eq, map_mul]

/-- The knot complex of the right-handed trefoil: three generators with `∂1 = U · 0 + 2`. -/
def trefoil : KnotFloer.KnotComplex (Fin 3) where
  differential := linearCombination _
    ![0, single 0 (MvPolynomial.X 0) + single 2 1, 0]
  maslov := ![0, -1, -2]
  alexander := ![1, 0, -1]
  finite_generator := inferInstance
  differential_sq := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    fin_cases x <;> simp
  maslov_differential x y m hm := by
    fin_cases x <;> fin_cases y <;> simp_all [MvPolynomial.X]
    subst hm; simp
  alexander_differential x y m hm := by
    fin_cases x <;> fin_cases y <;> simp_all [MvPolynomial.X]
    subst hm; simp

/-- The column of the knot complex of the right-handed trefoil is its filtered hat complex. -/
theorem exists_equiv_trefoil :
    ∃ e : GridConcordance.trefoilComplex.Generator ≃ (column trefoil).Generator,
      (∀ x, (column trefoil).maslov (e x) = GridConcordance.trefoilComplex.maslov x) ∧
      (∀ x, (column trefoil).level (e x) = GridConcordance.trefoilComplex.level x) ∧
      ∀ x y, (column trefoil).d (single (e x) 1) (e y) =
        GridConcordance.trefoilComplex.d (single x 1) y := by
  obtain ⟨e, hM, hA, hd⟩ := exists_equiv trefoil
  refine ⟨e, hM, hA, fun x y => (hd x y).trans ?_⟩
  rw [GridConcordance.trefoilD_single]
  fin_cases x <;> fin_cases y <;> simp [trefoil]

/-- The graded Euler characteristic of the column of the right-handed trefoil is the Alexander
polynomial. -/
theorem eulerCharacteristic_trefoil : (column trefoil).eulerCharacteristic =
    LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) := by
  obtain ⟨e, hM, hA, -⟩ := exists_equiv trefoil
  rw [GridConcordance.FilteredComplex.eulerCharacteristic, ← finsum_comp_equiv e,
    finsum_eq_sum_of_fintype]
  simp only [hM, hA, Fin.sum_univ_three]
  simp [trefoil, sub_eq_add_neg]

end Published2.KnotComplex.ColumnSanity

end
