import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MatrixFactorization
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedDiagram
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Koszul factorizations with internal variables

A Koszul factorization over the polynomials in internal and external variables is a factorization
over those in the external variables alone when the two columns pair to a polynomial in these. A
map that is linear over all variables is homogeneous when its entries are.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {ι σ : Type} {m : ℕ}

variable (ι σ) in
/-- The free module on the sets of rows over the polynomials in internal variables `ι` and
external ones `σ`, as a graded module over the polynomials in `σ`: the monomial `e` on the set `S`
has parity `|S|` and degree `deg S + 2 e`. -/
def koszulModule (deg : Finset (Fin m) → ℤ) : GradedFreeModule σ where
  Carrier := Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)
  Index := Σ _ : Finset (Fin m), ι →₀ ℕ
  basis := Pi.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)
  parity x := x.1.card
  degree x := deg x.1 + 2 * x.2.degree

/-- A map linear over all variables is homogeneous if its entries are. -/
lemma isHomogeneousMap_restrictScalars {deg deg' : Finset (Fin m) → ℤ} {k : ℤ} {p : ZMod 2}
    (f : (Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)]
      (Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)))
    (hp : ∀ S T, f (Pi.single S 1) T ≠ 0 → (T.card : ZMod 2) = S.card + p)
    (hd : ∀ S T, HasTotalDegree (f (Pi.single S 1) T) (deg S + k - deg' T)) :
    GradedFreeModule.IsHomogeneousMap (M := koszulModule ι σ deg) (N := koszulModule ι σ deg')
      (f.restrictScalars (MvPolynomial σ ℚ)) k p := by
  classical
  rintro ⟨S, a⟩ ⟨T, c⟩ e h
  change ((Pi.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)).repr
    (f ((Pi.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)) ⟨S, a⟩)) ⟨T, c⟩).coeff e ≠ 0 at h
  rw [Pi.basis_repr, Pi.basis_apply, coe_basisMonomials] at h
  have hsingle : (Pi.single S (monomial a 1) : Finset (Fin m) →
      MvPolynomial ι (MvPolynomial σ ℚ)) = (monomial a (1 : MvPolynomial σ ℚ)) •
        (Pi.single S (1 : MvPolynomial ι (MvPolynomial σ ℚ)) :
          Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hsingle, map_smul, Pi.smul_apply, smul_eq_mul] at h
  change ((monomial a 1 * f (Pi.single S 1) T).coeff c).coeff e ≠ 0 at h
  rw [coeff_monomial_mul'] at h
  split at h
  · next hac =>
    rw [one_mul] at h
    refine ⟨hp S T fun h0 => h (by rw [h0, coeff_zero, coeff_zero]), ?_⟩
    have h' := hd S T _ _ h
    have hc : c.degree = (c - a).degree + a.degree := by
      rw [← map_add, tsub_add_cancel_of_le hac]
    show 2 * (e.degree : ℤ) + (deg' T + 2 * (c.degree : ℤ)) = deg S + 2 * (a.degree : ℤ) + k
    rw [hc, Nat.cast_add]
    omega
  · exact absurd (coeff_zero e) h

lemma koszulTerm_single {R : Type*} [CommRing R] (a b : Fin m → R) (i : Fin m)
    (S T : Finset (Fin m)) :
    koszulTerm a b i (Pi.single S 1) T =
      if symmDiff T {i} = S then koszulSign T i * (if i ∈ T then a i else b i) else 0 := by
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one,
    mul_zero]

lemma hasTotalDegree_koszulSign (T : Finset (Fin m)) (i : Fin m) :
    HasTotalDegree (koszulSign T i : MvPolynomial ι (MvPolynomial σ ℚ)) 0 :=
  (hasTotalDegree_one.neg.pow _).congr (by ring)

lemma card_symmDiff_singleton (T : Finset (Fin m)) (i : Fin m) :
    ((symmDiff T {i}).card : ZMod 2) = T.card + 1 := by
  by_cases hi : i ∈ T
  · have h : symmDiff T {i} = T.erase i := by
      ext r
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hr : r = i <;> simp [hr, hi]
    rw [h, ← Finset.card_erase_add_one hi, Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ZMod 2) + 1 = 0 from by decide, add_zero]
  · have h : symmDiff T {i} = insert i T := by
      ext r
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hr : r = i <;> simp [hr, hi]
    rw [h, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]

variable {n : ℕ} {w : MvPolynomial σ ℚ}

/-- The Koszul factorization `{a, b}` as a factorization over the external variables, with basis
degree `offset + ∑ shift i` on a set of rows. -/
def koszulFactorization (a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)) (shift : Fin m → ℤ)
    (offset : ℤ) (hw : ∑ i, a i * b i = C w)
    (ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i))
    (hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i)) : MatrixFactorization n w where
  toGradedFreeModule := koszulModule ι σ fun S => offset + ∑ i ∈ S, shift i
  differential := LinearMap.restrictScalars
    (M := Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ))
    (M₂ := Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) (MvPolynomial σ ℚ)
    (koszulDifferential a b)
  differential_sq v := by
    refine (koszulDifferential_sq a b v).trans (funext fun S => ?_)
    exact (congrArg (· * _) hw).trans (smul_eq_C_mul _ w).symm
  differential_isHomogeneous := by
    classical
    refine isHomogeneousMap_restrictScalars _ (fun S T h => ?_) fun S T => ?_
    · rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply] at h
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [koszulTerm_single] at hi
      split at hi
      · next hS =>
        rw [← hS, card_symmDiff_singleton, add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide,
          add_zero]
      · exact absurd rfl hi
    · rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
      refine HasTotalDegree.sum _ fun i _ => ?_
      rw [koszulTerm_single]
      split
      · next hS =>
        subst hS
        by_cases hi : i ∈ T
        · have h : symmDiff T {i} = T.erase i := by
            ext r
            simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
            by_cases hr : r = i <;> simp [hr, hi]
          rw [if_pos hi, h]
          exact ((hasTotalDegree_koszulSign T i).mul (ha i)).congr (by
            rw [← Finset.sum_erase_add _ _ hi]; ring)
        · have h : symmDiff T {i} = insert i T := by
            ext r
            simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            by_cases hr : r = i <;> simp [hr, hi]
          rw [if_neg hi, h]
          exact ((hasTotalDegree_koszulSign T i).mul (hb i)).congr (by
            rw [Finset.sum_insert hi]; ring)
      · exact hasTotalDegree_zero _

end Canon.LinkHomology.KhovanovRozansky
