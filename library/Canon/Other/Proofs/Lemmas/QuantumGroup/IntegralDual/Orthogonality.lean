import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.QuasiPairing
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.HalfScale
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.RootVectors
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.IntegralMonomials
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExpansion
import Canon.Other.Proofs.QuantumInvariant.HabiroRing

/-!
# The PBW monomials in divided powers are orthogonal for Lusztig's form

The monomials in the root vectors of a longest word diagonalise the pairing of the positive half,
as the quasi-R-matrix of the word inverts it. So in `f` the monomials in the divided powers are
orthogonal, and the norm of the one at `n` is a unit of `ℤ[q, q⁻¹]` over the product of the
`(qᵣ², qᵣ²)_{nᵣ}` (Habiro–Lê, §5).

## Main definitions

* `Canon.NegativeHalf.pbwHalf`: the monomial in divided powers of root vectors, read in `f`.

## Main statements

* `Canon.QuantumGroup.quasiRCoefficient_mul_pairing`: the pairing along the monomials.
* `Canon.NegativeHalf.form_pbwHalf_of_ne`, `exists_form_pbwHalf_self`: orthogonality and norms.
-/

noncomputable section

open Finsupp (single)
open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon

namespace RootDatum.TriangularModel.Pos

open QuantumGroup (increasingMonomial decreasingMonomial)

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- The reversal of a power. -/
lemma rev_pow (x : Pos D q) (n : ℕ) : rev D q (x ^ n) = rev D q x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, rev_mul, ih, ← pow_succ']

/-- The reversal turns an increasing monomial into the decreasing one of the reversals. -/
lemma rev_increasingMonomial : ∀ {n : ℕ} (e : Fin n → Pos D q) (m : Fin n → ℕ),
    rev D q (increasingMonomial e m) = decreasingMonomial (fun r => rev D q (e r)) m
  | 0, e, m => by simp [increasingMonomial, decreasingMonomial]
  | n + 1, e, m => by
    conv_lhs => rw [← Fin.cons_self_tail e, QuantumGroup.increasingMonomial_cons, rev_mul, rev_pow,
      rev_increasingMonomial]
    rw [show (fun r => rev D q (e r)) =
        Fin.cons (rev D q (e 0)) fun r : Fin n => rev D q (e r.succ) from
      (Fin.cons_self_tail fun r => rev D q (e r)).symm, QuantumGroup.decreasingMonomial_cons]
    rfl

end RootDatum.TriangularModel.Pos

namespace QuantumGroup

open RootDatum.TriangularModel

/-- Scalars come out of an increasing monomial. -/
lemma increasingMonomial_smul {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] {n : ℕ}
    (c : Fin n → K) (e : Fin n → A) (m : Fin n → ℕ) :
    increasingMonomial (fun r => c r • e r) m = (∏ r, c r ^ m r) • increasingMonomial e m := by
  simp [increasingMonomial, smul_pow, prod_ofFn_smul]

/-- The coefficient of the q-exponential against the square of the factorial. -/
lemma quasiRCoefficient_mul_sq {k : Type*} [Field k] (p : kˣ) {n : ℕ}
    (h : qFactorial p n ≠ (0 : k)) :
    quasiRCoefficient p n * qFactorial p n ^ 2 =
      (-(p : k)⁻¹) ^ n * qPochhammer ((p : k) ^ 2) n := by
  have key : (p : k) ^ (n * (n + 1) / 2) * (1 - ((p ^ 2)⁻¹ : kˣ)) ^ n * qFactorial p n =
      (-(p : k)⁻¹) ^ n * qPochhammer ((p : k) ^ 2) n := by
    clear h
    induction n with
    | zero => simp [qFactorial_zero, qPochhammer]
    | succ n ih =>
      have hexp : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
        have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
        omega
      have hp : (p : k) ≠ 0 := p.ne_zero
      have hN := sub_inv_mul_qNat p (n + 1)
      rw [zpow_natCast, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at hN
      rw [qPochhammer, Finset.prod_range_succ, ← qPochhammer, qFactorial_succ, hexp, pow_add,
        pow_succ, pow_succ]
      rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at ih ⊢
      calc _ = ((p : k) ^ (n * (n + 1) / 2) * (1 - ((p : k) ^ 2)⁻¹) ^ n * qFactorial p n) *
            ((p : k) ^ n * (((p : k) - (p : k)⁻¹) * qNat p (n + 1))) := by
            field_simp
        _ = _ := by
            rw [ih, hN, pow_succ' (-(p : k)⁻¹) n, neg_pow, inv_pow]
            field_simp
            ring
  rw [quasiRCoefficient, ← key]
  field_simp

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- Along the monomials in the root vectors of a longest word the pairing is diagonal: weighted by
the coefficient of the quasi-R-matrix it is the scalar of the degree. -/
theorem quasiRCoefficient_mul_pairing (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)
    {w : List I} (hw : D.IsLongestWord w) (B : WordBasis D q w) {f : Fin w.length → k}
    (hf : ∀ r, rootVectorF D.rootLattice q w r =
      f r • flipHom D.rootLattice q (rootVectorE D.rootLattice q w r))
    {n m : Fin w.length → ℕ}
    (hnm : ∑ r, m r • D.wordRoot w r = ∑ r, n r • D.wordRoot w r) [Decidable (m = n)] :
    ((∏ r, quasiRCoefficient (q ^ D.d (w.get r)) (m r)) * ∏ r, f r ^ m r) *
        Pos.pairing D q (increasingMonomial B.vec n)
          (Pos.rev D q (increasingMonomial B.vec m)) =
      if m = n then D.degreeScalar q (∑ r, n r • D.wordRoot w r) else 0 := by
  classical
  set β := ∑ r, n r • D.wordRoot w r
  set u := increasingMonomial B.vec n
  obtain ⟨g, hg⟩ := (posHom D q).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 posHom_injective)
  have key := quasiRPart_pairing hq hD hw β (increasingMonomial_mem_degreePart B.mem_degree n)
    ((Pos.pairing D q u ∘ₗ Pos.rev D q) ∘ₗ g)
    fun z => by
      rw [LinearMap.comp_apply, show g (posHom D q z) = z from LinearMap.congr_fun hg z]
      rfl
  set s := (finite_setOf_sum_wordRoot hD hw.1 β).toFinset with hs
  have hsum : ∑ a ∈ s, (((∏ r, quasiRCoefficient (q ^ D.d (w.get r)) (a r)) * ∏ r, f r ^ a r) *
      Pos.pairing D q u (Pos.rev D q (increasingMonomial B.vec a))) • increasingMonomial B.vec a =
      D.degreeScalar q β • u := by
    have hneg : Function.Injective (negHom D q) := fun a b e =>
      posHom_injective (q := q) (by
        simpa [← flipHom_posHom, flipHom_flipHom] using congrArg (flipHom D.rootLattice q) e)
    refine hneg ?_
    rw [map_smul, ← key, quasiRPart_eq_sum hD hw.1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hE : (List.ofFn fun r => rootVectorE D.rootLattice q w r ^ a r).prod =
        posHom D q (increasingMonomial B.vec a) := by
      rw [map_increasingMonomial]
      simp only [increasingMonomial, B.posHom_vec]
    have hF : (List.ofFn fun r => rootVectorF D.rootLattice q w r ^ a r).prod =
        (∏ r, f r ^ a r) • negHom D q (increasingMonomial B.vec a) := by
      rw [map_increasingMonomial, ← increasingMonomial_smul]
      simp only [increasingMonomial, hf, ← B.posHom_vec, flipHom_posHom]
    rw [quasiRMonomial, map_smul, map_smul, hE, hF, contractFirst_tmul, LinearMap.comp_apply,
      show g (posHom D q _) = _ from LinearMap.congr_fun hg _, LinearMap.comp_apply, smul_smul,
      smul_smul]
    rw [LinearMap.id_apply, mul_right_comm]
  have hmem : ∀ a : Fin w.length → ℕ, a ∈ s ↔ ∑ r, a r • D.wordRoot w r = β := fun a => by
    rw [hs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hli := linearIndependent_iff'.1 B.linearIndependent_increasing s
    (fun a => ((∏ r, quasiRCoefficient (q ^ D.d (w.get r)) (a r)) * ∏ r, f r ^ a r) *
      Pos.pairing D q u (Pos.rev D q (increasingMonomial B.vec a)) -
        if a = n then D.degreeScalar q β else 0)
    (by rw [Finset.sum_congr rfl fun a _ => sub_smul _ _ _, Finset.sum_sub_distrib, hsum,
          Finset.sum_congr rfl fun a _ => ite_smul _ _ _ _]
        simp [u, (hmem n).2 rfl])
    m ((hmem m).2 hnm)
  rw [sub_eq_zero.1 hli]
  congr

end QuantumGroup

namespace NegativeHalf

open QuantumGroup RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {w : List I}

variable (D w) in
/-- The element of `f` that `barEmbedding` sends to the monomial in divided powers of root
vectors. -/
def pbwHalf (n : Fin w.length → ℕ) : NegativeHalf D :=
  Function.invFun (barEmbedding D) (pbwDividedE D.rootLattice qVar w n)

/-- `pbwHalf` is sent to the monomial. -/
lemma barEmbedding_pbwHalf (hD : D.IsFiniteType) (hw : D.IsReducedWord w)
    (n : Fin w.length → ℕ) :
    barEmbedding D (pbwHalf D w n) = pbwDividedE D.rootLattice qVar w n :=
  Function.invFun_eq <| by
    obtain ⟨P, hP, -, -⟩ := exists_integral_pbwMonomials hD hw
    exact ⟨P n, hP n⟩

/-- The monomials lie in the integral form. -/
lemma pbwHalf_mem_integralForm (hD : D.IsFiniteType) (hw : D.IsReducedWord w)
    (n : Fin w.length → ℕ) : pbwHalf D w n ∈ integralForm D := by
  obtain ⟨P, hP, hint, -⟩ := exists_integral_pbwMonomials hD hw
  have e : pbwHalf D w n = P n :=
    barEmbedding_injective ((barEmbedding_pbwHalf hD hw n).trans (hP n).symm)
  exact e ▸ hint n

/-- `pbwHalf` is the element that is sent to the monomial. -/
lemma eq_pbwHalf (hD : D.IsFiniteType) (hw : D.IsReducedWord w) {n : Fin w.length → ℕ}
    {x : NegativeHalf D} (h : barEmbedding D x = pbwDividedE D.rootLattice qVar w n) :
    x = pbwHalf D w n :=
  barEmbedding_injective (h.trans (barEmbedding_pbwHalf hD hw n).symm)

/-- The symbols `(q_i², q_i²)_n` do not vanish. -/
lemma qPochhammer_sq_ne_zero (i : I) (n : ℕ) :
    qPochhammer (((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ h => by
    have hd := D.d_pos i
    refine qVar_pow_ne_one (D.d i * 2 * (j + 1)) (by positivity) (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, Units.val_one, pow_mul, pow_mul, ← Units.val_pow_eq_pow_val]
    exact (sub_eq_zero.1 h).symm

/-- Bar fixes the factorials at the symmetrisers. -/
lemma barQ_inv_qFactorial (i : I) (n : ℕ) :
    barQ (qFactorial (qVar ^ D.d i) n)⁻¹ = (qFactorial (qVar ^ D.d i) n)⁻¹ := by
  rw [map_inv₀, show barQ _ = (barQ.toRingHom : RatFunc ℚ →+* RatFunc ℚ) _ from rfl,
    map_qFactorial, ← qFactorial_inv (qVar ^ D.d i)]
  congr 2
  ext
  simp [← inv_pow]

/-- The element `pbwHalf` as a multiple of the reversal of the increasing monomial in the
half. -/
lemma exists_pbwHalf_eq (hD : D.IsFiniteType) (hw : D.IsReducedWord w)
    (B : WordBasis D qVar w) (n : Fin w.length → ℕ) :
    ∃ u ∈ laurentUnits, pbwHalf D w n =
      ((u : RatFunc ℚ) * ∏ r, (qFactorial (qVar ^ D.d (w.get r)) (n r))⁻¹) •
        rev D (Pos.toHalf (increasingMonomial B.vec n)) := by
  choose g hg hgE using fun r => (exists_laurentUnits_rootVector hD hw r).2
  have hvec : ∀ r, barPos D (Pos.toHalf (B.vec r)) =
      (g r : RatFunc ℚ) • Pos.rev D qVar (B.vec r) := fun r => posHom_injective (q := qVar) (by
    rw [← bar_posHom, B.posHom_vec, hgE, map_smul, ← revMap_posHom, B.posHom_vec])
  set G : (RatFunc ℚ)ˣ := ∏ r, g r ^ n r with hG
  refine ⟨Units.map (barQ : RatFunc ℚ →* RatFunc ℚ) G⁻¹, map_barQ_mem_laurentUnits
    (inv_mem (Subgroup.prod_mem _ fun r _ => Subgroup.pow_mem _ (hg r) _)),
    (eq_pbwHalf hD hw ?_).symm⟩
  have hinc : barPos D (Pos.toHalf (increasingMonomial B.vec n)) =
      (∏ r, (g r : RatFunc ℚ) ^ n r) •
        increasingMonomial (fun r => Pos.rev D qVar (B.vec r)) n := by
    rw [map_increasingMonomial, map_increasingMonomial, ← increasingMonomial_smul]
    simp only [hvec]
  have hc : barQ ((Units.map (barQ : RatFunc ℚ →* RatFunc ℚ) G⁻¹ : (RatFunc ℚ)ˣ) *
      ∏ r, (qFactorial (qVar ^ D.d (w.get r)) (n r))⁻¹) * ∏ r, (g r : RatFunc ℚ) ^ n r =
      ∏ r, (qFactorial (qVar ^ D.d (w.get r)) (n r))⁻¹ := by
    rw [map_mul, map_prod]
    simp only [barQ_inv_qFactorial, Units.coe_map, MonoidHom.coe_coe, barQ_barQ]
    rw [show ∏ r, (g r : RatFunc ℚ) ^ n r = (G : RatFunc ℚ) by
      rw [hG, Units.coe_prod]; simp, mul_assoc, mul_comm _ (G : RatFunc ℚ), ← mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [barEmbedding_eq_posHom, barPos_smul, barPos_rev, hinc, map_smul (Pos.rev D qVar),
    Pos.rev_increasingMonomial, smul_smul, hc, map_smul, map_decreasingMonomial]
  simp only [Pos.rev_rev, B.posHom_vec, pbwDividedE, decreasingMonomial, prod_reverse_ofFn_smul]


/-- Lusztig's form on two of the monomials, through the pairing of the half. -/
lemma exists_form_pbwHalf_eq (hD : D.IsFiniteType) (hw : D.IsReducedWord w)
    (B : WordBasis D qVar w) (n m : Fin w.length → ℕ) : ∃ u ∈ laurentUnits,
    form D (pbwHalf D w n) (pbwHalf D w m) = (u : RatFunc ℚ) *
      ((∏ r, (qFactorial (qVar ^ D.d (w.get r)) (n r))⁻¹) *
        ∏ r, (qFactorial (qVar ^ D.d (w.get r)) (m r))⁻¹) *
      ((D.degreeScalar qVar (∑ r, n r • D.wordRoot w r))⁻¹ *
        Pos.pairing D qVar (increasingMonomial B.vec n)
          (Pos.rev D qVar (increasingMonomial B.vec m))) := by
  obtain ⟨u, hu, hun⟩ := exists_pbwHalf_eq hD hw B n
  obtain ⟨v, hv, hvm⟩ := exists_pbwHalf_eq hD hw B m
  obtain ⟨c, hc, hform⟩ := exists_form_toHalf_eq (D := D) (∑ r, n r • D.wordRoot w r)
  refine ⟨u * v * c, mul_mem (mul_mem hu hv) hc, ?_⟩
  rw [hun, hvm]
  simp only [map_smul, LinearMap.smul_apply, form_rev_rev,
    hform _ (increasingMonomial_mem_degreePart B.mem_degree n)]
  simp only [smul_eq_mul, Units.val_mul]
  ring

/-- Monomials at different exponents are orthogonal. -/
theorem form_pbwHalf_of_ne (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    {n m : Fin w.length → ℕ} (h : n ≠ m) : form D (pbwHalf D w n) (pbwHalf D w m) = 0 := by
  classical
  obtain ⟨B⟩ := nonempty_wordBasis qVar_pow_ne_one hD hw.1
  obtain ⟨u, -, e⟩ := exists_form_pbwHalf_eq hD hw.1 B n m
  rw [e]
  suffices Pos.pairing D qVar (increasingMonomial B.vec n)
      (Pos.rev D qVar (increasingMonomial B.vec m)) = 0 by rw [this, mul_zero, mul_zero]
  by_cases hdeg : ∑ r, m r • D.wordRoot w r = ∑ r, n r • D.wordRoot w r
  · choose f hf hfE using fun r => (exists_laurentUnits_rootVector hD hw.1 r).1
    have e' := quasiRCoefficient_mul_pairing qVar_pow_ne_one hD hw B
      (f := fun r => (f r : RatFunc ℚ)) hfE hdeg
    rw [if_neg (Ne.symm h)] at e'
    refine (mul_eq_zero.1 e').resolve_left (mul_ne_zero ?_ ?_)
    · refine Finset.prod_ne_zero_iff.2 fun r _ h0 => ?_
      have := quasiRCoefficient_mul_sq (qVar ^ D.d (w.get r)) (qFactorial_qVar_pow_ne_zero
        (w.get r) (m r))
      rw [h0, zero_mul] at this
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (inv_ne_zero (Units.ne_zero _))))
        (qPochhammer_sq_ne_zero (w.get r) (m r)) this.symm
    · exact Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (Units.ne_zero _)
  · exact Pos.pairing_eq_zero_of_ne (increasingMonomial_mem_degreePart B.mem_degree n)
      (Pos.rev_mem (increasingMonomial_mem_degreePart B.mem_degree m)) (Ne.symm hdeg)

/-- The norm of a monomial is a unit of `ℤ[q, q⁻¹]` over its factor `halfScale`. -/
theorem exists_form_pbwHalf_self (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (n : Fin w.length → ℕ) : ∃ u ∈ laurentUnits,
    form D (pbwHalf D w n) (pbwHalf D w n) * integralLaurentHom (halfScale D n) =
      (u : RatFunc ℚ) := by
  classical
  obtain ⟨B⟩ := nonempty_wordBasis qVar_pow_ne_one hD hw.1
  obtain ⟨u, hu, e⟩ := exists_form_pbwHalf_eq hD hw.1 B n n
  choose f hf hfE using fun r => (exists_laurentUnits_rootVector hD hw.1 r).1
  have e' := quasiRCoefficient_mul_pairing qVar_pow_ne_one hD hw B
    (f := fun r => (f r : RatFunc ℚ)) hfE (rfl : ∑ r, n r • D.wordRoot w r = _)
  rw [if_pos rfl] at e'
  refine ⟨u * (∏ r, f r ^ n r)⁻¹ * ∏ r, (-(qVar ^ D.d (w.get r))) ^ n r,
    mul_mem (mul_mem hu (inv_mem (Subgroup.prod_mem _ fun r _ => Subgroup.pow_mem _ (hf r) _)))
      (Subgroup.prod_mem _ fun r _ => Subgroup.pow_mem _
        (neg_mem_laurentUnits (qVar_pow_mem_laurentUnits _)) _), ?_⟩
  set C := ∏ r, quasiRCoefficient (qVar ^ D.d (w.get r)) (n r)
  set K := ∏ r, (qFactorial (qVar ^ D.d (w.get r)) (n r))⁻¹
  set F := ∏ r, ((f r : RatFunc ℚ)) ^ n r
  set S := ∏ r, (-((qVar ^ D.d (w.get r) : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹) ^ n r
  have hH : integralLaurentHom (halfScale D n) * S = C * (K ^ 2)⁻¹ := by
    rw [halfScale, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_pow,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [inv_pow, inv_inv, quasiRCoefficient_mul_sq _ (qFactorial_qVar_pow_ne_zero _ _),
      map_qPochhammer, integralLaurentHom_T, mul_comm (2 : ℤ), zpow_mul, zpow_natCast,
      show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val, mul_comm]
  have hS : S * ∏ r, ((-(qVar ^ D.d (w.get r)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ n r = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [← mul_pow, Units.val_neg, neg_mul_neg, inv_mul_cancel₀ (Units.ne_zero _), one_pow]
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (Units.ne_zero _)
  have hK : K ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ =>
    inv_ne_zero (qFactorial_qVar_pow_ne_zero _ _)
  have hDS : D.degreeScalar qVar (∑ r, n r • D.wordRoot w r) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _
      (qi_sub_inv_ne_zero D qVar_pow_ne_one i)) (Units.ne_zero _)
  rw [e, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_prod, Units.coe_prod]
  simp only [Units.val_pow_eq_pow_val]
  set G := ∏ r, ((-(qVar ^ D.d (w.get r)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ n r
  rw [← e']
  rw [← e'] at hDS
  have hπ := right_ne_zero_of_mul hDS
  have hC := left_ne_zero_of_mul (left_ne_zero_of_mul hDS)
  field_simp at hH ⊢
  rw [mul_right_comm _ F G, mul_div_assoc, div_self hF, mul_one]
  linear_combination -(integralLaurentHom (halfScale D n) * K ^ 2) * hS + G * hH

end NegativeHalf

end Canon

end
