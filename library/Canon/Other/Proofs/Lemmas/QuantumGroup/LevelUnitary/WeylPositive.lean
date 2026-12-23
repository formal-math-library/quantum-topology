import Canon.Other.Proofs.Lemmas.LinearAlgebra.PosDefPath
import Canon.Other.Proofs.Lemmas.QuantumGroup.ClosedAlcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.BarSymmetrisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.SimpleAtOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.WeylPolarisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.ParameterOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTensor
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The form of a Weyl module at parameter one is positive definite

The polarisations of the global basis of `V(λ)` are polynomials in `q` with constant term the
identity matrix, and for `0 < q ≤ 1` their matrix is invertible, the Weyl modules there being
simple. So it is positive definite at one, where it is the matrix of the contravariant form.

## Main statements

* `Canon.LusztigSpecialisation.re_weylForm_one_pos`
-/

noncomputable section

open Finsupp Module Matrix
open scoped ComplexConjugate ComplexOrder

namespace Canon

open QuantumGroup (crystalLabelling crystalLabelling_isCompatible finite_surviving polarisation
  projHighestWeight highestWeightVector)
open NegativeHalf (GlobalLabel)

variable {I : Type} {D : CartanDatum I}

namespace lusztigForm

open CrystalLattice

lemma laurentEval_id (p : LaurentPolynomial ℚ) :
    laurentEval (RingHom.id ℚ) p = rationalLaurentHom p := by
  induction p using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | C_mul_T m a => rw [laurentEval_C_mul_T]; simp [rationalLaurentHom]

/-- A Laurent polynomial congruent modulo `q` to a rational number is a polynomial in `q` with
that constant term. -/
lemma exists_polynomial_eq_of_isSmall {L : LaurentPolynomial ℚ} {c : ℚ}
    (h : IsSmall (rationalLaurentHom L - algebraMap ℚ (RatFunc ℚ) c)) :
    ∃ p : Polynomial ℚ, Polynomial.toLaurent p = L ∧ p.coeff 0 = c := by
  have hC : laurentEval (RingHom.id ℚ) (LaurentPolynomial.C c) = algebraMap ℚ (RatFunc ℚ) c := by
    have h := laurentEval_C_mul_T (RingHom.id ℚ) c 0
    simpa using h
  rw [← laurentEval_id, ← hC, ← map_sub, isSmall_laurentEval_iff Function.injective_id] at h
  have hcoeff : ∀ m ≤ 0, L.coeff m = (LaurentPolynomial.C c).coeff m := fun m hm => by
    have := h m hm
    rwa [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at this
  have hneg : ∀ m < 0, L.coeff m = 0 := fun m hm => by
    rw [hcoeff m hm.le, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne hm.ne]
  refine ⟨L.coeff.sum fun m a => Polynomial.monomial m.toNat a, ?_, ?_⟩
  · rw [map_finsuppSum]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single L]
    refine Finsupp.sum_congr fun m hm => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
      ← LaurentPolynomial.single_eq_C_mul_T, Int.toNat_of_nonneg]
    exact not_lt.1 fun h0 => Finsupp.mem_support_iff.1 hm (hneg m h0)
  · rw [Finsupp.sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · rw [Polynomial.coeff_monomial, if_pos Int.toNat_zero, hcoeff 0 le_rfl,
        ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro m hm hm0
      rw [Polynomial.coeff_monomial, if_neg]
      have := not_lt.1 fun h0 => Finsupp.mem_support_iff.1 hm (hneg m h0)
      omega
    · intro hm
      simp [Finsupp.notMem_support_iff.1 hm]

variable (D) in
/-- The polarisation of the vectors of two labels, as a Laurent polynomial. -/
def globalGram (n : I → ℕ) (b b' : GlobalLabel D) : LaurentPolynomial ℚ :=
  LusztigSpecialisation.vacuumLaurent n (contra D (globalFormElement D b) * globalFormElement D b')

lemma rationalLaurentHom_globalGram (n : I → ℕ) (b b' : GlobalLabel D) :
    rationalLaurentHom (globalGram D n b b') = polarisation D n
      (projHighestWeight D n (NegativeHalf.globalElement D b))
      (projHighestWeight D n (NegativeHalf.globalElement D b')) := by
  rw [globalGram, LusztigSpecialisation.rationalLaurentHom_vacuumLaurent, MulMemClass.coe_mul,
    coe_contra, vacuum_contra_mul, coe_globalFormElement, coe_globalFormElement,
    QuantumGroup.projHighestWeight_apply, QuantumGroup.projHighestWeight_apply]

lemma globalGram_comm (n : I → ℕ) (b b' : GlobalLabel D) :
    globalGram D n b b' = globalGram D n b' b :=
  rationalLaurentHom_injective <| by
    rw [rationalLaurentHom_globalGram, rationalLaurentHom_globalGram,
      QuantumGroup.polarisation_comm]

end lusztigForm

namespace LusztigSpecialisation

open lusztigForm

variable {n : I → ℕ}

/-- The vectors of the surviving labels are independent at every parameter. -/
lemma linearIndependent_weylElementVector (hD : D.IsFiniteType) {k : Type*} [Field k] [CharZero k]
    (ζ : kˣ) :
    LinearIndependent k fun b : (crystalLabelling D).surviving n => weylElementVector D ζ n b := by
  have := (finite_surviving (m := n) hD).fintype
  have := finite_weylModule_of_isFiniteType (ζ := ζ) hD n
  have := QuantumGroup.finiteDimensional_highestWeightModule (n := n) hD
  have hspan : ⊤ ≤ Submodule.span k (Set.range
      fun b : (crystalLabelling D).surviving n => weylElementVector D ζ n b) := by
    rw [← span_weylElementVector (D := D) (ζ := ζ) (m := n), Set.image_eq_range]
  refine linearIndependent_of_top_le_span_of_card_eq_finrank hspan (le_antisymm ?_ ?_)
  · rw [finrank_weylModule_eq]
    exact ((crystalLabelling D).isNearlyOrthonormal_projHighestWeight_globalVec
      (crystalLabelling_isCompatible D) n).linearIndependent.fintype_card_le_finrank
  · exact finrank_le_of_span_eq_top (top_le_iff.1 hspan)

/-- The polarisation on the vectors of labels is the value of their polarisation in `V(λ)`. -/
lemma weylPolarisation_weylElementVector {ζ : ℂˣ} (b b' : GlobalLabel D) :
    weylPolarisation D ζ n (weylElementVector D ζ n b) (weylElementVector D ζ n b') =
      evalLaurent ζ (globalGram D n b b') :=
  weylPolarisation_ofForm_smul n _ _

/-- At one `K` acts trivially on a Weyl module. -/
lemma K_smul_weylModule_one (γ : I →₀ ℤ) (y : WeylModule D (1 : ℂˣ) n) :
    ofForm D (1 : ℂˣ) (lusztigForm.K D γ) • y = y :=
  Submodule.iSup_induction
    (motive := fun y => ofForm D (1 : ℂˣ) (lusztigForm.K D γ) • y = y) _
    ((isTypeOne_weylModule D (1 : ℂˣ) n) ▸ Submodule.mem_top (x := y))
    (fun _ _ hv => LusztigSpecialisation.ofForm_K_smul_one hv γ) (smul_zero _)
    fun a b ha hb => by rw [smul_add, ha, hb]

/-- At one the star and the antiautomorphism of the polarisation agree on the negative part. -/
lemma star_smul_eq_contra_smul {g : lusztigForm D} (hg : g ∈ negativePart D)
    (y : WeylModule D (1 : ℂˣ) n) :
    ofForm D (1 : ℂˣ) (lusztigForm.star D g) • y =
      ofForm D (1 : ℂˣ) (lusztigForm.contra D g) • y := by
  induction hg using Submodule.span_induction generalizing y with
  | mem g hg =>
    obtain ⟨w, rfl⟩ := hg
    induction w generalizing y with
    | nil => simp [fMonomial]
    | cons p w ih =>
      obtain ⟨i, r⟩ := p
      obtain ⟨c, hc⟩ := exists_contra_dividedF (D := D) i r
      rw [show fMonomial D ((i, r) :: w) = dividedF D i r * fMonomial D w by simp [fMonomial],
        lusztigForm.star_mul, lusztigForm.contra_mul, map_mul, map_mul, mul_smul, mul_smul, ih,
        lusztigForm.star_dividedF, hc, ofForm_smul, evalLaurent_T, smul_assoc, map_mul, mul_smul,
        K_smul_weylModule_one, _root_.one_zpow, Units.val_one, one_smul]
  | zero =>
    rw [show lusztigForm.star D (0 : lusztigForm D) = 0 from
        Subtype.ext (by simp [lusztigForm.coe_star]),
      show lusztigForm.contra D (0 : lusztigForm D) = 0 from
        Subtype.ext (by simp [lusztigForm.coe_contra])]
  | add a b _ _ ha hb =>
    rw [lusztigForm.star_add, lusztigForm.contra_add, map_add, map_add, add_smul, add_smul, ha, hb]
  | smul c a _ ha =>
    rw [lusztigForm.star_smul, lusztigForm.contra_smul, ofForm_smul, ofForm_smul, smul_assoc,
      smul_assoc, ha, evalLaurent_invert (by simp)]
    congr 1
    induction c using LaurentPolynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | C_mul_T m a => simp [evalLaurent]

/-- At one the form on the vectors of labels is the polarisation. -/
lemma weylForm_weylElementVector_one (h1 : conj ((1 : ℂˣ) : ℂ) = (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ))
    (b b' : GlobalLabel D) :
    weylForm h1 n (weylElementVector D 1 n b) (weylElementVector D 1 n b') =
      evalLaurent (1 : ℂˣ) (globalGram D n b b') := by
  have hv : weylVector D (1 : ℂˣ) n = ofForm D (1 : ℂˣ) 1 • weylVector D 1 n := by
    rw [map_one, one_smul]
  rw [weylElementVector, isContravariantForm_weylForm (D := D) h1 n (globalFormElement D b),
    star_smul_eq_contra_smul (globalFormElement_mem b), weylElementVector, ← mul_smul, ← map_mul,
    hv, ← mul_smul (ofForm D (1 : ℂˣ) _) (ofForm D (1 : ℂˣ) 1), ← map_mul, mul_one,
    weylForm_ofForm_smul,
    lusztigForm.star_one, one_mul]
  rfl

/-- **At parameter one the form of a Weyl module is positive definite.** -/
theorem re_weylForm_one_pos (hD : D.IsFiniteType)
    (h1 : conj ((1 : ℂˣ) : ℂ) = (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)) {x : WeylModule D (1 : ℂˣ) n}
    (hx : x ≠ 0) : 0 < (weylForm h1 n x x).re := by
  classical
  cases @nonempty_fintype I hD.1
  have := (finite_surviving (m := n) hD).fintype
  have horth := (crystalLabelling D).isNearlyOrthonormal_projHighestWeight_globalVec
    (crystalLabelling_isCompatible D) n
  have hp : ∀ b b' : (crystalLabelling D).surviving n, ∃ p : Polynomial ℚ,
      Polynomial.toLaurent p = globalGram D n b b' ∧ p.coeff 0 = if b = b' then 1 else 0 :=
    fun b b' => exists_polynomial_eq_of_isSmall <| by
      rw [rationalLaurentHom_globalGram]
      split_ifs with h
      · subst h; rw [map_one]; exact horth.diag b
      · rw [map_zero, sub_zero]; exact horth.offDiag b b' h
  choose p hp hp0 using hp
  let M : ℝ → Matrix ((crystalLabelling D).surviving n) ((crystalLabelling D).surviving n) ℂ :=
    fun t b b' => ((Polynomial.aeval t (p b b') : ℝ) : ℂ)
  have heval : ∀ (t : ℝ) (ζ : ℂˣ), (ζ : ℂ) = t → ∀ b b' : (crystalLabelling D).surviving n,
      evalLaurent ζ (globalGram D n b b') = M t b b' := fun t ζ hζ b b' => by
    rw [← hp, evalLaurent, LaurentPolynomial.eval₂_toLaurent, hζ]
    show _ = algebraMap ℝ ℂ (Polynomial.aeval t (p b b'))
    rw [← Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def]
    exact congrArg (fun f => (p b b').eval₂ f (t : ℂ)) (RingHom.ext_rat _ _)
  have hsymm : ∀ t b b', M t b b' = M t b' b := fun t b b' => by
    simp only [M]
    rw [show p b b' = p b' b from Polynomial.toLaurent_injective
      (by rw [hp, hp, globalGram_comm])]
  have hH : ∀ t, (M t).IsHermitian := fun t => Matrix.ext fun b b' => by
    rw [conjTranspose_apply, hsymm t b' b]
    exact Complex.conj_ofReal _
  have hsimple : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ ζ : ℂˣ, (ζ : ℂ) = t →
      IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n) := fun t ht ht1 ζ hζ => by
    rcases ht1.lt_or_eq with hlt | rfl
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ζ : ℂ) D.weightDenominator_pos
      have hz0 : z ≠ 0 := fun e =>
        ζ.ne_zero (by rw [← hz, e, zero_pow D.weightDenominator_pos.ne'])
      have hs : Units.mk0 z hz0 ^ D.weightDenominator = ζ := Units.ext hz
      obtain ⟨word, hword⟩ := hD.exists_isLongestWord
      rcases isEmpty_or_nonempty I with hI | hI
      · have := fun m => finiteDimensional_weylModule (ζ := ζ) (n := m) hD
        exact isSimpleModule_weylModule_of_linked hD n hs (fun ν =>
          exists_isRMatrixAction_commute_monodromy hD hword hs (isTypeOne_weylModule D ζ n)
            (isTypeOne_weylModule D ζ ν)) fun μ _ _ _ _ _ => funext fun i => isEmptyElim i
      refine isSimpleModule_weylModule_of_orderOf_eq_zero hD hs hword
        (orderOf_eq_zero_iff'.2 fun m hm h => ?_) n
      rw [← pow_mul] at h
      have h' : ((t ^ (D.symmetriserGcd * m) : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_pow, ← hζ, ← Units.val_pow_eq_pow_val, h, Units.val_one]
      exact (pow_lt_one₀ ht.le hlt (Nat.mul_pos D.symmetriserGcd_pos hm).ne').ne
        (by exact_mod_cast h')
    · obtain rfl : ζ = 1 := Units.ext (by simpa using hζ)
      exact isSimpleModule_weylModule_one hD n
  have hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0 := fun t ht hdet => by
    rcases ht.1.eq_or_lt with rfl | ht0
    · have : M 0 = 1 := Matrix.ext fun b b' => by
        simp only [M, ← Polynomial.coeff_zero_eq_aeval_zero', hp0, Matrix.one_apply]
        split_ifs <;> simp
      simp [this] at hdet
    obtain ⟨c, hc0, hc⟩ := exists_mulVec_eq_zero_iff.2 hdet
    let ζ : ℂˣ := Units.mk0 (t : ℂ) (by exact_mod_cast ht0.ne')
    have := hsimple t ht0 ht.2 ζ rfl
    set e := fun b : (crystalLabelling D).surviving n => weylElementVector D ζ n b
    have hz : ∑ b, c b • e b = 0 := eq_zero_of_weylPolarisation n fun y => by
      have hy : y ∈ Submodule.span ℂ (Set.range e) := by
        rw [← Set.image_eq_range, span_weylElementVector]; trivial
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b', rfl⟩ := hy
        simp only [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          weylPolarisation_weylElementVector, heval t ζ rfl, smul_eq_mul]
        refine Eq.trans ?_ (congrFun hc b')
        exact Finset.sum_congr rfl fun b _ => by rw [hsymm, mul_comm]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul r a _ ha => rw [map_smul, ha, smul_zero]
    exact hc0 (funext (Fintype.linearIndependent_iff.1
      (linearIndependent_weylElementVector hD ζ) c hz))
  have h0 : (M 0).PosDef := by
    rw [show M 0 = 1 from Matrix.ext fun b b' => by
      simp only [M, ← Polynomial.coeff_zero_eq_aeval_zero', hp0, Matrix.one_apply]
      split_ifs <;> simp]
    exact Matrix.PosDef.one
  have hcont : ContinuousOn M (Set.Icc 0 1) := Continuous.continuousOn <|
    continuous_pi fun b => continuous_pi fun b' =>
      Complex.continuous_ofReal.comp (Polynomial.continuous_aeval _)
  have h1' := posDef_of_continuousOn isPreconnected_Icc isCompact_Icc hcont (fun t _ => hH t) hdet
    (Set.left_mem_Icc.2 zero_le_one) h0 1 (Set.right_mem_Icc.2 zero_le_one)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (show x ∈ Submodule.span ℂ (Set.range fun b : (crystalLabelling D).surviving n =>
      weylElementVector D (1 : ℂˣ) n b) by
      rw [← Set.image_eq_range, span_weylElementVector]; trivial)
  have hc : c ≠ 0 := fun h => hx (by simp [h])
  have hsum : weylForm h1 n (∑ b, c b • weylElementVector D 1 n b)
      (∑ b, c b • weylElementVector D 1 n b) = Star.star c ⬝ᵥ M 1 *ᵥ c := by
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, dotProduct,
      mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum, smul_eq_mul,
      RingHom.id_apply, weylForm_weylElementVector_one, heval 1 1 (by simp)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
  rw [hsum]
  exact (Complex.pos_iff.1 (h1'.dotProduct_mulVec_pos hc)).1

end LusztigSpecialisation

end Canon

end
