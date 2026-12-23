import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.LatticeAtOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.LinkedWeylModule

/-!
# Weyl modules at parameter one are simple

At `ζ = 1` the operators `E i`, `F i` of a Weyl module satisfy Serre's relations, so in finite type
every submodule has an invariant complement and a submodule without the highest weight vector
vanishes.

## Main statements

* `Canon.LusztigSpecialisation.isSimpleModule_weylModule_one`
-/

noncomputable section

open Finsupp

namespace Canon.LusztigSpecialisation

open lusztigForm

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k]

/-- The Serre element of the generators of the specialisation vanishes. -/
lemma quantumSerre_ofForm_eq_zero {ζ : kˣ} (x : I → lusztigForm D) {i j : I}
    (h : D.quantumSerre qVar (fun l => (x l : GenericQuantumGroup D)) i j = 0) :
    D.quantumSerre ζ (fun l => ofForm D ζ (x l)) i j = 0 := by
  have hq : ∀ s, rationalLaurentHom (qBinom (laurentQ ^ D.d i) (1 - D.a i j).toNat s) =
      qBinom (qVar ^ D.d i) (1 - D.a i j).toNat s := fun s => by
    rw [map_qBinom, map_pow, map_laurentQ]
  have hz : ∀ s, evalLaurent ζ (qBinom (laurentQ ^ D.d i) (1 - D.a i j).toNat s) =
      qBinom (ζ ^ D.d i) (1 - D.a i j).toNat s := fun s => by
    rw [map_qBinom, map_pow, evalLaurent_map_laurentQ]
  have h0 : (∑ s ∈ Finset.range ((1 - D.a i j).toNat + 1),
      ((-1 : LaurentPolynomial ℚ) ^ s * qBinom (laurentQ ^ D.d i) (1 - D.a i j).toNat s) •
        (x i ^ ((1 - D.a i j).toNat - s) * x j * x i ^ s) : lusztigForm D) = 0 := by
    refine Subtype.ext ?_
    rw [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, ← h, CartanDatum.quantumSerre]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [SetLike.val_smul, QuantumGroup.laurent_smul_def, map_mul, map_pow, map_neg, map_one, hq,
      MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
  rw [CartanDatum.quantumSerre, ← map_zero (ofForm D ζ), ← h0, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ofForm_smul, map_mul, map_pow, map_neg, map_one, hz, map_mul, map_mul, map_pow, map_pow]

variable (D k) in
/-- The generators `E i`, `F i` of a Weyl module at parameter one, as a weight representation. -/
def weylRepresentationOne (hD : D.IsFiniteType) (n : I → ℕ) :
    WeightRepresentation D.weightLattice (1 : kˣ) :=
  haveI : FiniteDimensional k (WeylModule D (1 : kˣ) n) := by
    cases @nonempty_fintype I hD.1
    exact finiteDimensional_weylModule hD
  { space := WeylModule D (1 : kˣ) n
    weightSpace := weightSpace D (1 : kˣ) (WeylModule D (1 : kˣ) n)
    weightSpace_indep := iSupIndep_weightSpace
    iSup_weightSpace := isTypeOne_weylModule D (1 : kˣ) n
    E := fun i => Algebra.lsmul k k _ (ofForm D 1 (dividedE D i 1))
    F := fun i => Algebra.lsmul k k _ (ofForm D 1 (dividedF D i 1))
    E_mem := fun i μ v hv => by
      have h := dividedE_smul_mem_weightSpace_add i hv 1
      rwa [show μ + D.weightLattice.root i = fun j => μ j + ((1 : ℕ) : ℤ) * D.a j i from
        funext fun j => by simp [CartanDatum.weightLattice]]
    F_mem := fun i μ v hv => by
      have h := dividedF_smul_mem_weightSpace_sub i hv 1
      rw [Algebra.lsmul_coe,
        show μ - D.weightLattice.root i = fun j => μ j - ((1 : ℕ) : ℤ) * D.a j i from
          funext fun j => by simp [CartanDatum.weightLattice]]
      exact h
    E_F_self := fun i μ v hv => by
      simp only [Algebra.lsmul_coe]
      have e : lusztigForm.dividedE D i 1 * lusztigForm.dividedF D i 1 =
          lusztigForm.dividedF D i 1 * lusztigForm.dividedE D i 1 +
            lusztigForm.kBinom D i 0 1 := by
        refine Subtype.ext ?_
        rw [AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul, coe_dividedE_one,
          coe_dividedF_one, ← sub_eq_iff_eq_add', QuantumGroup.E_mul_F_self]
        simp [lusztigForm.kBinom, QuantumGroup.kBinom]
      rw [← mul_smul, ← map_mul, e, map_add, map_mul, add_smul, mul_smul, add_sub_cancel_left,
        (mem_weightSpace.1 hv).2 i 1, one_pow, qInt_unit_one]
      congr 1
      have hc : D.weightLattice.coroot i μ = μ i := rfl
      rw [hc, qChoose]
      split_ifs with h
      · rw [qBinom_unit_one, Nat.choose_one_right, ← Int.cast_natCast (R := k),
          Int.toNat_of_nonneg h]
      · rw [qBinom_unit_one, Nat.choose_one_right, pow_one, Nat.cast_one,
          show (1 : ℤ) - μ i - 1 = -μ i by ring, ← Int.cast_natCast (R := k),
          Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
    E_F_ne := fun i j h => by
      refine LinearMap.ext fun v => ?_
      simp only [Module.End.mul_apply, Algebra.lsmul_coe]
      rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul]
      congr 2
      refine Subtype.ext ?_
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_dividedE_one, coe_dividedF_one]
      exact QuantumGroup.E_mul_F_of_ne h
    serre_E := fun i j h => by
      rw [← CartanDatum.map_quantumSerre D 1
        (Algebra.lsmul k k (WeylModule D (1 : kˣ) n))
        (fun l => ofForm D 1 (dividedE D l 1)) i j,
        quantumSerre_ofForm_eq_zero _ (by
          simpa only [coe_dividedE_one] using QuantumGroup.quantumSerre_E h), map_zero]
    serre_F := fun i j h => by
      rw [← CartanDatum.map_quantumSerre D 1
        (Algebra.lsmul k k (WeylModule D (1 : kˣ) n))
        (fun l => ofForm D 1 (dividedF D l 1)) i j,
        quantumSerre_ofForm_eq_zero _ (by
          simpa only [coe_dividedF_one] using QuantumGroup.quantumSerre_F h), map_zero] }

/-- **In finite type the Weyl modules at parameter one are simple.** -/
theorem isSimpleModule_weylModule_one (hD : D.IsFiniteType) (n : I → ℕ) :
    IsSimpleModule (LusztigSpecialisation D (1 : kˣ)) (WeylModule D (1 : kˣ) n) := by
  classical
  cases @nonempty_fintype I hD.1
  have := finiteDimensional_weylModule (ζ := (1 : kˣ)) (n := n) hD
  have : Nontrivial (WeylModule D (1 : kˣ) n) :=
    nontrivial_of_ne _ _ (weylVector_ne_zero D 1 n)
  refine isSimpleModule_iff _ _ |>.2 { eq_bot_or_eq_top := fun N => ?_ }
  by_cases hv : weylVector D (1 : kˣ) n ∈ N
  · refine .inr (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨a, rfl⟩ := WeylModule.mk_surjective y
    rw [WeylModule.mk_eq_smul]
    exact N.smul_mem a hv
  refine .inl ?_
  let V := weylRepresentationOne D k hD n
  set π := WeightRepresentation.serreAction V
  have hgen : ∀ S : Submodule k (WeylModule D (1 : kˣ) n), weylVector D 1 n ∈ S →
      (∀ i, ∀ x ∈ S, π (SerreAlgebra.genF k (Matrix.of D.a) i) x ∈ S) → S = ⊤ := by
    intro S h0 hF
    rw [eq_top_iff, ← span_fMonomial_smul_weylVector, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => simpa [fMonomial] using h0
    | cons p w ih =>
      obtain ⟨i, r⟩ := p
      obtain ⟨c, hc, -, e⟩ := exists_pow_eq_dividedF (D := D) i r
      have hpow : ∀ m x, x ∈ S → ofForm D (1 : kˣ) (dividedF D i 1 ^ m) • x ∈ S := fun m => by
        induction m with
        | zero => intro x hx; simpa using hx
        | succ m im =>
          intro x hx
          rw [pow_succ, map_mul, mul_smul]
          refine im _ ?_
          have h := hF i x hx
          rw [(WeightRepresentation.serreAction_gen V i).2.2] at h
          exact Eq.mp (congrArg (· ∈ S) (Algebra.lsmul_apply k k _ (ofForm D 1 (dividedF D i 1)) x))
            h
      have hr := hpow r _ ih
      rw [e, ofForm_smul, smul_assoc] at hr
      have hne : evalLaurent (1 : kˣ) c ≠ 0 := by
        have he : evalLaurent (1 : kˣ) c =
            ((LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 c : ℚ) : k) := by
          clear hc e hr
          induction c using LaurentPolynomial.induction_on' with
          | add a b ha hb => simp [ha, hb]
          | C_mul_T m a => simp [evalLaurent]
        rw [he]
        exact_mod_cast hc
      have := S.smul_mem (evalLaurent (1 : kˣ) c)⁻¹ hr
      rw [inv_smul_smul₀ hne] at this
      simpa [fMonomial, mul_smul] using this
  have hN : ∀ x, ∀ z ∈ N.restrictScalars k, π x z ∈ N.restrictScalars k :=
    WeightRepresentation.serreAction_mem π
      (fun i z hz => by
        rw [(WeightRepresentation.serreAction_gen V i).2.1]
        exact (Submodule.restrictScalars_mem k N _).2
          (N.smul_mem (ofForm D 1 (dividedE D i 1)) hz))
      (fun i z hz => by
        rw [(WeightRepresentation.serreAction_gen V i).2.2]
        exact (Submodule.restrictScalars_mem k N _).2
          (N.smul_mem (ofForm D 1 (dividedF D i 1)) hz))
  have h := SerreAlgebra.eq_bot_of_le_lowered hD π (v := weylVector D (1 : kˣ) n)
    (μ := fun i => (n i : k)) (fun i => by
      rw [(WeightRepresentation.serreAction_gen V i).1,
        V.weightScalar_apply (μ := fun i => (n i : ℤ)) _ weylVector_mem_weightSpace]
      simp) (N := N.restrictScalars k) hN (fun S h0 hF => by rw [hgen S h0 hF]; exact le_top) hv
  exact (Submodule.restrictScalars_eq_bot_iff k _ _).1 h

end Canon.LusztigSpecialisation

end
