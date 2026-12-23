import Canon.Other.Proofs.QuantumGroup.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestWeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.QChoose
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalSpecialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator

/-!
# The structure of Weyl modules

The products of divided powers of the `F_i` applied to the highest weight vector span the integral
form `U_A v_λ` over `ℚ[q, q⁻¹]`. Hence the Weyl module is spanned by their images, these have
weights below `λ`, and the highest weight vector is not zero.
-/

noncomputable section

open Finsupp

namespace Canon

namespace QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {k : Type*} [Field k] {q : kˣ}

lemma K_mul_F_pow (γ : X) (i : I) : ∀ r : ℕ, (K γ : QuantumGroup R q) * F i ^ r =
    ((q ^ (-((D.d i : ℤ) * R.coroot i γ * r)) : kˣ) : k) • (F i ^ r * K γ)
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, ← mul_assoc, K_mul_F_pow γ i r, smul_mul_assoc, mul_assoc (F i ^ r) (K γ),
      K_mul_F, mul_smul_comm,
      smul_smul, ← Units.val_mul, ← zpow_add, ← mul_assoc]
    congr 3
    push_cast
    ring

lemma K_mul_dividedF (γ : X) (i : I) (r : ℕ) : (K γ : QuantumGroup R qVar) * dividedF i r =
    ((qVar ^ (-((D.d i : ℤ) * R.coroot i γ * r)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (dividedF i r * K γ) := by
  rw [dividedF, mul_smul_comm, K_mul_F_pow, smul_mul_assoc, smul_comm]

lemma dividedE_mul_dividedF_of_ne {i j : I} (h : i ≠ j) (r s : ℕ) :
    (dividedE i r : QuantumGroup R qVar) * dividedF j s = dividedF j s * dividedE i r :=
  (((Commute.pow_pow (E_mul_F_of_ne h) r s).smul_left _).smul_right _).eq

/-- `F_i^(a) F_i^(b)` is `[a + b, a]` times `F_i^(a + b)`. -/
lemma dividedF_mul_dividedF (i : I) (a b : ℕ) :
    (dividedF i a : GenericQuantumGroup D) * dividedF i b =
      qBinom (qVar ^ D.d i) (a + b) a • dividedF i (a + b) := by
  rw [dividedF, dividedF, dividedF, smul_mul_smul_comm, ← pow_add, smul_smul,
    ← qBinom_mul_qFactorial _ a b]
  congr 1
  have h1 := qFactorial_ne_zero (parameterIsGeneric_qVar (D := D) i) a
  have h2 := qFactorial_ne_zero (parameterIsGeneric_qVar (D := D) i) b
  have h3 := qFactorial_ne_zero (parameterIsGeneric_qVar (D := D) i) (a + b)
  rw [← qBinom_mul_qFactorial] at h3
  field_simp [left_ne_zero_of_mul (left_ne_zero_of_mul h3)]

end QuantumGroup

namespace CartanDatum

variable {I : Type*} (D : CartanDatum I)

lemma weightExp_rootHom (γ x : I →₀ ℤ) :
    VermaModule.weightExp D (D.weightLattice.rootHom x) γ = D.form γ x := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single i n =>
    rw [show single i n = n • single i (1 : ℤ) by simp, map_smul, map_smul, LinearMap.smul_apply,
      D.form_single_one_left, ← D.weightLattice.coroot_rootHom i x]
    simp [VermaModule.weightExp, linearCombination_single, weightLattice]

end CartanDatum

open QuantumGroup

namespace lusztigForm

variable {I : Type*} (D : CartanDatum I) (n : I → ℕ)

/-- The product of divided powers `F_{i₁}^(r₁) ⋯ F_{iₖ}^(rₖ)` of a word. -/
def fMonomial (w : List (I × ℕ)) : lusztigForm D :=
  (w.map fun x => dividedF D x.1 x.2).prod

/-- The degree `r₁ α_{i₁} + ⋯ + rₖ α_{iₖ}` of a word. -/
def fDegree (w : List (I × ℕ)) : I →₀ ℤ := (w.map fun x => single x.1 (x.2 : ℤ)).sum

/-- The weight `λ` lowered by the degree of a word. -/
def fWeight (w : List (I × ℕ)) : I → ℤ :=
  (fun i => (n i : ℤ)) - D.weightLattice.rootHom (fDegree w)

/-- The vector `F^(w) v_λ`. -/
def fVector (w : List (I × ℕ)) : HighestWeightModule D n :=
  (fMonomial D w : GenericQuantumGroup D) • highestWeightVector D n

variable {D n}

@[simp] lemma fVector_nil : fVector D n [] = highestWeightVector D n := by
  simp [fVector, fMonomial]

lemma fVector_cons (x : I × ℕ) (w : List (I × ℕ)) : fVector D n (x :: w) =
    (QuantumGroup.dividedF x.1 x.2 : GenericQuantumGroup D) • fVector D n w := by
  rw [fVector, fMonomial, List.map_cons, List.prod_cons, MulMemClass.coe_mul, mul_smul]
  rfl

lemma fDegree_cons (x : I × ℕ) (w : List (I × ℕ)) :
    fDegree (x :: w) = single x.1 (x.2 : ℤ) + fDegree w := List.sum_cons

lemma fDegree_nonneg (w : List (I × ℕ)) : 0 ≤ fDegree w := by
  induction w with
  | nil => exact le_rfl
  | cons x w ih =>
    rw [fDegree_cons]
    exact add_nonneg (single_nonneg.2 (Int.natCast_nonneg _)) ih

lemma K_smul_fVector (γ : I →₀ ℤ) (w : List (I × ℕ)) :
    (QuantumGroup.K γ : GenericQuantumGroup D) • fVector D n w =
      ((qVar ^ VermaModule.weightExp D (fWeight D n w) γ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        fVector D n w := by
  induction w with
  | nil => simpa [fWeight, fDegree] using K_smul_highestWeightVector (D := D) (n := n) γ
  | cons x w ih =>
    rw [fVector_cons, ← mul_smul (QuantumGroup.K γ : GenericQuantumGroup D), K_mul_dividedF,
      smul_assoc, mul_smul, ih, smul_comm (QuantumGroup.dividedF x.1 x.2 : GenericQuantumGroup D),
      smul_smul, ← Units.val_mul, ← zpow_add]
    congr 3
    have e : ∀ μ ν : I → ℤ, VermaModule.weightExp D (μ - ν) γ =
        VermaModule.weightExp D μ γ - VermaModule.weightExp D ν γ := fun μ ν => by
      simp [VermaModule.weightExp, linearCombination_apply, Finsupp.sum, mul_sub,
        Finset.sum_sub_distrib]
    rw [fWeight, fWeight, e, e, D.weightExp_rootHom, D.weightExp_rootHom, fDegree_cons, map_add,
        D.form_comm γ (single x.1 _),
      show single x.1 (x.2 : ℤ) = (x.2 : ℤ) • single x.1 (1 : ℤ) by simp, map_smul,
      LinearMap.smul_apply, D.form_single_one_left, smul_eq_mul]
    ring

lemma Ki_smul_fVector (i : I) (w : List (I × ℕ)) :
    (QuantumGroup.Ki i : GenericQuantumGroup D) • fVector D n w =
      (((qVar ^ D.d i) ^ fWeight D n w i : (RatFunc ℚ)ˣ) : RatFunc ℚ) • fVector D n w := by
  rw [Ki_eq, K_smul_fVector, ← zpow_natCast qVar (D.d i), ← zpow_mul]
  congr 3
  simp [VermaModule.weightExp, linearCombination_single, CartanDatum.rootLattice]

/-- The variable `q` as a unit of `ℚ[q, q⁻¹]`. -/
def laurentQ : (LaurentPolynomial ℚ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; rfl
  inv_val := by rw [← LaurentPolynomial.T_add]; rfl

lemma map_laurentQ :
    Units.map (rationalLaurentHom : LaurentPolynomial ℚ →* RatFunc ℚ) laurentQ = qVar :=
  Units.ext (by simp [laurentQ])

lemma evalLaurent_map_laurentQ {k : Type*} [Field k] [CharZero k] (ζ : kˣ) :
    Units.map (evalLaurent ζ : LaurentPolynomial ℚ →* k) laurentQ = ζ :=
  Units.ext (by simp [laurentQ])

lemma kBinom_smul_fVector (i : I) (c : ℤ) (t : ℕ) (w : List (I × ℕ)) :
    (QuantumGroup.kBinom i c t : GenericQuantumGroup D) • fVector D n w =
      rationalLaurentHom (qChoose (laurentQ ^ D.d i) (fWeight D n w i + c) t) •
        fVector D n w := by
  rw [map_qChoose, map_pow, map_laurentQ]
  exact kBinom_smul_of_Ki_smul (Ki_smul_fVector i w) c t

variable (D n) in
/-- The integral form `U_A v_λ`, as the span over `ℚ[q, q⁻¹]` of the vectors `F^(w) v_λ`. -/
def formSpan : AddSubgroup (HighestWeightModule D n) :=
  AddSubgroup.closure (Set.range fun x : LaurentPolynomial ℚ × List (I × ℕ) =>
    rationalLaurentHom x.1 • fVector D n x.2)

lemma fVector_mem (w : List (I × ℕ)) : fVector D n w ∈ formSpan D n :=
  AddSubgroup.subset_closure ⟨(1, w), by simp⟩

lemma smul_mem_formSpan (c : LaurentPolynomial ℚ) {y : HighestWeightModule D n}
    (hy : y ∈ formSpan D n) : rationalLaurentHom c • y ∈ formSpan D n := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    exact AddSubgroup.subset_closure ⟨(c * x.1, x.2), by simp [smul_smul]⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | neg a _ ha => rw [smul_neg]; exact neg_mem ha

lemma smul_formSpan_le (u : GenericQuantumGroup D)
    (h : ∀ w, u • fVector D n w ∈ formSpan D n) {y : HighestWeightModule D n}
    (hy : y ∈ formSpan D n) : u • y ∈ formSpan D n := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    rw [smul_comm]
    exact smul_mem_formSpan _ (h _)
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | neg a _ ha => rw [smul_neg]; exact neg_mem ha

lemma dividedF_smul_mem (i : I) (r : ℕ) {y : HighestWeightModule D n} (hy : y ∈ formSpan D n) :
    (QuantumGroup.dividedF i r : GenericQuantumGroup D) • y ∈ formSpan D n :=
  smul_formSpan_le _ (fun w => by
    rw [← fVector_cons (i, r) w]; exact fVector_mem _) hy

lemma dividedE_smul_fVector_mem (i : I) (w : List (I × ℕ)) : ∀ r : ℕ,
    (QuantumGroup.dividedE i r : GenericQuantumGroup D) • fVector D n w ∈ formSpan D n := by
  induction w with
  | nil =>
    rintro (_ | r)
    · simp only [QuantumGroup.dividedE, qFactorial_zero, inv_one, one_smul, pow_zero]
      exact fVector_mem _
    · rw [fVector_nil, QuantumGroup.dividedE, smul_assoc, pow_succ, mul_smul,
        E_smul_highestWeightVector, smul_zero, smul_zero]
      exact zero_mem _
  | cons x w ih =>
    intro r
    obtain ⟨j, s⟩ := x
    rw [fVector_cons, ← mul_smul (QuantumGroup.dividedE i r : GenericQuantumGroup D)]
    rcases eq_or_ne i j with rfl | h
    · rw [dividedE_mul_dividedF r s, Finset.sum_smul]
      refine sum_mem fun t _ => ?_
      rw [mul_smul, mul_smul]
      exact dividedF_smul_mem _ _ (smul_formSpan_le _ (fun w' => by
        rw [kBinom_smul_fVector]; exact smul_mem_formSpan _ (fVector_mem _)) (ih _))
    · rw [dividedE_mul_dividedF_of_ne h, mul_smul]
      exact dividedF_smul_mem _ _ (ih r)

lemma coe_smul_mem (u : lusztigForm D) {y : HighestWeightModule D n} (hy : y ∈ formSpan D n) :
    (u : GenericQuantumGroup D) • y ∈ formSpan D n := by
  obtain ⟨x, hx⟩ := u
  dsimp only
  induction hx using Algebra.adjoin_induction generalizing y with
  | mem a ha =>
    rcases ha with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨γ, rfl⟩
    · exact smul_formSpan_le _ (fun w => dividedE_smul_fVector_mem i w r) hy
    · exact dividedF_smul_mem i r hy
    · refine smul_formSpan_le _ (fun w => ?_) hy
      rw [K_smul_fVector, ← rationalLaurentHom_T]
      exact smul_mem_formSpan _ (fVector_mem _)
  | algebraMap c =>
    rw [RingHom.algebraMap_toAlgebra', RingHom.comp_apply, algebraMap_smul]
    exact smul_mem_formSpan _ hy
  | add a b _ _ ha hb => rw [add_smul]; exact add_mem (ha hy) (hb hy)
  | mul a b _ _ ha hb => rw [mul_smul]; exact ha (hb hy)

variable (n) in
/-- Every element of the integral form agrees on `v_λ` with a combination of products of divided
powers of the `F_i`. -/
lemma exists_sub_mem_highestWeightIdeal (u : lusztigForm D) :
    ∃ g ∈ Submodule.span (LaurentPolynomial ℚ) (Set.range (fMonomial D)),
      ((u - g : lusztigForm D) : GenericQuantumGroup D) ∈ highestWeightIdeal D n := by
  have key : ∀ y ∈ formSpan D n,
      ∃ g ∈ Submodule.span (LaurentPolynomial ℚ) (Set.range (fMonomial D)),
        (g : GenericQuantumGroup D) • highestWeightVector D n = y := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      refine ⟨x.1 • fMonomial D x.2, Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.2, rfl⟩), ?_⟩
      rw [SetLike.val_smul, laurent_smul_def, smul_assoc]
      rfl
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨g, hg, rfl⟩ := ha
      obtain ⟨g', hg', rfl⟩ := hb
      exact ⟨g + g', add_mem hg hg', by rw [AddMemClass.coe_add, add_smul]⟩
    | neg a _ ha =>
      obtain ⟨g, hg, rfl⟩ := ha
      exact ⟨-g, neg_mem hg, by rw [NegMemClass.coe_neg, neg_smul]⟩
  obtain ⟨g, hg, e⟩ := key _ (coe_smul_mem u (fVector_mem (n := n) []))
  refine ⟨g, hg, ?_⟩
  have h : HighestWeightModule.mk D n ((u - g : lusztigForm D) : GenericQuantumGroup D) = 0 := by
    rw [HighestWeightModule.mk_eq_smul, AddSubgroupClass.coe_sub, sub_smul, e, fVector_nil,
      sub_self]
  exact (Submodule.Quotient.mk_eq_zero _).1 h

lemma exists_laurent_counit_fMonomial (w : List (I × ℕ)) :
    ∃ c, rationalLaurentHom c = negativeHalfCounit
      (VermaModule.action D (fun l => (n l : ℤ)) (fMonomial D w : GenericQuantumGroup D) 1) := by
  induction w with
  | nil => exact ⟨1, by simp [fMonomial]⟩
  | cons x w ih =>
    obtain ⟨c, hc⟩ := ih
    rw [fMonomial, List.map_cons, List.prod_cons, MulMemClass.coe_mul, map_mul,
      Module.End.mul_apply, ← fMonomial]
    rcases Nat.eq_zero_or_pos x.2 with h | h
    · refine ⟨c, ?_⟩
      simp [dividedF, QuantumGroup.dividedF, h, qFactorial_zero, hc]
    · refine ⟨0, ?_⟩
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      simp [dividedF, QuantumGroup.dividedF, hr, map_smul, pow_succ', VermaModule.action_F,
        VermaModule.opF, negativeHalfCounit]

variable (n) in
lemma exists_laurent_counit (u : lusztigForm D) :
    ∃ c, rationalLaurentHom c = negativeHalfCounit
      (VermaModule.action D (fun l => (n l : ℤ)) (u : GenericQuantumGroup D) 1) := by
  obtain ⟨g, hg, hug⟩ := exists_sub_mem_highestWeightIdeal n u
  have e := negativeHalfCounit_eq_zero (action_one_mem_dominantKernel hug)
  rw [AddSubgroupClass.coe_sub, map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at e
  rw [e]
  clear e hug u
  induction hg using Submodule.span_induction with
  | mem g hg => obtain ⟨w, rfl⟩ := hg; exact exists_laurent_counit_fMonomial w
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    exact ⟨c + c', by simp [hc, hc']⟩
  | smul r a _ ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨r * c, by
      rw [map_mul, hc, SetLike.val_smul, laurent_smul_def, map_smul, LinearMap.smul_apply,
        map_smul, smul_eq_mul]⟩

end lusztigForm

namespace LusztigSpecialisation

open lusztigForm

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

section Independence

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- Weight spaces of different weights are independent, at every parameter. -/
lemma iSupIndep_weightSpace : iSupIndep (weightSpace D ζ V) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v hv hsum μ hμ
    by_contra hne
    obtain ⟨ν, hν, hμν⟩ : ∃ ν ∈ s, ν ≠ μ := by
      by_contra hc
      push Not at hc
      rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hμ, hc⟩, Finset.sum_singleton] at hsum
      exact hne hsum
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hμν
    obtain ⟨u, c, hc, hu⟩ : ∃ (u : LusztigSpecialisation D ζ) (c : (I → ℤ) → k),
        c μ ≠ c ν ∧ ∀ ρ ∈ s, u • v ρ = c ρ • v ρ := by
      rcases ne_or_eq ((ζ ^ D.d i) ^ μ i) ((ζ ^ D.d i) ^ ν i) with h | h
      · exact ⟨_, fun ρ => (((ζ ^ D.d i) ^ ρ i : kˣ) : k), fun e => h (Units.ext e),
          fun ρ hρ => (mem_weightSpace.1 (hv ρ hρ)).1 i⟩
      · obtain ⟨t, ht⟩ : ∃ t, qChoose (ζ ^ D.d i) (μ i) t ≠ qChoose (ζ ^ D.d i) (ν i) t := by
          by_contra hc
          push Not at hc
          exact hi (eq_of_qChoose_eq _ h hc).symm
        exact ⟨_, fun ρ => qChoose (ζ ^ D.d i) (ρ i) t, ht,
          fun ρ hρ => (mem_weightSpace.1 (hv ρ hρ)).2 i t⟩
    have h0 : ∑ ρ ∈ s.erase ν, (c ρ - c ν) • v ρ = 0 := by
      have h1 : ∑ ρ ∈ s, (c ρ - c ν) • v ρ = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [← Finset.smul_sum, hsum, smul_zero, sub_zero, ← Finset.sum_congr rfl hu,
          ← Finset.smul_sum, hsum, smul_zero]
      rw [← Finset.add_sum_erase _ _ hν] at h1
      simpa using h1
    have hcv := ih (s.erase ν) (Finset.erase_ssubset hν) (fun ρ => (c ρ - c ν) • v ρ)
      (fun ρ hρ => Submodule.smul_mem _ _ (hv ρ (Finset.mem_of_mem_erase hρ))) h0 μ
      (Finset.mem_erase.2 ⟨fun e => hμν e.symm, hμ⟩)
    rcases smul_eq_zero.1 hcv with h | h
    · exact hc (sub_eq_zero.1 h)
    · exact hne h

end Independence

variable {n : I → ℕ}

/-- A relation `u v = c v` at generic parameter holds in the Weyl module at `ζ`. -/
lemma ofForm_smul_fMonomial {u : lusztigForm D} {c : LaurentPolynomial ℚ} {w : List (I × ℕ)}
    (h : (u : GenericQuantumGroup D) • fVector D n w = rationalLaurentHom c • fVector D n w) :
    ofForm D ζ u • (ofForm D ζ (fMonomial D w) • weylVector D ζ n) =
      evalLaurent ζ c • (ofForm D ζ (fMonomial D w) • weylVector D ζ n) := by
  rw [← smul_assoc (evalLaurent ζ c), ← ofForm_smul, ← mul_smul (ofForm D ζ u), ← map_mul,
    ← sub_eq_zero, ← sub_smul, ← map_sub]
  refine ofForm_smul_weylVector_eq_zero ((Submodule.Quotient.mk_eq_zero _).1 (?_ :
    HighestWeightModule.mk D n _ = 0))
  rw [HighestWeightModule.mk_eq_smul, AddSubgroupClass.coe_sub, MulMemClass.coe_mul,
    SetLike.val_smul, laurent_smul_def, sub_smul, smul_assoc, mul_smul]
  exact sub_eq_zero.2 h

variable (D ζ n) in
lemma fMonomial_smul_weylVector_mem_weightSpace (w : List (I × ℕ)) :
    ofForm D ζ (fMonomial D w) • weylVector D ζ n ∈
      weightSpace D ζ (WeylModule D ζ n) (fWeight D n w) := by
  rw [mem_weightSpace]
  refine ⟨fun i => ?_, fun i t => ?_⟩
  · rw [ofForm_smul_fMonomial (c := LaurentPolynomial.T ((D.d i : ℤ) * fWeight D n w i))
      (Ki_smul_fVector i w |>.trans (by rw [rationalLaurentHom_T, zpow_mul, zpow_natCast]))]
    rw [evalLaurent_T, zpow_mul, zpow_natCast]
  · rw [ofForm_smul_fMonomial (c := qChoose (laurentQ ^ D.d i) (fWeight D n w i) t)
      ((kBinom_smul_fVector i 0 t w).trans (by rw [add_zero]))]
    rw [map_qChoose, map_pow, evalLaurent_map_laurentQ]

/-- The weight of the highest weight vector. -/
lemma weylVector_mem_weightSpace :
    weylVector D ζ n ∈ weightSpace D ζ (WeylModule D ζ n) fun i => (n i : ℤ) := by
  simpa [fMonomial, fWeight, fDegree] using
    fMonomial_smul_weylVector_mem_weightSpace D ζ n []

/-- The Weyl module is spanned by the `F^(w) v_λ`. -/
lemma span_fMonomial_smul_weylVector :
    Submodule.span k (Set.range fun w => ofForm D ζ (fMonomial D w) • weylVector D ζ n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨a, rfl⟩ := WeylModule.mk_surjective x
  rw [WeylModule.mk_eq_smul]
  have ha : a ∈ Submodule.span k (Set.range (ofForm D ζ)) := by
    rw [span_range_ofForm]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨g, hg, hug⟩ := exists_sub_mem_highestWeightIdeal n u
    have e := ofForm_smul_weylVector_eq_zero (ζ := ζ) hug
    rw [map_sub, sub_smul, sub_eq_zero] at e
    rw [e]
    clear e hug
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨w, rfl⟩ := hg; exact Submodule.subset_span ⟨w, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, add_smul]; exact add_mem ha hb
    | smul r a _ ha =>
      rw [ofForm_smul, smul_assoc]
      exact Submodule.smul_mem _ _ ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ _ ha

variable (D ζ n) in
/-- Weyl modules are of type 1. -/
theorem isTypeOne_weylModule : IsTypeOne D ζ (WeylModule D ζ n) := by
  refine eq_top_iff.2 ?_
  rw [← span_fMonomial_smul_weylVector, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (fMonomial_smul_weylVector_mem_weightSpace D ζ n w)

variable (D ζ n) in
/-- An integral functional on the generic module that vanishes on the annihilator of `v_λ` detects
that an element does not kill the highest weight vector at `ζ`. -/
lemma smul_weylVector_ne_zero (φ : GenericQuantumGroup D →ₗ[RatFunc ℚ] RatFunc ℚ)
    (hint : ∀ u : lusztigForm D, ∃ c, rationalLaurentHom c = φ u)
    (hker : ∀ u ∈ highestWeightIdeal D n, φ u = 0) {u : lusztigForm D} {c : LaurentPolynomial ℚ}
    (hu : φ u = rationalLaurentHom c) (hc : evalLaurent ζ c ≠ 0) :
    ofForm D ζ u • weylVector D ζ n ≠ 0 := by
  choose Φ hΦ using hint
  let := (evalLaurent ζ).toAlgebra
  let Φₗ : lusztigForm D →ₗ[LaurentPolynomial ℚ] k :=
    { toFun := fun u => evalLaurent ζ (Φ u)
      map_add' := fun u v => by
        rw [← map_add]; congr 1; refine rationalLaurentHom_injective ?_
        simp [hΦ]
      map_smul' := fun c u => by
        show evalLaurent ζ (Φ (c • u)) = evalLaurent ζ c * evalLaurent ζ (Φ u)
        rw [← map_mul]
        congr 1; refine rationalLaurentHom_injective ?_
        simp [hΦ, laurent_smul_def, map_smul] }
  let Ψ : LusztigSpecialisation D ζ →ₗ[k] k :=
    TensorProduct.AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton k (lusztigForm D →ₗ[LaurentPolynomial ℚ] k) Φₗ)
  have hΨ : ∀ u, Ψ (ofForm D ζ u) = evalLaurent ζ (Φ u) := fun u => by
    change (TensorProduct.AlgebraTensorModule.lift _) ((1 : k) ⊗ₜ[LaurentPolynomial ℚ] u) = _
    simp [Φₗ]
  intro h0
  rw [← WeylModule.mk_eq_smul] at h0
  have hx : ∀ x ∈ weylIdeal D ζ n, ∀ a, Ψ (a * x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      intro a
      have ha : a ∈ Submodule.span k (Set.range (ofForm D ζ)) := by
        rw [span_range_ofForm]; trivial
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨b, rfl⟩ := ha
        have hz : Φ (b * v) = 0 := rationalLaurentHom_injective (by
          rw [hΦ, map_zero]; exact hker _ (Ideal.mul_mem_left _ _ hv))
        rw [← map_mul, hΨ, hz, map_zero]
      | zero => simp
      | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
      | smul r a _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]
    | zero => simp
    | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have h := hx _ ((Submodule.Quotient.mk_eq_zero _).1 h0) 1
  rw [one_mul, hΨ, show Φ u = c from rationalLaurentHom_injective ((hΦ u).trans hu)] at h
  exact hc h

variable (D ζ n) in
/-- The highest weight vector of a Weyl module is not zero, at every parameter. -/
theorem weylVector_ne_zero : weylVector D ζ n ≠ 0 := by
  simpa [lusztigForm.fMonomial] using smul_weylVector_ne_zero D ζ n
    (negativeHalfCounit.toLinearMap.comp ((LinearMap.applyₗ (1 : NegativeHalf D)).comp
      (VermaModule.action D (fun l => (n l : ℤ))).toLinearMap))
    (exists_laurent_counit n)
    (fun u hu => negativeHalfCounit_eq_zero (action_one_mem_dominantKernel hu))
    (u := 1) (c := 1) (by simp) (by simp)

/-- In finite type a Weyl module has the highest weight `λ`. -/
theorem isGreatestWeight_weylModule (hD : D.IsFiniteType) :
    IsGreatestWeight D ζ (WeylModule D ζ n) fun i => (n i : ℤ) := by
  refine ⟨hD, fun h => weylVector_ne_zero D ζ n ((Submodule.eq_bot_iff _).1 h _
    weylVector_mem_weightSpace), fun μ hμ => ?_⟩
  by_contra hc
  push Not at hc
  refine hμ (disjoint_self.1 ((iSupIndep_weightSpace (V := WeylModule D ζ n) μ).mono_right ?_))
  refine le_trans le_top ?_
  rw [← span_fMonomial_smul_weylVector, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  refine Submodule.mem_iSup_of_mem (fWeight D n w) (Submodule.mem_iSup_of_mem ?_
    (fMonomial_smul_weylVector_mem_weightSpace D ζ n w))
  rintro rfl
  exact hc (fDegree w) (fDegree_nonneg w) (by simp [fWeight])

/-- A relation `u v_λ = c v_λ` at generic parameter holds in the Weyl module at `ζ`. -/
lemma ofForm_smul_weylVector_eq {u : lusztigForm D} {c : LaurentPolynomial ℚ}
    (h : (u : GenericQuantumGroup D) • highestWeightVector D n =
      rationalLaurentHom c • highestWeightVector D n) :
    ofForm D ζ u • weylVector D ζ n = evalLaurent ζ c • weylVector D ζ n := by
  simpa [fMonomial] using ofForm_smul_fMonomial (w := []) (ζ := ζ) (by simpa using h)

/-- The divided powers `E_i^(r)`, `r ≥ 1`, kill the highest weight vector. -/
lemma dividedE_smul_weylVector (i : I) {r : ℕ} (hr : r ≠ 0) :
    ofForm D ζ (lusztigForm.dividedE D i r) • weylVector D ζ n = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [ofForm_smul_weylVector_eq (c := 0) (by
    rw [map_zero, zero_smul]
    show (QuantumGroup.dividedE i (s + 1) : GenericQuantumGroup D) • highestWeightVector D n = 0
    rw [QuantumGroup.dividedE, smul_assoc, pow_succ, mul_smul, E_smul_highestWeightVector,
      smul_zero, smul_zero]), map_zero, zero_smul]

/-- The divided powers `F_i^(r)`, `r > λ_i`, kill the highest weight vector. -/
lemma dividedF_smul_weylVector (i : I) {r : ℕ} (hr : n i < r) :
    ofForm D ζ (lusztigForm.dividedF D i r) • weylVector D ζ n = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hr)
  rw [ofForm_smul_weylVector_eq (c := 0) (by
    rw [map_zero, zero_smul]
    show (QuantumGroup.dividedF i ((n i + 1) + s) : GenericQuantumGroup D) •
      highestWeightVector D n = 0
    rw [QuantumGroup.dividedF, smul_assoc, add_comm, pow_add, mul_smul,
      F_pow_smul_highestWeightVector, smul_zero, smul_zero]), map_zero, zero_smul]

/-- `E_i F_i v_λ = [λ_i] v_λ`. -/
lemma dividedE_dividedF_smul_weylVector (i : I) :
    ofForm D ζ (lusztigForm.dividedE D i 1) • ofForm D ζ (lusztigForm.dividedF D i 1) •
      weylVector D ζ n = qBinom (ζ ^ D.d i) (n i) 1 • weylVector D ζ n := by
  rw [← mul_smul, ← map_mul, ofForm_smul_weylVector_eq
    (c := qBinom (laurentQ ^ D.d i) (n i) 1) (u := lusztigForm.dividedE D i 1 *
        lusztigForm.dividedF D i 1)
    (by
      show (QuantumGroup.dividedE i 1 * QuantumGroup.dividedF i 1 : GenericQuantumGroup D) •
        highestWeightVector D n = _
      rw [map_qBinom, map_pow, map_laurentQ, dividedE_mul_dividedF,
        min_self, Finset.sum_range_succ, Finset.sum_range_one, add_smul]
      simp only [mul_smul, Nat.sub_self, Nat.sub_zero, Nat.cast_one, Nat.cast_zero, mul_zero,
        mul_one, zero_sub]
      simp only [show QuantumGroup.dividedE i 0 = (1 : GenericQuantumGroup D) by
        simp [QuantumGroup.dividedE, qFactorial_zero], show QuantumGroup.dividedF i 0 =
          (1 : GenericQuantumGroup D) by simp [QuantumGroup.dividedF, qFactorial_zero], one_smul]
      rw [QuantumGroup.dividedE, smul_assoc, pow_one, E_smul_highestWeightVector]
      simp only [smul_zero, zero_add]
      rw [kBinom_smul_of_Ki_smul (Ki_smul_highestWeightVector i)]
      norm_num [qChoose_natCast]),
    map_qBinom, map_pow, evalLaurent_map_laurentQ]

/-- For the weight zero the generic module is trivial. -/
lemma smul_highestWeightVector_zero (u : GenericQuantumGroup D) :
    u • highestWeightVector D (0 : I → ℕ) =
      Coalgebra.counit (R := RatFunc ℚ) u • highestWeightVector D (0 : I → ℕ) := by
  induction u using QuantumGroup.induction_generators with
  | algebraMap r => simp [algebraMap_smul]
  | E i => simp
  | F i => simpa using F_pow_smul_highestWeightVector (D := D) (n := (0 : I → ℕ)) i
  | K γ => simp [K_smul_highestWeightVector, VermaModule.weightExp, linearCombination_apply]
  | mul a b ha hb => rw [mul_smul, hb, smul_comm, ha, smul_smul, Bialgebra.counit_mul, mul_comm]
  | add a b ha hb => rw [add_smul, ha, hb, map_add, add_smul]

/-- The Weyl module of weight zero is the trivial module: every element acts by the counit. -/
lemma smul_weylVector_zero (u : LusztigSpecialisation D ζ) :
    u • weylVector D ζ (0 : I → ℕ) =
      Coalgebra.counit (R := k) u • weylVector D ζ (0 : I → ℕ) := by
  have hu : u ∈ Submodule.span k (Set.range (ofForm D ζ)) := by
    rw [span_range_ofForm]; trivial
  induction hu using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl⟩ := ha
    rw [ofForm_smul_weylVector_eq (c := Coalgebra.counit (R := LaurentPolynomial ℚ) u) (by
      rw [rationalLaurentHom_counit]; exact smul_highestWeightVector_zero _), counit_ofForm]
  | zero => simp
  | add a b _ _ ha hb => rw [add_smul, ha, hb, map_add, add_smul]
  | smul c a _ ha => rw [smul_assoc, ha, map_smul, smul_assoc]

/-- The Weyl module of weight zero is spanned by its highest weight vector. -/
lemma exists_smul_weylVector_zero (x : WeylModule D ζ (0 : I → ℕ)) :
    ∃ c : k, c • weylVector D ζ (0 : I → ℕ) = x := by
  obtain ⟨u, rfl⟩ := WeylModule.mk_surjective x
  exact ⟨_, ((WeylModule.mk_eq_smul u).trans (smul_weylVector_zero u)).symm⟩

/-- The Weyl module of weight zero as a vector space: the line through `v_0`. -/
def weylModuleZeroEquiv : WeylModule D ζ (0 : I → ℕ) ≃ₗ[k] k :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (weylVector D ζ (0 : I → ℕ)))
    ⟨smul_left_injective k (weylVector_ne_zero D ζ 0), exists_smul_weylVector_zero⟩).symm

/-- In rank one a product of divided powers of `F` is a multiple of a single divided power. -/
lemma exists_fMonomial_eq_smul [Subsingleton I] (i : I) (w : List (I × ℕ)) :
    ∃ (c : LaurentPolynomial ℚ) (r : ℕ), fMonomial D w = c • lusztigForm.dividedF D i r := by
  induction w with
  | nil => exact ⟨1, 0, Subtype.ext (by
      simp [fMonomial, lusztigForm.dividedF, QuantumGroup.dividedF, qFactorial_zero])⟩
  | cons x w ih =>
    obtain ⟨c, r, hc⟩ := ih
    refine ⟨qBinom (laurentQ ^ D.d i) (x.2 + r) x.2 * c, x.2 + r, Subtype.ext ?_⟩
    rw [fMonomial, List.map_cons, List.prod_cons, ← fMonomial, hc, Subsingleton.elim x.1 i,
      MulMemClass.coe_mul, SetLike.val_smul, SetLike.val_smul, laurent_smul_def,
      laurent_smul_def, map_mul, map_qBinom, map_pow, map_laurentQ, mul_smul_comm,
      mul_comm, mul_smul]
    congr 1
    exact QuantumGroup.dividedF_mul_dividedF i x.2 r

/-- In rank one the Weyl module is spanned by the `F^(r) v_λ`, `r ≤ λ`. -/
lemma span_dividedF_smul_weylVector [Subsingleton I] (i : I) :
    Submodule.span k (Set.range fun r : Fin (n i + 1) =>
      ofForm D ζ (lusztigForm.dividedF D i r) • weylVector D ζ n) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← span_fMonomial_smul_weylVector, Submodule.span_le]
  have hmem : ∀ r, ofForm D ζ (lusztigForm.dividedF D i r) • weylVector D ζ n ∈
      Submodule.span k (Set.range fun r : Fin (n i + 1) =>
        ofForm D ζ (lusztigForm.dividedF D i r) • weylVector D ζ n) := fun r => by
    rcases lt_or_ge r (n i + 1) with h | h
    · exact Submodule.subset_span ⟨⟨r, h⟩, rfl⟩
    · rw [dividedF_smul_weylVector i (Nat.lt_of_succ_le h)]; exact zero_mem _
  rintro _ ⟨w, rfl⟩
  obtain ⟨c, r, hc⟩ := exists_fMonomial_eq_smul i w
  dsimp only
  rw [hc, ofForm_smul, smul_assoc]
  exact Submodule.smul_mem _ _ (hmem r)

end LusztigSpecialisation

namespace lusztigForm

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ} (i : I)

/-- The coefficient of `θ_i` in an element of `f`. -/
def thetaCoefficient : NegativeHalf D →ₗ[RatFunc ℚ] RatFunc ℚ :=
  negativeHalfCounit.toLinearMap.comp (NegativeHalf.skewDerivation i)

open scoped Classical in
lemma thetaCoefficient_theta_mul (l : I) (x : NegativeHalf D) :
    thetaCoefficient i (NegativeHalf.theta l * x) =
      (if l = i then 1 else 0) * negativeHalfCounit x := by
  simp [thetaCoefficient, NegativeHalf.skewDerivation_mul, NegativeHalf.twist_theta,
    negativeHalfCounit]
  split_ifs <;> simp

lemma negativeHalfCounit_theta_pow (l : I) (m : ℕ) :
    negativeHalfCounit (NegativeHalf.theta (D := D) l ^ (m + 1)) = 0 := by
  simp [negativeHalfCounit]

lemma thetaCoefficient_eq_zero (hn : 1 ≤ n i) {x : NegativeHalf D}
    (hx : x ∈ dominantKernel D n) : thetaCoefficient i x = 0 := by
  refine Submodule.iSup_induction (motive := fun y => thetaCoefficient i y = 0) _ hx
    (fun j y hy => ?_) (map_zero _) fun a b ha hb => by rw [map_add, ha, hb, add_zero]
  obtain ⟨z, rfl⟩ := hy
  rw [LinearMap.mulRight_apply]
  induction z using NegativeHalf.induction_left with
  | one =>
    rw [one_mul, pow_succ', thetaCoefficient_theta_mul]
    rcases eq_or_ne j i with rfl | h
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
      rw [hm, add_comm 1 m, negativeHalfCounit_theta_pow, mul_zero]
    · rw [if_neg h, zero_mul]
  | theta l y =>
    rw [mul_assoc, thetaCoefficient_theta_mul, map_mul, negativeHalfCounit_theta_pow, mul_zero,
      mul_zero]
  | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  | smul c a ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]

lemma exists_laurent_thetaCoefficient_fMonomial (w : List (I × ℕ)) :
    ∃ c, rationalLaurentHom c = thetaCoefficient i
      (VermaModule.action D (fun l => (n l : ℤ)) (fMonomial D w : GenericQuantumGroup D) 1) := by
  induction w with
  | nil => exact ⟨0, by simp [fMonomial, thetaCoefficient]⟩
  | cons x w ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨e, he⟩ := exists_laurent_counit_fMonomial (D := D) (n := n) w
    rw [fMonomial, List.map_cons, List.prod_cons, MulMemClass.coe_mul, map_mul,
      Module.End.mul_apply, ← fMonomial]
    obtain ⟨j, r⟩ := x
    rcases r with _ | _ | r
    · exact ⟨c, by simp [dividedF, QuantumGroup.dividedF, qFactorial_zero, hc]⟩
    · classical
      refine ⟨if j = i then e else 0, ?_⟩
      simp [dividedF, QuantumGroup.dividedF, qFactorial, qInt, qNat, VermaModule.action_F,
        VermaModule.opF, thetaCoefficient_theta_mul, apply_ite rationalLaurentHom, he]
    · refine ⟨0, ?_⟩
      simp [dividedF, QuantumGroup.dividedF, map_smul, pow_succ', VermaModule.action_F,
        VermaModule.opF, thetaCoefficient_theta_mul, negativeHalfCounit]

variable (n) in
lemma exists_laurent_thetaCoefficient (hn : 1 ≤ n i) (u : lusztigForm D) :
    ∃ c, rationalLaurentHom c = thetaCoefficient i
      (VermaModule.action D (fun l => (n l : ℤ)) (u : GenericQuantumGroup D) 1) := by
  obtain ⟨g, hg, hug⟩ := exists_sub_mem_highestWeightIdeal n u
  have e := thetaCoefficient_eq_zero i hn (action_one_mem_dominantKernel hug)
  rw [AddSubgroupClass.coe_sub, map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at e
  rw [e]
  clear e hug u
  induction hg using Submodule.span_induction with
  | mem g hg => obtain ⟨w, rfl⟩ := hg; exact exists_laurent_thetaCoefficient_fMonomial i w
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    exact ⟨c + c', by simp [hc, hc']⟩
  | smul r a _ ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨r * c, by
      rw [map_mul, hc, SetLike.val_smul, laurent_smul_def, map_smul, LinearMap.smul_apply,
        map_smul, smul_eq_mul]⟩

end lusztigForm

namespace LusztigSpecialisation

open lusztigForm

variable {I : Type*} (D : CartanDatum I) {k : Type*} [Field k] [CharZero k] (ζ : kˣ) (n : I → ℕ)

/-- `F_i v_λ` is not zero when `λ_i ≥ 1`, at every parameter. -/
theorem dividedF_one_smul_weylVector_ne_zero {i : I} (hn : 1 ≤ n i) :
    ofForm D ζ (lusztigForm.dividedF D i 1) • weylVector D ζ n ≠ 0 := by
  classical
  refine smul_weylVector_ne_zero D ζ n
    ((thetaCoefficient i).comp ((LinearMap.applyₗ (1 : NegativeHalf D)).comp
      (VermaModule.action D (fun l => (n l : ℤ))).toLinearMap))
    (exists_laurent_thetaCoefficient n i hn)
    (fun u hu => thetaCoefficient_eq_zero i hn (action_one_mem_dominantKernel hu)) (c := 1) ?_
    (by simp)
  simp [lusztigForm.dividedF, QuantumGroup.dividedF, qFactorial, qInt, qNat,
    VermaModule.action_F, VermaModule.opF, thetaCoefficient]

end LusztigSpecialisation

end Canon
