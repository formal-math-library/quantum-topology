import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Integral
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.DividedPower
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Words in divided powers

Products of divided powers span `_A f`. The weight spaces of `f` are independent, as the Serre
relations are homogeneous, and the twisted product of homogeneous elements is the product with a
power of `q`.

## Main statements

* `Canon.NegativeHalf.span_dividedWord`: products of divided powers span `_A f`.
* `Canon.NegativeHalf.iSupIndep_weightSpace`: the weight spaces are independent.
* `Canon.NegativeHalf.twistedMul_tmul_of_mem`: the twisted product of homogeneous tensors.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I}

/-- The product of a list of divided powers. -/
def dividedWord (D : CartanDatum I) (w : List (I × ℕ)) : NegativeHalf D :=
  (w.map fun p => dividedPower p.1 p.2).prod

@[simp] lemma dividedWord_nil : dividedWord D [] = 1 := rfl

@[simp] lemma dividedWord_cons (p : I × ℕ) (w : List (I × ℕ)) :
    dividedWord D (p :: w) = dividedPower p.1 p.2 * dividedWord D w := by
  simp [dividedWord]

@[simp] lemma dividedWord_append (v w : List (I × ℕ)) :
    dividedWord D (v ++ w) = dividedWord D v * dividedWord D w := by
  simp [dividedWord]

lemma dividedWord_mem (w : List (I × ℕ)) : dividedWord D w ∈ integralForm D := by
  induction w with
  | nil => exact one_mem _
  | cons p w ih =>
    rw [dividedWord_cons]
    exact mul_mem (dividedPower_mem_integralForm p.1 p.2) ih

/-- `_A f` is spanned by the products of divided powers. -/
lemma span_dividedWord :
    Submodule.span (LaurentPolynomial ℤ) (Set.range (dividedWord D)) =
      Subalgebra.toSubmodule (integralForm D) := by
  rw [integralForm, Algebra.adjoin_eq_span]
  refine congrArg _ (Set.ext fun x => ⟨?_, fun hx => ?_⟩)
  · rintro ⟨w, rfl⟩
    refine list_prod_mem fun y hy => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
    exact Submonoid.subset_closure ⟨p, rfl⟩
  · induction hx using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact ⟨[p], by simp⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨v, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      exact ⟨v ++ w, dividedWord_append v w⟩

lemma theta_pow_eq (i : I) (n : ℕ) :
    theta (D := D) i ^ n = qFactorial (qVar ^ D.d i) n • dividedPower i n := by
  rw [dividedPower, smul_smul, mul_inv_cancel₀ (qFactorial_qVar_pow_ne_zero i n), one_smul]

lemma dividedPower_one (i : I) : dividedPower (D := D) i 1 = theta i := by
  simp [dividedPower, qFactorial_succ, qFactorial_zero, qNat]

lemma dividedPower_mem_weightSpace (i : I) (n : ℕ) :
    dividedPower (D := D) i n ∈ weightSpace (Finsupp.single i n) := by
  refine Submodule.smul_mem _ _ ?_
  induction n with
  | zero => simpa using one_mem_weightSpace
  | succ n ih =>
    rw [pow_succ, Finsupp.single_add]
    exact mul_mem_weightSpace ih (theta_mem_weightSpace i)

lemma dividedWord_mem_weightSpace (w : List (I × ℕ)) :
    dividedWord D w ∈ weightSpace (w.map fun p => Finsupp.single p.1 p.2).sum := by
  induction w with
  | nil => simpa using one_mem_weightSpace
  | cons p w ih =>
    rw [dividedWord_cons, List.map_cons, List.sum_cons]
    exact mul_mem_weightSpace (dividedPower_mem_weightSpace p.1 p.2) ih

section grading

open AddMonoidAlgebra (single)

lemma prod_map_single_theta (w : List I) :
    (w.map fun l => single (Finsupp.single l 1) (theta (D := D) l)).prod =
      single (wordWeight w) (w.map theta).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
      AddMonoidAlgebra.single_mul_single, wordWeight_cons]

/-- The Serre element of the generators placed in their weights vanishes. -/
lemma quantumSerre_single_theta {i j : I} (h : i ≠ j) :
    D.quantumSerre qVar (fun l => single (Finsupp.single l 1) (theta (D := D) l)) i j = 0 := by
  set r := (1 - D.a i j).toNat with hr
  have hs : ∀ s ∈ Finset.range (r + 1), (single (Finsupp.single i 1) (theta (D := D) i) ^ (r - s) *
      single (Finsupp.single j 1) (theta j) * single (Finsupp.single i 1) (theta i) ^ s :
        AddMonoidAlgebra (NegativeHalf D) (I →₀ ℕ)) =
      single (Finsupp.single i r + Finsupp.single j 1)
        (theta i ^ (r - s) * theta j * theta i ^ s) := fun s hs => by
    rw [Finset.mem_range] at hs
    rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    congr 1
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      add_right_comm, ← Finsupp.single_add, Nat.sub_add_cancel (by omega)]
  simp only [CartanDatum.quantumSerre, ← hr]
  rw [Finset.sum_congr rfl fun s hs' => by rw [hs s hs', AddMonoidAlgebra.smul_single]]
  have h0 := quantumSerre_theta (D := D) h
  simp only [CartanDatum.quantumSerre, ← hr] at h0
  exact (map_sum (AddMonoidAlgebra.singleAddHom _) _ _).symm.trans (by rw [h0, map_zero])

variable (D) in
/-- The coaction of the weights: a product of generators goes to itself placed in its weight. -/
def gradeHom : NegativeHalf D →ₐ[RatFunc ℚ] AddMonoidAlgebra (NegativeHalf D) (I →₀ ℕ) :=
  lift _ fun _ _ h => quantumSerre_single_theta h

lemma gradeHom_of_mem {ν : I →₀ ℕ} {x : NegativeHalf D} (hx : x ∈ weightSpace ν) :
    gradeHom D x = single ν x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    rw [map_list_prod, List.map_map, ← prod_map_single_theta]
    exact congrArg _ (List.map_congr_left fun l _ => lift_theta _ _ l)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, AddMonoidAlgebra.single_add]
  | smul c a _ ha => rw [map_smul, ha, AddMonoidAlgebra.smul_single]

/-- The weight spaces of `f` are independent. -/
theorem iSupIndep_weightSpace : iSupIndep (weightSpace (D := D)) := by
  classical
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv hsum ν hν => ?_
  have h := congrArg (gradeHom D) hsum
  rw [map_sum, map_zero, Finset.sum_congr rfl fun μ hμ => gradeHom_of_mem (hv μ hμ)] at h
  have := congrArg (fun z : AddMonoidAlgebra (NegativeHalf D) (I →₀ ℕ) => z.coeff ν) h
  simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, hν] using this

end grading

section twisted

/-- The form of two weights. -/
abbrev weightPairing (D : CartanDatum I) (μ ν : I →₀ ℕ) : ℤ :=
  D.form (μ.mapRange Nat.cast Nat.cast_zero) (ν.mapRange Nat.cast Nat.cast_zero)

lemma weightPairing_zero_left (ν : I →₀ ℕ) : weightPairing D 0 ν = 0 := by simp [weightPairing]

lemma weightPairing_add_left (μ μ' ν : I →₀ ℕ) :
    weightPairing D (μ + μ') ν = weightPairing D μ ν + weightPairing D μ' ν := by
  simp [weightPairing, Finsupp.mapRange_add (Nat.cast_add (R := ℤ))]

lemma weightPairing_add_right (μ ν ν' : I →₀ ℕ) :
    weightPairing D μ (ν + ν') = weightPairing D μ ν + weightPairing D μ ν' := by
  simp [weightPairing, Finsupp.mapRange_add (Nat.cast_add (R := ℤ))]

lemma twist_of_mem (i : I) {ν : I →₀ ℕ} {c : NegativeHalf D} (hc : c ∈ weightSpace ν) :
    twist i c = ((qVar ^ (-weightPairing D (Finsupp.single i 1) ν) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      c := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp [weightPairing]
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, twist_theta, ih, smul_mul_smul_comm,
        wordWeight_cons, weightPairing_add_right, neg_add, zpow_add, Units.val_mul,
        show weightPairing D (Finsupp.single i 1) (Finsupp.single l 1) = D.dot i l by
          simp [weightPairing]]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul r a _ ha => rw [map_smul, ha, smul_comm]

lemma rightFactor_tmul_of_mem {μ ν : I →₀ ℕ} {b c : NegativeHalf D} (hb : b ∈ weightSpace μ)
    (hc : c ∈ weightSpace ν) (d : NegativeHalf D) :
    rightFactor D b (c ⊗ₜ d) =
      ((qVar ^ (-weightPairing D μ ν) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • c ⊗ₜ (b * d) := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp [weightPairing_zero_left]
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, map_smul,
        rightFactor_theta, rightGenerator_tmul, twist_of_mem l hc, ← TensorProduct.smul_tmul',
        smul_smul, ← Units.val_mul, ← zpow_add, wordWeight_cons, weightPairing_add_left, mul_assoc,
        TensorProduct.smul_tmul']
      congr 3
      ring_nf
  | zero => simp
  | add a a' _ _ ha ha' =>
    rw [map_add, LinearMap.add_apply, ha, ha', add_mul, TensorProduct.tmul_add, smul_add]
  | smul r a _ ha =>
    rw [map_smul, LinearMap.smul_apply, ha, smul_mul_assoc, TensorProduct.tmul_smul, smul_comm]

/-- The twisted product of homogeneous tensors. -/
lemma twistedMul_tmul_of_mem {μ ν : I →₀ ℕ} {b c : NegativeHalf D} (hb : b ∈ weightSpace μ)
    (hc : c ∈ weightSpace ν) (a d : NegativeHalf D) :
    twistedMul D (a ⊗ₜ b) (c ⊗ₜ d) =
      ((qVar ^ (-weightPairing D μ ν) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (a * c) ⊗ₜ (b * d) := by
  rw [twistedMul_tmul_left, Module.End.mul_apply, rightFactor_tmul_of_mem hb hc, map_smul,
    leftFactor_tmul]

end twisted

end Canon.NegativeHalf

end
