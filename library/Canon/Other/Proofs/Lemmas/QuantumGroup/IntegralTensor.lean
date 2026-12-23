import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Polarisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralFormWords
import Canon.Other.Proofs.QuantumGroup.HighestWeightTensor

/-!
# The integral form of a tensor product of highest weight modules

The integral forms are stable under the generators `F i` and `K_i⁻¹`, so they contain every
standard vector; the coefficient of the highest weight vector of an integral vector is a Laurent
polynomial.
-/

noncomputable section

open TensorProduct

namespace Canon

universe u

variable {I : Type u} {D : CartanDatum I}

namespace NegativeHalf

/-- The integral form is stable under powers of `q`. -/
lemma qVar_zpow_smul_mem_integralForm (z : ℤ) {x : NegativeHalf D} (hx : x ∈ integralForm D) :
    ((qVar ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x ∈ integralForm D := by
  rw [← integralLaurentHom_T, ← laurent_smul_def]
  exact Subalgebra.smul_mem _ hx _

/-- The inverse twist preserves the integral form. -/
lemma twistInv_mem_integralForm (i : I) {x : NegativeHalf D} (hx : x ∈ integralForm D) :
    VermaModule.twistInv D i x ∈ integralForm D := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨⟨l, m⟩, rfl⟩ := hy
    show VermaModule.twistInv D i (dividedPower l m) ∈ _
    rw [dividedPower, map_smul, map_pow, VermaModule.twistInv_theta, smul_pow, smul_comm,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    exact qVar_zpow_smul_mem_integralForm _ (dividedPower_mem_integralForm l m)
  | algebraMap p =>
    rw [algebraMap_laurent, AlgHom.commutes, ← algebraMap_laurent]
    exact Subalgebra.algebraMap_mem _ p
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

end NegativeHalf

namespace QuantumGroup

variable {n : I → ℕ}

/-- Membership of the integral highest weight module. -/
lemma mem_integralHighestWeight {y : HighestWeightModule D n} :
    y ∈ integralHighestWeight D n ↔
      ∃ x ∈ NegativeHalf.integralForm D, projHighestWeight D n x = y := Iff.rfl

/-- The highest weight vector is integral. -/
lemma highestWeightVector_mem_integralHighestWeight :
    highestWeightVector D n ∈ integralHighestWeight D n :=
  mem_integralHighestWeight.2 ⟨1, one_mem _, projHighestWeight_one⟩

/-- Lowering generators preserve the integral module. -/
lemma F_smul_mem_integralHighestWeight (i : I) {y : HighestWeightModule D n}
    (hy : y ∈ integralHighestWeight D n) :
    (F i : QuantumGroup D.rootLattice qVar) • y ∈ integralHighestWeight D n := by
  obtain ⟨x, hx, rfl⟩ := mem_integralHighestWeight.1 hy
  refine mem_integralHighestWeight.2
    ⟨NegativeHalf.theta i * x, mul_mem ?_ hx, projHighestWeight_theta_mul i x⟩
  rw [← NegativeHalf.dividedPower_one i]
  exact NegativeHalf.dividedPower_mem_integralForm i 1

/-- `K_i⁻¹` preserves the integral module. -/
lemma K_neg_root_smul_mem_integralHighestWeight (i : I) {y : HighestWeightModule D n}
    (hy : y ∈ integralHighestWeight D n) :
    (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) • y ∈
      integralHighestWeight D n := by
  obtain ⟨x, hx, rfl⟩ := mem_integralHighestWeight.1 hy
  refine mem_integralHighestWeight.2 ⟨_, ?_, projHighestWeight_opK (-D.rootLattice.root i) x⟩
  rw [(VermaModule.opK_root_eq i x).2, ← zpow_natCast qVar, ← zpow_mul]
  exact NegativeHalf.qVar_zpow_smul_mem_integralForm _ (NegativeHalf.twistInv_mem_integralForm i hx)

/-- The coefficient of `v_λ` in an integral vector is a Laurent polynomial. -/
lemma polarisation_mem_integralLaurent {y : HighestWeightModule D n}
    (hy : y ∈ integralHighestWeight D n) :
    polarisation D n (highestWeightVector D n) y ∈ integralLaurent := by
  obtain ⟨x, hx, rfl⟩ := mem_integralHighestWeight.1 hy
  clear hy
  rw [← projHighestWeight_one, polarisation_proj, polarisationPullback_one_left]
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨l, m⟩, rfl⟩ := hz
    show negativeHalfCounit (NegativeHalf.dividedPower l m) ∈ integralLaurent
    cases m with
    | zero => simp [NegativeHalf.dividedPower, qFactorial_zero, one_mem]
    | succ m => simp [NegativeHalf.dividedPower, negativeHalfCounit, zero_mem]
  | algebraMap p =>
    rw [NegativeHalf.algebraMap_laurent, AlgHom.commutes]
    exact ⟨p, rfl⟩
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

namespace HighestWeightTensor

/-- A tensor of integral vectors is integral. -/
lemma snoc_mem_integralForm {m : ℕ} {n : Fin (m + 1) → I → ℕ}
    {x : HighestWeightTensor D (Fin.init n)} {y : HighestWeightModule D (n (Fin.last m))}
    (hx : x ∈ integralForm D (Fin.init n)) (hy : y ∈ integralHighestWeight D (n (Fin.last m))) :
    snoc D n (x ⊗ₜ y) ∈ integralForm D n :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- The integral form is stable under each `F i`. -/
theorem F_smul_mem_integralForm (i : I) : ∀ {ℓ : ℕ} {n : Fin ℓ → I → ℕ}
    {z : HighestWeightTensor D n}, z ∈ integralForm D n →
      (F i : QuantumGroup D.rootLattice qVar) • z ∈ integralForm D n
  | 0, n, z, hz => by
    obtain ⟨c, rfl⟩ := (empty D n).surjective z
    rw [smul_empty, counitHom_F, zero_mul, map_zero]
    exact zero_mem _
  | m + 1, n, z, hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      rw [F_smul_snoc]
      exact add_mem
        (snoc_mem_integralForm (F_smul_mem_integralForm i hx)
          (K_neg_root_smul_mem_integralHighestWeight i hy))
        (snoc_mem_integralForm hx (F_smul_mem_integralHighestWeight i hy))
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul c a _ ha =>
      rw [laurent_smul_def, smul_comm, ← laurent_smul_def]
      exact Submodule.smul_mem _ c ha

/-- Standard vectors of downward strands read from the right are integral. -/
lemma standardVectorFromRight_mem_integralForm : ∀ (w : List (Option I)) {ℓ : ℕ}
    (n : Fin ℓ → I → ℕ),
    standardVectorFromRight D n (w.map (Option.map SignedIndex.neg)) ∈ integralForm D n
  | [], 0, n => by
    rw [List.map_nil, standardVectorFromRight]; exact Submodule.subset_span rfl
  | [], m + 1, n => by rw [List.map_nil, standardVectorFromRight]; exact zero_mem _
  | none :: w, 0, n => by
    rw [List.map_cons, Option.map_none, standardVectorFromRight]; exact zero_mem _
  | none :: w, m + 1, n => by
    rw [List.map_cons, Option.map_none, standardVectorFromRight]
    exact snoc_mem_integralForm (standardVectorFromRight_mem_integralForm w _)
      highestWeightVector_mem_integralHighestWeight
  | some i :: w, ℓ, n => by
    rw [List.map_cons, Option.map_some, standardVectorFromRight]
    exact F_smul_mem_integralForm i (standardVectorFromRight_mem_integralForm w n)

/-- Standard vectors lie in the integral form. -/
theorem standardVector_mem_integralForm {ℓ : ℕ} (n : Fin ℓ → I → ℕ) (w : List (Option I)) :
    standardVector D n w ∈ integralForm D n := by
  rw [standardVector, doubleStandardVector, ← List.map_reverse]
  exact standardVectorFromRight_mem_integralForm _ n

end HighestWeightTensor

end QuantumGroup

end Canon

end
