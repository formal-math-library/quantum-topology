import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.HalfProducts
import Canon.Other.Proofs.QuantumGroup.Hopf

/-!
# The coproduct of the scaled monomials of the half

In the coproduct with `E ↦ E ⊗ 1 + K ⊗ E` a scaled monomial `(q, q)_n E^(n)` of a longest word is
a combination with coefficients in `ℤ[q, q⁻¹]` of the tensors of two of them, with `K` of the
degree of the second in the first leg. This carries the stability of the dual lattice under the
coproduct of `f` to the quantum group.

## Main definitions

* `Canon.QuantumGroup.comulFlip`: the coproduct with `E ↦ E ⊗ 1 + K ⊗ E`.

## Main statements

* `Canon.QuantumGroup.exists_comulFlip_pbwScaledE`.
-/

noncomputable section

open Finsupp (single)
open scoped TensorProduct

namespace Canon.QuantumGroup

open RootDatum.TriangularModel
open NegativeHalf (pbwHalf halfScale barEmbedding barPos)

variable {I : Type*} {D : CartanDatum I}

variable (D) in
/-- The opposite of the coproduct, with `E i ↦ E i ⊗ 1 + K i ⊗ E i`. -/
def comulFlip : QuantumGroup D.rootLattice qVar →ₐ[RatFunc ℚ]
    QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar :=
  (Algebra.TensorProduct.comm (RatFunc ℚ) (QuantumGroup D.rootLattice qVar)
    (QuantumGroup D.rootLattice qVar)).toAlgHom.comp (comulHom D.rootLattice qVar)

/-- The value of `comulFlip` at `E i`. -/
lemma comulFlip_E (i : I) : comulFlip D (E i) =
    (E i : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ] 1 +
      (K (single i 1) : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ] E i := by
  simp [comulFlip, comulHom_E, Ki_eq, add_comm, show D.rootLattice.root i = single i 1 from rfl]

/-- The tensors `K i ⊗ E i` satisfy the quantum Serre relations. -/
lemma quantumSerre_K_tmul_E {i j : I} (h : i ≠ j) :
    D.quantumSerre qVar (fun l => (K (single l 1) : QuantumGroup D.rootLattice qVar)
      ⊗ₜ[RatFunc ℚ] (E l : QuantumGroup D.rootLattice qVar)) i j = 0 := by
  have hcomm : ∀ γ δ : I →₀ ℤ, Commute (K γ : QuantumGroup D.rootLattice qVar) (K δ) :=
    fun γ δ => by rw [Commute, SemiconjBy, K_mul_K, K_mul_K, add_comm]
  obtain ⟨r, hr⟩ : ∃ r, (1 - D.a i j).toNat = r := ⟨_, rfl⟩
  have key : ∀ s ∈ Finset.range (r + 1),
      (K (single i 1) : QuantumGroup D.rootLattice qVar) ^ (r - s) * K (single j 1) *
        K (single i 1) ^ s = K (single i 1) ^ r * K (single j 1) := fun s hs => by
    rw [mul_assoc, ← ((hcomm _ _).pow_left s).eq, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))]
  have e := quantumSerre_E (R := D.rootLattice) (q := qVar) h
  simp only [CartanDatum.quantumSerre, hr] at e ⊢
  calc _ = ((K (single i 1) : QuantumGroup D.rootLattice qVar) ^ r * K (single j 1)) ⊗ₜ[RatFunc ℚ]
      ∑ s ∈ Finset.range (r + 1),
        ((-1 : RatFunc ℚ) ^ s * qBinom (qVar ^ D.d i) r s) •
          ((E i : QuantumGroup D.rootLattice qVar) ^ (r - s) * E j * E i ^ s) := by
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
          TensorProduct.tmul_smul, key s hs]
    _ = 0 := by rw [e, TensorProduct.tmul_zero]

variable (D) in
/-- The half in the second leg, with the `K` of the degree in the first. -/
def cartanLeg : Pos D qVar →ₐ[RatFunc ℚ]
    QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar :=
  Pos.lift (fun l => (K (single l 1) : QuantumGroup D.rootLattice qVar) ⊗ₜ E l)
    fun _ _ h => quantumSerre_K_tmul_E h

@[simp] lemma cartanLeg_theta (i : I) :
    cartanLeg D (theta D qVar i) =
      (K (single i 1) : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ] E i :=
  Pos.lift_theta _ _ i

/-- `cartanLeg` on a homogeneous element. -/
lemma cartanLeg_of_mem {ν : I →₀ ℤ} {y : Pos D qVar} (hy : y ∈ Pos.degreePart D qVar ν) :
    cartanLeg D y = (K ν : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ] posHom D qVar y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl, rfl⟩ := hy
    induction a with
    | nil => simp [Algebra.TensorProduct.one_def]
    | cons i a ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, cartanLeg_theta, ih, posHom_theta,
        Algebra.TensorProduct.tmul_mul_tmul, K_mul_K, Pos.wordDegree_cons]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb, TensorProduct.tmul_add]
  | smul c a _ ha => simp [ha, TensorProduct.tmul_smul]

variable (D) in
/-- The tensor square of `f` in that of the quantum group: `a ⊗ b` goes to `a K ⊗ b` with `K` of
the degree of `b`. -/
def halfTensor : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D →+
    QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
      (fun b => (barEmbedding D a ⊗ₜ[RatFunc ℚ] (1 : QuantumGroup D.rootLattice qVar)) *
        cartanLeg D (barPos D b))
      fun b b' => by rw [map_add, map_add, mul_add])
      fun a a' => by
        ext b
        simp [TensorProduct.add_tmul, add_mul])
    fun c a b => by
      simp only [AddMonoidHom.mk'_apply, NegativeHalf.barEmbedding_smul, NegativeHalf.barPos_smul,
        map_smul, mul_smul_comm, ← TensorProduct.smul_tmul', smul_mul_assoc]

/-- The value of `halfTensor` on a pure tensor. -/
lemma halfTensor_tmul (a b : NegativeHalf D) :
    halfTensor D (a ⊗ₜ b) = (barEmbedding D a ⊗ₜ[RatFunc ℚ] (1 : QuantumGroup D.rootLattice qVar)) *
      cartanLeg D (barPos D b) := rfl

/-- `halfTensor` is semilinear. -/
lemma halfTensor_smul (c : RatFunc ℚ)
    (t : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D) :
    halfTensor D (c • t) = barQ c • halfTensor D t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.smul_tmul', halfTensor_tmul, halfTensor_tmul,
      NegativeHalf.barEmbedding_smul, ← TensorProduct.smul_tmul', smul_mul_assoc]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, smul_add]

/-- The coproduct of the quantum group on the half is that of `f`. -/
theorem comulFlip_barEmbedding (y : NegativeHalf D) :
    comulFlip D (barEmbedding D y) = halfTensor D (NegativeHalf.coproduct D y) := by
  have key : ∀ y (u : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D),
      comulFlip D (barEmbedding D y) * halfTensor D u =
        halfTensor D (NegativeHalf.coproductAction D y u) := fun y => by
    induction y using NegativeHalf.induction with
    | algebraMap c =>
      intro u
      rw [NegativeHalf.barEmbedding_algebraMap, AlgHom.commutes, ← Algebra.smul_def,
        AlgHom.commutes, Module.algebraMap_end_apply, halfTensor_smul]
    | mul a b ha hb =>
      intro u
      rw [map_mul, map_mul, map_mul, mul_assoc, hb, ha, Module.End.mul_apply]
    | add a b ha hb =>
      intro u
      rw [map_add, map_add, map_add, add_mul, ha, hb, LinearMap.add_apply, map_add]
    | theta i =>
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => rw [map_add, mul_add, hs, ht, map_add, map_add]
      | tmul a b =>
        have hK : (K (single i 1) : QuantumGroup D.rootLattice qVar) * barEmbedding D a =
            barEmbedding D (NegativeHalf.twist i a) * K (single i 1) := by
          rw [NegativeHalf.barEmbedding_eq_posHom, K_mul_posHom,
            NegativeHalf.barEmbedding_eq_posHom, NegativeHalf.barPos_twist]
        rw [NegativeHalf.barEmbedding_theta, comulFlip_E,
          NegativeHalf.coproductAction_theta, LinearMap.add_apply,
          NegativeHalf.leftFactor_tmul, NegativeHalf.rightGenerator_tmul, map_add,
          halfTensor_tmul, halfTensor_tmul, halfTensor_tmul, add_mul, map_mul, map_mul,
          NegativeHalf.barEmbedding_theta, map_mul, NegativeHalf.barPos_theta, cartanLeg_theta,
          ← mul_assoc, ← mul_assoc, ← mul_assoc]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hK]
  have h := key y (1 ⊗ₜ 1)
  rwa [← NegativeHalf.coproduct_apply, halfTensor_tmul, map_one, map_one, map_one,
    ← Algebra.TensorProduct.one_def, one_mul, mul_one] at h

variable {w : List I}

/-- A scaled monomial is a combination over `ℤ[q, q⁻¹]` of the tensors of two scaled monomials
with `K` of the degree of the second in the first leg. -/
theorem exists_comulFlip_pbwScaledE (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (n : Fin w.length → ℕ) :
    ∃ c : (Fin w.length → ℕ) × (Fin w.length → ℕ) →₀ RatFunc ℚ,
      (∀ p, c p ∈ integralLaurent) ∧ comulFlip D (pbwScaledE D n) = c.sum fun p r =>
        r • ((pbwScaledE D p.1 * K (∑ l, p.2 l • D.wordRoot w l)) ⊗ₜ[RatFunc ℚ]
          pbwScaledE D p.2) := by
  classical
  choose u hu hub using NegativeHalf.exists_barQ_halfScale (D := D) (w := w)
  have hbar : ∀ m, barEmbedding D (halfScale D m • pbwHalf D w m) =
      (u m : RatFunc ℚ) • pbwScaledE D m := fun m => by
    rw [NegativeHalf.laurent_smul_def, NegativeHalf.barEmbedding_smul,
      NegativeHalf.barEmbedding_pbwHalf hD hw.1, hub, mul_smul, pbwScaledE]
  obtain ⟨c, hc, he⟩ := NegativeHalf.coproduct_mem_span_dualForm hD hw
    (NegativeHalf.halfScale_smul_pbwHalf_mem_dualForm hD hw n)
  refine ⟨Finsupp.onFinset c.support
      (fun p => (((u n)⁻¹ * (u p.1 * u p.2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * barQ (c p))
      fun p hp => Finsupp.mem_support_iff.2 fun h => hp (by simp [h]),
    fun p => mul_mem (coe_mem_integralLaurent (mul_mem (inv_mem (hu n)) (mul_mem (hu _) (hu _))))
      (NegativeHalf.barQ_mem_integralLaurent (hc p)), ?_⟩
  have hterm : ∀ p : (Fin w.length → ℕ) × (Fin w.length → ℕ),
      halfTensor D ((halfScale D p.1 • pbwHalf D w p.1) ⊗ₜ[RatFunc ℚ]
        (halfScale D p.2 • pbwHalf D w p.2)) = ((u p.1 * u p.2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          ((pbwScaledE D p.1 * K (∑ l, p.2 l • D.wordRoot w l)) ⊗ₜ[RatFunc ℚ]
            pbwScaledE D p.2) := fun p => by
    have hdeg : barPos D (halfScale D p.2 • pbwHalf D w p.2) ∈
        Pos.degreePart D qVar (∑ l, p.2 l • D.wordRoot w l) := by
      rw [NegativeHalf.laurent_smul_def, NegativeHalf.barPos_smul]
      exact Submodule.smul_mem _ _ (NegativeHalf.barPos_pbwHalf_mem_degreePart hD hw.1 _)
    rw [halfTensor_tmul, cartanLeg_of_mem hdeg, ← NegativeHalf.barEmbedding_eq_posHom, hbar, hbar,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_mul_assoc, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, Units.val_mul]
    simp only [← TensorProduct.smul_tmul', smul_smul, mul_comm (u p.1 : RatFunc ℚ)]
  have e := comulFlip_barEmbedding (halfScale D n • pbwHalf D w n)
  rw [hbar, map_smul, he, Finsupp.sum, map_sum] at e
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp),
    ← inv_smul_smul (u n) (comulFlip D (pbwScaledE D n)), Units.smul_def (u n), e,
    Units.smul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [halfTensor_smul, hterm, smul_smul, smul_smul, Finsupp.onFinset_apply]
  congr 1
  simp only [Units.val_mul]
  ring

end Canon.QuantumGroup

end
