/-
The pivotal structure of the weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.TensorCat.PivotalStructure
import Canon.Hopf.FDRep.Pivotal
import Canon.QuantumGroup.UnrolledTensor
import Canon.Lemmas.QuantumGroup.UnrolledDuality

/-!
# The pivotal structure of the weight modules of `U_q^H sl(2)`

Let `r` be a positive integer and `q = exp (π i / r)`.  In the unrolled quantum group `U_q^H sl(2)`
the element `K` is group-like and conjugation by it is the square of the antipode, and the powers
of `K ^ r` are group-like and central, because `q ^ (2 r) = 1`.  So `K ^ (1 - r)` is a pivotal
element.  On a weight module `V` its action, followed by the canonical map to the double dual, is
an isomorphism `V ≅ V**`, and these isomorphisms are a pivotal structure on the category of
weight modules: the one that belongs to its ribbon structure.

## Main definitions

* `Published3.UnrolledSl2.pivotalElement r`: the element `K ^ (1 - r)`.
* `Published3.UnrolledSl2.pivotalIso V`: the isomorphism `V ≅ V**`, `v ↦ (φ ↦ φ (K ^ (1 - r) v))`.
* `Published3.UnrolledSl2.pivotalStructure r`: the pivotal structure formed by these isomorphisms.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2

namespace Published3

namespace UnrolledSl2

section Algebra

variable {k : Type*} [Field k] {q : kˣ}

/-- An element that commutes with the five generators commutes with every element. -/
theorem commute_of_generators {z : UnrolledSl2 k q} (hE : Commute z E) (hF : Commute z F)
    (hK : Commute z K) (hKinv : Commute z Kinv) (hH : Commute z H) (x : UnrolledSl2 k q) :
    Commute z x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes c z).symm
  | grade1 i => fin_cases i <;> assumption
  | mul a b ha hb =>
    rw [map_mul]
    exact ha.mul_right hb
  | add a b ha hb =>
    rw [map_add]
    exact ha.add_right hb

/-- The square of the antipode is conjugation by the group-like element `K`. -/
theorem isPivotalElem_K : Hopf.IsPivotalElem k (K : UnrolledSl2 k q) where
  isGroupLikeElem := isGroupLikeElem_K
  antipode_antipode x := by
    rw [antipode_K]
    obtain ⟨x, rfl⟩ := mk_surjective x
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
        HopfAlgebra.antipode_one, HopfAlgebra.antipode_one, mul_smul_comm, mul_one,
        smul_mul_assoc, K_mul_Kinv]
    | grade1 i =>
      fin_cases i
      · change HopfAlgebra.antipode k (HopfAlgebra.antipode k E) = K * E * Kinv
        rw [antipode_E, map_neg, antipode_mul, antipode_E, antipode_Kinv, mul_neg, neg_neg,
          mul_assoc]
      · change HopfAlgebra.antipode k (HopfAlgebra.antipode k F) = K * F * Kinv
        rw [antipode_F, map_neg, antipode_mul, antipode_F, antipode_K, neg_mul, neg_neg]
      · change HopfAlgebra.antipode k (HopfAlgebra.antipode k K) = K * K * Kinv
        rw [antipode_K, antipode_Kinv, mul_assoc, K_mul_Kinv, mul_one]
      · change HopfAlgebra.antipode k (HopfAlgebra.antipode k Kinv) = K * Kinv * Kinv
        rw [antipode_Kinv, antipode_K, K_mul_Kinv, one_mul]
      · change HopfAlgebra.antipode k (HopfAlgebra.antipode k H) = K * H * Kinv
        rw [antipode_H, map_neg, antipode_H, neg_neg, ← H_mul_K, mul_assoc, K_mul_Kinv, mul_one]
    | mul a b ha hb =>
      rw [map_mul, antipode_mul, antipode_mul, ha, hb]
      simp only [mul_assoc, Kinv_mul_K_mul]
    | add a b ha hb => simp only [map_add, ha, hb, mul_add, add_mul]

/-- `E K⁻ⁿ = q ^ (2 n) K⁻ⁿ E`. -/
theorem E_mul_pow_Kinv (n : ℕ) :
    (E * Kinv ^ n : UnrolledSl2 k q) = ((q : k) ^ 2) ^ n • (Kinv ^ n * E) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, E_mul_Kinv, mul_smul_comm,
      smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]

/-- `F K⁻ⁿ = q ^ (-2 n) K⁻ⁿ F`. -/
theorem F_mul_pow_Kinv (n : ℕ) :
    (F * Kinv ^ n : UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) ^ n • (Kinv ^ n * F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, F_mul_Kinv, mul_smul_comm,
      smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]

end Algebra

/-- At `q = exp (π i / r)` the element `K ^ (-r)` is central, as `q ^ (2 r) = 1`. -/
theorem commute_Kinv_pow {r : ℕ} (hr : r ≠ 0) (x : UnrolledSl2 ℂ (rootQ r)) :
    Commute (Kinv ^ r) x := by
  have hq : ((rootQ r : ℂ) ^ 2) ^ r = 1 := by
    rw [← pow_mul, val_rootQ_pow, WeightModuleB.qPow_eq_one_iff hr]
    exact ⟨1, by push_cast; ring⟩
  refine commute_of_generators ?_ ?_ ?_ ?_ ?_ x
  · have h := E_mul_pow_Kinv (q := rootQ r) r
    rw [hq, one_smul] at h
    exact h.symm
  · have h := F_mul_pow_Kinv (q := rootQ r) r
    rw [inv_pow, inv_pow, hq, inv_one, one_smul] at h
    exact h.symm
  · exact Commute.pow_left (Kinv_mul_K.trans K_mul_Kinv.symm) r
  · exact Commute.pow_left rfl r
  · exact Commute.pow_left H_mul_Kinv.symm r

/-- The element `K ^ (1 - r) = (K⁻¹) ^ (r - 1)` of the unrolled quantum group of `sl(2)` at
`q = exp (π i / r)`, for `r ≥ 1`. -/
noncomputable def pivotalElement (r : ℕ) : UnrolledSl2 ℂ (rootQ r) :=
  Kinv ^ (r - 1)

/-- The element `K ^ (1 - r)` is a pivotal element: it is group-like and conjugation by it is the
square of the antipode. -/
theorem isPivotalElem_pivotalElement (r : ℕ) [NeZero r] :
    Hopf.IsPivotalElem ℂ (pivotalElement r) := by
  have h : pivotalElement r = K * Kinv ^ r := by
    rw [← Nat.succ_pred_eq_of_ne_zero (NeZero.ne r), pow_succ', ← mul_assoc, K_mul_Kinv, one_mul]
    rfl
  rw [h]
  exact isPivotalElem_K.mul_of_central isGroupLikeElem_Kinv.pow (commute_Kinv_pow (NeZero.ne r))

variable {r : ℕ} [NeZero r]

/-- The isomorphism from a weight module `V` to its double dual `V**` that the pivotal element
`K ^ (1 - r)` determines: it sends `v` to the functional `φ ↦ φ (K ^ (1 - r) v)` on `V*`. -/
noncomputable def pivotalIso (V : WeightModuleB r) :
    V ≅ ((Vᘁ : WeightModuleB r)ᘁ : WeightModuleB r) :=
  (isWeightModule r).isoMk
    (Hopf.FDRep.pivotalIso (g := pivotalElement r) (isPivotalElem_pivotalElement r) V.obj)

/-- The value of the isomorphism `V ≅ V**`. -/
theorem pivotalIso_hom_apply (V : WeightModuleB r) (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V) :
    (show Module.Dual ℂ (Module.Dual ℂ V.obj.V) from (pivotalIso V).hom.hom.1 v) φ =
      φ (V.obj.ρ (pivotalElement r) v) :=
  rfl

/-- The isomorphisms `V ≅ V**` are natural. -/
theorem pivotalIso_hom_naturality {V W : WeightModuleB r} (f : V ⟶ W) :
    f ≫ (pivotalIso W).hom = (pivotalIso V).hom ≫ rightAdjointMate (rightAdjointMate f) := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine LinearMap.ext fun v => LinearMap.ext fun (φ : Module.Dual ℂ W.obj.V) => ?_
  have h₁ := WeightModuleB.rightAdjointMate_hom_val_apply (rightAdjointMate f)
    ((pivotalIso V).hom.hom.1 v) φ
  have h₂ := WeightModuleB.rightAdjointMate_hom_val_apply f φ (V.obj.ρ (pivotalElement r) v)
  exact (congrArg φ (f.hom.2.apply (pivotalElement r) v).symm).trans (h₂.symm.trans h₁.symm)

/-- The isomorphisms `V ≅ V**` are compatible with the tensor product. -/
theorem pivotalIso_hom_tensor (V W : WeightModuleB r) :
    (pivotalIso (V ⊗ W)).hom ≫ doubleDualTensorHom V W =
      (pivotalIso V).hom ⊗ₘ (pivotalIso W).hom := by
  rw [doubleDualTensorHom, ← Category.assoc, ← Iso.eq_comp_inv]
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine TensorProduct.ext' fun x y => TensorProduct.ext' fun ψ φ => ?_
  have h₀ := WeightModuleB.rightAdjointMate_hom_val_apply (rightDualTensorIso V W).inv
    ((pivotalIso (V ⊗ W)).hom.hom.1 (x ⊗ₜ[ℂ] y)) (ψ ⊗ₜ[ℂ] φ)
  have h₁ := congrArg (show Module.Dual ℂ (Module.Dual ℂ (V ⊗ W).obj.V) from
    (pivotalIso (V ⊗ W)).hom.hom.1 (x ⊗ₜ[ℂ] y))
      (LinearMap.congr_fun (WeightModuleB.rightDualTensorIso_inv_hom_val V W) (ψ ⊗ₜ[ℂ] φ))
  have h₂ := LinearMap.congr_fun (LinearMap.congr_fun
    (WeightModuleB.rightDualTensorIso_inv_hom_val (Wᘁ : WeightModuleB r) (Vᘁ : WeightModuleB r))
      ((pivotalIso V).hom.hom.1 x ⊗ₜ[ℂ] (pivotalIso W).hom.hom.1 y)) (ψ ⊗ₜ[ℂ] φ)
  refine (h₀.trans h₁).trans (Eq.trans ?_ h₂.symm)
  have h₃ := LinearMap.congr_fun (Hopf.tensorRep_of_isGroupLikeElem V.obj.ρ W.obj.ρ
    (isPivotalElem_pivotalElement r).isGroupLikeElem) (x ⊗ₜ[ℂ] y)
  exact (congrArg (TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ)) h₃).trans
    (mul_comm _ _)

/-- The pivotal structure on the category of finite-dimensional weight modules of the unrolled
quantum group of `sl(2)` at `q = exp (π i / r)` that is given by the element `K ^ (1 - r)`: the
isomorphism from a weight module `V` to its double dual `V**` sends `v` to the functional
`φ ↦ φ (K ^ (1 - r) v)` on `V*`.

See more: bcgp-non-semisimple-tqft p.48
See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: the sources take `r ≥ 2`; the same formula is kept for `r = 1`, where `K ^ (1 - r) = 1`. -/
noncomputable def pivotalStructure (r : ℕ) [NeZero r] : PivotalStructure (WeightModuleB r) where
  iso := NatIso.ofComponents pivotalIso pivotalIso_hom_naturality
  tensor := pivotalIso_hom_tensor

end UnrolledSl2

end Published3
