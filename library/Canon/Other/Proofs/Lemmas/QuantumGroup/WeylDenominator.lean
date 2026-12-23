import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylGroupFiniteType
import Canon.Other.Proofs.QuantumGroup.Alcove
import Canon.Other.Proofs.QuantumGroup.WeylCharacter
import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The Weyl denominator

In finite type the Weyl group of the weight lattice is finite and fixes the Weyl vector only by
the identity; so the Weyl denominator is non-zero, and the Weyl character is unique.
-/

noncomputable section

open Finsupp

namespace Canon

namespace RootDatum

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] (R : RootDatum D X)

lemma coroot_rootHom (i : I) (x : I →₀ ℤ) :
    R.coroot i (R.rootHom x) = D.rootLattice.coroot i x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single j n => simp [R.coroot_root, D.rootLattice_coroot_single]

lemma reflection_rootHom (i : I) (x : I →₀ ℤ) :
    R.reflection i (R.rootHom x) = R.rootHom (D.simpleReflection i x) := by
  rw [reflection_apply, coroot_rootHom, D.simpleReflection_eq_sub_single, map_sub, rootHom_single]

lemma exists_mem_weylGroup_rootHom {g : X ≃ₗ[ℤ] X} (hg : g ∈ R.weylGroup) :
    ∃ h ∈ D.weylGroup, ∀ x, g (R.rootHom x) = R.rootHom (h x) := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, D.simpleReflection_mem_weylGroup i, R.reflection_rootHom i⟩
  | one => exact ⟨1, one_mem _, fun x => rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a', ha', ea⟩ := ha
    obtain ⟨b', hb', eb⟩ := hb
    exact ⟨a' * b', mul_mem ha' hb', fun x => ((congrArg a (eb x)).trans (ea _))⟩
  | inv a _ ha =>
    obtain ⟨a', ha', ea⟩ := ha
    refine ⟨a'⁻¹, inv_mem ha', fun x => ?_⟩
    apply a.injective
    show a (a.symm _) = a (R.rootHom (a'.symm x))
    rw [a.apply_symm_apply, ea, a'.apply_symm_apply]

end RootDatum

namespace CartanDatum

variable {I : Type*} {D : CartanDatum I}

lemma weightLattice_rootHom_apply (x : I →₀ ℤ) (i : I) :
    D.weightLattice.rootHom x i = D.rootLattice.coroot i x :=
  D.weightLattice.coroot_rootHom i x

lemma IsFiniteType.eq_zero_of_rootHom_eq_zero (h : D.IsFiniteType) {x : I →₀ ℤ}
    (hx : D.weightLattice.rootHom x = 0) : x = 0 := by
  by_contra hne
  refine (h.2 x hne).ne' ?_
  conv_lhs => arg 1; arg 2; rw [← x.sum_single]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show single i (x i) = x i • single i (1 : ℤ) by simp, map_smul, LinearMap.smul_apply,
    form_single_one_left, ← weightLattice_rootHom_apply, hx]
  simp

lemma IsFiniteType.rootHom_injective (h : D.IsFiniteType) :
    Function.Injective D.weightLattice.rootHom :=
  (injective_iff_map_eq_zero _).2 fun _ => h.eq_zero_of_rootHom_eq_zero

lemma IsFiniteType.exists_smul_eq_rootHom (h : D.IsFiniteType) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ μ : I → ℤ, ∃ x, D.weightLattice.rootHom x = m • μ := by
  classical
  have := h.1
  cases nonempty_fintype I
  set A : Matrix I I ℤ := Matrix.of D.a with hA
  have hmul : ∀ v : I → ℤ, D.weightLattice.rootHom (Finsupp.equivFunOnFinite.symm v) =
      A.mulVec v := fun v => by
    ext i
    rw [RootDatum.rootHom, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [Matrix.mulVec, dotProduct, weightLattice, hA, mul_comm]
  refine ⟨A.det, fun hd => ?_, fun μ => ⟨Finsupp.equivFunOnFinite.symm (A.adjugate.mulVec μ), ?_⟩⟩
  · obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    have := h.eq_zero_of_rootHom_eq_zero ((hmul v).trans hv0)
    exact hv ((Finsupp.equivFunOnFinite.apply_symm_apply v).symm.trans
      (by rw [this]; rfl))
  · rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma IsFiniteType.weightLattice_ext (h : D.IsFiniteType)
    {f g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (e : ∀ x, f (D.weightLattice.rootHom x) = g (D.weightLattice.rootHom x)) : f = g := by
  obtain ⟨m, hm, hsurj⟩ := h.exists_smul_eq_rootHom
  refine LinearEquiv.ext fun μ => smul_right_injective _ hm ?_
  obtain ⟨x, hx⟩ := hsurj μ
  show m • f μ = m • g μ
  rw [← map_smul, ← map_smul, ← hx, e]

lemma IsFiniteType.finite_weightLattice_weylGroup (h : D.IsFiniteType) :
    Finite D.weightLattice.weylGroup := by
  have := D.finite_weylGroup h
  choose φ hφ e using fun g : D.weightLattice.weylGroup =>
    D.weightLattice.exists_mem_weylGroup_rootHom g.2
  refine Finite.of_injective (fun g => (⟨φ g, hφ g⟩ : D.weylGroup)) fun g g' hgg => ?_
  refine Subtype.ext (h.weightLattice_ext fun x => ?_)
  have hφ' : φ g = φ g' := congrArg Subtype.val hgg
  rw [e g x, e g' x, hφ']

lemma weightPairing_rootHom (x y : I →₀ ℤ) :
    D.weightPairing (D.weightLattice.rootHom x) y = D.form y x := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp [hy, hz]
  | single i n =>
    rw [show single i n = n • single i (1 : ℤ) by simp, map_smul, map_smul, LinearMap.smul_apply,
      form_single_one_left, ← weightLattice_rootHom_apply]
    simp

lemma weightPairing_smul (m : ℤ) (μ : I → ℤ) (y : I →₀ ℤ) :
    D.weightPairing (m • μ) y = m * D.weightPairing μ y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz, mul_add]
  | single j n => simp; ring

lemma weightPairing_pos {μ : I → ℤ} (hμ : ∀ i, 0 < μ i) {y : I →₀ ℤ} (hy : 0 ≤ y) (h0 : y ≠ 0) :
    0 < D.weightPairing μ y := by
  simp only [weightPairing, Finsupp.linearCombination_apply]
  refine Finset.sum_pos (fun j hj => ?_) (support_nonempty_iff.2 h0)
  have h1 : 0 < y j := lt_of_le_of_ne (hy j) (mem_support_iff.1 hj).symm
  have h2 : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
  exact mul_pos h1 (mul_pos h2 (hμ j))

/-- A strictly dominant weight is fixed by the identity only. -/
lemma IsFiniteType.eq_one_of_apply_eq_self (h : D.IsFiniteType)
    {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ D.weightLattice.weylGroup) {μ : I → ℤ}
    (hμ : ∀ i, 0 < μ i) (e : g μ = μ) : g = 1 := by
  obtain ⟨g', hg', eg⟩ := D.weightLattice.exists_mem_weylGroup_rootHom hg
  obtain ⟨m, hm, hsurj⟩ := h.exists_smul_eq_rootHom
  obtain ⟨r, hr⟩ := hsurj μ
  have hr' : g' r = r := by
    refine sub_eq_zero.1 (h.eq_zero_of_rootHom_eq_zero ?_)
    rw [map_sub, ← eg, hr, map_smul, e, sub_self]
  have key : g' = 1 := h.eq_one_of_forall_nonneg hg' fun i => by
    refine (h.nonneg_or_nonpos hg' i).resolve_right fun hneg => ?_
    have hinv := D.form_of_mem_weylGroup hg' (single i 1) r
    rw [hr', ← weightPairing_rootHom, ← weightPairing_rootHom, hr, weightPairing_smul,
      weightPairing_smul] at hinv
    have hinv' := mul_left_cancel₀ hm hinv
    have hne : g' (single i 1) ≠ 0 := by simp
    have h1 := weightPairing_pos (D := D) hμ (neg_nonneg.2 hneg) (neg_ne_zero.2 hne)
    have h2 := weightPairing_pos (D := D) hμ (single_nonneg.2 zero_le_one)
      (single_ne_zero.2 one_ne_zero) (y := single i 1)
    rw [map_neg] at h1
    omega
  exact h.weightLattice_ext fun x => by rw [eg, key]; rfl

/-- The Weyl vector is fixed by the identity only. -/
lemma IsFiniteType.eq_one_of_apply_weylVector (h : D.IsFiniteType)
    {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ D.weightLattice.weylGroup)
    (e : g D.weylVector = D.weylVector) : g = 1 :=
  h.eq_one_of_apply_eq_self hg (fun _ => one_pos) e

lemma IsFiniteType.alternatingSum_coeff_weylVector (h : D.IsFiniteType) :
    (D.alternatingSum D.weylVector).coeff D.weylVector = 1 := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  rw [alternatingSum, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single 1]
  · simp
  · intro w _ hw
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
    exact fun e => hw (Subtype.ext (h.eq_one_of_apply_weylVector w.2 e.symm))
  · simp

/-- Weyl's formula determines the character. -/
lemma IsWeylCharacter.unique {l : I → ℤ} {χ χ' : AddMonoidAlgebra ℤ (I → ℤ)}
    (hχ : D.IsWeylCharacter l χ) (hχ' : D.IsWeylCharacter l χ') : χ = χ' := by
  have := hχ.1.1
  refine mul_right_cancel₀ (fun e => ?_) (hχ.2.2.trans hχ'.2.2.symm)
  simpa [e] using hχ.1.alternatingSum_coeff_weylVector

end CartanDatum

end Canon
