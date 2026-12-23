/-
Tests for the box tensor product of a type DA bimodule and a type DD bimodule.
-/
import Canon.Published2.DDBimodule
import Canon.Published2.DABimodule.Identity
import Canon.Lemmas.BorderedKnot.BoxSteps
import Canon.Lemmas.BorderedKnot.Duality.DD.Tensor
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the box tensor product with a type DD bimodule

* The tensor product with the identity bimodule gives the type DD bimodule back.
* On a type D structure, which is a type DD bimodule with a trivial second algebra, it is the box
  tensor product of type DA bimodules.
* Without a differential only the operations without inputs are left.
* Two arrows, one after the other, give the operation with two inputs and the product of the
  elements on the other side.
-/

namespace Published2.DDBimodule.Sanity

open BorderedKnot SliceAlgebra DAOperations
open scoped TensorProduct

variable {m₂ k₂ m₁ k₁ m k : ℕ} {S₂ S₁ S : Finset ℕ}

open Classical in
/-- The coefficients of a pure tensor of a basis element. -/
theorem coefficient_basisElem_tmul (b a : PureElement m₁ k₁ S₁) (c : SliceAlgebra m k S) :
    coefficient b (basisElem a ⊗ₜ c) = if a = b then c else 0 := by
  rw [coefficient, TensorProduct.lift.tmul, extend_basisElem]
  split_ifs <;> rfl

/-- The coefficients of a pure tensor. -/
theorem coefficient_tmul (b : PureElement m₁ k₁ S₁) (a : SliceAlgebra m₁ k₁ S₁)
    (c : SliceAlgebra m k S) : coefficient b (a ⊗ₜ c) = coeff a b • c := by
  classical
  induction a using induction_linear with
  | zero => rw [TensorProduct.zero_tmul, map_zero]; exact (zero_smul _ _).symm
  | add a a' h h' => rw [TensorProduct.add_tmul, map_add, h, h']; exact (add_smul _ _ _).symm
  | single p r =>
    rw [TensorProduct.smul_tmul, coefficient_basisElem_tmul]
    change _ = (r • Finsupp.single p (1 : ZMod 2)) b • c
    rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul,
      zero_smul]

/-- An element of the tensor product is the sum over its coefficients. -/
theorem exists_finset (t : SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S) :
    ∃ P : Finset (PureElement m₁ k₁ S₁), (∀ b ∉ P, coefficient b t = 0) ∧
      ∀ P', P ⊆ P' → ∑ b ∈ P', basisElem b ⊗ₜ coefficient b t = t := by
  classical
  induction t with
  | zero => exact ⟨∅, by simp⟩
  | add t t' h h' =>
    obtain ⟨P, hP, hs⟩ := h
    obtain ⟨P', hP', hs'⟩ := h'
    refine ⟨P ∪ P', fun b hb => ?_, fun Q hQ => ?_⟩
    · rw [Finset.mem_union, not_or] at hb
      rw [map_add, hP b hb.1, hP' b hb.2, add_zero]
    · simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [hs Q (Finset.union_subset_left hQ), hs' Q (Finset.union_subset_right hQ)]
  | tmul a c =>
    induction a using induction_linear with
    | zero => exact ⟨∅, by simp⟩
    | add a a' h h' =>
      obtain ⟨P, hP, hs⟩ := h
      obtain ⟨P', hP', hs'⟩ := h'
      refine ⟨P ∪ P', fun b hb => ?_, fun Q hQ => ?_⟩
      · rw [Finset.mem_union, not_or] at hb
        rw [TensorProduct.add_tmul, map_add, hP b hb.1, hP' b hb.2, add_zero]
      · simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
        rw [hs Q (Finset.union_subset_left hQ), hs' Q (Finset.union_subset_right hQ)]
    | single p r =>
      refine ⟨{p}, fun b hb => ?_, fun Q hQ => ?_⟩
      · rw [TensorProduct.smul_tmul, coefficient_basisElem_tmul,
          if_neg fun h => hb (Finset.mem_singleton.2 h.symm)]
      · simp only [TensorProduct.smul_tmul, coefficient_basisElem_tmul]
        rw [Finset.sum_eq_single_of_mem p (Finset.singleton_subset_iff.1 hQ) fun b _ hb => ?_,
          if_pos rfl]
        rw [if_neg hb.symm, TensorProduct.tmul_zero]

open Classical in
/-- A basis element between two idempotents. -/
theorem idempotent_mul_basisElem_mul (s s' : IdemState m k) (p : PureElement m k S) :
    idempotent s * basisElem p * idempotent s' =
      if p.left = s ∧ p.right = s' then basisElem p else 0 := by
  rw [idempotent, idempotent, mul_def (basisElem _), mulHom_basisElem, idem_mul]
  by_cases h : s = p.left
  · rw [if_pos h]
    change basisElem p * _ = _
    rw [mul_def, mulHom_basisElem, mul_idem]
    by_cases h' : p.right = s'
    · rw [if_pos h', if_pos ⟨h.symm, h'⟩]
      rfl
    · rw [if_neg h', if_neg fun e => h' e.2]
      rfl
  · rw [if_neg h, if_neg fun e => h e.1.symm]
    exact zero_mul _

open Classical in
/-- The coefficients of an element between idempotents. -/
theorem coefficient_idempotent_mul (b : PureElement m₁ k₁ S₁) (s s' : IdemState m₁ k₁)
    (r r' : IdemState m k) (t : SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S) :
    coefficient b (idempotent s ⊗ₜ idempotent r * t * idempotent s' ⊗ₜ idempotent r') =
      if b.left = s ∧ b.right = s' then idempotent r * coefficient b t * idempotent r' else 0 := by
  induction t with
  | zero => simp
  | add t t' h h' =>
    rw [mul_add, add_mul, map_add, h, h', map_add, mul_add, add_mul]
    split_ifs <;> simp
  | tmul a c =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    induction a using induction_linear with
    | zero => simp
    | add a a' h h' =>
      rw [mul_add, add_mul, TensorProduct.add_tmul, map_add, h, h', TensorProduct.add_tmul, map_add,
        mul_add, add_mul]
      split_ifs <;> simp
    | single p x =>
      rw [mul_smul_comm, smul_mul_assoc, idempotent_mul_basisElem_mul, TensorProduct.smul_tmul,
        TensorProduct.smul_tmul, coefficient_basisElem_tmul]
      by_cases hp : p = b
      · subst hp
        rw [if_pos rfl, mul_smul_comm, smul_mul_assoc]
        by_cases h : p.left = s ∧ p.right = s'
        · rw [if_pos h, if_pos h, coefficient_basisElem_tmul, if_pos rfl]
        · rw [if_neg h, if_neg h, TensorProduct.zero_tmul, map_zero]
      · rw [if_neg hp, mul_zero, zero_mul, ite_self]
        by_cases h : p.left = s ∧ p.right = s'
        · rw [if_pos h, coefficient_basisElem_tmul, if_neg hp]
        · rw [if_neg h, TensorProduct.zero_tmul, map_zero]

/-- The square of an idempotent. -/
theorem idempotent_mul_idempotent (s : IdemState m k) :
    idempotent s * idempotent s = (idempotent s : SliceAlgebra m k S) := by
  rw [idempotent, mul_def, mulHom_basisElem, mul_idem, if_pos (by rfl)]
  rfl

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The tensor product with the identity bimodule gives the type DD bimodule back. -/
theorem boxMatrix_identityBimodule (left : G → IdemState m₁ k₁) (right : G → IdemState m k)
    (δ : Matrix G G (SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S))
    (hδ : ∀ y z, idempotent (left y) ⊗ₜ idempotent (right y) * δ y z *
      idempotent (left z) ⊗ₜ idempotent (right z) = δ y z)
    (p q : {p : IdemState m₁ k₁ × G // p.1 = left p.2}) :
    boxMatrix (DABimodule.identityBimodule m₁ k₁ S₁) left right δ p q = δ p.1.2 q.1.2 := by
  classical
  obtain ⟨P, hP, hs⟩ := exists_finset (δ p.1.2 q.1.2)
  have key : ∀ b, (DABimodule.identityBimodule m₁ k₁ S₁).op p.1.1 [b] q.1.1 ⊗ₜ[ZMod 2]
      iterate right δ [b] p.1.2 q.1.2 = basisElem b ⊗ₜ coefficient b (δ p.1.2 q.1.2) := by
    intro b
    have h := coefficient_idempotent_mul b (left p.1.2) (left q.1.2) (right p.1.2) (right q.1.2)
      (δ p.1.2 q.1.2)
    rw [hδ] at h
    have hi : iterate right δ [b] p.1.2 q.1.2 =
        idempotent (right p.1.2) * coefficient b (δ p.1.2 q.1.2) := by
      simp [iterate]
    change (if b.left = p.1.1 ∧ b.right = q.1.1 then basisElem b else 0) ⊗ₜ _ = _
    rw [p.2, q.2, hi]
    by_cases hb : b.left = left p.1.2 ∧ b.right = left q.1.2
    · rw [if_pos hb, h, if_pos hb, ← mul_assoc, ← mul_assoc, idempotent_mul_idempotent]
    · rw [if_neg hb, h, if_neg hb, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  change ∑ᶠ bs, _ = _
  rw [finsum_eq_sum_of_support_subset (s := P.image fun b => [b])]
  · rw [Finset.sum_image fun _ _ _ _ h => List.singleton_injective h]
    exact (Finset.sum_congr rfl fun b _ => key b).trans (hs P subset_rfl)
  · intro bs hbs
    rw [Function.mem_support] at hbs
    rcases bs with _ | ⟨b, _ | ⟨b', r⟩⟩
    · exact absurd (TensorProduct.zero_tmul _ _) hbs
    · rw [key] at hbs
      refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by_contra fun hb => hbs ?_))
      rw [hP b hb, TensorProduct.tmul_zero]
    · exact absurd (TensorProduct.zero_tmul _ _) hbs

/-- The unit of the algebra of a slice without points. -/
theorem one_eq_basisElem (s : IdemState 0 0) :
    (1 : SliceAlgebra 0 0 ∅) = basisElem (PureElement.idem s) := by
  have : Subsingleton (IdemState 0 0) :=
    ⟨fun x y => Subtype.ext
      ((Finset.card_eq_zero.1 x.card).trans (Finset.card_eq_zero.1 y.card).symm)⟩
  rw [one_def, Fintype.sum_subsingleton _ s]

/-- The iterates of a type D structure, whose second algebra is trivial. -/
theorem iterate_typeD (Y : DAOperations m₁ k₁ S₁ m k S) [DecidableEq Y.Gen] (s : IdemState 0 0)
    (bs : List (PureElement m₁ k₁ S₁)) (y z : Y.Gen) :
    iterate (fun _ => s) (fun y z => Y.op y [] z ⊗ₜ (1 : SliceAlgebra 0 0 ∅)) bs y z =
      Y.multiplicity y [] bs z • (1 : SliceAlgebra 0 0 ∅) := by
  classical
  have hd : Matrix.diagonal (fun _ : Y.Gen => (idempotent s : SliceAlgebra 0 0 ∅)) = 1 := by
    rw [idempotent, ← one_eq_basisElem]
    exact Matrix.diagonal_one
  unfold iterate
  rw [hd, one_mul]
  induction bs generalizing y with
  | nil =>
    rw [multiplicity_nil]
    by_cases h : y = z <;> simp [h]
  | cons b bs ih =>
    rw [multiplicity_cons, List.map_cons, List.prod_cons, Matrix.mul_apply]
    simp only [ih, List.length_nil, zero_add, Finset.sum_range_one, List.take_nil, List.drop_nil,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    change coefficient b (Y.op y [] x ⊗ₜ 1) * _ = _
    rw [coefficient_tmul, smul_mul_smul_comm, mul_one]

/-- On a type D structure, which is a type DD bimodule with a trivial second algebra, it is the
box tensor product of type DA bimodules. -/
theorem boxMatrix_typeD (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (Y : DAOperations m₁ k₁ S₁ m k S)
    [DecidableEq Y.Gen] (s : IdemState 0 0) (p q : (X.box Y).Gen) :
    boxMatrix X Y.left (fun _ => s) (fun y z => Y.op y [] z ⊗ₜ (1 : SliceAlgebra 0 0 ∅)) p q =
      (X.box Y).op p [] q ⊗ₜ 1 := by
  have hinj : Function.Injective ((TensorProduct.mk (ZMod 2) (SliceAlgebra m₂ k₂ S₂)
      (SliceAlgebra 0 0 ∅)).flip 1).toAddMonoidHom :=
    Function.LeftInverse.injective (g := fun t => coefficient (PureElement.idem s)
      (TensorProduct.comm (ZMod 2) _ _ t)) fun a => by
        change coefficient _ (1 ⊗ₜ a) = a
        rw [one_eq_basisElem s, coefficient_basisElem_tmul, if_pos rfl]
  refine Eq.trans ?_ (AddMonoidHom.map_finsum_of_injective _ hinj _).symm
  refine finsum_congr fun bs => ?_
  rw [iterate_typeD]
  change _ = (_ • _) ⊗ₜ _
  rw [TensorProduct.smul_tmul]

/-- On a type DD bimodule without differential only the operations without inputs are left. -/
theorem boxMatrix_zero {G : Type} [Fintype G] [DecidableEq G] (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)
    (left : G → IdemState m₁ k₁) (right : G → IdemState m k)
    (p q : {p : X.Gen × G // X.right p.1 = left p.2}) :
    boxMatrix X left right
        (0 : Matrix G G (SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S)) p q =
      if p.1.2 = q.1.2 then X.op p.1.1 [] q.1.1 ⊗ₜ idempotent (right p.1.2) else 0 := by
  change ∑ᶠ bs, _ = _
  rw [finsum_eq_single _ [] fun bs hbs => ?_]
  · by_cases h : p.1.2 = q.1.2 <;> simp [iterate, h]
  · obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil hbs
    simp [iterate, Matrix.map_zero]

/-- Two arrows of a type DD bimodule, one after the other: the bimodule takes the two elements on
its side as its inputs, and the other two are multiplied in the same order. -/
theorem boxMatrix_two_arrows (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (left : Fin 3 → IdemState m₁ k₁)
    (right : Fin 3 → IdemState m k) (a b : PureElement m₁ k₁ S₁) (c d : SliceAlgebra m k S)
    (p q : {p : X.Gen × Fin 3 // X.right p.1 = left p.2}) (hp : p.1.2 = 0) (hq : q.1.2 = 2) :
    boxMatrix X left right !![0, basisElem a ⊗ₜ c, 0; 0, 0, basisElem b ⊗ₜ d; 0, 0, 0] p q =
      X.op p.1.1 [a, b] q.1.1 ⊗ₜ (idempotent (right 0) * (c * d)) := by
  classical
  change ∑ᶠ bs, _ = _
  rw [hp, hq, finsum_eq_single _ [a, b] fun bs hbs => ?_]
  · simp [iterate, Matrix.mul_apply, Fin.sum_univ_three, coefficient_basisElem_tmul]
  · rcases bs with _ | ⟨u, _ | ⟨v, _ | ⟨w, r⟩⟩⟩
    · simp [iterate]
    · simp [iterate]
    · simp [iterate, Matrix.mul_apply, Fin.sum_univ_three, coefficient_basisElem_tmul]
      rw [← ite_and, if_neg fun h => hbs (by rw [h.1, h.2]), TensorProduct.tmul_zero]
    · simp [iterate, Matrix.mul_apply, Fin.sum_univ_three, coefficient_basisElem_tmul]

end Published2.DDBimodule.Sanity
