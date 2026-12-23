import Canon.StandardForms.AnySize.Algebras.Proofs.Family
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tensor products over sets of labels

For spaces indexed by the labels `1, …, m` we form, for every set of labels, the tensor product of
the spaces with label in the set.  A partition of a set identifies the tensor product over the set
with the tensor product of those over the two parts; on pure tensors, written as restrictions of
families indexed by all labels, this is the identity.

## Main definitions

* `StandardForms.AnySize.Algebras.LabelTensor M S`: the tensor product over the labels in `S`.
* `StandardForms.AnySize.Algebras.LabelTensor.pure M S g`: the tensor of the entries of `g` in `S`.
* `StandardForms.AnySize.Algebras.LabelTensor.mulEquiv M h`: the identification along a partition.
-/

universe u

open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

open Labels

variable {m : ℕ}

/-- The labels in a set of labels, numbered from `0`. -/
abbrev Labels.Index (S : Labels m) : Type := {β : Fin m // S.1 β.succ}

namespace Labels

variable {S T U : Labels m}

/-- The first summand of a partition lies in the union. -/
theorem IsPartition.left_mem (h : IsPartition S T U) {i : Fin (m + 1)} (hi : S.1 i) : U.1 i :=
  (h.2 i).2 (Or.inl hi)

/-- The second summand of a partition lies in the union. -/
theorem IsPartition.right_mem (h : IsPartition S T U) {i : Fin (m + 1)} (hi : T.1 i) : U.1 i :=
  (h.2 i).2 (Or.inr hi)

/-- The labels in the two parts of a partition are the labels in the union. -/
def IsPartition.sumEquiv (h : IsPartition S T U) : S.Index ⊕ T.Index ≃ U.Index :=
  Equiv.ofBijective
    (Sum.elim (fun β => ⟨β.1, h.left_mem β.2⟩) (fun β => ⟨β.1, h.right_mem β.2⟩))
    ⟨by
      rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) e <;>
        obtain rfl : a = b := congrArg Subtype.val e
      exacts [rfl, absurd ⟨ha, hb⟩ (h.1 _), absurd ⟨hb, ha⟩ (h.1 _), rfl],
    fun β => ((h.2 _).1 β.2).elim (fun hS => ⟨Sum.inl ⟨β.1, hS⟩, rfl⟩)
      fun hT => ⟨Sum.inr ⟨β.1, hT⟩, rfl⟩⟩

end Labels

variable {k : Type u} [Field k] (M : Fin m → Type u) [∀ β, AddCommGroup (M β)] [∀ β, Module k (M β)]

variable (k) in
/-- The tensor product over `k` of the spaces with label in a set of labels. -/
abbrev LabelTensor (S : Labels m) : Type u := ⨂[k] β : S.Index, M β.1

namespace LabelTensor

variable (k) in
/-- The pure tensor of the entries with label in `S`. -/
def pure (S : Labels m) (g : ∀ β, M β) : LabelTensor k M S :=
  PiTensorProduct.tprod k fun β => g β.1

/-- Pure tensors depend only on the entries in the set. -/
theorem pure_congr {S : Labels m} {g g' : ∀ β, M β} (h : ∀ β : Fin m, S.1 β.succ → g β = g' β) :
    pure k M S g = pure k M S g' :=
  congrArg (PiTensorProduct.tprod k) (funext fun β => h β.1 β.2)

omit [∀ β, AddCommGroup (M β)] in
/-- Entries for the two parts of a partition combine. -/
theorem exists_merge {S T U : Labels m} (h : IsPartition S T U) (a b : ∀ β, M β) :
    ∃ w : ∀ β, M β, (∀ β : Fin m, S.1 β.succ → a β = w β) ∧
      ∀ β : Fin m, T.1 β.succ → b β = w β := by
  classical
  refine ⟨fun β => if S.1 β.succ then a β else b β, fun β hS => (if_pos hS).symm, fun β hT => ?_⟩
  exact (if_neg fun hS => h.1 _ ⟨hS, hT⟩).symm

/-- Pure tensors are all the tensors of entries indexed by the set. -/
theorem exists_pure_eq (S : Labels m) (a : ∀ β : S.Index, M β.1) :
    ∃ g, pure k M S g = PiTensorProduct.tprod k a := by
  classical
  exact ⟨fun β => if h : S.1 β.succ then a ⟨β, h⟩ else 0,
    congrArg (PiTensorProduct.tprod k) (funext fun β => dif_pos β.2)⟩

/-- Linear maps that agree on pure tensors are equal. -/
theorem hom_ext {S : Labels m} {Z : Type u} [AddCommGroup Z] [Module k Z]
    {f f' : LabelTensor k M S →ₗ[k] Z} (h : ∀ g, f (pure k M S g) = f' (pure k M S g)) :
    f = f' :=
  PiTensorProduct.ext (MultilinearMap.ext fun a => by
    obtain ⟨g, hg⟩ := exists_pure_eq (k := k) M S a
    simpa [hg] using h g)

/-- The tensor product over a union is that of the tensor products over the parts. -/
def mulEquiv {S T U : Labels m} (h : IsPartition S T U) :
    LabelTensor k M S ⊗[k] LabelTensor k M T ≃ₗ[k] LabelTensor k M U :=
  PiTensorProduct.tmulEquivDep k (fun s => M (h.sumEquiv.symm.symm s).1) ≪≫ₗ
    (PiTensorProduct.reindex k (fun u : U.Index => M u.1) h.sumEquiv.symm).symm

/-- The identification along a partition on pure tensors. -/
theorem mulEquiv_pure {S T U : Labels m} (h : IsPartition S T U) (g : ∀ β, M β) :
    mulEquiv M h (pure k M S g ⊗ₜ pure k M T g) = pure k M U g := by
  change (PiTensorProduct.reindex k (fun u : U.Index => M u.1) h.sumEquiv.symm).symm
    (PiTensorProduct.tmulEquivDep k (fun s => M (h.sumEquiv.symm.symm s).1)
      ((PiTensorProduct.tprod k fun β : S.Index => g β.1) ⊗ₜ
        (PiTensorProduct.tprod k fun β : T.Index => g β.1))) = _
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  refine (PiTensorProduct.tmulEquivDep_apply _ _ _ _).trans ?_
  refine Eq.trans ?_ (PiTensorProduct.reindex_tprod (R := k) (s := fun u : U.Index => M u.1)
    h.sumEquiv.symm fun u => g u.1).symm
  refine congrArg (PiTensorProduct.tprod k) (funext fun s => ?_)
  cases s <;> rfl

end LabelTensor

end StandardForms.AnySize.Algebras
