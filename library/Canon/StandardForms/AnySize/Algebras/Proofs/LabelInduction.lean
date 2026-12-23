import Canon.StandardForms.AnySize.Algebras.Proofs.Family

/-!
# Sets of labels bounded by a number

Sets of labels are peeled from the top: a set of labels at most `n + 1` is one at most `n`, or the
disjoint union of the label `n + 1` and such a set.

## Main definitions

* `StandardForms.AnySize.Algebras.Labels.Below n S`: all labels of `S` are at most `n`.
* `StandardForms.AnySize.Algebras.Labels.erase β S`: the set `S` without the label `β + 1`.
-/

open CategoryTheory

namespace StandardForms.AnySize.Algebras

namespace Labels

variable {m : ℕ}

/-- Two sets of labels with the same members are equal. -/
theorem ext {S T : Labels m} (h : ∀ i, S.1 i ↔ T.1 i) : S = T :=
  Subtype.ext (funext fun i => propext (h i))

/-- The label `1` of `⟨1⟩` pulls back along the Segal morphism to the label `β + 1`. -/
theorem preimage_segalMorphism (β : Fin m) :
    preimage (HigherCat.SegalGamma.segalMorphism m β).hom.toFun
      (HigherCat.SegalGamma.segalMorphism m β).hom.map_point (single (0 : Fin 1)) = single β := by
  refine ext fun (i : Fin (m + 1)) => ?_
  change ((if i.val = β.succ.val then 1 else 0 : Fin 2) = (0 : Fin 1).succ) ↔ i = β.succ
  by_cases hi : i.val = β.succ.val <;> simp [hi, Fin.ext_iff]

/-- All labels of `S` are at most `n`. -/
def Below (n : ℕ) (S : Labels m) : Prop :=
  ∀ i, S.1 i → (i : ℕ) ≤ n

/-- A set of labels is bounded by the number of labels. -/
theorem below_self (S : Labels m) : Below m S := fun i _ => Nat.le_of_lt_succ i.isLt

/-- A set of labels bounded by zero is empty. -/
theorem eq_empty_of_below_zero {S : Labels m} (h : Below 0 S) : S = empty m :=
  ext fun i => ⟨fun hi => S.2 <| (Fin.ext (Nat.le_zero.1 (h i hi)) : i = 0) ▸ hi, False.elim⟩

/-- The summands of a partition are bounded as the union is. -/
theorem Below.left {n : ℕ} {S T U : Labels m} (hU : Below n U) (h : IsPartition S T U) :
    Below n S := fun i hi => hU i ((h.2 i).2 (Or.inl hi))

/-- The summands of a partition are bounded as the union is. -/
theorem Below.right {n : ℕ} {S T U : Labels m} (hU : Below n U) (h : IsPartition S T U) :
    Below n T := hU.left h.symm

/-- The set `S` without the label `β + 1`. -/
def erase (β : Fin m) (S : Labels m) : Labels m :=
  ⟨fun i => S.1 i ∧ i ≠ β.succ, fun h => S.2 h.1⟩

/-- A set containing `β + 1` is that label and the rest. -/
theorem isPartition_erase {β : Fin m} {S : Labels m} (h : S.1 β.succ) :
    IsPartition (single β) (erase β S) S :=
  ⟨fun _ hi => hi.2.2 hi.1, fun i => ⟨fun hi => (em (i = β.succ)).imp id fun hne => ⟨hi, hne⟩,
    fun hi => hi.elim (fun e : i = β.succ => e ▸ h) And.left⟩⟩

/-- Erasing the top label lowers the bound. -/
theorem Below.erase {n : ℕ} {hn : n < m} {S : Labels m} (h : Below (n + 1) S) :
    Below n (erase ⟨n, hn⟩ S) := fun i hi =>
  Nat.le_of_lt_succ <| lt_of_le_of_ne (h i hi.1) fun e => hi.2 (Fin.ext (by simpa using e))

/-- A set without the top label is bounded by one less. -/
theorem Below.of_not_mem {n : ℕ} {hn : n < m} {S : Labels m} (h : Below (n + 1) S)
    (h' : ¬ S.1 (⟨n, hn⟩ : Fin m).succ) : Below n S := fun i hi =>
  Nat.le_of_lt_succ <| lt_of_le_of_ne (h i hi) fun e =>
    h' ((Fin.ext (by simpa using e) : i = (⟨n, hn⟩ : Fin m).succ) ▸ hi)

/-- Erasing a label from a summand erases it from the union. -/
theorem IsPartition.erase_left {β : Fin m} {S T U : Labels m} (h : IsPartition S T U)
    (hS : S.1 β.succ) : IsPartition (Labels.erase β S) T (Labels.erase β U) :=
  ⟨fun i hi => h.1 i ⟨hi.1.1, hi.2⟩, fun i => ⟨fun hi => ((h.2 i).1 hi.1).imp (⟨·, hi.2⟩) id,
    fun hi => hi.elim (fun hs => ⟨(h.2 i).2 (Or.inl hs.1), hs.2⟩) fun ht =>
      ⟨(h.2 i).2 (Or.inr ht), fun e => h.1 i ⟨e ▸ hS, ht⟩⟩⟩⟩

/-- Erasing its label from a singleton leaves nothing. -/
theorem erase_single (β : Fin m) : erase β (single β) = empty m :=
  ext fun _ => ⟨fun hi => hi.2 hi.1, False.elim⟩

end Labels

end StandardForms.AnySize.Algebras
