import Canon.StandardForms.AnySize.Algebras.Proofs.TensorModel

/-!
# A family with prescribed chains at the single labels

Every tuple of chains of bimodules, one for each label, extends to a family over the sets of
labels: the chain of a set is the tensor product over `k` of the chains of its labels.

## Main definitions and results

* `StandardForms.AnySize.Algebras.familyOfChains C`: the family.
* `StandardForms.AnySize.Algebras.familyOfChainsSingle C β`: its chain at a single label is the
  given one.
* `StandardForms.AnySize.Algebras.exists_family_of_chains`: every tuple of chains comes from a
  family.
-/

universe u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

open Labels

variable {k : Type u} [Field k] {m p : ℕ} (C : Fin m → Chain k p)

namespace LabelTensor

variable (N : Fin m → ChainModel k p)

/-- The product is commutative. -/
theorem mul_comm {S T U : Labels m} (h : IsPartition S T U) {i j : Fin (p + 1)}
    (x : Carrier N S i j) (y : Carrier N T i j) :
    mul N h i j x y = mul N h.symm i j y x := by
  have e : mul N h i j = (mul N h.symm i j).flip :=
    hom_ext _ fun a => hom_ext _ fun b => by
      obtain ⟨w, ha, hb, hw⟩ := exists_mul_arrows N h a b
      change mul N h i j (arrows N S a) (arrows N T b) =
        mul N h.symm i j (arrows N T b) (arrows N S a)
      rw [hw, ha, hb, mul_arrows]
  exact LinearMap.congr_fun₂ e x y

/-- The product is associative. -/
theorem mul_assoc {S T R ST TR U : Labels m} (hST : IsPartition S T ST) (hTR : IsPartition T R TR)
    (h₁ : IsPartition ST R U) (h₂ : IsPartition S TR U) {i j : Fin (p + 1)}
    (x : Carrier N S i j) (y : Carrier N T i j) (z : Carrier N R i j) :
    mul N h₁ i j (mul N hST i j x y) z = mul N h₂ i j x (mul N hTR i j y z) := by
  have e : (mul N hST i j).compr₂ (mul N h₁ i j) =
      (LinearMap.llcomp k _ _ _).flip (mul N hTR i j) ∘ₗ
        (LinearMap.llcomp k _ _ _) ∘ₗ mul N h₂ i j :=
    hom_ext _ fun a => hom_ext _ fun b => hom_ext _ fun c => by
      change mul N h₁ i j (mul N hST i j (arrows N S a) (arrows N T b)) (arrows N R c) =
        mul N h₂ i j (arrows N S a) (mul N hTR i j (arrows N T b) (arrows N R c))
      obtain ⟨v, hva, hvb⟩ := exists_merge (fun β => (N β).V i j) hST a b
      obtain ⟨w, hwv, hwc⟩ := exists_merge (fun β => (N β).V i j) h₁ v c
      have ha : arrows N S a = arrows N S w :=
        pure_congr _ fun β hβ => (hva β hβ).trans (hwv β (hST.left_mem hβ))
      have hb : arrows N T b = arrows N T w :=
        pure_congr _ fun β hβ => (hvb β hβ).trans (hwv β (hST.right_mem hβ))
      have hc : arrows N R c = arrows N R w := pure_congr _ hwc
      rw [ha, hb, hc, mul_arrows, mul_arrows, mul_arrows, mul_arrows]
  exact LinearMap.congr_fun (LinearMap.congr_fun₂ e x y) z

/-- The product of the units is the unit. -/
theorem mul_one {S T U : Labels m} (h : IsPartition S T U) (i : Fin (p + 1)) :
    mul N h i i (one N S i) (one N T i) = one N U i :=
  mul_arrows N h _

/-- A product with the empty tensor changes nothing. -/
theorem mul_empty {S : Labels m} {i j : Fin (p + 1)} (g : ∀ β, (N β).V i j)
    (x : Carrier N S i j) :
    mul N (isPartition_empty S) i j x (arrows N (Labels.empty m) g) = x := by
  have e : (mul N (isPartition_empty S) i j).flip (arrows N (Labels.empty m) g) = LinearMap.id :=
    hom_ext _ fun a => by
      change mul N (isPartition_empty S) i j (arrows N S a) (arrows N _ g) = arrows N S a
      rw [show arrows N (Labels.empty m) g = arrows N (Labels.empty m) a from
        pure_congr _ fun _ hβ => hβ.elim, mul_arrows]
  exact LinearMap.congr_fun e x

end LabelTensor

open LabelTensor

/-- The family of the tensor products of a tuple of chains over the sets of labels. -/
def familyOfChains : Family k m p where
  chain S := (tensorModel (fun β => (C β).toModel) S).chain
  mul h i j _ := mul (fun β => (C β).toModel) h i j
  mul_comm h _ _ _ x y := LabelTensor.mul_comm (fun β => (C β).toModel) h x y
  mul_assoc hST hTR h₁ h₂ _ _ _ x y z :=
    LabelTensor.mul_assoc (fun β => (C β).toModel) hST hTR h₁ h₂ x y z
  interchange h _ _ _ hij hjl x y x' y' :=
    LabelTensor.interchange (fun β => (C β).toModel) h hij hjl x y x' y'
  mul_one h i := LabelTensor.mul_one (fun β => (C β).toModel) h i
  bijective {_ _ _} h {i j} _ := by
    have e : TensorProduct.lift (mul (fun β => (C β).toModel) h i j) =
        (mulEquiv (k := k) (fun β => (C β).toModel.V i j) h).toLinearMap :=
      TensorProduct.ext' fun _ _ => rfl
    exact e ▸ LinearEquiv.bijective _
  gen {i j} _ := arrows (fun β => (C β).toModel) (Labels.empty m) (i := i) (j := j) 0
  mul_gen _ x := mul_empty (fun β => (C β).toModel) 0 x
  comp_gen hij hjl := (comp_arrows (fun β => (C β).toModel) (Labels.empty m) hij hjl 0 0).trans
    (pure_congr _ fun _ hβ => False.elim hβ)
  gen_self i :=
    show arrows (fun β => (C β).toModel) _ 0 = one (fun β => (C β).toModel) (Labels.empty m) i from
      pure_congr _ fun _ hβ => False.elim hβ
  gen_bijective {i j} _ := by
    let e := (emptyEquiv (fun β => (C β).toModel) i j).symm
    suffices h : (fun c : k => c • arrows (fun β => (C β).toModel) (Labels.empty m) (i := i)
        (j := j) 0) = e from h.symm ▸ e.bijective
    refine funext fun c => e.symm.injective ?_
    simp [e, emptyEquiv_arrows]

/-- At a single label the family is the given chain. -/
def familyOfChainsSingle (β : Fin m) : (familyOfChains C).chain (single β) ≅ C β :=
  Chain.isoMk
    (fun {i j} hij =>
      (singleEquiv (fun γ => (C γ).toModel) β i j).trans ((C β).toModelEquiv hij))
    (fun i => congrArg ((C β).toModelEquiv (le_refl i))
      (singleEquiv_arrows (fun γ => (C γ).toModel) β fun γ => (C γ).toModel.one i))
    (fun hij hjl x y => congrArg ((C β).toModelEquiv (hij.trans hjl))
      (singleEquiv_comp (fun γ => (C γ).toModel) β hij hjl x y))

/-- Every tuple of chains comes, up to isomorphism, from a family. -/
theorem exists_family_of_chains :
    ∃ F : Family k m p, ∀ β, Nonempty (F.chain (single β) ≅ C β) :=
  ⟨familyOfChains C, fun β => ⟨familyOfChainsSingle C β⟩⟩

end StandardForms.AnySize.Algebras
