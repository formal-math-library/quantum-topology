import Canon.StandardForms.AnySize.Algebras.Proofs.ChainModel
import Canon.StandardForms.AnySize.Algebras.Proofs.LabelInduction
import Canon.StandardForms.AnySize.Algebras.Proofs.LabelTensor
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Tensor products of models of chains over sets of labels

For models of chains indexed by the labels, the tensor products of their carriers over a set of
labels form a model again, with units and compositions taken factor by factor: the compositions
are balanced tensor products because this holds for one factor and passes to tensor products
over `k`.

## Main definitions

* `StandardForms.AnySize.Algebras.LabelTensor.comp`: composition factor by factor.
* `StandardForms.AnySize.Algebras.tensorModel N S`: the model of the labels in `S`.
-/

universe u

open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

open Labels

variable {k : Type u} [Field k] {m p : ℕ} (N : Fin m → ChainModel k p)

namespace LabelTensor

/-- The carrier from `i` to `j` over a set of labels. -/
abbrev Carrier (S : Labels m) (i j : Fin (p + 1)) : Type u :=
  LabelTensor k (fun β => (N β).V i j) S

/-- The pure tensor of arrows from `i` to `j`. -/
abbrev arrows (S : Labels m) {i j : Fin (p + 1)} (g : ∀ β, (N β).V i j) : Carrier N S i j :=
  pure k (fun β => (N β).V i j) S g

/-- The unit at a vertex over a set of labels. -/
abbrev one (S : Labels m) (i : Fin (p + 1)) : Carrier N S i i :=
  arrows N S fun β => (N β).one i

/-- Composition factor by factor. -/
def comp (S : Labels m) {i j l : Fin (p + 1)} (hij : i ≤ j) (hjl : j ≤ l) :
    Carrier N S i j →ₗ[k] Carrier N S j l →ₗ[k] Carrier N S i l :=
  PiTensorProduct.map₂ fun β => (N β.1).comp hij hjl

/-- Composition on pure tensors. -/
theorem comp_arrows (S : Labels m) {i j l : Fin (p + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (g : ∀ β, (N β).V i j) (g' : ∀ β, (N β).V j l) :
    comp N S hij hjl (arrows N S g) (arrows N S g') =
      arrows N S fun β => (N β).comp hij hjl (g β) (g' β) :=
  PiTensorProduct.map₂_tprod_tprod _ _ _

/-- The unit is neutral on the left. -/
theorem one_comp (S : Labels m) {i j : Fin (p + 1)} (hij : i ≤ j) (x : Carrier N S i j) :
    comp N S le_rfl hij (one N S i) x = x :=
  LinearMap.congr_fun (hom_ext _ (f' := LinearMap.id) fun g => by
    rw [comp_arrows]
    exact pure_congr _ fun β _ => (N β).one_comp hij (g β)) x

/-- The unit is neutral on the right. -/
theorem comp_one (S : Labels m) {i j : Fin (p + 1)} (hij : i ≤ j) (x : Carrier N S i j) :
    comp N S hij le_rfl x (one N S j) = x :=
  LinearMap.congr_fun (hom_ext _ (f := (comp N S hij le_rfl).flip (one N S j))
    (f' := LinearMap.id) fun g => by
    rw [LinearMap.flip_apply, comp_arrows]
    exact pure_congr _ fun β _ => (N β).comp_one hij (g β)) x

/-- Composition is associative. -/
theorem assoc (S : Labels m) {i j l n : Fin (p + 1)} (hij : i ≤ j) (hjl : j ≤ l) (hln : l ≤ n)
    (x : Carrier N S i j) (y : Carrier N S j l) (z : Carrier N S l n) :
    comp N S (hij.trans hjl) hln (comp N S hij hjl x y) z =
      comp N S hij (hjl.trans hln) x (comp N S hjl hln y z) := by
  have e : (comp N S hij hjl).compr₂ (comp N S (hij.trans hjl) hln) =
      (LinearMap.llcomp k _ _ _).flip (comp N S hjl hln) ∘ₗ
        (LinearMap.llcomp k _ _ _) ∘ₗ comp N S hij (hjl.trans hln) :=
    hom_ext _ fun a => hom_ext _ fun b => hom_ext _ fun c => by
      change comp N S (hij.trans hjl) hln (comp N S hij hjl (arrows N S a) (arrows N S b))
          (arrows N S c) =
        comp N S hij (hjl.trans hln) (arrows N S a)
          (comp N S hjl hln (arrows N S b) (arrows N S c))
      rw [comp_arrows, comp_arrows, comp_arrows, comp_arrows]
      exact pure_congr _ fun β _ => (N β).assoc hij hjl hln (a β) (b β) (c β)
  exact LinearMap.congr_fun (LinearMap.congr_fun₂ e x y) z

/-- The product along a partition, as a bilinear map. -/
def mul {S T U : Labels m} (h : IsPartition S T U) (i j : Fin (p + 1)) :
    Carrier N S i j →ₗ[k] Carrier N T i j →ₗ[k] Carrier N U i j :=
  (TensorProduct.mk k _ _).compr₂ (mulEquiv _ h).toLinearMap

/-- The product of pure tensors. -/
theorem mul_arrows {S T U : Labels m} (h : IsPartition S T U) {i j : Fin (p + 1)}
    (g : ∀ β, (N β).V i j) : mul N h i j (arrows N S g) (arrows N T g) = arrows N U g :=
  mulEquiv_pure (k := k) (fun β => (N β).V i j) h g

/-- The product of two pure tensors is pure. -/
theorem exists_mul_arrows {S T U : Labels m} (h : IsPartition S T U) {i j : Fin (p + 1)}
    (a b : ∀ β, (N β).V i j) :
    ∃ w, arrows N S a = arrows N S w ∧ arrows N T b = arrows N T w ∧
      mul N h i j (arrows N S a) (arrows N T b) = arrows N U w := by
  obtain ⟨w, ha, hb⟩ := exists_merge (fun β => (N β).V i j) h a b
  refine ⟨w, pure_congr _ ha, pure_congr _ hb, ?_⟩
  rw [arrows, arrows, pure_congr _ ha, pure_congr _ hb]
  exact mul_arrows N h w

/-- The product presents the tensor product over `k`. -/
theorem isBalanced_mul {S T U : Labels m} (h : IsPartition S T U) (i j : Fin (p + 1)) :
    IsBalanced (LinearMap.lsmul k (Carrier N S i j)).flip (LinearMap.lsmul k (Carrier N T i j))
      (mul N h i j) :=
  isBalanced_mk.comp_equiv (mulEquiv _ h)

/-- The product commutes with composition. -/
theorem interchange {S T U : Labels m} (h : IsPartition S T U) {i j l : Fin (p + 1)}
    (hij : i ≤ j) (hjl : j ≤ l) (x : Carrier N S i j) (y : Carrier N T i j)
    (x' : Carrier N S j l) (y' : Carrier N T j l) :
    comp N U hij hjl (mul N h i j x y) (mul N h j l x' y') =
      mul N h i l (comp N S hij hjl x x') (comp N T hij hjl y y') := by
  have e : ∀ a b a' b', comp N U hij hjl (mul N h i j (arrows N S a) (arrows N T b))
      (mul N h j l (arrows N S a') (arrows N T b')) =
      mul N h i l (comp N S hij hjl (arrows N S a) (arrows N S a'))
        (comp N T hij hjl (arrows N T b) (arrows N T b')) := fun a b a' b' => by
    obtain ⟨w, ha, hb, hw⟩ := exists_mul_arrows N h a b
    obtain ⟨w', ha', hb', hw'⟩ := exists_mul_arrows N h a' b'
    rw [hw, hw', ha, hb, ha', hb', comp_arrows, comp_arrows, comp_arrows, mul_arrows]
  have e₁ : ∀ b a' b', ∀ x, comp N U hij hjl (mul N h i j x (arrows N T b))
      (mul N h j l (arrows N S a') (arrows N T b')) =
      mul N h i l (comp N S hij hjl x (arrows N S a'))
        (comp N T hij hjl (arrows N T b) (arrows N T b')) := fun b a' b' =>
    LinearMap.congr_fun (hom_ext _
      (f := (comp N U hij hjl).flip (mul N h j l (arrows N S a') (arrows N T b')) ∘ₗ
        (mul N h i j).flip (arrows N T b))
      (f' := (mul N h i l).flip (comp N T hij hjl (arrows N T b) (arrows N T b')) ∘ₗ
        (comp N S hij hjl).flip (arrows N S a')) fun a => e a b a' b')
  have e₂ : ∀ a' b', ∀ y, comp N U hij hjl (mul N h i j x y)
      (mul N h j l (arrows N S a') (arrows N T b')) =
      mul N h i l (comp N S hij hjl x (arrows N S a'))
        (comp N T hij hjl y (arrows N T b')) := fun a' b' =>
    LinearMap.congr_fun (hom_ext _
      (f := (comp N U hij hjl).flip (mul N h j l (arrows N S a') (arrows N T b')) ∘ₗ
        mul N h i j x)
      (f' := mul N h i l (comp N S hij hjl x (arrows N S a')) ∘ₗ
        (comp N T hij hjl).flip (arrows N T b')) fun b => e₁ b a' b' x)
  have e₃ : ∀ b', ∀ x', comp N U hij hjl (mul N h i j x y)
      (mul N h j l x' (arrows N T b')) =
      mul N h i l (comp N S hij hjl x x')
        (comp N T hij hjl y (arrows N T b')) := fun b' =>
    LinearMap.congr_fun (hom_ext _
      (f := comp N U hij hjl (mul N h i j x y) ∘ₗ (mul N h j l).flip (arrows N T b'))
      (f' := (mul N h i l).flip (comp N T hij hjl y (arrows N T b')) ∘ₗ comp N S hij hjl x)
      fun a' => e₂ a' b' y)
  exact LinearMap.congr_fun (hom_ext _
    (f := comp N U hij hjl (mul N h i j x y) ∘ₗ mul N h j l x')
    (f' := mul N h i l (comp N S hij hjl x x') ∘ₗ comp N T hij hjl y) fun b' => e₃ b' x') y'

/-- The tensor product over one label is the factor. -/
def singleEquiv (β : Fin m) (i j : Fin (p + 1)) :
    Carrier N (Labels.single β) i j ≃ₗ[k] (N β).V i j :=
  haveI : Subsingleton (Labels.single β).Index :=
    ⟨fun a b => Subtype.ext (Fin.succ_injective m (a.2.trans b.2.symm))⟩
  PiTensorProduct.subsingletonEquiv
    (s := fun γ : (Labels.single β).Index => (N γ.1).V i j) ⟨β, rfl⟩

/-- The tensor product over one label on pure tensors. -/
theorem singleEquiv_arrows (β : Fin m) {i j : Fin (p + 1)} (g : ∀ γ, (N γ).V i j) :
    singleEquiv N β i j (arrows N (Labels.single β) g) = g β :=
  haveI : Subsingleton (Labels.single β).Index :=
    ⟨fun a b => Subtype.ext (Fin.succ_injective m (a.2.trans b.2.symm))⟩
  PiTensorProduct.subsingletonEquiv_apply_tprod _ _

/-- The composition over one label is that of the factor. -/
theorem singleEquiv_comp (β : Fin m) {i j l : Fin (p + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (x : Carrier N (Labels.single β) i j) (y : Carrier N (Labels.single β) j l) :
    singleEquiv N β i l (comp N (Labels.single β) hij hjl x y) =
      (N β).comp hij hjl (singleEquiv N β i j x) (singleEquiv N β j l y) := by
  have e : (comp N (Labels.single β) hij hjl).compr₂ (singleEquiv N β i l).toLinearMap =
      ((N β).comp hij hjl).compl₁₂ (singleEquiv N β i j).toLinearMap
        (singleEquiv N β j l).toLinearMap :=
    hom_ext _ fun a => hom_ext _ fun b => by
      change singleEquiv N β i l (comp N _ hij hjl (arrows N _ a) (arrows N _ b)) =
        (N β).comp hij hjl (singleEquiv N β i j (arrows N _ a))
          (singleEquiv N β j l (arrows N _ b))
      rw [comp_arrows, singleEquiv_arrows, singleEquiv_arrows, singleEquiv_arrows]
  exact LinearMap.congr_fun₂ e x y

/-- The tensor product over no label is the ground field. -/
def emptyEquiv (i j : Fin (p + 1)) : Carrier N (Labels.empty m) i j ≃ₗ[k] k :=
  haveI : IsEmpty (Labels.empty m).Index := ⟨fun a => a.2⟩
  PiTensorProduct.isEmptyEquiv _

/-- The tensor product over no label on pure tensors. -/
theorem emptyEquiv_arrows {i j : Fin (p + 1)} (g : ∀ γ, (N γ).V i j) :
    emptyEquiv N i j (arrows N (Labels.empty m) g) = 1 :=
  haveI : IsEmpty (Labels.empty m).Index := ⟨fun a => a.2⟩
  PiTensorProduct.isEmptyEquiv_apply_tprod (ι := (Labels.empty m).Index)
    (s := fun γ => (N γ.1).V i j) _

/-- The composition over no label is the multiplication of the ground field. -/
theorem emptyEquiv_comp {i j l : Fin (p + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (x : Carrier N (Labels.empty m) i j) (y : Carrier N (Labels.empty m) j l) :
    emptyEquiv N i l (comp N (Labels.empty m) hij hjl x y) =
      emptyEquiv N i j x * emptyEquiv N j l y := by
  have e : (comp N (Labels.empty m) hij hjl).compr₂ (emptyEquiv N i l).toLinearMap =
      (LinearMap.mul k k).compl₁₂ (emptyEquiv N i j).toLinearMap
        (emptyEquiv N j l).toLinearMap :=
    hom_ext _ fun a => hom_ext _ fun b => by
      change emptyEquiv N i l (comp N _ hij hjl (arrows N _ a) (arrows N _ b)) =
        emptyEquiv N i j (arrows N _ a) * emptyEquiv N j l (arrows N _ b)
      rw [comp_arrows, emptyEquiv_arrows, emptyEquiv_arrows, emptyEquiv_arrows, one_mul]
  exact LinearMap.congr_fun₂ e x y

/-- Composition is balanced over each set of labels. -/
theorem isBalanced_comp {i j l : Fin (p + 1)} (hij : i ≤ j) (hjl : j ≤ l) (S : Labels m) :
    IsBalanced (comp N S hij le_rfl) (comp N S le_rfl hjl) (comp N S hij hjl) := by
  suffices h : ∀ n, n ≤ m → ∀ S : Labels m, Below n S →
      IsBalanced (comp N S hij le_rfl) (comp N S le_rfl hjl) (comp N S hij hjl) from
    h m le_rfl S (below_self S)
  intro n
  induction n with
  | zero =>
    intro _ S hS
    obtain rfl := eq_empty_of_below_zero hS
    have hk : IsBalanced (LinearMap.mul k k) (LinearMap.mul k k) (LinearMap.mul k k) :=
      isBalanced_of_left_unit _ _ (1 : k) one_mul one_mul fun a b c => mul_assoc a b c
    exact hk.congr (emptyEquiv N i j).symm (emptyEquiv N j j).symm (emptyEquiv N j l).symm
      (emptyEquiv N i l).symm
      (fun _ _ => (emptyEquiv N i j).injective (by simp [emptyEquiv_comp]))
      (fun _ _ => (emptyEquiv N j l).injective (by simp [emptyEquiv_comp]))
      (fun _ _ => (emptyEquiv N i l).injective (by simp [emptyEquiv_comp]))
  | succ n ih =>
    intro hn S hS
    have hn' : n < m := hn
    by_cases hmem : S.1 (⟨n, hn'⟩ : Fin m).succ
    · have h := isPartition_erase hmem
      have h₁ : IsBalanced (comp N (single ⟨n, hn'⟩) hij le_rfl)
          (comp N (single ⟨n, hn'⟩) le_rfl hjl) (comp N (single ⟨n, hn'⟩) hij hjl) :=
        ((N ⟨n, hn'⟩).balanced hij hjl).congr (singleEquiv N _ i j).symm
          (singleEquiv N _ j j).symm (singleEquiv N _ j l).symm (singleEquiv N _ i l).symm
          (fun _ _ => (singleEquiv N _ i j).injective (by simp [singleEquiv_comp]))
          (fun _ _ => (singleEquiv N _ j l).injective (by simp [singleEquiv_comp]))
          (fun _ _ => (singleEquiv N _ i l).injective (by simp [singleEquiv_comp]))
      exact h₁.external (ih hn'.le (Labels.erase ⟨n, hn'⟩ S) hS.erase)
        (isBalanced_mul N h i j) (isBalanced_mul N h j j) (isBalanced_mul N h j l)
        (isBalanced_mul N h i l) (one N _ j) (one N _ j) (comp_one N _ hij) (comp_one N _ hij)
        (one_comp N _ hjl) (one_comp N _ hjl)
        (fun x y x' y' => interchange N h hij le_rfl x y x' y')
        (fun x y x' y' => interchange N h le_rfl hjl x y x' y')
        (fun x y x' y' => interchange N h hij hjl x y x' y')
    · exact ih (Nat.le_of_succ_le hn) S (hS.of_not_mem hmem)

end LabelTensor

/-- The model of the labels in a set: tensor products of the carriers, with units and
compositions factor by factor. -/
def tensorModel (S : Labels m) : ChainModel k p where
  V i j := LabelTensor.Carrier N S i j
  one := LabelTensor.one N S
  comp := LabelTensor.comp N S
  one_comp := LabelTensor.one_comp N S
  comp_one := LabelTensor.comp_one N S
  assoc := LabelTensor.assoc N S
  balanced hij hjl := LabelTensor.isBalanced_comp N hij hjl S

end StandardForms.AnySize.Algebras
