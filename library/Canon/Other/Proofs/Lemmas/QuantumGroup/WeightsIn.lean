import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Twist
import Canon.Other.Proofs.QuantumGroup.TiltingCategory.Level

/-!
# Tilting modules with weights in a subgroup

The tilting modules whose weights lie in a subgroup of the weight lattice contain the unit, are
closed under tensor products, duals and finite sums, and receive only zero maps from modules with
weights outside.

## Main statements

* `Canon.LusztigSpecialisation.weightsIn_isMonoidal`
* `Canon.LusztigSpecialisation.weightsIn_rightDual`
* `Canon.LusztigSpecialisation.weightsIn_biproduct`
* `Canon.LusztigSpecialisation.hom_eq_zero_of_weightsIn`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type} {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ : kˣ}

/-- If a set of weights carries all of a module then it contains every weight. -/
lemma mem_of_weightSpace_ne_bot {V : Type*} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    {S : Set (I → ℤ)} (h : ∀ x : V, x ∈ ⨆ ν ∈ S, weightSpace D ζ V ν) {μ : I → ℤ}
    (hμ : weightSpace D ζ V μ ≠ ⊥) : μ ∈ S := by
  by_contra hS
  exact hμ (disjoint_self.1 ((iSupIndep_weightSpace (D := D) (ζ := ζ) (V := V) μ).mono_right
    fun x _ => (iSup₂_le fun ν hν => le_iSup₂_of_le ν (fun e : ν = μ => hS (by rw [← e]; exact hν))
      le_rfl :
      (⨆ ν ∈ S, weightSpace D ζ V ν) ≤ _) (h x)))

variable (Λ : AddSubgroup (I → ℤ))

/-- The unit has weight zero. -/
lemma weightsIn_unit [(tiltingModules D ζ).IsMonoidal] :
    weightsIn D ζ (Λ : Set (I → ℤ)) (𝟙_ (tiltingModules D ζ).FullSubcategory) :=
  fun _ hμ => mem_of_weightSpace_ne_bot
    (fun x => Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem Λ.zero_mem
      (mem_weightSpace_unit x))) hμ

/-- The weights of a tensor product are sums of weights of the factors. -/
lemma exists_add_eq_of_weightSpace_tensorObj [(tiltingModules D ζ).IsMonoidal]
    {X Y : (tiltingModules D ζ).FullSubcategory} {μ : I → ℤ}
    (hμ : weightSpace D ζ (X ⊗ Y).obj μ ≠ ⊥) :
    ∃ a b, weightSpace D ζ X.obj a ≠ ⊥ ∧ weightSpace D ζ Y.obj b ≠ ⊥ ∧ a + b = μ := by
  let S : Set (I → ℤ) :=
    {ν | ∃ a b, weightSpace D ζ X.obj a ≠ ⊥ ∧ weightSpace D ζ Y.obj b ≠ ⊥ ∧ a + b = ν}
  refine (mem_of_weightSpace_ne_bot ?_ hμ : μ ∈ S)
  show ∀ t : TensorProduct k X.obj Y.obj, t ∈ (⨆ ν ∈ S,
    weightSpace D ζ (X.obj ⊗ Y.obj : FinDimModule k (LusztigSpecialisation D ζ)) ν : Submodule k _)
  intro t
  induction t with
  | zero => exact zero_mem _
  | add t t' ht ht' => exact add_mem ht ht'
  | tmul x y =>
    have hx : x ∈ ⨆ a, weightSpace D ζ X.obj a := by rw [X.property.1]; trivial
    have hy : y ∈ ⨆ b, weightSpace D ζ Y.obj b := by rw [Y.property.1]; trivial
    induction hx using Submodule.iSup_induction' with
    | mem a x hx =>
      induction hy using Submodule.iSup_induction' with
      | mem b y hy =>
        rcases eq_or_ne x 0 with rfl | hx0
        · rw [TensorProduct.zero_tmul]; exact zero_mem _
        rcases eq_or_ne y 0 with rfl | hy0
        · rw [TensorProduct.tmul_zero]; exact zero_mem _
        exact Submodule.mem_iSup_of_mem (a + b) (Submodule.mem_iSup_of_mem
          ⟨a, b, (Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩,
            (Submodule.ne_bot_iff _).2 ⟨y, hy, hy0⟩, rfl⟩ (tmul_mem_weightSpace hx hy))
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add y y' _ _ h h' => rw [TensorProduct.tmul_add]; exact add_mem h h'
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add x x' _ _ h h' => rw [TensorProduct.add_tmul]; exact add_mem h h'

/-- Weights in a subgroup are preserved by tensor products. -/
lemma weightsIn_tensorObj [(tiltingModules D ζ).IsMonoidal]
    {X Y : (tiltingModules D ζ).FullSubcategory} (hX : weightsIn D ζ (Λ : Set (I → ℤ)) X)
    (hY : weightsIn D ζ (Λ : Set (I → ℤ)) Y) : weightsIn D ζ (Λ : Set (I → ℤ)) (X ⊗ Y) :=
  fun _ hμ => by
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_add_eq_of_weightSpace_tensorObj hμ
    exact Λ.add_mem (hX a ha) (hY b hb)

/-- Weights in a subgroup give a monoidal class. -/
theorem weightsIn_isMonoidal [(tiltingModules D ζ).IsMonoidal] :
    (weightsIn D ζ (Λ : Set (I → ℤ))).IsMonoidal where
  prop_unit := weightsIn_unit Λ
  prop_tensor := fun _ _ hX hY => weightsIn_tensorObj Λ hX hY

/-- The weights of the dual are the negatives. -/
theorem weightsIn_rightDual [(tiltingModules D ζ).IsMonoidal]
    [IsClosedUnderRightDuals (tiltingModules D ζ)] {X : (tiltingModules D ζ).FullSubcategory}
    (hX : weightsIn D ζ (Λ : Set (I → ℤ)) X) :
    weightsIn D ζ (Λ : Set (I → ℤ)) (DualClosed.dualObj (tiltingModules D ζ) X) := by
  intro μ hμ
  obtain ⟨φ, hφ, hφ0⟩ := (Submodule.ne_bot_iff _).1 hμ
  by_contra hΛ
  refine hφ0 (ext_weight (V := X.obj) X.property.1 (f := (_ : Module.Dual k X.obj))
    (g := (0 : Module.Dual k X.obj)) fun a x hx => ?_)
  rcases eq_or_ne x 0 with rfl | hx0
  · exact (map_zero _).trans (map_zero _).symm
  refine (dual_apply_eq_zero hφ hx fun h => hΛ ?_).trans (LinearMap.zero_apply x).symm
  rw [eq_neg_of_add_eq_zero_left h]
  exact Λ.neg_mem (hX a ((Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩))

/-- A morphism from a module without weights in a set to one with all weights in it is zero. -/
theorem hom_eq_zero_of_weightsIn {S : Set (I → ℤ)} {W X : (tiltingModules D ζ).FullSubcategory}
    (hW : ∀ μ ∈ S, weightSpace D ζ W.obj μ = ⊥) (hX : weightsIn D ζ S X) (f : W ⟶ X) : f = 0 :=
  ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
    ext_weight W.property.1 fun μ v hv => by
      show f.hom.hom.hom.hom v = 0
      by_contra h0
      have hv' : weightSpace D ζ X.obj μ ≠ ⊥ :=
        (Submodule.ne_bot_iff _).2 ⟨_, hom_mem_weightSpace f.hom hv, h0⟩
      rw [hW μ (hX μ hv'), Submodule.mem_bot] at hv
      exact h0 (by rw [hv, map_zero])

open Limits in
/-- Finite sums of modules with weights in a subgroup have weights in it. -/
theorem weightsIn_biproduct [HasFiniteBiproducts (tiltingModules D ζ).FullSubcategory]
    {J : Type} [Fintype J] (f : J → (tiltingModules D ζ).FullSubcategory)
    (h : ∀ j, weightsIn D ζ (Λ : Set (I → ℤ)) (f j)) :
    weightsIn D ζ (Λ : Set (I → ℤ)) (⨁ f) := by
  intro μ hμ
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
  by_contra hΛ
  refine hx0 ?_
  have e := congrArg (fun g : ⨁ f ⟶ ⨁ f => g.hom.hom.hom.hom x) (biproduct.total (f := f)).symm
  have hz : ∀ j, (biproduct.π f j).hom.hom.hom.hom x = 0 := fun j => by
    by_contra h0
    exact hΛ (h j μ ((Submodule.ne_bot_iff _).2 ⟨_, hom_mem_weightSpace _ hx, h0⟩))
  let F : (⨁ f ⟶ ⨁ f) →+ (⨁ f).obj :=
    { toFun := fun g => g.hom.hom.hom.hom x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  calc x = F (𝟙 (⨁ f)) := rfl
    _ = ∑ j, F (biproduct.π f j ≫ biproduct.ι f j) := by rw [← map_sum, biproduct.total]
    _ = 0 := Finset.sum_eq_zero fun j _ => by
      show (biproduct.ι f j).hom.hom.hom.hom ((biproduct.π f j).hom.hom.hom.hom x) = 0
      rw [hz j, map_zero]

end Canon.LusztigSpecialisation

end
