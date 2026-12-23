/-
The state space of the Reshetikhin–Turaev theory as a sum over colourings of the handles.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ClosedValue.Blocks.Formulas
import Canon.ReshetikhinTuraev.StateSpace
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The handle object as a sum of coloured pairs

The `g`-th power of `H = ⨁ V ⊗ Vᘁ` is the sum, over the colourings of `g` pairs by simple
classes, of the words `V₀ ⊗ V₀ᘁ ⊗ V₁ ⊗ ⋯`.  So the space `Hom(𝟙, H^{⊗ g})` is the sum of the
spaces of morphisms into these words.

## Main results

* `BordismPresentation.Comparison.exists_handleWord_projections`: the projections and inclusions.
* `BordismPresentation.Comparison.nonempty_stateSpace_equiv_blocks`: the space as a sum of blocks.
-/

open CategoryTheory MonoidalCategory Limits TensorCat
open ReshetikhinTuraev ReshetikhinTuraev.ExtendedTheory

universe w v u

noncomputable section

namespace BordismPresentation.Comparison

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]
  [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)]

omit [BraidedCategory C] in
/-- The power of the handle object has a projection to and an inclusion of every coloured word,
orthogonal and exhausting it. -/
theorem exists_handleWord_projections [DecidableEq (TensorCat.SimpleClass C)] (g : ℕ) :
    ∃ (p : ∀ i : Fin g → TensorCat.SimpleClass C, BraidRep.tensorPow (handleObject C) g ⟶
          tensorWord (pairWord (fun a : TensorCat.SimpleClass C => a.out) i))
      (s : ∀ i : Fin g → TensorCat.SimpleClass C,
          tensorWord (pairWord (fun a : TensorCat.SimpleClass C => a.out) i) ⟶
            BraidRep.tensorPow (handleObject C) g),
      (∀ i, s i ≫ p i = 𝟙 _) ∧ (∀ i j, j ≠ i → s i ≫ p j = 0) ∧ ∑ i, p i ≫ s i = 𝟙 _ := by
  induction g with
  | zero =>
    refine ⟨fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => Category.id_comp _,
      fun i j h => (h (Subsingleton.elim _ _)).elim, ?_⟩
    rw [Fintype.sum_unique]
    exact Category.id_comp _
  | succ g ih =>
    obtain ⟨p, s, hid, hne, htot⟩ := ih
    let T := BraidRep.tensorPow (handleObject C) g
    let X : TensorCat.SimpleClass C → C := fun a => a.out ⊗ (a.out)ᘁ
    let W : (Fin g → TensorCat.SimpleClass C) → C := fun i =>
      tensorWord (pairWord (fun a : TensorCat.SimpleClass C => a.out) i)
    let P : ∀ (a : TensorCat.SimpleClass C) (i), (⨁ X) ⊗ T ⟶ X a ⊗ W i := fun a i =>
      biproduct.π X a ⊗ₘ p i
    let S : ∀ (a : TensorCat.SimpleClass C) (i), X a ⊗ W i ⟶ (⨁ X) ⊗ T := fun a i =>
      biproduct.ι X a ⊗ₘ s i
    have hPS : ∀ a i b j, S a i ≫ P b j = (biproduct.ι X a ≫ biproduct.π X b) ⊗ₘ (s i ≫ p j) :=
      fun a i b j => MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _
    refine ⟨fun i => P (i 0) (fun j => i j.succ) ≫ (α_ _ _ _).hom,
      fun i => (α_ _ _ _).inv ≫ S (i 0) fun j => i j.succ, fun i => ?_, fun i j hij => ?_, ?_⟩
    · show ((α_ _ _ _).inv ≫ S _ _) ≫ P _ _ ≫ (α_ _ _ _).hom = 𝟙 _
      rw [Category.assoc, reassoc_of% (hPS (i 0) (fun j => i j.succ) (i 0) (fun j => i j.succ)),
        biproduct.ι_π_self, hid]
      simp [X, W]
    · show ((α_ _ _ _).inv ≫ S _ _) ≫ P _ _ ≫ (α_ _ _ _).hom = 0
      rw [Category.assoc, reassoc_of% (hPS (i 0) (fun j => i j.succ) (j 0) (fun n => j n.succ))]
      by_cases h : i 0 = j 0
      · have h' : (fun n : Fin g => j n.succ) ≠ fun n => i n.succ := fun e =>
          hij (funext (Fin.cases h.symm (congrFun e)))
        rw [hne _ _ h', MonoidalPreadditive.tensor_zero]
        simp
      · rw [biproduct.ι_π_ne X h, MonoidalPreadditive.zero_tensor]
        simp
    · show ∑ i : Fin (g + 1) → TensorCat.SimpleClass C,
          (P (i 0) (fun j => i j.succ) ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv ≫ S (i 0) (fun j => i j.succ) = 𝟙 ((⨁ X) ⊗ T)
      have hsum : ∑ a : TensorCat.SimpleClass C, ∑ i, P a i ≫ S a i =
          𝟙 ((⨁ X) ⊗ T) := by
        simp only [P, S, MonoidalCategory.tensorHom_comp_tensorHom]
        simp only [← tensor_sum, ← sum_tensor, htot]
        rw [show ∑ j, biproduct.π X j ≫ biproduct.ι X j = 𝟙 (⨁ X) from
          biproduct.hom_ext _ _ fun a => by simp [Preadditive.sum_comp, biproduct.ι_π, comp_dite]]
        exact MonoidalCategory.id_tensorHom_id _ _
      refine Eq.trans ?_ hsum
      rw [← (Fin.consEquiv fun _ : Fin (g + 1) => TensorCat.SimpleClass C).sum_comp,
        Fintype.sum_prod_type]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rfl

omit [BraidedCategory C] in
/-- The state space of genus `g` is the sum of the spaces of the coloured words. -/
theorem nonempty_stateSpace_equiv_blocks [MonoidalLinear k C]
    [DecidableEq (TensorCat.SimpleClass C)] (g : ℕ) :
    Nonempty (stateSpace k C g ≃ₗ[k] DirectSum (Fin g → TensorCat.SimpleClass C) fun i =>
      𝟙_ C ⟶ tensorWord (pairWord (fun a : TensorCat.SimpleClass C => a.out) i)) := by
  obtain ⟨p, s, hid, hne, htot⟩ := exists_handleWord_projections (C := C) g
  let L : (𝟙_ C ⟶ BraidRep.tensorPow (handleObject C) g) ≃ₗ[k] ∀ i : Fin g → TensorCat.SimpleClass C,
      𝟙_ C ⟶ tensorWord (pairWord (fun a : TensorCat.SimpleClass C => a.out) i) :=
    { toFun := fun u i => u ≫ p i
      map_add' := fun u u' => funext fun i => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c u => funext fun i => Linear.smul_comp _ _ _ _ _ _
      invFun := fun f => ∑ i, f i ≫ s i
      left_inv := fun u => by
        simp only [Category.assoc, ← Preadditive.comp_sum, htot, Category.comp_id]
      right_inv := fun f => funext fun j => by
        simp only [Preadditive.sum_comp, Category.assoc]
        rw [Fintype.sum_eq_single j fun i hi => by rw [hne i j (Ne.symm hi), comp_zero], hid,
          Category.comp_id] }
  exact ⟨L ≪≫ₗ (DirectSum.linearEquivFunOnFintype k _ _).symm⟩

end BordismPresentation.Comparison

end
