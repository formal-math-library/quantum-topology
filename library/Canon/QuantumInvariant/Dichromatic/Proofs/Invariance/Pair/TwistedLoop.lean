/-
The twisted Kirby colour in a pre-modular category.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.Algebra
import Canon.Other.Proofs.Lemmas.Category.Modular.HandleLoop
import Canon.Other.Proofs.Lemmas.Category.Reversed
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ColourInvariance

/-!
# The twisted Kirby colour in a pre-modular category

The loop in the colour `∑ θ(U) ^ (±1) dim U • U` round an object is the Gauss sum of the sign times
the twist to the power `∓1`. No invertibility of the S-matrix enters: the identity for the inverse
twist is the one for the twist read in the category with the reverse braiding, where a loop round
a strand is a loop round the dual strand.

## Main results

* `HandleCalculus.sum_twist_inv_mul_qdim_mul_sMatrix`: a column of the S-matrix against the
  inversely twisted dimensions.
* `HandleCalculus.sum_zpow_twist_qdim_smul_monodromy`: the loop round an object.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon (SimpleClass HasScalarEnd_o qdim twistScalar rightPartialTrace)

namespace HandleCalculus

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- The trace of the inverse double braiding with a simple colour is the Hopf link of the dual
colour. -/
theorem endScalar_catTrace_inv_monodromy {X U : C} [Simple X] [HasScalarEnd_o k X]
    [HasScalarEnd_o k U] (φ : U ≅ (Xᘁ : C)) (Y : C) :
    Canon.endScalar k (Canon.catTrace ((β_ Y X).inv ≫ (β_ X Y).inv)) =
      Canon.hopfLinkScalar k U Y := by
  let e : U ⊗ X ⟶ 𝟙_ C := φ.hom ▷ X ≫ ε_ X (Xᘁ : C)
  have hq : qdim k U = qdim k X :=
    (Canon.qdim_congr φ).trans (Canon.qdim_rightDual X)
  have he : e ≠ 0 := fun h => by
    refine id_nonzero X ?_
    have h' : ε_ X (Xᘁ : C) = 0 := by
      rw [← cancel_epi (φ.hom ▷ X), Limits.comp_zero]; exact h
    have z := ExactPairing.evaluation_coevaluation (X := X) (Y := (Xᘁ : C))
    rw [h'] at z
    simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero] at z
    calc 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
      _ = 0 := by rw [← z]; simp
  set f := rightPartialTrace Y ((β_ Y X).inv ≫ (β_ X Y).inv)
  have h := Canon.rightPartialTrace_inv_monodromy_comp Y e
  rw [Canon.rightPartialTrace_monodromy k, ← Canon.endScalar_smul_id (k := k)
    (rightPartialTrace Y ((β_ Y X).inv ≫ (β_ X Y).inv)), MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight] at h
  simp only [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Linear.smul_comp,
    Category.id_comp] at h
  have hc : Canon.endScalar k f = Canon.loopScalar k U Y := by
    by_contra hne
    have h0 : (Canon.endScalar k f - Canon.loopScalar k U Y) • e = 0 := by
      rw [sub_smul, h, sub_self]
    exact he ((smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne))
  rw [Canon.hopfLinkScalar_eq_loopScalar_mul, hq, ← hc]
  rw [Canon.catTrace_tensor_eq]
  exact (congrArg (fun g => Canon.endScalar k (Canon.catTrace g))
    (Canon.endScalar_smul_id (k := k) f).symm).trans (Canon.catTrace_eq_smul_qdim _)

/-- A column of the S-matrix against the inversely twisted dimensions. -/
theorem sum_twist_inv_mul_qdim_mul_sMatrix [Finite (SimpleClass C)] (Y : SimpleClass C) :
    ∑ X : SimpleClass C, (twistScalar k X.rep)⁻¹ * qdim k X.rep * Canon.sMatrix k C X Y =
      twistScalar k Y.rep * qdim k Y.rep * Canon.gaussSumInv k C := by
  classical
  obtain ⟨t, ht⟩ := Canon.exists_dualPermutation k C
  let _ : Canon.IsFusionCategory k (Canon.Reversed C) :=
    inferInstanceAs (Canon.IsFusionCategory k C)
  let _ : Finite (SimpleClass (Canon.Reversed C)) := inferInstanceAs (Finite (SimpleClass C))
  let _ : HasScalarEnd_o k (𝟙_ (Canon.Reversed C)) :=
    inferInstanceAs (HasScalarEnd_o k (𝟙_ C))
  have hC : ∀ s : SimpleClass C, HasScalarEnd_o k s.rep := inferInstance
  let _ : ∀ s : SimpleClass (Canon.Reversed C), HasScalarEnd_o k s.rep := fun s => hC s
  let r : SimpleClass C → SimpleClass (Canon.Reversed C) := fun s => s
  have hθ : ∀ s : SimpleClass C, twistScalar k (r s).rep = (twistScalar k s.rep)⁻¹ := fun s => by
    refine eq_inv_of_mul_eq_one_left ?_
    show Canon.endScalar k (Canon.RibbonCategory.twist s.rep).inv *
      Canon.endScalar k (Canon.RibbonCategory.twist s.rep).hom = 1
    rw [← Canon.endScalar_comp, Iso.inv_hom_id, Canon.endScalar_id]
  have hd : ∀ s : SimpleClass C, qdim k (r s).rep = qdim k s.rep := fun s =>
    congrArg (Canon.endScalar k) ((Canon.catTrace_id (C := Canon.Reversed C) (r s).rep).symm.trans
      ((Canon.Reversed.catTrace_eq C (𝟙 s.rep)).trans (Canon.catTrace_id s.rep)))
  have hg : Canon.gaussSum k (Canon.Reversed C) = Canon.gaussSumInv k C :=
    Finset.sum_bij' (fun s _ => s) (fun s _ => r s) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl)
      fun s _ => congrArg₂ (fun a b : k => a * b ^ 2) (hθ s) (hd s)
  have h := Canon.sum_twist_mul_qdim_mul_sMatrix (k := k) (C := Canon.Reversed C) (r Y)
  rw [hg, hθ Y, hd Y] at h
  refine mul_right_cancel₀ (inv_ne_zero (Canon.twistScalar_ne_zero (k := k) Y.rep))
    (Eq.trans ?_ (h.trans ?_))
  · refine congrArg (· * _) ?_
    refine (Fintype.sum_equiv t _ _ fun s => ?_).symm
    obtain ⟨φ⟩ := ht s
    have : Simple (s.repᘁ : C) := Simple.of_iso φ.symm
    have : HasScalarEnd_o k (s.repᘁ : C) := ⟨by
      convert (Linear.homCongr k φ φ).bijective.comp
        (hC (t s)).bijective_smul_id using 1
      funext c
      simp [Linear.homCongr_apply]⟩
    rw [hθ, hd, Canon.twistScalar_congr (k := k) φ, Canon.twistScalar_rightDual,
      Canon.qdim_congr φ, Canon.qdim_rightDual]
    refine congrArg (HMul.hMul _) (Eq.trans ?_ (endScalar_catTrace_inv_monodromy φ Y.rep))
    exact congrArg (fun a : 𝟙_ C ⟶ 𝟙_ C => Canon.endScalar k a) (Canon.Reversed.catTrace_eq C ((β_ Y.rep s.rep).inv ≫ (β_ s.rep Y.rep).inv))
  · have := Canon.twistScalar_ne_zero (k := k) Y.rep
    field_simp

/-- **The loop in a twisted Kirby colour.** Round any object it is the Gauss sum of the sign times
the opposite power of the twist. -/
theorem sum_zpow_twist_qdim_smul_monodromy [Fintype (SimpleClass C)] (o : Bool) (S : C) :
    ∑ s : SimpleClass C,
        ((bif o then twistScalar k s.rep else (twistScalar k s.rep)⁻¹) * qdim k s.rep) •
          rightPartialTrace s.rep ((β_ S s.rep).hom ≫ (β_ s.rep S).hom) =
      (bif o then Canon.gaussSum k C else Canon.gaussSumInv k C) •
        (bif o then (Canon.RibbonCategory.twist S).inv
          else (Canon.RibbonCategory.twist S).hom) := by
  classical
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := Canon.simple_unit k (C := C)
  let θ' : ∀ U : C, U ⟶ U := fun U => bif o then (Canon.RibbonCategory.twist U).inv
    else (Canon.RibbonCategory.twist U).hom
  have hn : ∀ {U V : C} (f : U ⟶ V), f ≫ θ' V = θ' U ≫ f := fun f => by
    cases o
    · exact Canon.RibbonCategory.twist_naturality f
    · exact Canon.Reversed.twist_inv_naturality C f
  rw [← sub_eq_zero]
  refine (Canon.isCompleteSimpleFamily_rep k).eq_zero_of_forall_comp_left fun t p => ?_
  rw [Preadditive.comp_sub, sub_eq_zero,
    Canon.RibbonValue.sum_smul_monodromyTrace_naturality]
  show _ = p ≫ (_ • θ' _)
  rw [Linear.comp_smul, hn, ← Linear.smul_comp]
  refine congrArg (· ≫ p) ?_
  have hθ : θ' t.rep =
      (bif o then (twistScalar k t.rep)⁻¹ else twistScalar k t.rep) • 𝟙 t.rep := by
    cases o
    · exact Canon.twist_eq_smul (k := k) t.rep
    · show (Canon.RibbonCategory.twist t.rep).inv = (twistScalar k t.rep)⁻¹ • _
      rw [← cancel_mono (Canon.RibbonCategory.twist t.rep).hom, Iso.inv_hom_id,
        Canon.twist_eq_smul (k := k) t.rep, Linear.smul_comp, Category.id_comp, smul_smul,
        inv_mul_cancel₀ (Canon.twistScalar_ne_zero _), one_smul]
  simp only [Canon.rightPartialTrace_monodromy k, hθ, smul_smul, ← Finset.sum_smul]
  refine congrArg (· • 𝟙 t.rep)
    (mul_right_cancel₀ (Canon.qdim_ne_zero (k := k) t.rep (id_nonzero _)) ?_)
  rw [Finset.sum_mul]
  simp only [mul_assoc, ← Canon.hopfLinkScalar_eq_loopScalar_mul]
  simp only [← mul_assoc, Canon.hopfLinkScalar_comm (k := k) t.rep]
  cases o
  · refine (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans
      ((sum_twist_inv_mul_qdim_mul_sMatrix t).trans ?_)
    simp only [cond_false]
    ring
  · refine mul_right_cancel₀ (Canon.twistScalar_ne_zero (k := k) t.rep)
      ((congrArg (· * _) (Finset.sum_congr (by ext; simp) fun _ _ => rfl)).trans
        ((Canon.sum_twist_mul_qdim_mul_sMatrix (k := k) t).trans ?_))
    have := Canon.twistScalar_ne_zero (k := k) t.rep
    simp only [cond_true]
    field_simp

end HandleCalculus

end
