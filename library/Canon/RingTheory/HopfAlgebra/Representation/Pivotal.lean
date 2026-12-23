import Canon.RingTheory.HopfAlgebra.Representation.Rigid
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic


universe u v
open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HopfAlgebra.FDRep

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

noncomputable def pivotalStructure (g : PivotalElement k U) :
    MonoidalCategory.PivotalStructure (FDRep k U) where
  iso X := isoMk (X := X) (Y := (Xᘁ)ᘁ)
    ((LinearEquiv.ofLinearMap (re₁₂ := RingHomInvPair.ids) (re₂₁ := RingHomInvPair.ids)
      (X.ρ g.val) (X.ρ (antipode k g.val))
      (by rw [← Module.End.mul_eq_comp, ← map_mul, g.isGroupLikeElem.mul_antipode_cancel,
        map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, g.isGroupLikeElem.antipode_mul_cancel,
        map_one]; rfl)).trans (Module.evalEquiv k X)) fun a => by
    have hg : g.val * a = antipode k (antipode k a) * g.val := by
      rw [g.antipode_antipode, mul_assoc (g.val * a), g.isGroupLikeElem.antipode_mul_cancel,
        mul_one]
    refine LinearMap.ext fun x => LinearMap.ext fun φ : Module.Dual k X => ?_
    have h := LinearMap.congr_fun (congrArg X.ρ hg) x
    rw [map_mul, map_mul] at h
    exact congrArg φ h
  naturality {X Y} f := by
    have mate {A B : FDRep k U} (h : A ⟶ B) : (hᘁ).toLinearMap = h.toLinearMap.dualMap :=
      LinearMap.ext fun φ => LinearMap.ext fun a =>
        congrArg (fun m : Bᘁ ⊗ A ⟶ 𝟙_ (FDRep k U) => m.toLinearMap (φ ⊗ₜ a))
          (rightAdjointMate_comp_evaluation h)
    refine Hom.ext ?_
    change _ ∘ₗ f.toLinearMap = ((fᘁ)ᘁ).toLinearMap ∘ₗ _
    rw [mate, mate]
    refine LinearMap.ext fun x => LinearMap.ext fun φ : Module.Dual k Y => ?_
    exact congrArg φ (LinearMap.congr_fun (f.comm g.val) x).symm
  tensor X Y := by
    have mate {A B : FDRep k U} (h : A ⟶ B) : (hᘁ).toLinearMap = h.toLinearMap.dualMap :=
      LinearMap.ext fun φ => LinearMap.ext fun a =>
        congrArg (fun m : Bᘁ ⊗ A ⟶ 𝟙_ (FDRep k U) => m.toLinearMap (φ ⊗ₜ a))
          (rightAdjointMate_comp_evaluation h)
    have hinv (A B : FDRep k U) (ψ : Module.Dual k B) (χ : Module.Dual k A) (a : A) (b : B) :
        DFunLike.coe (F := Module.Dual k ↥(A ⊗ B))
          ((rightDualTensorIso A B).inv.toLinearMap (ψ ⊗ₜ χ)) (a ⊗ₜ b) = χ a * ψ b := by
      have hP : ((rightDualTensorIso A B).hom ▷ (A ⊗ B)) ≫ ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ) =
          ε_ (A ⊗ B) (A ⊗ B)ᘁ := by
        have := @rightAdjointMate_comp_evaluation _ _ _ (A ⊗ B) (A ⊗ B) ⟨Bᘁ ⊗ Aᘁ⟩
          ⟨(A ⊗ B)ᘁ⟩ (𝟙 _)
        rw [whiskerLeft_id, Category.id_comp] at this
        exact this
      have hP' : ((rightDualTensorIso A B).inv ▷ (A ⊗ B)) ≫ ε_ (A ⊗ B) (A ⊗ B)ᘁ =
          ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ) := by
        rw [← hP, inv_hom_whiskerRight_assoc]
      refine (congrArg (fun m : (Bᘁ ⊗ Aᘁ) ⊗ (A ⊗ B) ⟶ 𝟙_ (FDRep k U) =>
        m.toLinearMap ((ψ ⊗ₜ χ) ⊗ₜ (a ⊗ₜ b))) hP').trans ?_
      change ψ (χ a • b) = χ a * ψ b
      rw [map_smul, smul_eq_mul]
    have hL (x : X) (y : Y) : (X ⊗ Y).ρ g.val (x ⊗ₜ y) = X.ρ g.val x ⊗ₜ Y.ρ g.val y := by
      change Module.endTensorEndAlgHom
        (Algebra.TensorProduct.map X.ρ Y.ρ (Coalgebra.comul (R := k) g.val)) (x ⊗ₜ[k] y) = _
      rw [g.isGroupLikeElem.comul_eq_tmul_self, Algebra.TensorProduct.map_tmul,
        Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    refine Hom.ext (TensorProduct.ext' fun x y => TensorProduct.ext' fun (ψ : Module.Dual k Y)
      (χ : Module.Dual k X) => ?_)
    change DFunLike.coe (F := Module.Dual k ↥(Yᘁ ⊗ Xᘁ))
        (((rightDualTensorIso X Y).invᘁ).toLinearMap
          (Module.Dual.eval k ↥(X ⊗ Y) ((X ⊗ Y).ρ g.val (x ⊗ₜ y)))) _ =
      DFunLike.coe (F := Module.Dual k ↥(Yᘁ ⊗ Xᘁ))
        ((rightDualTensorIso Yᘁ Xᘁ).inv.toLinearMap
          (Module.Dual.eval k X (X.ρ g.val x) ⊗ₜ Module.Dual.eval k Y (Y.ρ g.val y))) _
    rw [mate, hL]
    exact ((hinv X Y ψ χ (X.ρ g.val x) (Y.ρ g.val y)).trans (mul_comm _ _)).trans
      (hinv Yᘁ Xᘁ (Module.Dual.eval k X (X.ρ g.val x)) (Module.Dual.eval k Y (Y.ρ g.val y))
        ψ χ).symm

end HopfAlgebra.FDRep
