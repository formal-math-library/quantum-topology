import Canon.RingTheory.HopfAlgebra.Representation.Monoidal
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic


universe u v
open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HopfAlgebra
variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {R : U ⊗[k] U}
open FDRep (act act₃)

namespace FDRep

noncomputable def rMatrixSwapIso (hR : IsQuasitriangular R) (X Y : FDRep k U) : X ⊗ Y ≅ Y ⊗ X :=
  isoMk (X := X.tensor Y) (Y := Y.tensor X) ((LinearMap.GeneralLinearGroup.toLinearEquiv
    (Units.map (act X Y).toMonoidHom hR.isUnit.unit)).trans (TensorProduct.comm k X Y)) fun a => by
  have hc (t : U ⊗[k] U) : (TensorProduct.comm k X Y).toLinearMap ∘ₗ act X Y
      (TensorProduct.comm k U U t) = act Y X t ∘ₗ (TensorProduct.comm k X Y).toLinearMap := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | tmul b c =>
      refine TensorProduct.ext' fun x y => ?_
      simp only [act, TensorProduct.comm_tmul, AlgHom.coe_comp, Function.comp_apply,
        Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, LinearMap.coe_comp,
        LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.map_tmul]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  change (TensorProduct.comm k X Y).toLinearMap ∘ₗ act X Y R ∘ₗ act X Y (Coalgebra.comul a) =
    act Y X (Coalgebra.comul a) ∘ₗ (TensorProduct.comm k X Y).toLinearMap ∘ₗ act X Y R
  rw [← Module.End.mul_eq_comp, ← map_mul, ← hR.comul_op, map_mul, Module.End.mul_eq_comp,
    ← LinearMap.comp_assoc, hc, LinearMap.comp_assoc]

end FDRep

def BraidedFDRep (_ : IsQuasitriangular R) : Type _ := FDRep k U

namespace BraidedFDRep
variable (hR : IsQuasitriangular R)

instance : Category (BraidedFDRep hR) := inferInstanceAs (Category (FDRep k U))

noncomputable instance : MonoidalCategory (BraidedFDRep hR) :=
  inferInstanceAs (MonoidalCategory (FDRep k U))

instance : Preadditive (BraidedFDRep hR) := inferInstanceAs (Preadditive (FDRep k U))

instance : Linear k (BraidedFDRep hR) := inferInstanceAs (Linear k (FDRep k U))

instance : MonoidalPreadditive (BraidedFDRep hR) :=
  inferInstanceAs (MonoidalPreadditive (FDRep k U))

instance : MonoidalLinear k (BraidedFDRep hR) :=
  inferInstanceAs (MonoidalLinear k (FDRep k U))

open Algebra.TensorProduct (includeLeft includeRight) in
noncomputable instance : BraidedCategory (BraidedFDRep hR) := by
  have hn {X X' Y Y' : FDRep k U} (f : X ⟶ X') (g : Y ⟶ Y') (t : U ⊗[k] U) : act X' Y' t ∘ₗ
      TensorProduct.map f.toLinearMap g.toLinearMap =
        TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ act X Y t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | tmul b c =>
      refine TensorProduct.ext' fun x y => ?_
      have hf := LinearMap.congr_fun (f.comm b) x
      have hg := LinearMap.congr_fun (g.comm c) y
      simp only [LinearMap.comp_apply] at hf hg
      simp only [act, AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.map_tmul,
        Module.endTensorEndAlgHom_apply, LinearMap.coe_comp, TensorProduct.map_tmul,
        TensorProduct.AlgebraTensorModule.map_tmul, hf, hg]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  have hnat {X X' Y Y' : FDRep k U} (f : X ⟶ X') (g : Y ⟶ Y') :
      ((TensorProduct.comm k X' Y').toLinearMap ∘ₗ act X' Y' R) ∘ₗ
        TensorProduct.map f.toLinearMap g.toLinearMap = TensorProduct.map g.toLinearMap
          f.toLinearMap ∘ₗ (TensorProduct.comm k X Y).toLinearMap ∘ₗ act X Y R := by
    rw [LinearMap.comp_assoc, hn, ← LinearMap.comp_assoc,
      show (TensorProduct.comm k X' Y').toLinearMap ∘ₗ TensorProduct.map f.toLinearMap
        g.toLinearMap = TensorProduct.map g.toLinearMap f.toLinearMap ∘ₗ
          (TensorProduct.comm k X Y).toLinearMap from TensorProduct.ext' fun _ _ => rfl,
      LinearMap.comp_assoc]
  have hΔ (X Y Z : FDRep k U) (t : U ⊗[k] U) : act X (Y.tensor Z) t = Module.endTensorEndAlgHom
      (S := k) (Algebra.TensorProduct.map X.ρ (act Y Z)
        (Algebra.TensorProduct.map (AlgHom.id k U) (Bialgebra.comulAlgHom k U) t)) ∧
      act (X.tensor Y) Z t = act₃ X Y Z
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k U) t) := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨by simp only [map_zero]; rfl, by simp only [map_zero]; rfl⟩
    | tmul a b => exact ⟨rfl, rfl⟩
    | add s t hs ht =>
      exact ⟨by simp only [map_add, hs.1, ht.1]; rfl, by simp only [map_add, hs.2, ht.2]; rfl⟩
  have hfwd (X Y Z : FDRep k U) (s t : U ⊗[k] U) :
      (TensorProduct.assoc k Y Z X).toLinearMap ∘ₗ (TensorProduct.comm k X (Y ⊗[k] Z)).toLinearMap
        ∘ₗ Module.endTensorEndAlgHom (S := k) (Algebra.TensorProduct.map X.ρ (act Y Z)
          (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := U) (C := U) (D := U)
            (Algebra.TensorProduct.map (includeLeft (S := k)) (AlgHom.id k U) s *
              includeLeft (S := k) t))) ∘ₗ (TensorProduct.assoc k X Y Z).toLinearMap =
      TensorProduct.map LinearMap.id ((TensorProduct.comm k X Z).toLinearMap ∘ₗ act X Z s) ∘ₗ
        (TensorProduct.assoc k Y X Z).toLinearMap ∘ₗ
          TensorProduct.map ((TensorProduct.comm k X Y).toLinearMap ∘ₗ act X Y t) LinearMap.id := by
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul, LinearMap.comp_zero, LinearMap.zero_comp,
        TensorProduct.map_zero_right]
    | add s s' hs hs' => simp only [map_add, add_mul, LinearMap.comp_add, LinearMap.add_comp,
        TensorProduct.map_add_right, hs, hs']
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero, LinearMap.comp_zero, LinearMap.zero_comp,
          TensorProduct.map_zero_left]
      | add t t' ht ht' => simp only [map_add, mul_add, LinearMap.comp_add, LinearMap.add_comp,
          TensorProduct.map_add_left, ht, ht']
      | tmul c d =>
        refine TensorProduct.ext_threefold fun x y z => ?_
        simp only [act, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
          AlgHom.coe_id, id_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          Algebra.TensorProduct.assoc_tmul, map_mul, AlgHom.coe_comp, Function.comp_apply,
          Module.endTensorEndAlgHom_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
          TensorProduct.assoc_tmul, TensorProduct.AlgebraTensorModule.map_tmul,
          Module.End.mul_apply, TensorProduct.comm_tmul, TensorProduct.map_tmul,
          LinearMap.id_coe]
  have hrev (X Y Z : FDRep k U) (s t : U ⊗[k] U) :
      (TensorProduct.assoc k Z X Y).symm.toLinearMap ∘ₗ
        (TensorProduct.comm k (X ⊗[k] Y) Z).toLinearMap ∘ₗ act₃ X Y Z
          (Algebra.TensorProduct.map (includeLeft (S := k)) (AlgHom.id k U) s *
            Algebra.TensorProduct.map includeRight (AlgHom.id k U) t) ∘ₗ
        (TensorProduct.assoc k X Y Z).symm.toLinearMap =
      TensorProduct.map ((TensorProduct.comm k X Z).toLinearMap ∘ₗ act X Z s) LinearMap.id ∘ₗ
        (TensorProduct.assoc k X Z Y).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id ((TensorProduct.comm k Y Z).toLinearMap ∘ₗ act Y Z t) := by
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul, LinearMap.comp_zero, LinearMap.zero_comp,
        TensorProduct.map_zero_left]
    | add s s' hs hs' => simp only [map_add, add_mul, LinearMap.comp_add, LinearMap.add_comp,
        TensorProduct.map_add_left, hs, hs']
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero, LinearMap.comp_zero, LinearMap.zero_comp,
          TensorProduct.map_zero_right]
      | add t t' ht ht' => simp only [map_add, mul_add, LinearMap.comp_add, LinearMap.add_comp,
          TensorProduct.map_add_right, ht, ht']
      | tmul c d =>
        refine TensorProduct.ext_threefold' fun x y z => ?_
        simp only [act₃, act, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.includeLeft_apply, AlgHom.coe_id, id_eq,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, AlgHom.coe_comp, Function.comp_apply, Module.endTensorEndAlgHom_apply,
          map_mul, LinearMap.coe_comp, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
          TensorProduct.AlgebraTensorModule.map_tmul, Module.End.mul_apply,
          TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_coe]
  exact
    { braiding := FDRep.rMatrixSwapIso hR
      braiding_naturality_right := fun X _ _ f => FDRep.Hom.ext (hnat (𝟙 X) f)
      braiding_naturality_left := fun f Z => FDRep.Hom.ext (hnat f (𝟙 Z))
      hexagon_forward := fun X Y Z => FDRep.Hom.ext <| by
        have := hfwd X Y Z R R
        rw [← hR.comul_right, AlgEquiv.apply_symm_apply, ← (hΔ X Y Z R).1] at this
        exact this
      hexagon_reverse := fun X Y Z => FDRep.Hom.ext <| by
        have := hrev X Y Z R R
        rw [← hR.comul_left, ← (hΔ X Y Z R).2] at this
        exact this }

end BraidedFDRep

def BalancedFDRep {v : U} (h : IsRibbon R v) : Type _ := BraidedFDRep h.isQuasitriangular

namespace BalancedFDRep
variable {v : U} (h : IsRibbon R v)

instance : Category (BalancedFDRep h) := inferInstanceAs (Category (BraidedFDRep _))

noncomputable instance : MonoidalCategory (BalancedFDRep h) :=
  inferInstanceAs (MonoidalCategory (BraidedFDRep h.isQuasitriangular))

instance : Preadditive (BalancedFDRep h) :=
  inferInstanceAs (Preadditive (BraidedFDRep h.isQuasitriangular))

instance : Linear k (BalancedFDRep h) :=
  inferInstanceAs (Linear k (BraidedFDRep h.isQuasitriangular))

instance : MonoidalPreadditive (BalancedFDRep h) :=
  inferInstanceAs (MonoidalPreadditive (BraidedFDRep h.isQuasitriangular))

instance : MonoidalLinear k (BalancedFDRep h) :=
  inferInstanceAs (MonoidalLinear k (BraidedFDRep h.isQuasitriangular))

noncomputable instance : BraidedCategory (BalancedFDRep h) :=
  inferInstanceAs (BraidedCategory (BraidedFDRep h.isQuasitriangular))

noncomputable instance : BalancedCategory (BalancedFDRep h) := by
  have hββ (X Y : FDRep k U) (s t : U ⊗[k] U) : ((TensorProduct.comm k Y X).toLinearMap ∘ₗ
      act Y X s) ∘ₗ (TensorProduct.comm k X Y).toLinearMap ∘ₗ act X Y t =
        act X Y (TensorProduct.comm k U U s * t) := by
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s s' hs hs' => simp only [map_add, add_mul, LinearMap.comp_add, LinearMap.add_comp, hs,
        hs']
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero, LinearMap.comp_zero]
      | add t t' ht ht' => simp only [map_add, mul_add, LinearMap.comp_add, ht, ht']
      | tmul c d =>
        refine TensorProduct.ext' fun x y => ?_
        simp only [act, AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.map_tmul,
          Module.endTensorEndAlgHom_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
          TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.comm_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, map_mul, Module.End.mul_apply]
  have key (t : U) (h1 : t * v = 1) (h2 : v * t = 1) (h3 : ∀ a, Commute t a) :
      Bialgebra.comulAlgHom k U t = (t ⊗ₜ[k] t) * (TensorProduct.comm k U U R * R) := by
    have hct (x : U ⊗[k] U) : Commute (t ⊗ₜ[k] t) x := by
      induction x using TensorProduct.induction_on with
      | zero => exact Commute.zero_right _
      | tmul a b => simp only [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
          (h3 a).eq, (h3 b).eq]
      | add x y hx hy => exact hx.add_right hy
    rw [(hct _).eq]
    calc Bialgebra.comulAlgHom k U t = Bialgebra.comulAlgHom k U t * ((v ⊗ₜ v) * (t ⊗ₜ t)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, h2, ← Algebra.TensorProduct.one_def, mul_one]
      _ = Bialgebra.comulAlgHom k U (t * v) * (TensorProduct.comm k U U R * R) * (t ⊗ₜ t) := by
          rw [← h.comul_mul, map_mul, Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply]
          simp only [mul_assoc]
      _ = _ := by rw [h1, map_one, one_mul]
  have hmain (X Y : FDRep k U) (t : U) (h1 : t * v = 1) (h2 : v * t = 1) (h3 : ∀ a, Commute t a) :
      act X Y (Bialgebra.comulAlgHom k U t) = TensorProduct.map (X.ρ t) (Y.ρ t) ∘ₗ
        ((TensorProduct.comm k Y X).toLinearMap ∘ₗ act Y X R) ∘ₗ
          (TensorProduct.comm k X Y).toLinearMap ∘ₗ act X Y R := by
    rw [hββ, key t h1 h2 h3, map_mul, Module.End.mul_eq_comp,
      show TensorProduct.map (X.ρ t) (Y.ρ t) = act X Y (t ⊗ₜ t) from
        TensorProduct.ext' fun x y => by
          simp only [TensorProduct.map_tmul, act, AlgHom.coe_comp, Function.comp_apply,
            Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
            TensorProduct.AlgebraTensorModule.map_tmul]]
  exact
    { twist := fun (X : FDRep k U) => FDRep.isoMk (LinearMap.GeneralLinearGroup.toLinearEquiv
        (Units.map X.ρ.toMonoidHom h.isUnit.unit⁻¹)) fun a => by
          change X.ρ ↑h.isUnit.unit⁻¹ ∘ₗ X.ρ a = X.ρ a ∘ₗ X.ρ ↑h.isUnit.unit⁻¹
          rw [← Module.End.mul_eq_comp, ← map_mul,
            (Commute.units_inv_left (u := h.isUnit.unit) (h.commute a)).eq, map_mul,
            Module.End.mul_eq_comp]
      twist_naturality := fun f => FDRep.Hom.ext (FDRep.Hom.comm f ↑h.isUnit.unit⁻¹).symm
      twist_tensor := fun X Y => FDRep.Hom.ext (hmain X Y _ h.isUnit.val_inv_mul
        h.isUnit.mul_val_inv fun a => Commute.units_inv_left (u := h.isUnit.unit) (h.commute a)) }

end BalancedFDRep
end HopfAlgebra
