/-
Tests of the action of linear forms on a representation of a group functor.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.Lemmas.Links2.GroupFunctor.Scalar
import Canon.Published2.GroupFunctor.Comodule
import Canon.Published2.GroupFunctor.DualAction
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Tests: the action of linear forms

* On the line of weight `n` of the multiplicative group a linear form `l` on `U` acts through a
  unit `w` of `U` as the scalar `l (w ^ n)`.
* On a comodule with coaction `m ↦ ∑ mᵢ ⊗ hᵢ` a linear form `l` on the Hopf algebra sends `m` to
  `∑ l(hᵢ) mᵢ`, as does `RightComodule.formAction`.  The counit acts as the identity, and a
  convolution product as a composition: the comodule is a module over the dual algebra.
* Morphisms of representations commute with the action of linear forms.
-/

namespace Published2.GroupFunctor.DualActionTest

universe u

open CategoryTheory TensorProduct

noncomputable section

/-- On the line of weight `n` a linear form `l` acts through a unit `w` as `l (w ^ n)`. -/
theorem dualAction_weight (k : Type u) [CommRing k] (n : ℤ) (U : CommAlgCat.{u} k) (w : Uˣ)
    (l : Module.Dual k U) (c : k) :
    Rep.dualAction (G := unitsFunctor k) ⟨k, weight k n⟩ w l c = l ((w ^ n : Uˣ) : U) * c :=
  congrArg (fun t => TensorProduct.lid k k (l.rTensor k t)) (weightHom_one_tmul k n w c)

/-- A morphism of representations commutes with the action of linear forms. -/
theorem dualAction_hom {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {V W : Rep G}
    (f : V ⟶ W) {U : CommAlgCat.{u} k} (w : G.obj U) (l : Module.Dual k U) (v : V) :
    W.dualAction w l (Rep.Hom.toLinearMap f v) = Rep.Hom.toLinearMap f (V.dualAction w l v) := by
  have h := LinearMap.congr_fun (f.2 U w) (1 ⊗ₜ v)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul] at h
  refine (congrArg (fun t => TensorProduct.lid k W (l.rTensor W t)) h).trans ?_
  change _ = f.1 (TensorProduct.lid k V (l.rTensor V (V.act U w (1 ⊗ₜ v))))
  induction V.act U w (1 ⊗ₜ v) using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A linear form on a Hopf algebra acts on a comodule by `m ↦ ∑ l(hᵢ) mᵢ`. -/
theorem dualAction_ofComod (M : Comod.{u, u, u} k H) (l : Module.Dual k H) (m : M) :
    ((Rep.ofComod k H).obj M).dualAction (U := CommAlgCat.of k H) (universalPoint k H) l m =
      TensorProduct.rid k M (l.lTensor M (M.coact m)) := by
  rw [← comm_comodHom_universalPoint, lTensor_comm, TensorProduct.rid_comm]
  rfl

/-- On a comodule this is the action `RightComodule.formAction` of linear forms on a coalgebra. -/
theorem dualAction_eq_formAction (M : Comod.{u, u, u} k H) (P : RightComodule k H M)
    (hP : P.coact = M.coact) (l : Module.Dual k H) :
    ((Rep.ofComod k H).obj M).dualAction (U := CommAlgCat.of k H) (universalPoint k H) l =
      P.formAction l :=
  LinearMap.ext fun m => (dualAction_ofComod M l m).trans <|
    congrArg (fun f : M →ₗ[k] M ⊗[k] H => TensorProduct.rid k M (l.lTensor M (f m))) hP.symm

variable (V : Rep (AffineGroup.points k H))

theorem dualAction_universalPoint (l : Module.Dual k H) (v : V) :
    V.dualAction (U := CommAlgCat.of k H) (universalPoint k H) l v =
      TensorProduct.rid k V (l.lTensor V (universalCoact V v)) := by
  rw [universalCoact_apply, lTensor_comm, TensorProduct.rid_comm]
  rfl

/-- The counit acts as the identity. -/
theorem dualAction_counit (v : V) : V.dualAction (U := CommAlgCat.of k H) (universalPoint k H)
    (Coalgebra.counit (R := k) (A := H)) v = v := by
  rw [dualAction_universalPoint, universalCoact_counit, TensorProduct.rid_tmul, one_smul]

/-- A convolution product acts as the composition. -/
theorem dualAction_convMul (l l' : WithConv (H →ₗ[k] k)) :
    V.dualAction (U := CommAlgCat.of k H) (universalPoint k H) (l * l').ofConv =
      V.dualAction (U := CommAlgCat.of k H) (universalPoint k H) l.ofConv *
        V.dualAction (U := CommAlgCat.of k H) (universalPoint k H) l'.ofConv := by
  refine LinearMap.ext fun v => ?_
  have e : (l * l').ofConv = (LinearMap.mul' k k ∘ₗ TensorProduct.map l.ofConv l'.ofConv) ∘ₗ
      Coalgebra.comul := rfl
  rw [Module.End.mul_apply, dualAction_universalPoint, dualAction_universalPoint,
    dualAction_universalPoint, e, LinearMap.lTensor_comp, LinearMap.comp_apply,
    ← universalCoact_coassoc]
  induction universalCoact V v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
    induction universalCoact V a using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_tmul, smul_zero]
    | add x y hx hy => simp only [map_add, add_tmul, smul_add, hx, hy]
    | tmul b h' => simp [smul_smul, mul_comm]

end

end Published2.GroupFunctor.DualActionTest
