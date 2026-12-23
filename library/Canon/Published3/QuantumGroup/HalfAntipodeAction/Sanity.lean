import Canon.Lemmas.Links3.QuantumGroup.SlTwoExample
import Canon.Lemmas.QuantumGroup.AntipodeCopInverse
import Canon.Published3.QuantumGroup.HalfAction
import Canon.Published3.QuantumGroup.HalfAntipodeAction
import Canon.Published3.QuantumGroup.HalfEmbedding
import Canon.Published3.QuantumGroup.WeightRepAction
import Canon.Published3.QuantumGroup.WeightRepDual
import Canon.Published3.QuantumGroup.WeightRepTensorObj

/-!
# The positive half acting through the antipode, tested

* An element of the positive half acts as its antipode in the quantum group.
* The transposes of these operators are the action of the positive half on the dual on the other
  side.
* On a singular vector of a tensor product an element of the positive half acts on the first factor
  as its antipode does on the second.
* On the vector representation of quantum `sl₂` the generator acts by `(a, b) ↦ (-q⁻¹ b, 0)`.
-/

namespace Published3.QuantumGroup.HalfAntipodeActionTest

universe u

open _root_.QuantumGroup WeightRep TensorProduct

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ} (M N : WeightRep D k q)

/-- A generator acts as `-K_i⁻¹ E_i`. -/
theorem antipodeAction_theta (i : I) : M.antipodeAction (PositiveHalf.theta k q C i) =
    MulOpposite.op (-(M.K (-(C.d i • h i)) * M.E i)) :=
  PositiveHalf.lift_theta k q C _ _ i

/-- An element of the positive half acts as its antipode in the quantum group. -/
theorem antipodeAction_eq_action (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) (a : PositiveHalf k q C) :
    (M.antipodeAction a).unop =
      M.action hq (Uq.antipodeCop k q _ (PositiveHalf.toPos k q (RootDatum.rootLattice C) a)) := by
  have e : M.antipodeAction = (AlgHom.op (M.action hq)).comp
      ((Uq.antipodeOp k q (RootDatum.rootLattice C)).comp
        (PositiveHalf.toPos k q (RootDatum.rootLattice C))) :=
    PositiveHalf.hom_ext fun i => by
      have h1 : PositiveHalf.toPos k q (RootDatum.rootLattice C) (PositiveHalf.theta k q C i) =
        Uq.E k q _ i := Uq.serreToE_serreGen k q _ i
      rw [antipodeAction_theta, AlgHom.comp_apply, AlgHom.comp_apply, h1, Uq.antipodeOp_E]
      change _ = MulOpposite.op (M.action hq (-(Uq.K k q _ _ * Uq.E k q _ i)))
      rw [map_neg, map_mul, action, Uq.lift_E, Uq.lift_K, LatticeDatum.rootLattice_root, map_neg,
        rootCoweight_single, one_smul]
  rw [e]
  rfl

/-- The transposes of the operators are the action of the positive half on the dual on the other
side. -/
theorem leftDual_positiveAction [Module.Finite k M.V] (a : PositiveHalf k q C)
    (f : Module.Dual k M.V) :
    M.leftDual.positiveAction a f = f ∘ₗ (M.antipodeAction a).unop := by
  let T : (Module.End k M.V)ᵐᵒᵖ →ₐ[k] Module.End k (Module.Dual k M.V) :=
    AlgHom.ofLinearMap (Module.Dual.transpose ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap)
      rfl fun _ _ => rfl
  have e : M.leftDual.positiveAction = T.comp M.antipodeAction := PositiveHalf.hom_ext fun i =>
    (PositiveHalf.lift_theta k q C _ _ i).trans (congrArg T (antipodeAction_theta M i)).symm
  exact LinearMap.congr_fun (DFunLike.congr_fun e a) f

/-- If all the `E_i` kill the tensor `t`, an element of the positive half acts on the first factor
of `t` as its antipode does on the second. -/
theorem rTensor_positiveAction {t : M.V ⊗[k] N.V} (ht : ∀ i, tensorE M N i t = 0)
    (a : PositiveHalf k q C) :
    (M.positiveAction a).rTensor N.V t = (N.antipodeAction a).unop.lTensor M.V t := by
  have hθ : Algebra.adjoin k (Set.range (PositiveHalf.theta k q C)) = ⊤ :=
    Uq.adjoin_range_serreGen k q C
  have ha : a ∈ Algebra.adjoin k (Set.range (PositiveHalf.theta k q C)) := hθ ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    have h1 := congrArg ((N.K (-(C.d i • h i))).lTensor M.V) (ht i)
    rw [tensorE, LinearMap.add_apply, map_add, map_zero, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, LinearMap.lTensor_comp_map, LinearMap.lTensor_comp_map] at h1
    rw [antipodeAction_theta, positiveAction, PositiveHalf.lift_theta, MulOpposite.unop_op,
      LinearMap.lTensor_neg, LinearMap.neg_apply, eq_neg_iff_add_eq_zero, ← h1]
    have h2 : N.K (-(C.d i • h i)) ∘ₗ N.K (C.d i • h i) = LinearMap.id :=
      LinearMap.ext fun v => N.K_neg_K_apply _ v
    rw [h2]
    rfl
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, LinearMap.rTensor_smul,
      LinearMap.lTensor_smul]
    rfl
  | add x y _ _ hx hy =>
    rw [map_add, map_add, LinearMap.rTensor_add, LinearMap.add_apply, hx, hy, MulOpposite.unop_add,
      LinearMap.lTensor_add, LinearMap.add_apply]
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, LinearMap.rTensor_mul, Module.End.mul_apply, hy, MulOpposite.unop_mul,
      LinearMap.lTensor_mul, Module.End.mul_apply, ← hx, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

end General

/-- On the vector representation of quantum `sl₂` the generator acts by `(a, b) ↦ (-q⁻¹ b, 0)`. -/
theorem antipodeAction_vectorRep (k : Type u) [Field k] (q : kˣ) (a b : k) :
    ((vectorRep k q).antipodeAction (PositiveHalf.theta k q _ ())).unop (![a, b] : Fin 2 → k) =
      ![-(((q⁻¹ : kˣ) : k) * b), 0] := by
  rw [antipodeAction_theta, vectorRep_K_eq, vectorRep_E_eq]
  funext j
  fin_cases j
  · change -(((q ^ (-1 : ℤ) : kˣ) : k) * b) = -(((q⁻¹ : kˣ) : k) * b)
    rw [zpow_neg_one]
  · exact neg_eq_zero.2 (mul_zero _)

end Published3.QuantumGroup.HalfAntipodeActionTest
