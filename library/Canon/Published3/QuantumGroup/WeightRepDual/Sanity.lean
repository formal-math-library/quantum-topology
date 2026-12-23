import Canon.Hopf.Representation
import Canon.Lemmas.Links3.QuantumGroup.SlTwoExample
import Canon.Lemmas.Links3.QuantumGroup.WeightRepModels
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Published3.QuantumGroup.Symmetries
import Canon.Published3.QuantumGroup.WeightRepDual
import Canon.Published3.QuantumGroup.WeightRepEvaluation

/-!
# The duals of a weight representation, tested

* The operators `E_i` and `F_i` kill the dual of the trivial representation.
* The dual on the other side is the dual, rescaled.
* The evaluation of functionals is a morphism, on the left of the representation for the dual and on
  the right for the dual on the other side.
* Over a field the Hopf algebra `U_q(𝔤)` acts on the dual through its antipode, on the dual on the
  other side through the inverse of its antipode and on a rescaled representation through its
  automorphism `Published3.QuantumGroup.rescale`.
* On the vector representation of quantum `sl₂` all operators are computed; the two duals differ.
-/

namespace Published3.QuantumGroup.WeightRepDualTest

universe u

open _root_.QuantumGroup WeightRep

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} (M : WeightRep D k q)

/-- On the dual of the trivial representation `E_i` and `F_i` act by zero. -/
theorem dual_trivial (i : I) :
    (trivial D k q).dualE i = 0 ∧ (trivial D k q).dualF i = 0 :=
  ⟨LinearMap.ext fun f => LinearMap.ext fun v => by
      change f (-(0 : (trivial D k q).V)) = 0
      rw [neg_zero, map_zero],
    LinearMap.ext fun f => LinearMap.ext fun v => by
      change f (-((trivial D k q).K _ (0 : (trivial D k q).V))) = 0
      rw [map_zero, neg_zero, map_zero]⟩

/-- The dual on the other side is the rescaling of the dual by `q_i ^ (-2)`. -/
theorem leftDual_eq_rescale [Module.Finite k M.V] :
    M.leftDual = M.dual.rescale fun i => (q ^ C.d i) ^ (-2 : ℤ) := by
  have e : ∀ i, q ^ (-(C.d i • h i)) (α i) = (q ^ C.d i) ^ (-2 : ℤ) := fun i => by
    rw [AddMonoidHom.neg_apply, AddMonoidHom.nsmul_apply, D, C.cartan_diag, ← smul_neg,
      zpow_d_smul]
  simp only [leftDual, WeightRep.rescale]
  congr 1
  · funext i
    rw [dualMap_neg_K_mul_E, e]
    rfl
  · funext i
    rw [dualMap_neg_F_mul_K, e]
    rfl

open CategoryTheory MonoidalCategory TensorProduct in
/-- The evaluation of functionals is a morphism `V^* ⊗ V ⟶ 𝟙` for the dual `V^*` and a morphism
`V ⊗ *V ⟶ 𝟙` for the dual `*V` on the other side. -/
theorem exists_evaluation [Module.Finite k M.V] :
    (∃ e : M.dual ⊗ M ⟶ 𝟙_ (WeightRep D k q),
        ∀ (f : Module.Dual k M.V) (v : M.V), e.1 (f ⊗ₜ[k] v) = f v) ∧
      ∃ e : M ⊗ M.leftDual ⟶ 𝟙_ (WeightRep D k q),
        ∀ (v : M.V) (f : Module.Dual k M.V), e.1 (v ⊗ₜ[k] f) = f v :=
  ⟨⟨M.evaluation, fun _ _ => rfl⟩, M.leftEvaluation, fun _ _ => rfl⟩

open CategoryTheory in
/-- Rescaling by the powers `q ^ ⟨μ, α i⟩` for a coweight `μ` gives an isomorphic representation:
the element `K_μ` is an isomorphism. -/
theorem nonempty_iso_rescale (μ : X →+ ℤ) :
    Nonempty (M ≅ M.rescale fun i => q ^ μ (α i)) := by
  have h1 : ∀ ν : X →+ ℤ, M.K ν * M.K (-ν) = 1 := fun ν => by rw [K_mul_K, add_neg_cancel, K_zero]
  have h2 : M.K (-μ) * M.K μ = 1 := by rw [K_mul_K, neg_add_cancel, K_zero]
  have hmem : ∀ (ν : X →+ ℤ) (x : X), ∀ v ∈ M.weight x, M.K ν v ∈ M.weight x := fun ν x v hv => by
    rw [M.K_apply ν hv]
    exact Submodule.smul_mem _ _ hv
  exact ⟨isoOfLinearEquiv (N := M.rescale fun i => q ^ μ (α i))
    (LinearEquiv.ofLinearMap (M.K μ) (M.K (-μ)) (h1 μ) h2)
    (fun i => (M.K_mul_E μ i).trans (smul_mul_assoc _ (M.E i) (M.K μ)).symm)
    (fun i => (M.K_mul_F μ i).trans (by
      rw [zpow_neg]
      exact (smul_mul_assoc _ (M.F i) (M.K μ)).symm)) (hmem μ) (hmem (-μ))⟩

/-- Rescaling by `1` changes nothing. -/
theorem rescale_one : M.rescale 1 = M := by
  simp only [WeightRep.rescale, Pi.one_apply, inv_one, Units.val_one, one_smul]
  rfl

/-- Rescaling by `c` and then by `c'` is rescaling by the product. -/
theorem rescale_rescale (c c' : I → kˣ) : (M.rescale c).rescale c' = M.rescale (c' * c) := by
  unfold WeightRep.rescale
  congr 1
  · exact funext fun i => (smul_smul _ _ (M.E i)).trans (by rw [Pi.mul_apply, Units.val_mul])
  · exact funext fun i => (smul_smul _ _ (M.F i)).trans (by
      rw [Pi.mul_apply, mul_inv, Units.val_mul])

end General

section Field

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ} (M : WeightRep D k q)
  (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1)

/-- Over a field `U_q(𝔤)` acts on the dual as a Hopf algebra acts on the dual of a representation,
through its antipode. -/
theorem toUq_dual [Module.Finite k M.V] : M.dual.toUq hq = Hopf.dualRep (M.toUq hq) :=
  Uq.hom_ext
    (fun i => (M.dual.toUq_E hq i).trans (congrArg LinearMap.dualMap
      (by rw [Uq.hopfAntipode_E, map_neg, map_mul, toUq_E, toUq_K]; rfl :
        M.toUq hq (HopfAlgebra.antipode k (Uq.E k q (coweightLattice D) i)) = _)).symm)
    (fun i => (M.dual.toUq_F hq i).trans (congrArg LinearMap.dualMap
      (by rw [Uq.hopfAntipode_F, map_neg, map_mul, toUq_F, toUq_K]; rfl :
        M.toUq hq (HopfAlgebra.antipode k (Uq.F k q (coweightLattice D) i)) = _)).symm)
    fun μ => (M.dual.toUq_K hq μ).trans ((M.dual_K μ).trans (congrArg LinearMap.dualMap
      (by rw [Uq.hopfAntipode_K, toUq_K] :
        M.toUq hq (HopfAlgebra.antipode k (Uq.K k q (coweightLattice D) μ)) = _)).symm)

/-- Over a field the antipode `S a` of an element `a` of `U_q(𝔤)` acts on the dual on the other side
by the transpose of the operator of `a`. -/
theorem toUq_leftDual [Module.Finite k M.V] (a : Uq k q (coweightLattice D)) :
    M.leftDual.toUq hq (HopfAlgebra.antipode k a) = (M.toUq hq a).dualMap := by
  induction a using Uq.induction_on with
  | algebraMap r =>
    rw [Uq.antipode_apply, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      AlgHom.commutes, AlgHom.commutes]
    exact LinearMap.ext fun f : Module.Dual k M.V => LinearMap.ext fun v => (map_smul f r v).symm
  | E i =>
    rw [Uq.hopfAntipode_E, map_neg, map_mul, toUq_E, toUq_E, toUq_K, leftDual_K, neg_neg]
    refine LinearMap.ext fun f : Module.Dual k M.V => LinearMap.ext fun v => ?_
    change -(f (M.K _ (-(M.K _ (M.E i v))))) = f (M.E i v)
    rw [map_neg, map_neg, neg_neg]
    exact congrArg f (M.K_K_neg_apply _ _)
  | F i =>
    rw [Uq.hopfAntipode_F, map_neg, map_mul, toUq_F, toUq_F, toUq_K, leftDual_K]
    refine LinearMap.ext fun f : Module.Dual k M.V => LinearMap.ext fun v => ?_
    change -(f (-(M.F i (M.K _ (M.K _ v))))) = f (M.F i v)
    rw [map_neg, neg_neg]
    exact congrArg (fun w => f (M.F i w)) (M.K_K_neg_apply _ _)
  | K μ => rw [Uq.hopfAntipode_K, toUq_K, toUq_K, leftDual_K, neg_neg]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact LinearMap.ext fun f : Module.Dual k M.V => LinearMap.ext fun v => (map_add f _ _).symm
  | mul x y hx hy =>
    rw [Uq.hopfAntipode_mul, map_mul, hx, hy, map_mul]
    rfl

/-- Over a field `U_q(𝔤)` acts on the rescaled representation through its automorphism that
multiplies `E_i` by `c i` and `F_i` by `(c i)⁻¹`. -/
theorem toUq_rescale (c : I → kˣ) : (M.rescale c).toUq hq =
    (M.toUq hq).comp (QuantumGroup.rescale k q (coweightLattice D) c).toAlgHom :=
  Uq.hom_ext
    (fun i => ((M.rescale c).toUq_E hq i).trans
      ((congrArg (M.toUq hq) (rescaleHom_E ..)).trans (by rw [map_smul, toUq_E]; rfl)).symm)
    (fun i => ((M.rescale c).toUq_F hq i).trans
      ((congrArg (M.toUq hq) (rescaleHom_F ..)).trans
        (by rw [map_smul, toUq_F, ← Units.val_inv_eq_inv_val]; rfl)).symm)
    fun μ => ((M.rescale c).toUq_K hq μ).trans
      ((congrArg (M.toUq hq) (rescaleHom_K ..)).trans (M.toUq_K hq μ)).symm

end Field

section Vector

variable (k : Type u) [CommRing k] (q : kˣ)

/-- On the dual of the vector representation `E` sends the first coordinate to `-q` times the
second, and `F` sends the second to `-q⁻¹` times the first. -/
theorem dual_vector :
    (vectorRep k q).dual.E () (firstCoord k q) = -((q : k) • secondCoord k q) ∧
      (vectorRep k q).dual.E () (secondCoord k q) = 0 ∧
      (vectorRep k q).dual.F () (firstCoord k q) = 0 ∧
      (vectorRep k q).dual.F () (secondCoord k q) = -(((q⁻¹ : kˣ) : k) • firstCoord k q) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine LinearMap.ext fun v : Fin 2 → k => ?_
  · simp only [dual, dualE, vectorRep_K_eq, vectorRep_E_eq]
    change -(((q ^ (1 : ℤ) : kˣ) : k) * v 1) = -((q : k) * v 1)
    rw [zpow_one]
  · simp only [dual, dualE, vectorRep_K_eq, vectorRep_E_eq]
    exact neg_zero
  · simp only [dual, dualF, vectorRep_K_eq, vectorRep_F_eq]
    change -(((q ^ (1 : ℤ) : kˣ) : k) * 0) = 0
    rw [mul_zero, neg_zero]
  · simp only [dual, dualF, vectorRep_K_eq, vectorRep_F_eq]
    change -(((q ^ (-1 : ℤ) : kˣ) : k) * v 0) = -(((q⁻¹ : kˣ) : k) * v 0)
    rw [zpow_neg_one]

/-- On the dual on the other side `E` sends the first coordinate to `-q⁻¹` times the second, and `F`
sends the second to `-q` times the first. -/
theorem leftDual_vector :
    (vectorRep k q).leftDual.E () (firstCoord k q) = -(((q⁻¹ : kˣ) : k) • secondCoord k q) ∧
      (vectorRep k q).leftDual.E () (secondCoord k q) = 0 ∧
      (vectorRep k q).leftDual.F () (firstCoord k q) = 0 ∧
      (vectorRep k q).leftDual.F () (secondCoord k q) = -((q : k) • firstCoord k q) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine LinearMap.ext fun v : Fin 2 → k => ?_
  · simp only [leftDual, vectorRep_K_eq, vectorRep_E_eq]
    change -(((q ^ (-1 : ℤ) : kˣ) : k) * v 1) = -(((q⁻¹ : kˣ) : k) * v 1)
    rw [zpow_neg_one]
  · simp only [leftDual, vectorRep_K_eq, vectorRep_E_eq]
    change -(((q ^ (1 : ℤ) : kˣ) : k) * 0) = 0
    rw [mul_zero, neg_zero]
  · simp only [leftDual, vectorRep_K_eq, vectorRep_F_eq]
    exact neg_zero
  · simp only [leftDual, vectorRep_K_eq, vectorRep_F_eq]
    change -(((q ^ (1 : ℤ) : kˣ) : k) * v 0) = -((q : k) * v 0)
    rw [zpow_one]

/-- On the rescaled vector representation `E` sends the second basis vector to `c` times the first,
and `F` sends the first to `c⁻¹` times the second. -/
theorem rescale_vector (c : kˣ) :
    ((vectorRep k q).rescale fun _ => c).E () (![0, 1] : Fin 2 → k) = (![(c : k), 0] : Fin 2 → k) ∧
      ((vectorRep k q).rescale fun _ => c).F () (![1, 0] : Fin 2 → k) =
        (![0, ((c⁻¹ : kˣ) : k)] : Fin 2 → k) :=
  ⟨(congrArg (fun w : Fin 2 → k => (c : k) • w) (vectorRep_E k q () ![0, 1])).trans (by simp),
    (congrArg (fun w : Fin 2 → k => ((c⁻¹ : kˣ) : k) • w) (vectorRep_F k q () ![1, 0])).trans
      (by simp)⟩

end Vector

end Published3.QuantumGroup.WeightRepDualTest
