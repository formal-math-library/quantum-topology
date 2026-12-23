/-
Tests for the duals of the objects of `Rep_q^fd(G)`.
-/
import Canon.QuantumGroup.LusztigRepDual
import Canon.Lemmas.QuantumGroup.LusztigRep.Dualizable
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples

/-!
# Tests for duals in `Rep_q^fd(G)`

* The action on the dual: `K_μ` acts on a linear form as the transpose of `K_(-μ)`, `E_i` as
  minus the transpose of `E_i K_i⁻¹` and `F_i` as minus the transpose of `K_i F_i`; these are the
  values of the antipode for the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`.
* The grading of the dual: a linear form has degree `x` exactly when it vanishes on the graded
  pieces of degree other than `-x`; the dual of an object in one degree `x` is in the degree
  `-x`.
* The duals of `Rep_q^fd(G)` as a right rigid category
  (`FreeLusztigRep.rightRigidCategory`): the right dual is the dual object, with the action
  `(a • f) v = f (S a • v)`; the evaluation is `f ⊗ v ↦ f v` on `V* ⊗ V`, the coevaluation sends
  `1` to a tensor `∑ w_j ⊗ f_j` with `∑ f_j (v) w_j = v`, and neither vanishes on a non-zero
  object; for `V(1)` the coevaluation is `1 ↦ e_0 ⊗ e_0* + e_1 ⊗ e_1*`.  An object of `Rep_q(G)`
  has a dual exactly when it is finitely generated and projective, and the dual is unique up
  to isomorphism.
* The dual of the vector representation `V(1)` of `SL₂`, with basis `e_0`, `e_1` of degrees `1`,
  `-1`: the coordinate forms `e_0*`, `e_1*` have degrees `-1`, `1`, and
  `E e_0* = -q e_1*`, `E e_1* = 0`, `F e_1* = -q⁻¹ e_0*`, `F e_0* = 0`, so that `e_1*` is a
  highest weight vector of weight `1` and the dual is again a copy of `V(1)`, with
  `e_0 ↦ e_1*`, `e_1 ↦ -q⁻¹ e_0*`.
-/

namespace QuantumGroup

namespace LusztigRep

namespace DualSanity

universe u

section Action

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {k : Type*} [CommRing k] {q : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)

/-- On the dual, `K_μ` acts as the transpose of `K_(-μ)`. -/
theorem contragredient_K (μ : Λ) (f : Module.Dual k V) :
    RestrictedUq.contragredient ρ (RestrictedUq.K R k q μ) f =
      f ∘ₗ ρ (RestrictedUq.K R k q (-μ)) := by
  refine LinearMap.ext fun v => ?_
  rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_K, MulOpposite.unop_op,
    LinearMap.comp_apply]

/-- On the dual, `E_i` acts as minus the transpose of `E_i K_i⁻¹`. -/
theorem contragredient_E_one (i : I) (f : Module.Dual k V) :
    RestrictedUq.contragredient ρ (RestrictedUq.E R k q i 1) f =
      -(f ∘ₗ ρ (RestrictedUq.E R k q i 1 * RestrictedUq.K R k q (-R.root i))) := by
  refine LinearMap.ext fun v => ?_
  rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_E, MulOpposite.unop_op]
  simp

/-- On the dual, `F_i` acts as minus the transpose of `K_i F_i`. -/
theorem contragredient_F_one (i : I) (f : Module.Dual k V) :
    RestrictedUq.contragredient ρ (RestrictedUq.F R k q i 1) f =
      -(f ∘ₗ ρ (RestrictedUq.K R k q (R.root i) * RestrictedUq.F R k q i 1)) := by
  refine LinearMap.ext fun v => ?_
  rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_F, MulOpposite.unop_op]
  simp

end Action

section Object

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (V : LusztigRep G k q) [Module.Finite k V.V]

/-- The action on the dual object is the contragredient action. -/
theorem dual_rho : V.dual.ρ = RestrictedUq.contragredient V.ρ :=
  rfl

/-- A linear form has degree `x` in the dual object exactly when it vanishes on the graded
pieces of `V` of every degree other than `-x`. -/
theorem mem_dual_weight_iff (x : Λ) (f : Module.Dual k V.V) :
    f ∈ V.dual.weight x ↔ ∀ y, y ≠ -x → ∀ v ∈ V.weight y, f v = 0 :=
  Iff.rfl

/-- A linear form that vanishes off the graded piece of degree `y` has degree `-y` in the
dual. -/
theorem mem_dual_weight_neg (y : Λ) (f : Module.Dual k V.V)
    (hf : ∀ z, z ≠ y → ∀ v ∈ V.weight z, f v = 0) : f ∈ V.dual.weight (-y) := by
  intro z hz v hv
  rw [neg_neg] at hz
  exact hf z hz v hv

/-- A linear form of degree `x` on `V` that does not vanish shows that `V` has a non-zero
graded piece of degree `-x`. -/
theorem weight_neg_ne_bot_of_mem_dual_weight {x : Λ} {f : Module.Dual k V.V}
    (hf : f ∈ V.dual.weight x) (h0 : f ≠ 0) : V.weight (-x) ≠ ⊥ := by
  intro hbot
  refine h0 (V.dualWeight_ext hf (V.dualWeight x).zero_mem fun v hv => ?_)
  rw [hbot, Submodule.mem_bot] at hv
  rw [hv, map_zero, map_zero]

end Object

section Character

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ)

/-- The dual of an object in the single degree `x` is in the degree `-x`: every linear form has
the degree `-x`. -/
theorem dual_ofCharacter_weight_neg {x : Λ} (hx : ∀ i, G.coroot i x = 0) (M : Type u)
    [AddCommGroup M] [Module k M] [Module.Finite k (ofCharacter G k q hx M).V] :
    (ofCharacter G k q hx M).dual.weight (-x) = ⊤ := by
  refine top_le_iff.1 fun (f : Module.Dual k M) _ => ?_
  refine mem_dual_weight_neg (ofCharacter G k q hx M) x f fun z hz v hv => ?_
  have hv0 : v = 0 := eq_zero_of_mem_singleDegree k M hz hv
  rw [hv0]
  exact map_zero f

/-- The dual of an object in the single degree `x` has no linear form of degree `y ≠ -x` other
than zero. -/
theorem dual_ofCharacter_weight_of_ne {x y : Λ} (hx : ∀ i, G.coroot i x = 0) (M : Type u)
    [AddCommGroup M] [Module k M] [Module.Finite k (ofCharacter G k q hx M).V] (hy : y ≠ -x) :
    (ofCharacter G k q hx M).dual.weight y = ⊥ := by
  refine le_bot_iff.1 fun (f : Module.Dual k M) hf => (Submodule.mem_bot (R := k)).2 ?_
  change f = 0
  refine LinearMap.ext fun v => ?_
  refine hf x (fun h => hy (by rw [h, neg_neg])) v ?_
  change v ∈ singleDegree k M x x
  rw [singleDegree_self]
  exact Submodule.mem_top

end Character

section VectorRepresentation

open ReductiveDatum

variable (k : Type u) [CommRing k] (q : kˣ)

/-- For `SL₂` the fundamental weight `1` pairs to `1` with the simple coroot. -/
theorem sl2_coroot_one : sl2.coroot default (1 : ℤ) = ((1 : ℕ) : ℤ) :=
  rfl

/-- On the basis of `V(1)`, `K_μ e_b = q ^ ⟨1 - 2 b, μ⟩ e_b`. -/
theorem weylRep_K_single (μ : ℤ →+ ℤ) (b : Fin 2) :
    sl2.weylRep k q 1 1 sl2_coroot_one (RestrictedUq.K sl2.latticeDatum k q μ)
        (Pi.single b 1) =
      ((q ^ μ (1 - (b : ℕ) • 2) : kˣ) : k) • Pi.single b 1 :=
  sl2.weylRep_K_apply k q 1 1 sl2_coroot_one μ _ _ (sl2.single_mem_weylDegree k 1 1 b 1)

/-- In the dual of `V(1)`, `E e_0* = -q e_1*`. -/
theorem contragredient_weylRep_E_proj_zero :
    RestrictedUq.contragredient (sl2.weylRep k q 1 1 sl2_coroot_one)
        (RestrictedUq.E sl2.latticeDatum k q 0 1) (LinearMap.proj 0) =
      -(q : k) • (LinearMap.proj 1 : Module.Dual k (Fin 2 → k)) := by
  rw [contragredient_E_one]
  refine LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_single, LinearMap.neg_apply,
    LinearMap.comp_apply, map_mul, Module.End.mul_apply, weylRep_K_single, map_smul,
    LinearMap.proj_apply, Pi.smul_apply, weylRep_E_single]
  have h1 : ((sl2.cartan.d 0 : ℕ) : ℤ) * sl2.coroot 0 1 = 1 := rfl
  fin_cases b
  · simp
  · simp [h1]

/-- In the dual of `V(1)`, `E e_1* = 0`: the form `e_1*` is a highest weight vector. -/
theorem contragredient_weylRep_E_proj_one :
    RestrictedUq.contragredient (sl2.weylRep k q 1 1 sl2_coroot_one)
        (RestrictedUq.E sl2.latticeDatum k q 0 1) (LinearMap.proj 1) = 0 := by
  rw [contragredient_E_one]
  refine LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_single, LinearMap.neg_apply,
    LinearMap.comp_apply, map_mul, Module.End.mul_apply, weylRep_K_single, map_smul,
    LinearMap.proj_apply, Pi.smul_apply, weylRep_E_single]
  fin_cases b <;> simp

/-- In the dual of `V(1)`, `F e_1* = -q⁻¹ e_0*`. -/
theorem contragredient_weylRep_F_proj_one :
    RestrictedUq.contragredient (sl2.weylRep k q 1 1 sl2_coroot_one)
        (RestrictedUq.F sl2.latticeDatum k q 0 1) (LinearMap.proj 1) =
      -((q⁻¹ : kˣ) : k) • (LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) := by
  rw [contragredient_F_one]
  refine LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_
  have hF : sl2.weylRep k q 1 1 sl2_coroot_one (RestrictedUq.F sl2.latticeDatum k q 0 1)
      (Pi.single b 1) = if (b : ℕ) = 0 then Pi.single 1 1 else 0 := by
    funext a
    rw [weylRep_F_single]
    fin_cases b <;> fin_cases a <;> simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_single, LinearMap.neg_apply,
    LinearMap.comp_apply, map_mul, Module.End.mul_apply, hF]
  have h1 : ((sl2.cartan.d 0 : ℕ) : ℤ) * sl2.coroot 0 1 = 1 := rfl
  fin_cases b
  · simp [weylRep_K_single, h1]
  · simp

/-- In the dual of `V(1)`, `F e_0* = 0`. -/
theorem contragredient_weylRep_F_proj_zero :
    RestrictedUq.contragredient (sl2.weylRep k q 1 1 sl2_coroot_one)
        (RestrictedUq.F sl2.latticeDatum k q 0 1) (LinearMap.proj 0) = 0 := by
  rw [contragredient_F_one]
  refine LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_
  have hF : sl2.weylRep k q 1 1 sl2_coroot_one (RestrictedUq.F sl2.latticeDatum k q 0 1)
      (Pi.single b 1) = if (b : ℕ) = 0 then Pi.single 1 1 else 0 := by
    funext a
    rw [weylRep_F_single]
    fin_cases b <;> fin_cases a <;> simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_single, LinearMap.neg_apply,
    LinearMap.comp_apply, map_mul, Module.End.mul_apply, hF]
  fin_cases b
  · simp [weylRep_K_single]
  · simp

/-- In the dual of `V(1)` the coordinate form `e_1*` has the degree `1` and `e_0*` has the
degree `-1`. -/
theorem proj_mem_dualWeight_weyl :
    (LinearMap.proj 1 : Module.Dual k (Fin 2 → k)) ∈
        (weyl sl2 k q 1 1 sl2_coroot_one).dualWeight 1 ∧
      (LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) ∈
        (weyl sl2 k q 1 1 sl2_coroot_one).dualWeight (-1) := by
  constructor
  · intro y hy v hv
    have h := (mem_coordDegree k (f := fun j : Fin 2 => (1 : ℤ) - (j : ℕ) • sl2.root default)
      (x := y) (v := v)).1 hv 1
    exact h (fun h1 => hy (by rw [← h1]; decide))
  · intro y hy v hv
    have h := (mem_coordDegree k (f := fun j : Fin 2 => (1 : ℤ) - (j : ℕ) • sl2.root default)
      (x := y) (v := v)).1 hv 0
    exact h (fun h1 => hy (by rw [← h1]; decide))

end VectorRepresentation

section Rigid

open CategoryTheory MonoidalCategory TensorProduct

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (X : FreeLusztigRep G k q)

/-- The right dual of an object of `Rep_q^fd(G)` is the dual object: the dual module with the
contragredient action. -/
theorem rightDual_obj : (Xᘁ).obj = X.obj.dual :=
  rfl

/-- The evaluation of `Rep_q^fd(G)` is defined on `V* ⊗ V` and sends `f ⊗ v` to `f v`. -/
theorem evaluation_tmul (f : Module.Dual k X.obj.V) (v : X.obj.V) :
    (ε_ X Xᘁ).hom.1 (f ⊗ₜ[k] v) = f v :=
  rfl

/-- The coevaluation of `Rep_q^fd(G)` sends `1` to the coevaluation element of the module. -/
theorem coevaluation_one :
    (η_ X Xᘁ).hom.1 (1 : k) = Module.projectiveCoevaluationElement k X.obj.V :=
  Module.projectiveCoevaluation_apply_one k X.obj.V

/-- The coevaluation `1 ↦ ∑ w_j ⊗ f_j` decomposes every vector: `∑ f_j (v) w_j = v`. -/
theorem dualTensorHom_coevaluation_one (v : X.obj.V) :
    dualTensorHom k X.obj.V X.obj.V
        (TensorProduct.comm k X.obj.V (Module.Dual k X.obj.V) ((η_ X Xᘁ).hom.1 (1 : k))) v =
      v := by
  rw [coevaluation_one, Module.dualTensorHom_comm_projectiveCoevaluationElement,
    LinearMap.id_apply]

/-- The coevaluation of a non-zero object is not zero. -/
theorem coevaluation_ne_zero [Nontrivial X.obj.V] : η_ X Xᘁ ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
  have h2 : Module.projectiveCoevaluationElement k X.obj.V = 0 := by
    rw [← coevaluation_one, h]
    rfl
  have h1 := LinearMap.congr_fun
    (Module.dualTensorHom_comm_projectiveCoevaluationElement k X.obj.V) v
  rw [h2, map_zero, map_zero, LinearMap.zero_apply, LinearMap.id_apply] at h1
  exact hv h1.symm

/-- The evaluation of a non-zero object is not zero. -/
theorem evaluation_ne_zero [Nontrivial X.obj.V] : ε_ X Xᘁ ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
  have h0 : ∀ f : Module.Dual k X.obj.V, f v = 0 := by
    intro f
    rw [← evaluation_tmul X f v, h]
    rfl
  have key : ∀ t : X.obj.V ⊗[k] Module.Dual k X.obj.V,
      dualTensorHom k X.obj.V X.obj.V
        (TensorProduct.comm k X.obj.V (Module.Dual k X.obj.V) t) v = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
    | tmul w f => rw [TensorProduct.comm_tmul, dualTensorHom_apply, h0 f, zero_smul]
    | add s t hs ht => rw [map_add, map_add, LinearMap.add_apply, hs, ht, add_zero]
  have h1 := key (Module.projectiveCoevaluationElement k X.obj.V)
  rw [Module.dualTensorHom_comm_projectiveCoevaluationElement, LinearMap.id_apply] at h1
  exact hv h1

/-- The dual that `FreeLusztigRep.rightRigidCategory` gives to `X` carries the action through the
antipode `S` of the quantum group: `(a • f) v = f (S a • v)`. -/
theorem rightRigidCategory_rightDual_rho_apply (a : RestrictedUq G.latticeDatum k q)
    (f : Module.Dual k X.obj.V) (v : X.obj.V) :
    (show Module.Dual k X.obj.V from
        (FreeLusztigRep.rightRigidCategory.rightDual X).rightDual.obj.ρ a f) v =
      f (X.obj.ρ (RestrictedUq.antipodeHom G.latticeDatum k q a).unop v) :=
  RestrictedUq.contragredient_apply_apply X.obj.ρ a f v

/-- The antipode on `K_μ`, read on the dual that `FreeLusztigRep.rightRigidCategory` gives to `X`:
`(K_μ f) v = f (K_(-μ) v)`. -/
theorem rightRigidCategory_rightDual_rho_K (μ : Λ →+ ℤ) (f : Module.Dual k X.obj.V)
    (v : X.obj.V) :
    (show Module.Dual k X.obj.V from
        (FreeLusztigRep.rightRigidCategory.rightDual X).rightDual.obj.ρ
          (RestrictedUq.K G.latticeDatum k q μ) f) v =
      f (X.obj.ρ (RestrictedUq.K G.latticeDatum k q (-μ)) v) :=
  LinearMap.congr_fun (contragredient_K X.obj.ρ μ f) v

/-- The antipode on `E_i`, read on the dual that `FreeLusztigRep.rightRigidCategory` gives to
`X`: `(E_i f) v = -f (E_i K_i⁻¹ v)`. -/
theorem rightRigidCategory_rightDual_rho_E_one (i : I) (f : Module.Dual k X.obj.V)
    (v : X.obj.V) :
    (show Module.Dual k X.obj.V from
        (FreeLusztigRep.rightRigidCategory.rightDual X).rightDual.obj.ρ
          (RestrictedUq.E G.latticeDatum k q i 1) f) v =
      -f (X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1)
        (X.obj.ρ (RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i)) v)) := by
  have h := LinearMap.congr_fun (contragredient_E_one X.obj.ρ i f) v
  rw [LinearMap.neg_apply, LinearMap.comp_apply, map_mul, Module.End.mul_apply] at h
  exact h

/-- The antipode on `F_i`, read on the dual that `FreeLusztigRep.rightRigidCategory` gives to
`X`: `(F_i f) v = -f (K_i F_i v)`. -/
theorem rightRigidCategory_rightDual_rho_F_one (i : I) (f : Module.Dual k X.obj.V)
    (v : X.obj.V) :
    (show Module.Dual k X.obj.V from
        (FreeLusztigRep.rightRigidCategory.rightDual X).rightDual.obj.ρ
          (RestrictedUq.F G.latticeDatum k q i 1) f) v =
      -f (X.obj.ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i))
        (X.obj.ρ (RestrictedUq.F G.latticeDatum k q i 1) v)) := by
  have h := LinearMap.congr_fun (contragredient_F_one X.obj.ρ i f) v
  rw [LinearMap.neg_apply, LinearMap.comp_apply, map_mul, Module.End.mul_apply] at h
  exact h

/-- In the dual that `FreeLusztigRep.rightRigidCategory` gives to `X`, the linear forms of degree
`x` are those that vanish on the vectors of `X` of every degree other than `-x`. -/
theorem mem_rightRigidCategory_rightDual_weight_iff (x : Λ) (f : Module.Dual k X.obj.V) :
    f ∈ (FreeLusztigRep.rightRigidCategory.rightDual X).rightDual.obj.weight x ↔
      ∀ y, y ≠ -x → ∀ v ∈ X.obj.weight y, f v = 0 :=
  mem_dual_weight_iff X.obj x f

/-- The evaluation of the exact pairing of `FreeLusztigRep.rightRigidCategory` is the contraction
`f ⊗ v ↦ f v`, and its coevaluation sends `1` to the coevaluation element of the module. -/
theorem rightRigidCategory_evaluation_coevaluation (f : Module.Dual k X.obj.V) (v : X.obj.V) :
    (FreeLusztigRep.rightRigidCategory.rightDual X).exact.evaluation'.hom.1 (f ⊗ₜ[k] v) = f v ∧
      (FreeLusztigRep.rightRigidCategory.rightDual X).exact.coevaluation'.hom.1 (1 : k) =
        Module.projectiveCoevaluationElement k X.obj.V :=
  ⟨evaluation_tmul X f v, coevaluation_one X⟩

/-- The objects of `Rep_q(G)` that have a dual: an object `V` of `Rep_q(G)` is part of an exact
pairing with some object if and only if its module is finitely generated and projective, and
then the dual object `V*` is such a partner.  The objects of `Rep_q^fd(G)`, which are free of
finite rank, are among them. -/
theorem exists_nonempty_exactPairing_iff (V : LusztigRep G k q) :
    (∃ Y : LusztigRep G k q, Nonempty (ExactPairing V Y)) ↔
      Module.Finite k V.V ∧ Module.Projective k V.V := by
  constructor
  · rintro ⟨Y, ⟨hY⟩⟩
    exact ⟨finite_of_exactPairing V Y, projective_of_exactPairing V Y⟩
  · rintro ⟨h1, h2⟩
    exact ⟨V.dual, ⟨{ coevaluation' := V.coevaluation
                      evaluation' := V.evaluation
                      coevaluation_evaluation' :=
                        LusztigRep.hom_ext (Module.contractLeft_assoc_projectiveCoevaluation k V.V)
                      evaluation_coevaluation' :=
                        LusztigRep.hom_ext
                          (Module.contractLeft_assoc_projectiveCoevaluation' k V.V) }⟩⟩

/-- A right dual of an object `X` of `Rep_q^fd(G)` is unique: any object `Y` in an exact pairing
with `X` is isomorphic to the dual of `FreeLusztigRep.rightRigidCategory`. -/
theorem nonempty_iso_rightDual (Y : FreeLusztigRep G k q) [ExactPairing X Y] :
    Nonempty (Y ≅ (FreeLusztigRep.rightRigidCategory.rightDual X).rightDual) :=
  ⟨rightDualIso (inferInstanceAs (ExactPairing X Y))
    (FreeLusztigRep.rightRigidCategory.rightDual X).exact⟩

end Rigid

section VectorRepresentationDual

open CategoryTheory MonoidalCategory TensorProduct ReductiveDatum

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The vector representation `V(1)` of `SL₂` as an object of `Rep_q^fd(SL₂)`. -/
noncomputable def vectorRep : FreeLusztigRep sl2 k q :=
  ⟨weyl sl2 k q 1 1 sl2_coroot_one,
    inferInstanceAs (Module.Finite k (Fin 2 → k)),
    inferInstanceAs (Module.Free k (Fin 2 → k))⟩

/-- The coevaluation of `V(1)` sends `1` to `e_0 ⊗ e_0* + e_1 ⊗ e_1*`. -/
theorem coevaluation_vectorRep :
    (η_ (vectorRep k q) (vectorRep k q)ᘁ).hom.1 (1 : k) =
      (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) +
        (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (LinearMap.proj 1 : Module.Dual k (Fin 2 → k)) := by
  rw [coevaluation_one]
  change Module.projectiveCoevaluationElement k (Fin 2 → k) = _
  rw [Module.projectiveCoevaluationElement_eq_sum_basis k (Fin 2 → k) (Pi.basisFun k (Fin 2)),
    Fin.sum_univ_two]
  have h : ∀ i : Fin 2, (Pi.basisFun k (Fin 2)).coord i = LinearMap.proj i := fun i =>
    LinearMap.ext fun v => by
      rw [Module.Basis.coord_apply, Pi.basisFun_repr, LinearMap.proj_apply]
  rw [h, h, Pi.basisFun_apply, Pi.basisFun_apply]

/-- The evaluation of `V(1)` on `e_a* ⊗ e_b` is `1` for `a = b` and `0` otherwise. -/
theorem evaluation_vectorRep (a b : Fin 2) :
    (ε_ (vectorRep k q) (vectorRep k q)ᘁ).hom.1
        ((LinearMap.proj a : Module.Dual k (Fin 2 → k)) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k)) =
      if a = b then (1 : k) else 0 := by
  change (LinearMap.proj a : Module.Dual k (Fin 2 → k)) (Pi.single b 1) = _
  exact Pi.single_apply b (1 : k) a

/-- The dual that `FreeLusztigRep.rightRigidCategory` gives to `V(1)` of `SL₂`, on the coordinate
forms `e_0*`, `e_1*`: `E e_0* = -q e_1*` and `E e_1* = 0`, so that `e_1*` is a highest weight
vector. -/
theorem rightRigidCategory_rightDual_vectorRep_E :
    (FreeLusztigRep.rightRigidCategory.rightDual (vectorRep k q)).rightDual.obj.ρ
          (RestrictedUq.E sl2.latticeDatum k q 0 1) (LinearMap.proj 0) =
        -(q : k) • (LinearMap.proj 1 : Module.Dual k (Fin 2 → k)) ∧
      (FreeLusztigRep.rightRigidCategory.rightDual (vectorRep k q)).rightDual.obj.ρ
          (RestrictedUq.E sl2.latticeDatum k q 0 1) (LinearMap.proj 1) =
        (0 : Module.Dual k (Fin 2 → k)) :=
  ⟨contragredient_weylRep_E_proj_zero k q, contragredient_weylRep_E_proj_one k q⟩

/-- The dual that `FreeLusztigRep.rightRigidCategory` gives to `V(1)` of `SL₂`, on the coordinate
forms: `F e_1* = -q⁻¹ e_0*` and `F e_0* = 0`. -/
theorem rightRigidCategory_rightDual_vectorRep_F :
    (FreeLusztigRep.rightRigidCategory.rightDual (vectorRep k q)).rightDual.obj.ρ
          (RestrictedUq.F sl2.latticeDatum k q 0 1) (LinearMap.proj 1) =
        -((q⁻¹ : kˣ) : k) • (LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) ∧
      (FreeLusztigRep.rightRigidCategory.rightDual (vectorRep k q)).rightDual.obj.ρ
          (RestrictedUq.F sl2.latticeDatum k q 0 1) (LinearMap.proj 0) =
        (0 : Module.Dual k (Fin 2 → k)) :=
  ⟨contragredient_weylRep_F_proj_one k q, contragredient_weylRep_F_proj_zero k q⟩

/-- In the dual that `FreeLusztigRep.rightRigidCategory` gives to `V(1)` of `SL₂`, whose basis
vectors `e_0`, `e_1` have the degrees `1`, `-1`, the coordinate form `e_1*` has the degree `1`
and `e_0*` the degree `-1`. -/
theorem rightRigidCategory_rightDual_vectorRep_weight :
    (LinearMap.proj 1 : Module.Dual k (Fin 2 → k)) ∈
        (FreeLusztigRep.rightRigidCategory.rightDual (vectorRep k q)).rightDual.obj.weight 1 ∧
      (LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) ∈
        (FreeLusztigRep.rightRigidCategory.rightDual (vectorRep k q)).rightDual.obj.weight (-1) :=
  proj_mem_dualWeight_weyl k q

/-- The exact pairing that `FreeLusztigRep.rightRigidCategory` gives to `V(1)` of `SL₂`: the
coevaluation sends `1` to `e_0 ⊗ e_0* + e_1 ⊗ e_1*`, and the evaluation sends `e_a* ⊗ e_b` to
`1` for `a = b` and to `0` otherwise. -/
theorem rightRigidCategory_exact_vectorRep (a b : Fin 2) :
    (FreeLusztigRep.rightRigidCategory.rightDual (vectorRep k q)).exact.coevaluation'.hom.1
          (1 : k) =
        (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) +
          (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (LinearMap.proj 1 : Module.Dual k (Fin 2 → k)) ∧
      (FreeLusztigRep.rightRigidCategory.rightDual (vectorRep k q)).exact.evaluation'.hom.1
          ((LinearMap.proj a : Module.Dual k (Fin 2 → k)) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k)) =
        if a = b then (1 : k) else 0 :=
  ⟨coevaluation_vectorRep k q, evaluation_vectorRep k q a b⟩

end VectorRepresentationDual

end DualSanity

end LusztigRep

end QuantumGroup
