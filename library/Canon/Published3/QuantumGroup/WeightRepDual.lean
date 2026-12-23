/-
The two duals of a finite weight representation of a quantum group.
-/
import Canon.Lemmas.Links3.LinearAlgebra.DualGrading
import Canon.Lemmas.Links3.QuantumGroup.WeightRepDual
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Published3.QuantumGroup.DualWeight

/-!
# The duals of a weight representation

A Hopf algebra acts on the dual of a finite-dimensional representation through its antipode, and on
the dual on the other side through the inverse of the antipode. For a quantum group with the
coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` the antipode is
`E_i ↦ -E_i K_i⁻¹`, `F_i ↦ -K_i F_i`, and its inverse is `E_i ↦ -K_i⁻¹ E_i`, `F_i ↦ -F_i K_i`.

## Main definitions

* `Published3.QuantumGroup.WeightRep.dualE M i`, `Published3.QuantumGroup.WeightRep.dualF M i`: the
  operators of the generators on the dual.
* `Published3.QuantumGroup.WeightRep.dual M`: the dual of a finite weight representation.
* `Published3.QuantumGroup.WeightRep.rescale M c`: the weight representation with the operators
  `c i • E_i` and `(c i)⁻¹ • F_i`.
* `Published3.QuantumGroup.WeightRep.leftDual M`: the dual on the other side.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}

namespace WeightRep

variable {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

/-- The action of the generator `E_i` on the dual of a weight representation: the transpose of the
operator of its antipode `-E_i K_i⁻¹`, so that `(E_i f) v = -f (E_i K_i⁻¹ v)`.

See more: egno-tensor-categories p.112
See more: egno-tensor-categories p.120 -/
def dualE (M : WeightRep D k q) (i : I) : Module.End k (Module.Dual k M.V) :=
  (-(M.E i * M.K (-(C.d i • h i)))).dualMap

/-- The action of the generator `F_i` on the dual of a weight representation: the transpose of the
operator of its antipode `-K_i F_i`, so that `(F_i f) v = -f (K_i F_i v)`.

See more: egno-tensor-categories p.112
See more: egno-tensor-categories p.120 -/
def dualF (M : WeightRep D k q) (i : I) : Module.End k (Module.Dual k M.V) :=
  (-(M.K (C.d i • h i) * M.F i)).dualMap

/-- The weight spaces of the dual are independent. -/
theorem iSupIndep_dualWeight (M : WeightRep D k q) : iSupIndep M.dualWeight :=
  (iSupIndep_dualAnnihilator M.iSup_weight).comp neg_injective

/-- The weight spaces of the dual of a finitely generated weight representation span it. -/
theorem iSup_dualWeight (M : WeightRep D k q) [Module.Finite k M.V] : ⨆ x, M.dualWeight x = ⊤ :=
  ((Equiv.neg X).iSup_comp (g := fun x => (⨆ y ≠ x, M.weight y).dualAnnihilator)).trans
    (iSup_dualAnnihilator M.iSupIndep_weight M.iSup_weight)

/-- The operator of `E_i` on the dual raises the weight by `α i`. -/
theorem dualE_mem (M : WeightRep D k q) (i : I) (x : X) {f : Module.Dual k M.V}
    (hf : f ∈ M.dualWeight x) : M.dualE i f ∈ M.dualWeight (x + α i) :=
  mem_dualWeight.2 fun y hy v hv => by
    have h0 : f (M.E i v) = 0 := mem_dualWeight.1 hf (y + α i)
      (fun h => hy (by rw [neg_add, ← h, add_neg_cancel_right])) _ (M.E_mem i y v hv)
    rw [dualE, LinearMap.dualMap_apply, LinearMap.neg_apply, Module.End.mul_apply, M.K_apply _ hv,
      map_smul, map_neg, map_smul, h0, smul_zero, neg_zero]

/-- The operator of `F_i` on the dual lowers the weight by `α i`. -/
theorem dualF_mem (M : WeightRep D k q) (i : I) (x : X) {f : Module.Dual k M.V}
    (hf : f ∈ M.dualWeight x) : M.dualF i f ∈ M.dualWeight (x - α i) :=
  mem_dualWeight.2 fun y hy v hv => by
    have h0 : f (M.F i v) = 0 := mem_dualWeight.1 hf (y - α i)
      (fun h => hy (by rw [neg_sub', ← h, sub_neg_eq_add, sub_add_cancel])) _ (M.F_mem i y v hv)
    rw [dualF, LinearMap.dualMap_apply, LinearMap.neg_apply, Module.End.mul_apply,
      M.K_apply _ (M.F_mem i y v hv), map_neg, map_smul, h0, smul_zero, neg_zero]

/-- The commutator of the operators of `E_i` and `F_i` on the dual multiplies the functionals of
weight `x` by the quantum integer `[⟨h i, x⟩]`. -/
theorem dual_lie_self (M : WeightRep D k q) (i : I) (x : X) {f : Module.Dual k M.V}
    (hf : f ∈ M.dualWeight x) :
    M.dualE i (M.dualF i f) - M.dualF i (M.dualE i f) = qInt (q ^ C.d i) (h i x) • f := by
  obtain ⟨c, hc, h1, h2⟩ := M.antipode_comm i i
  rw [hc rfl, one_smul, sub_self, K_zero, mul_one] at h1 h2
  refine M.linearMap_ext fun y v hv => ?_
  have e1 : M.dualE i (M.dualF i f) v = f (M.F i (M.E i v)) := by
    simpa [dualE, dualF] using congrArg f (LinearMap.congr_fun h1 v)
  have e2 : M.dualF i (M.dualE i f) v = f (M.E i (M.F i v)) := by
    simpa [dualE, dualF] using congrArg f (LinearMap.congr_fun h2 v)
  rw [LinearMap.sub_apply, e1, e2, ← map_sub, ← neg_sub, M.lie_self i y v hv, map_neg, map_smul,
    LinearMap.smul_apply]
  by_cases hy : y = -x
  · rw [hy, map_neg, qInt_neg, neg_smul, neg_neg]
  · rw [mem_dualWeight.1 hf y hy v hv, smul_zero, smul_zero, neg_zero]

/-- The operators of `E_i` and `F_j` on the dual commute for `i ≠ j`. -/
theorem dual_lie_of_ne (M : WeightRep D k q) (i j : I) (hij : i ≠ j) :
    M.dualE i * M.dualF j = M.dualF j * M.dualE i := by
  obtain ⟨c, -, h1, h2⟩ := M.antipode_comm i j
  rw [M.lie_of_ne i j hij, ← h1] at h2
  refine LinearMap.ext fun f => LinearMap.ext fun v => ?_
  simpa [dualE, dualF] using (congrArg f (LinearMap.congr_fun h2 v)).symm

/-- The operators of the `E_i` on the dual satisfy the quantum Serre relations. -/
theorem dual_serre_E (M : WeightRep D k q) (i j : I) (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (M.dualE i) (M.dualE j) = 0 := by
  refine qSerre_dualMap_eq_zero _ _ ?_
  rw [← neg_one_smul k (M.E i * _), ← neg_one_smul k (M.E j * _), qSerre_smul_smul,
    M.antipode_serre_E i j hij, smul_zero]

/-- The operators of the `F_i` on the dual satisfy the quantum Serre relations. -/
theorem dual_serre_F (M : WeightRep D k q) (i j : I) (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (M.dualF i) (M.dualF j) = 0 := by
  refine qSerre_dualMap_eq_zero _ _ ?_
  rw [← neg_one_smul k (M.K _ * M.F i), ← neg_one_smul k (M.K _ * M.F j), qSerre_smul_smul,
    M.antipode_serre_F i j hij, smul_zero]

/-- The **dual** of a finitely generated weight representation `V`: the module `V^*` of linear
functionals on `V`, on which the quantum group acts through its antipode, by the transposes of the
operators `-E_i K_i⁻¹` and `-K_i F_i`. Its vectors of weight `x` are the functionals that vanish on
the vectors of all weights other than `-x`.

See more: egno-tensor-categories p.112
See more: egno-tensor-categories p.120
Convention: this is the dual with an evaluation `V^* ⊗ V ⟶ 𝟙`, the left dual of the cited book and the right dual of Mathlib. -/
def dual (M : WeightRep D k q) [Module.Finite k M.V] : WeightRep D k q where
  V := Module.Dual k M.V
  weight := M.dualWeight
  iSupIndep_weight := M.iSupIndep_dualWeight
  iSup_weight := M.iSup_dualWeight
  E := M.dualE
  F := M.dualF
  E_mem i x _ hf := M.dualE_mem i x hf
  F_mem i x _ hf := M.dualF_mem i x hf
  lie_self i x _ hf := M.dual_lie_self i x hf
  lie_of_ne := M.dual_lie_of_ne
  serre_E := M.dual_serre_E
  serre_F := M.dual_serre_F

/-- The **rescaling** of a weight representation by a family of units `c i`: the same module with
the same weight spaces, on which `E_i` acts by `c i • E_i` and `F_i` by `(c i)⁻¹ • F_i`. It is the
twist of the representation by the automorphism of the quantum group that multiplies the elements of
each degree `β` in the root lattice by `c(β)`, where `c` is the character with `c(α i) = c i`.

See more: kolb-quantum-symmetric-kac p.16
See more: balagovic-kolb-universal-k-matrix p.7 -/
def rescale (M : WeightRep D k q) (c : I → kˣ) : WeightRep D k q where
  V := M.V
  weight := M.weight
  iSupIndep_weight := M.iSupIndep_weight
  iSup_weight := M.iSup_weight
  E i := (c i : k) • M.E i
  F i := (((c i)⁻¹ : kˣ) : k) • M.F i
  E_mem i x v hv := Submodule.smul_mem _ _ (M.E_mem i x v hv)
  F_mem i x v hv := Submodule.smul_mem _ _ (M.F_mem i x v hv)
  lie_self i x v hv := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, map_smul, smul_smul, smul_smul, Units.mul_inv, Units.inv_mul, one_smul, one_smul,
      M.lie_self i x v hv]
  lie_of_ne i j hij := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, M.lie_of_ne i j hij, mul_comm]
  serre_E i j hij := by
    rw [qSerre_smul_smul, M.serre_E i j hij, smul_zero]
  serre_F i j hij := by
    rw [qSerre_smul_smul, M.serre_F i j hij, smul_zero]

/-- The transpose of the operator `-K_i⁻¹ E_i` is the operator of `E_i` on the dual multiplied by
`q ^ (-⟨d i • h i, α i⟩)`. -/
theorem dualMap_neg_K_mul_E (M : WeightRep D k q) (i : I) :
    (-(M.K (-(C.d i • h i)) * M.E i)).dualMap =
      ((q ^ (-(C.d i • h i)) (α i) : kˣ) : k) • M.dualE i := by
  rw [K_mul_E]
  ext f v
  simp [dualE]

/-- The transpose of the operator `-F_i K_i` is the operator of `F_i` on the dual multiplied by
`q ^ ⟨d i • h i, α i⟩`. -/
theorem dualMap_neg_F_mul_K (M : WeightRep D k q) (i : I) :
    (-(M.F i * M.K (C.d i • h i))).dualMap =
      (((q ^ (-(C.d i • h i)) (α i))⁻¹ : kˣ) : k) • M.dualF i := by
  rw [dualF, K_mul_F]
  ext f v
  simp

/-- The transpose of `-K_i⁻¹ E_i` raises the weight by `α i`. -/
theorem leftDual_E_mem (M : WeightRep D k q) [Module.Finite k M.V] (i : I) (x : X) :
    ∀ f ∈ M.dualWeight x, (-(M.K (-(C.d i • h i)) * M.E i)).dualMap f ∈ M.dualWeight (x + α i) :=
  M.dualMap_neg_K_mul_E i ▸
    (M.dual.rescale fun i => q ^ (-(C.d i • h i)) (α i)).E_mem i x

/-- The transpose of `-F_i K_i` lowers the weight by `α i`. -/
theorem leftDual_F_mem (M : WeightRep D k q) [Module.Finite k M.V] (i : I) (x : X) :
    ∀ f ∈ M.dualWeight x, (-(M.F i * M.K (C.d i • h i))).dualMap f ∈ M.dualWeight (x - α i) :=
  M.dualMap_neg_F_mul_K i ▸
    (M.dual.rescale fun i => q ^ (-(C.d i • h i)) (α i)).F_mem i x

/-- The commutator of the transposes of `-K_i⁻¹ E_i` and `-F_i K_i` multiplies the functionals of
weight `x` by the quantum integer `[⟨h i, x⟩]`. -/
theorem leftDual_lie_self (M : WeightRep D k q) [Module.Finite k M.V] (i : I) (x : X) :
    ∀ f ∈ M.dualWeight x, (-(M.K (-(C.d i • h i)) * M.E i)).dualMap
        ((-(M.F i * M.K (C.d i • h i))).dualMap f) -
      (-(M.F i * M.K (C.d i • h i))).dualMap ((-(M.K (-(C.d i • h i)) * M.E i)).dualMap f) =
        qInt (q ^ C.d i) (h i x) • f :=
  M.dualMap_neg_K_mul_E i ▸ M.dualMap_neg_F_mul_K i ▸
    (M.dual.rescale fun i => q ^ (-(C.d i • h i)) (α i)).lie_self i x

/-- The transposes of `-K_i⁻¹ E_i` and `-F_j K_j` commute for `i ≠ j`. -/
theorem leftDual_lie_of_ne (M : WeightRep D k q) [Module.Finite k M.V] (i j : I) (hij : i ≠ j) :
    ((-(M.K (-(C.d i • h i)) * M.E i)).dualMap * (-(M.F j * M.K (C.d j • h j))).dualMap :
      Module.End k (Module.Dual k M.V)) =
        (-(M.F j * M.K (C.d j • h j))).dualMap * (-(M.K (-(C.d i • h i)) * M.E i)).dualMap :=
  M.dualMap_neg_K_mul_E i ▸ M.dualMap_neg_F_mul_K j ▸
    (M.dual.rescale fun i => q ^ (-(C.d i • h i)) (α i)).lie_of_ne i j hij

/-- The transposes of the `-K_i⁻¹ E_i` satisfy the quantum Serre relations. -/
theorem leftDual_serre_E (M : WeightRep D k q) [Module.Finite k M.V] (i j : I) (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j)
      ((-(M.K (-(C.d i • h i)) * M.E i)).dualMap : Module.End k (Module.Dual k M.V))
      (-(M.K (-(C.d j • h j)) * M.E j)).dualMap = 0 :=
  M.dualMap_neg_K_mul_E i ▸ M.dualMap_neg_K_mul_E j ▸
    (M.dual.rescale fun i => q ^ (-(C.d i • h i)) (α i)).serre_E i j hij

/-- The transposes of the `-F_i K_i` satisfy the quantum Serre relations. -/
theorem leftDual_serre_F (M : WeightRep D k q) [Module.Finite k M.V] (i j : I) (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j)
      ((-(M.F i * M.K (C.d i • h i))).dualMap : Module.End k (Module.Dual k M.V))
      (-(M.F j * M.K (C.d j • h j))).dualMap = 0 :=
  M.dualMap_neg_F_mul_K i ▸ M.dualMap_neg_F_mul_K j ▸
    (M.dual.rescale fun i => q ^ (-(C.d i • h i)) (α i)).serre_F i j hij

/-- The **dual on the other side** of a finitely generated weight representation `V`: the module of
linear functionals on `V`, on which the quantum group acts through the inverse of its antipode, by
the transposes of the operators `-K_i⁻¹ E_i` and `-F_i K_i`. The weights are those of the dual.

See more: egno-tensor-categories p.112
See more: egno-tensor-categories p.120
Convention: this is the dual with an evaluation `V ⊗ *V ⟶ 𝟙`, the right dual of the cited book and the left dual of Mathlib, whose name it bears. -/
def leftDual (M : WeightRep D k q) [Module.Finite k M.V] : WeightRep D k q where
  V := Module.Dual k M.V
  weight := M.dualWeight
  iSupIndep_weight := M.iSupIndep_dualWeight
  iSup_weight := M.iSup_dualWeight
  E i := (-(M.K (-(C.d i • h i)) * M.E i)).dualMap
  F i := (-(M.F i * M.K (C.d i • h i))).dualMap
  E_mem := M.leftDual_E_mem
  F_mem := M.leftDual_F_mem
  lie_self := M.leftDual_lie_self
  lie_of_ne := M.leftDual_lie_of_ne
  serre_E := M.leftDual_serre_E
  serre_F := M.leftDual_serre_F

/-- The element `K_μ` acts on the dual as the transpose of its antipode `K_(-μ)`. -/
theorem dual_K (M : WeightRep D k q) [Module.Finite k M.V] (μ : X →+ ℤ) :
    M.dual.K μ = (M.K (-μ)).dualMap :=
  M.dual.linearMap_ext fun x (f : Module.Dual k M.V) hf => (M.dual.K_apply μ hf).trans <|
    M.linearMap_ext (f := ((q ^ μ x : kˣ) : k) • f) (g := (M.K (-μ)).dualMap f) fun y v hv => by
      rw [LinearMap.smul_apply, LinearMap.dualMap_apply, M.K_apply _ hv, map_smul]
      by_cases hy : y = -x
      · rw [hy, map_neg, AddMonoidHom.neg_apply, neg_neg]
      · rw [mem_dualWeight.1 hf y hy v hv, smul_zero, smul_zero]

/-- The element `K_μ` acts on the dual on the other side as on the dual. -/
theorem leftDual_K (M : WeightRep D k q) [Module.Finite k M.V] (μ : X →+ ℤ) :
    M.leftDual.K μ = (M.K (-μ)).dualMap :=
  M.dual_K μ

end WeightRep

end Published3.QuantumGroup

end
