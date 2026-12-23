/-
Tests for the invariant vectors of a weight representation.
-/
import Canon.Agreement.Hopf.FirstFormula
import Canon.Algebra.Module.InvariantPart
import Canon.Lemmas.Links3.QuantumGroup.VectorRepBasis
import Canon.Lemmas.Links3.QuantumGroup.WeightRepModels
import Canon.Published3.QuantumGroup.WeightRepInvariants
import Canon.Published3.QuantumGroup.WeightRepTensor
import Canon.QuantumGroup.Hopf
import Mathlib.Algebra.FreeAlgebra

/-!
# Tests for the invariant vectors of a weight representation

The invariant vectors are the invariant part of a module over an algebra with a counit, and those on
which the quantum group acts through its counit.  A morphism `N ⟶ M ⊗ N` belongs to each of them.
The vector representation of quantum `sl₂` has none but zero, and its tensor square has the
multiples of one vector.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace Published3.QuantumGroup.WeightRep.InvariantsTest

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} (M N : WeightRep D k q)

/-- Every vector of the trivial representation is invariant. -/
theorem invariants_trivial : (trivial D k q).invariants = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_invariants.2
    ⟨(singleDegree_self k k (0 : X)).ge Submodule.mem_top, fun _ => ⟨rfl, rfl⟩⟩

/-- The elements `K_μ` fix the invariant vectors. -/
theorem K_apply_of_mem {v : M.V} (hv : v ∈ M.invariants) (μ : X →+ ℤ) : M.K μ v = v := by
  rw [M.K_apply μ (mem_invariants.1 hv).1, map_zero, zpow_zero, Units.val_one, one_smul]

/-- **The counit.**  An invariant vector `v` of `M` gives a morphism from any representation `N` to
`M ⊗ N`, which sends `w` to `v ⊗ w`. -/
theorem mk_mem_homSubmodule {v : M.V} (hv : v ∈ M.invariants) :
    TensorProduct.mk k M.V N.V v ∈ homSubmodule N (tensorObj M N) := by
  have h1 := mem_invariants.1 hv
  refine ⟨fun i => LinearMap.ext fun w => ?_, fun i => LinearMap.ext fun w => ?_, fun x w hw => ?_⟩
  · change v ⊗ₜ N.E i w = M.E i v ⊗ₜ N.K (C.d i • h i) w + v ⊗ₜ N.E i w
    rw [(h1.2 i).1, zero_tmul, zero_add]
  · change v ⊗ₜ N.F i w = M.F i v ⊗ₜ w + M.K (-(C.d i • h i)) v ⊗ₜ N.F i w
    rw [(h1.2 i).2, zero_tmul, zero_add, K_apply_of_mem M hv]
  · rw [← zero_add x]
    exact Submodule.tmul_mem_tensorGrading h1.1 hw

/-- The tensor product of invariant vectors is invariant. -/
theorem tmul_mem_invariants {v : M.V} {w : N.V} (hv : v ∈ M.invariants) (hw : w ∈ N.invariants) :
    v ⊗ₜ[k] w ∈ (tensorObj M N).invariants := by
  obtain ⟨h1, h2⟩ := mem_invariants.1 hv
  obtain ⟨h3, h4⟩ := mem_invariants.1 hw
  refine mem_invariants.2 ⟨?_, fun i => ⟨?_, ?_⟩⟩
  · rw [← zero_add (0 : X)]
    exact Submodule.tmul_mem_tensorGrading h1 h3
  · change M.E i v ⊗ₜ N.K (C.d i • h i) w + v ⊗ₜ N.E i w = 0
    rw [(h2 i).1, (h4 i).1, zero_tmul, tmul_zero, zero_add]
  · change M.F i v ⊗ₜ w + M.K (-(C.d i • h i)) v ⊗ₜ N.F i w = 0
    rw [(h2 i).2, (h4 i).2, zero_tmul, tmul_zero, zero_add]

section InvariantPart

/-- The free algebra on the generators `E_i`, `F_i`, `K_μ` acts on a weight representation. -/
local instance : Module (FreeAlgebra k (I ⊕ I ⊕ (X →+ ℤ))) M.V :=
  Module.compHom M.V (FreeAlgebra.lift k (Sum.elim M.E (Sum.elim M.F M.K))).toRingHom

local instance : IsScalarTower k (FreeAlgebra k (I ⊕ I ⊕ (X →+ ℤ))) M.V :=
  IsScalarTower.of_algebraMap_smul fun c v => by
    change FreeAlgebra.lift k (Sum.elim M.E (Sum.elim M.F M.K)) (algebraMap k _ c) v = c • v
    rw [AlgHom.commutes, Module.algebraMap_end_apply]

/-- A vector that all `K_μ` fix has weight `0`, if the `K_μ` separate the weights from `0`. -/
theorem mem_weight_zero (hq : ∀ x : X, x ≠ 0 → ∃ μ : X →+ ℤ, IsUnit (((q ^ μ x : kˣ) : k) - 1))
    {v : M.V} (hv : ∀ μ, M.K μ v = v) : v ∈ M.weight 0 := by
  classical
  let e := (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.weight) M.isInternal).symm
  let p (x : X) := DirectSum.component k X (fun x => M.weight x) x ∘ₗ e.toLinearMap
  have h1 : ∀ x μ, p x ∘ₗ M.K μ = ((q ^ μ x : kˣ) : k) • p x := fun x μ =>
    M.linearMap_ext fun y w hw => by
      rw [LinearMap.comp_apply, M.K_apply μ hw, map_smul, LinearMap.smul_apply]
      by_cases hxy : y = x
      · rw [hxy]
      · have h2 : p x w = 0 := M.isInternal.ofBijective_coeLinearMap_of_mem_ne hxy hw
        rw [h2, smul_zero, smul_zero]
  have h2 : e v = DirectSum.of (fun x => M.weight x) 0 (p 0 v) := by
    refine DFinsupp.ext fun x => ?_
    by_cases hx : x = 0
    · rw [hx, DirectSum.of_eq_same]
      rfl
    · obtain ⟨μ, hμ⟩ := hq x hx
      have h3 := LinearMap.congr_fun (h1 x μ) v
      rw [LinearMap.comp_apply, hv, LinearMap.smul_apply, eq_comm, ← sub_eq_zero] at h3
      rw [DirectSum.of_eq_of_ne _ _ _ hx]
      exact (hμ.smul_eq_zero).1 ((sub_smul _ _ _).trans (by rw [one_smul]; exact h3))
  have h3 := congrArg (DirectSum.coeLinearMap M.weight) h2
  rw [DirectSum.coeLinearMap_of] at h3
  have h4 : DirectSum.coeLinearMap M.weight (e v) = v := e.symm_apply_apply v
  rw [← h4, h3]
  exact (p 0 v).2

/-- **The invariant part.**  If the `K_μ` separate the weights from `0`, the invariant vectors are
the invariant part of the module over the algebra generated by the `E_i`, the `F_i` and the `K_μ`
for its counit, which sends `E_i` and `F_i` to `0` and `K_μ` to `1`. -/
theorem invariants_eq_invariantPart
    (hq : ∀ x : X, x ≠ 0 → ∃ μ : X →+ ℤ, IsUnit (((q ^ μ x : kˣ) : k) - 1)) :
    M.invariants = (FreeAlgebra.lift k (Sum.elim 0 (Sum.elim 0 1)) :
      FreeAlgebra k (I ⊕ I ⊕ (X →+ ℤ)) →ₐ[k] k).invariantPart M.V := by
  have key : ∀ (g : I ⊕ I ⊕ (X →+ ℤ)) (v : M.V),
      FreeAlgebra.ι k g • v = Sum.elim M.E (Sum.elim M.F M.K) g v := fun g v => by
    change FreeAlgebra.lift k (Sum.elim M.E (Sum.elim M.F M.K)) (FreeAlgebra.ι k g) v = _
    rw [FreeAlgebra.lift_ι_apply]
  ext v
  refine ⟨fun hv a => ?_, fun hv => ?_⟩
  · obtain ⟨-, h1⟩ := mem_invariants.1 hv
    induction a using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes, algebraMap_smul, Algebra.algebraMap_self_apply]
    | grade1 g =>
      rw [key, FreeAlgebra.lift_ι_apply]
      obtain i | i | μ := g
      · exact (h1 i).1.trans (zero_smul k v).symm
      · exact (h1 i).2.trans (zero_smul k v).symm
      · exact (K_apply_of_mem M hv μ).trans (one_smul k v).symm
    | mul a b ha hb => rw [mul_smul, hb, smul_comm, ha, smul_smul, map_mul, mul_comm]
    | add a b ha hb => rw [add_smul, ha, hb, map_add, add_smul]
  · have h1 : ∀ g : I ⊕ I ⊕ (X →+ ℤ), Sum.elim M.E (Sum.elim M.F M.K) g v =
        (Sum.elim 0 (Sum.elim 0 1) g : k) • v := fun g => by
      rw [← key, hv, FreeAlgebra.lift_ι_apply]
    exact mem_invariants.2 ⟨mem_weight_zero M hq fun μ =>
      (h1 (Sum.inr (Sum.inr μ))).trans (one_smul k v), fun i =>
      ⟨(h1 (Sum.inl i)).trans (zero_smul k v), (h1 (Sum.inr (Sum.inl i))).trans (zero_smul k v)⟩⟩

end InvariantPart

/-- **The quantum group.**  Over a field the invariant vectors are those on which the quantum group
acts through its counit, if the `K_μ` separate the weights from `0`. -/
theorem invariants_eq_counit {k : Type u} [Field k] {q : kˣ} (M : WeightRep D k q)
    (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) (hμ : ∀ x : X, x ≠ 0 → ∃ μ : X →+ ℤ, q ^ μ x ≠ 1) :
    M.invariants = RefAgreement.Hopf.invariants (M.toUq hq) := by
  let R := coweightLattice D
  have hE (i : I) : Coalgebra.counit (R := k) (Uq.E k q R i) = 0 :=
    ((Uq.uniqueHopfAlgebra k q R).default.2.2.2 i).2.2.1
  have hF (i : I) : Coalgebra.counit (R := k) (Uq.F k q R i) = 0 :=
    ((Uq.uniqueHopfAlgebra k q R).default.2.2.2 i).2.2.2.1
  have hK (μ : X →+ ℤ) : Coalgebra.counit (R := k) (Uq.K k q R μ) = 1 :=
    ((Uq.uniqueHopfAlgebra k q R).default.2.2.1 μ).2.1
  ext v
  refine ⟨fun hv a => ?_, fun hv => mem_invariants.2
    ⟨mem_weight_zero M (fun x hx => ?_) fun μ => ?_, fun i => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨-, h1⟩ := mem_invariants.1 hv
    induction a using Uq.induction_on with
    | algebraMap r => rw [AlgHom.commutes, Module.algebraMap_end_apply, Bialgebra.counit_algebraMap]
    | E i => rw [M.toUq_E hq, (h1 i).1, hE, zero_smul]
    | F i => rw [M.toUq_F hq, (h1 i).2, hF, zero_smul]
    | K μ => rw [M.toUq_K hq, K_apply_of_mem M hv, hK, one_smul]
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, add_smul]
    | mul a b ha hb =>
      rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_comm, smul_smul,
        Bialgebra.counit_mul]
  · obtain ⟨μ, h1⟩ := hμ x hx
    exact ⟨μ, isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun h2 => h1 (Units.ext h2))⟩
  · rw [← M.toUq_K hq, hv, hK, one_smul]
  · rw [← M.toUq_E hq, hv, hE, zero_smul]
  · rw [← M.toUq_F hq, hv, hF, zero_smul]

section VectorRep

variable (k q)

/-- The vector representation of `U_q(sl₂)` has no invariant vectors but `0`. -/
theorem invariants_vectorRep : (vectorRep k q).invariants = ⊥ :=
  eq_bot_iff.2 fun v hv => by
    have h1 := (mem_vectorRep_weight k q).1 (mem_invariants.1 hv).1
    refine (Submodule.mem_bot k).2 (funext fun j => ?_)
    fin_cases j
    · exact h1.1 one_ne_zero
    · exact h1.2 (by decide)

/-- The tensors that `E` and `F` send to `0`. -/
theorem exists_of_tensorE_eq_zero (t : (vectorRep k q).V ⊗[k] (vectorRep k q).V)
    (hE : tensorE (vectorRep k q) (vectorRep k q) () t = 0)
    (hF : tensorF (vectorRep k q) (vectorRep k q) () t = 0) :
    ∃ a : k, a • ((q : k) • (vectorBasis k q 0 ⊗ₜ[k] vectorBasis k q 1) -
      vectorBasis k q 1 ⊗ₜ[k] vectorBasis k q 0) = t := by
  let b := (vectorBasis k q).tensorProduct (vectorBasis k q)
  have h0 : ∀ c : Fin 2 × Fin 2 → k, vectorTensor k q c = 0 → c = 0 := fun c h =>
    funext (Fintype.linearIndependent_iff.1 b.linearIndependent c h)
  obtain ⟨c, rfl⟩ : ∃ c, t = vectorTensor k q c := ⟨b.repr t, (b.sum_repr t).symm⟩
  have h1 := h0 _ ((tensorE_vectorTensor k q () c).symm.trans hE)
  have h2 := h0 _ ((tensorF_vectorTensor k q () c).symm.trans hF)
  have h3 : c (0, 1) + q * c (1, 0) = 0 := congrFun h1 (0, 0)
  have h4 : c (1, 1) = 0 := congrFun h1 (1, 0)
  have h5 : c (0, 0) = 0 := congrFun h2 (1, 0)
  refine ⟨-c (1, 0), ?_⟩
  simp only [vectorTensor, Fintype.sum_prod_type, Fin.sum_univ_two,
    Module.Basis.tensorProduct_apply, h4, h5, eq_neg_of_add_eq_zero_left h3]
  module

/-- **The quantum determinant.**  The invariant vectors of the tensor square of the vector
representation are the multiples of `q v₀ ⊗ v₁ - v₁ ⊗ v₀`. -/
theorem mem_invariants_tensor (t : (vectorRep k q).V ⊗[k] (vectorRep k q).V) :
    t ∈ (tensorObj (vectorRep k q) (vectorRep k q)).invariants ↔
      ∃ a : k, a • ((q : k) • (vectorBasis k q 0 ⊗ₜ[k] vectorBasis k q 1) -
        vectorBasis k q 1 ⊗ₜ[k] vectorBasis k q 0) = t := by
  constructor
  · intro ht
    obtain ⟨-, h1⟩ := mem_invariants.1 ht
    exact exists_of_tensorE_eq_zero k q t (h1 ()).1 (h1 ()).2
  · rintro ⟨a, rfl⟩
    let c : Fin 2 × Fin 2 → k := fun p => ![![0, a * q], ![-a, 0]] p.1 p.2
    have h1 : a • ((q : k) • (vectorBasis k q 0 ⊗ₜ[k] vectorBasis k q 1) -
        vectorBasis k q 1 ⊗ₜ[k] vectorBasis k q 0) = vectorTensor k q c := by
      simp only [vectorTensor, Fintype.sum_prod_type, Fin.sum_univ_two,
        Module.Basis.tensorProduct_apply, c, Matrix.cons_val]
      module
    have h2 := Submodule.tmul_mem_tensorGrading (vectorBasis_zero_mem k q) (vectorBasis_one_mem k q)
    have h2' :=
      Submodule.tmul_mem_tensorGrading (vectorBasis_one_mem k q) (vectorBasis_zero_mem k q)
    rw [add_neg_cancel] at h2
    rw [neg_add_cancel] at h2'
    have h3 : vectorTensor k q 0 = 0 := by simp [vectorTensor]
    refine mem_invariants.2 ⟨Submodule.smul_mem _ a (Submodule.sub_mem _
      (Submodule.smul_mem _ _ h2) h2'), fun _ => ⟨?_, ?_⟩⟩
    · rw [h1]
      refine (tensorE_vectorTensor k q () c).trans
        (Eq.trans (congrArg (vectorTensor k q) (funext fun p => ?_)) h3)
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;> simp [c, mul_comm]
    · rw [h1]
      refine (tensorF_vectorTensor k q () c).trans
        (Eq.trans (congrArg (vectorTensor k q) (funext fun p => ?_)) h3)
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;> simp [c, mul_comm]

end VectorRep

end Published3.QuantumGroup.WeightRep.InvariantsTest

end
