/-
Tests for the tensor product of weight representations.
-/
import Mathlib
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Canon.Lemmas.Links3.QuantumGroup.WeightRepLusztig
import Canon.Lemmas.Links3.QuantumGroup.WeightRepModels
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidMap
import Canon.Published3.QuantumGroup.WeightRepTensorObj
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.LusztigRepTensor

/-!
# Tests for `Published3.QuantumGroup.WeightRep.tensorObj`

* Weights add (`tmul_mem_weight`), ranks multiply (`finrank_tensorObj`), and the generators act on
  tensors of weight vectors by the formulas of the coproduct (`tensorObj_E_tmul`,
  `tensorObj_F_tmul`).
* Over a field the quantum group acts on the tensor product through its coproduct
  (`toUq_tensorObj`).  For the weight modules of Lusztig's integral form it is the tensor product of
  these modules (`tensorObj_ofLusztig`).
* The tensor square of the vector representation of `SL₂` has an invariant vector
  (`exists_invariant`), and the flip of the two factors is no morphism (`not_exists_hom_comm`).
-/

noncomputable section

namespace Published3.QuantumGroup.WeightRep

universe u

open CategoryTheory TensorProduct _root_.QuantumGroup

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} {M N : WeightRep D k q}

/-- Weights add in a tensor product. -/
theorem tmul_mem_weight {x y : X} {v : M.V} {w : N.V} (hv : v ∈ M.weight x) (hw : w ∈ N.weight y) :
    v ⊗ₜ w ∈ (tensorObj M N).weight (x + y) :=
  Submodule.tmul_mem_tensorGrading hv hw

/-- Ranks multiply in a tensor product. -/
theorem finrank_tensorObj [Nontrivial k] [Module.Free k M.V] [Module.Free k N.V] :
    Module.finrank k (tensorObj M N).V = Module.finrank k M.V * Module.finrank k N.V :=
  Module.finrank_tensorProduct

/-- The generator `E_i` on a tensor `v ⊗ w`, for `w` of weight `y`. -/
theorem tensorObj_E_tmul (i : I) {y : X} (v : M.V) {w : N.V} (hw : w ∈ N.weight y) :
    (tensorObj M N).E i (v ⊗ₜ w) =
      (((q ^ C.d i) ^ h i y : kˣ) : k) • (M.E i v ⊗ₜ[k] w) + v ⊗ₜ[k] N.E i w :=
  tensorE_apply_tmul M N i v hw

/-- The generator `F_i` on a tensor `v ⊗ w`, for `v` of weight `x`. -/
theorem tensorObj_F_tmul (i : I) {x : X} {v : M.V} (hv : v ∈ M.weight x) (w : N.V) :
    (tensorObj M N).F i (v ⊗ₜ w) =
      M.F i v ⊗ₜ[k] w + (((q ^ C.d i) ^ (-h i x) : kˣ) : k) • (v ⊗ₜ[k] N.F i w) :=
  tensorF_apply_tmul M N i hv w

end General

/-- Over a field the quantum group acts on a tensor product through its coproduct. -/
theorem toUq_tensorObj {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
    {h : I → X →+ ℤ} {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ}
    (M N : WeightRep D k q) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) (a : Uq k q (coweightLattice D)) :
    (tensorObj M N).toUq hq a = homTensorHomMap (RingHom.id k) M.V N.V M.V N.V
      (TensorProduct.map (M.toUq hq).toLinearMap (N.toUq hq).toLinearMap (Coalgebra.comul a)) := by
  let ρ := (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := M.V) (N := N.V)).comp
    ((Algebra.TensorProduct.map (M.toUq hq) (N.toUq hq)).comp (Bialgebra.comulAlgHom k _))
  have h0 : ∀ t, homTensorHomMap (RingHom.id k) M.V N.V M.V N.V
      (TensorProduct.map (M.toUq hq).toLinearMap (N.toUq hq).toLinearMap t) =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map (M.toUq hq) (N.toUq hq) t) := fun t => by
    induction t with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | tmul a b => rfl
    | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
  have hE : ∀ i, ρ (Uq.E k q (coweightLattice D) i) = tensorE M N i := fun i => by
    have e : Coalgebra.comul (R := k) (Uq.E k q (coweightLattice D) i) = _ :=
      ((Uq.uniqueHopfAlgebra k q (coweightLattice D)).default.2.2.2 i).1
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, e, map_add, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, toUq_E, toUq_K, toUq_E,
      map_one]
    rfl
  have hF : ∀ i, ρ (Uq.F k q (coweightLattice D) i) = tensorF M N i := fun i => by
    have e : Coalgebra.comul (R := k) (Uq.F k q (coweightLattice D) i) = _ :=
      ((Uq.uniqueHopfAlgebra k q (coweightLattice D)).default.2.2.2 i).2.1
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, e, map_add, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, toUq_F, toUq_K, toUq_F,
      map_one]
    rfl
  have hK : ∀ μ, ρ (Uq.K k q (coweightLattice D) μ) = TensorProduct.map (M.K μ) (N.K μ) :=
    fun μ => by
    have e : Coalgebra.comul (R := k) (Uq.K k q (coweightLattice D) μ) = _ :=
      ((Uq.uniqueHopfAlgebra k q (coweightLattice D)).default.2.2.1 μ).1
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, e,
      Algebra.TensorProduct.map_tmul, toUq_K, toUq_K]
    rfl
  have hρ : (tensorObj M N).toUq hq = ρ :=
    Uq.hom_ext (fun i => ((tensorObj M N).toUq_E hq i).trans (hE i).symm)
      (fun i => ((tensorObj M N).toUq_F hq i).trans (hF i).symm)
      (fun μ => ((tensorObj M N).toUq_K hq μ).trans ((tensorObj_K M N μ).trans (hK μ).symm))
  exact (AlgHom.congr_fun hρ a).trans (h0 _).symm

/-- For the weight modules of Lusztig's integral form of the quantum group of a reductive group the
tensor product is `QuantumGroup.LusztigRep.tensorObj`. -/
theorem tensorObj_ofLusztig {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
    (V W : LusztigRep G k q) :
    tensorObj (ofLusztig V) (ofLusztig W) = ofLusztig (LusztigRep.tensorObj V W) := by
  have hE : tensorE (ofLusztig V) (ofLusztig W) = (ofLusztig (LusztigRep.tensorObj V W)).E := by
    funext i
    refine ((RestrictedUq.tensorRep_E_one G.isFiniteType V.ρ W.ρ i).trans ?_).symm
    rw [tensorE, ofLusztig_K, G.latticeDatum_root, natCast_zsmul]
    rfl
  have hF : tensorF (ofLusztig V) (ofLusztig W) = (ofLusztig (LusztigRep.tensorObj V W)).F := by
    funext i
    refine ((RestrictedUq.tensorRep_F_one G.isFiniteType V.ρ W.ρ i).trans ?_).symm
    rw [tensorF, ofLusztig_K, G.latticeDatum_root, natCast_zsmul]
    rfl
  unfold tensorObj
  congr 1

/-- The tensor square of the vector representation `M` of `SL₂` has a nonzero invariant vector: one
of weight `0` that `E` and `F` kill. -/
theorem exists_invariant (k : Type u) [CommRing k] [Nontrivial k] (q : kˣ) :
    ∃ t : (tensorObj (vectorRep k q) (vectorRep k q)).V,
      t ≠ 0 ∧ t ∈ (tensorObj (vectorRep k q) (vectorRep k q)).weight 0 ∧
        (tensorObj (vectorRep k q) (vectorRep k q)).E () t = 0 ∧
          (tensorObj (vectorRep k q) (vectorRep k q)).F () t = 0 := by
  obtain ⟨e, ⟨h0, h1⟩, hE0, hE1, hF0, hF1⟩ := exists_basis_vectorRep k q
  have hE : tensorE (vectorRep k q) (vectorRep k q) ()
      ((q : k) • (e 0 ⊗ₜ e 1) - e 1 ⊗ₜ e 0) = 0 := by
    rw [map_sub, map_smul, tensorE_apply_tmul _ _ () _ h1, tensorE_apply_tmul _ _ () _ h0, hE0, hE1,
      zero_tmul, tmul_zero, smul_zero, zero_add, add_zero]
    simp [CartanDatum.rankOne]
  have hF : tensorF (vectorRep k q) (vectorRep k q) ()
      ((q : k) • (e 0 ⊗ₜ e 1) - e 1 ⊗ₜ e 0) = 0 := by
    rw [map_sub, map_smul, tensorF_apply_tmul _ _ () h0, tensorF_apply_tmul _ _ () h1, hF0, hF1,
      zero_tmul, tmul_zero, smul_zero, zero_add, add_zero]
    simp [CartanDatum.rankOne]
  have h2 : (q : k) • (e 0 ⊗ₜ e 1) - e 1 ⊗ₜ[k] e 0 ≠ 0 := fun h => by
    have e1 := congrArg (fun t => (e.tensorProduct e).repr t (1, 0)) h
    simp [Module.Basis.tensorProduct_repr_tmul_apply] at e1
  have h3 : (q : k) • (e 0 ⊗ₜ e 1) - e 1 ⊗ₜ[k] e 0 ∈
      Submodule.tensorGrading (vectorRep k q).weight (vectorRep k q).weight 0 :=
    sub_mem (Submodule.smul_mem _ _ (add_neg_cancel (1 : ℤ) ▸ tmul_mem_weight h0 h1))
      (neg_add_cancel (1 : ℤ) ▸ tmul_mem_weight h1 h0)
  exact ⟨_, h2, h3, hE, hF⟩

/-- The flip of the two factors is no morphism from the tensor square of the vector representation
of `SL₂` to itself, for `q ≠ 1`. -/
theorem not_exists_hom_comm (k : Type u) [Field k] {q : kˣ} (hq : q ≠ 1) :
    ¬ ∃ f : category.Hom (tensorObj (vectorRep k q) (vectorRep k q))
        (tensorObj (vectorRep k q) (vectorRep k q)),
      f.1 = (TensorProduct.comm k (vectorRep k q).V (vectorRep k q).V).toLinearMap := by
  rintro ⟨f, hf⟩
  obtain ⟨e, ⟨h0, h1⟩, hE0, hE1, -⟩ := exists_basis_vectorRep k q
  have h2 : TensorProduct.comm k _ _ (tensorE (vectorRep k q) (vectorRep k q) () (e 1 ⊗ₜ e 0)) =
      tensorE (vectorRep k q) (vectorRep k q) () (e 0 ⊗ₜ e 1) :=
    (LinearMap.congr_fun hf _).symm.trans ((LinearMap.congr_fun (f.2.1 ()) (e 1 ⊗ₜ e 0)).trans
      (congrArg (tensorE (vectorRep k q) (vectorRep k q) ()) (LinearMap.congr_fun hf (e 1 ⊗ₜ e 0))))
  rw [tensorE_apply_tmul _ _ () _ h0, tensorE_apply_tmul _ _ () _ h1, hE0, hE1, zero_tmul,
    tmul_zero, smul_zero, zero_add, add_zero, map_smul, comm_tmul] at h2
  have e1 := congrArg (fun t => (e.tensorProduct e).repr t (0, 0)) h2
  simp [Module.Basis.tensorProduct_repr_tmul_apply, CartanDatum.rankOne] at e1
  exact hq e1

end Published3.QuantumGroup.WeightRep

end
