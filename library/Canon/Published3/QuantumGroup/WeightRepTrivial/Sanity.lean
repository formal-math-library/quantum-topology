/-
Tests for the trivial representation of a quantum group.
-/
import Mathlib
import Canon.Lemmas.Links3.QuantumGroup.WeightRepModels
import Canon.Published3.QuantumGroup.WeightRepTrivial
import Canon.QuantumGroup.Hopf

/-!
# Tests for `Published3.QuantumGroup.WeightRep.trivial`

* It has rank `1` (`finrank_trivial`), and every vector has the weight `0` (`mem_trivial_weight`).
* Over a field the quantum group acts on it through the counit (`toUq_trivial`).
* The morphisms from it to a weight representation `M` are the vectors of `M` of weight `0` that the
  `E_i` and the `F_i` kill (`exists_hom_trivial_iff`).
-/

noncomputable section

namespace Published3.QuantumGroup.WeightRep

universe u

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j}

/-- The trivial representation has rank `1`. -/
theorem finrank_trivial {k : Type u} [CommRing k] [Nontrivial k] {q : kˣ} :
    Module.finrank k (trivial D k q).V = 1 :=
  Module.finrank_self k

/-- Every vector of the trivial representation has the weight `0`, and no nonzero vector has another
weight. -/
theorem mem_trivial_weight {k : Type u} [CommRing k] {q : kˣ} (x : X) (v : (trivial D k q).V) :
    v ∈ (trivial D k q).weight x ↔ x = 0 ∨ v = 0 := by
  refine ⟨fun hv => ?_, ?_⟩
  · by_contra hx
    exact hx (Or.inr (eq_zero_of_mem_singleDegree k _ (fun h0 => hx (Or.inl h0)) hv))
  · rintro (rfl | rfl)
    · exact (singleDegree_self k k (0 : X)).ge Submodule.mem_top
    · exact zero_mem _

/-- The quantum group acts on the trivial representation through its counit. -/
theorem toUq_trivial {k : Type u} [Field k] {q : kˣ} (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1)
    (a : Uq k q (coweightLattice D)) :
    (trivial D k q).toUq hq a = (Coalgebra.counit a : k) • 1 := by
  have e : (trivial D k q).toUq hq = (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k _) := by
    refine Uq.hom_ext (fun i => ?_) (fun i => ?_) (fun μ => ?_)
    · have e0 : Coalgebra.counit (R := k) (Uq.E k q (coweightLattice D) i) = 0 :=
        ((Uq.uniqueHopfAlgebra k q (coweightLattice D)).default.2.2.2 i).2.2.1
      rw [toUq_E, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, e0, map_zero]
      rfl
    · have e0 : Coalgebra.counit (R := k) (Uq.F k q (coweightLattice D) i) = 0 :=
        ((Uq.uniqueHopfAlgebra k q (coweightLattice D)).default.2.2.2 i).2.2.2.1
      rw [toUq_F, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, e0, map_zero]
      rfl
    · have e0 : Coalgebra.counit (R := k) (Uq.K k q (coweightLattice D) μ) = 1 :=
        ((Uq.uniqueHopfAlgebra k q (coweightLattice D)).default.2.2.1 μ).2.1
      rw [toUq_K, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, e0, map_one, trivial_K]
  rw [e, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one]

/-- The morphisms from the trivial representation to `M` are the invariant vectors of `M`: the
vectors of weight `0` that the `E_i` and the `F_i` kill. -/
theorem exists_hom_trivial_iff {k : Type u} [CommRing k] {q : kˣ} {M : WeightRep D k q} (v : M.V) :
    (∃ f : category.Hom (trivial D k q) M, f.1 (1 : k) = v) ↔
      v ∈ M.weight 0 ∧ (∀ i, M.E i v = 0) ∧ ∀ i, M.F i v = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨f.2.2.2 0 _ ((mem_trivial_weight 0 _).2 (Or.inl rfl)), fun i => ?_, fun i => ?_⟩
    · exact (LinearMap.congr_fun (f.2.1 i) (1 : k)).symm.trans (map_zero f.1)
    · exact (LinearMap.congr_fun (f.2.2.1 i) (1 : k)).symm.trans (map_zero f.1)
  · rintro ⟨h0, hE, hF⟩
    refine ⟨⟨LinearMap.toSpanSingleton k M.V v, fun i => ?_, fun i => ?_, fun x c hc => ?_⟩,
      one_smul k v⟩
    · refine LinearMap.ext fun c : k => ?_
      exact (zero_smul k v).trans ((smul_zero c).symm.trans (by rw [← hE i, ← map_smul]; rfl))
    · refine LinearMap.ext fun c : k => ?_
      exact (zero_smul k v).trans ((smul_zero c).symm.trans (by rw [← hF i, ← map_smul]; rfl))
    · rcases (mem_trivial_weight x c).1 hc with rfl | rfl
      · exact Submodule.smul_mem _ _ h0
      · have e : (0 : k) • v ∈ M.weight x := by rw [zero_smul]; exact zero_mem _
        exact e

end Published3.QuantumGroup.WeightRep

end
