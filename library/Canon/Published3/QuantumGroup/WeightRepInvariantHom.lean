/-
The morphisms from the trivial representation of a quantum group.
-/
import Canon.Published3.QuantumGroup.WeightRepInvariants
import Canon.Published3.QuantumGroup.WeightRepTensor

/-!
# The morphisms from the trivial representation

A morphism from the trivial representation of a quantum group to a weight representation `M` is
determined by the image of `1`, which is an invariant vector of `M`, and every invariant vector is
such an image.

## Main definition

* `Published3.QuantumGroup.WeightRep.invariantsEquivHom M`: the morphism from the trivial
  representation that belongs to an invariant vector.
-/

universe u

open CategoryTheory

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

/-- The **morphism from the trivial representation** that sends `1` to a given invariant vector `v`
of the weight representation `M`, and so `c` to `c • v`.  It is written as the isomorphism of
`k`-modules from the invariant vectors of `M` to the morphisms from the trivial representation to
`M`.

See more: standard notion (the invariants of a representation as the morphisms from the trivial one: Baker,
Notes on Hopf algebras over fields, Section 4.4, after (4.6)) -/
def invariantsEquivHom (M : WeightRep D k q) : M.invariants ≃ₗ[k] (trivial D k q ⟶ M) where
  toFun v := ⟨LinearMap.toSpanSingleton k M.V v, by
    obtain ⟨hv0, hv⟩ := mem_invariants.1 v.2
    refine ⟨fun i => LinearMap.ext_ring ?_, fun i => LinearMap.ext_ring ?_, fun x c hc => ?_⟩
    · exact (zero_smul k v.1).trans ((congrArg (M.E i) (one_smul k v.1)).trans (hv i).1).symm
    · exact (zero_smul k v.1).trans ((congrArg (M.F i) (one_smul k v.1)).trans (hv i).2).symm
    · by_cases hx : x = 0
      · exact hx ▸ (M.weight 0).smul_mem c hv0
      · obtain rfl : c = (0 : k) := eq_zero_of_mem_singleDegree k k hx hc
        exact Eq.mpr (congrArg (· ∈ M.weight x) (zero_smul k v.1)) (M.weight x).zero_mem⟩
  map_add' v w := Subtype.ext (LinearMap.ext fun c : k => smul_add c v.1 w.1)
  map_smul' c v := Subtype.ext (LinearMap.ext fun d : k => smul_comm d c v.1)
  invFun f := ⟨f.1 (1 : k), mem_invariants.2 ⟨f.2.2.2 0 _ (by
      change (1 : k) ∈ singleDegree k k (0 : X) 0
      rw [singleDegree_self]
      exact Submodule.mem_top), fun i =>
    ⟨(LinearMap.congr_fun (f.2.1 i) (1 : k)).symm.trans (map_zero f.1),
      (LinearMap.congr_fun (f.2.2.1 i) (1 : k)).symm.trans (map_zero f.1)⟩⟩⟩
  left_inv v := Subtype.ext (one_smul k v.1)
  right_inv f := Subtype.ext (LinearMap.ext_ring (one_smul k (f.1 (1 : k))))

end Published3.QuantumGroup.WeightRep

end
