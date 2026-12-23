import Canon.Topology.Knot.FiniteType.Order

namespace SingularFramedKnot.Resolutions

variable {K : SingularFramedKnot} {R : Type*} [CommRing R]

/-- Two resolution families of `K` list the same double points, and the same framing zeros, and
their extensions of `v` agree when their resolutions with the same negative singularities have the
same framed knot type (a lemma on `FramedKnotType.IsVassilievOfOrder` of
`Canon.Topology.Knot.FiniteType.Order`).
Catalogue: qt-def-order-of-a-finite-type-invariant-of-framed-knots. -/
theorem extension_eq_of_mk_eq (ρ ρ' : K.Resolutions) (v : FramedKnotType → R)
    (h : ∀ N ⊆ ρ.doubles, ∀ W ⊆ ρ.zeros,
      (Quot.mk _ (ρ.resolution N W) : FramedKnotType) = Quot.mk _ (ρ'.resolution N W)) :
    ρ.doubles = ρ'.doubles ∧ ρ.zeros = ρ'.zeros ∧ ρ.extension v = ρ'.extension v := by
  have hd : ρ.doubles = ρ'.doubles := Finset.coe_injective (ρ.coe_doubles.trans ρ'.coe_doubles.symm)
  have hz : ρ.zeros = ρ'.zeros := Finset.coe_injective (ρ.coe_zeros.trans ρ'.coe_zeros.symm)
  refine ⟨hd, hz, ?_⟩
  rw [extension, extension, ← hd, ← hz]
  refine Finset.sum_congr rfl fun N hN => Finset.sum_congr rfl fun W hW => ?_
  rw [h N (Finset.mem_powerset.1 hN) W (Finset.mem_powerset.1 hW)]

open Classical in
/-- The one-step skein relation of the extension at a framing zero `z` of `K`: the alternating sum
over the other singularities of `v` on the resolution positive at `z` minus `v` on the one
negative at `z` (a lemma on `FramedKnotType.IsVassilievOfOrder` of
`Canon.Topology.Knot.FiniteType.Order`).
Catalogue: qt-def-order-of-a-finite-type-invariant-of-framed-knots. -/
theorem extension_eq_sub_of_mem_zeros (ρ : K.Resolutions) (v : FramedKnotType → R) {z : Circle}
    (hz : z ∈ ρ.zeros) :
    ρ.extension v = ∑ N ∈ ρ.doubles.powerset, ∑ W ∈ (ρ.zeros.erase z).powerset,
      (-1) ^ (N.card + W.card) * (v (Quot.mk _ (ρ.resolution N W)) -
        v (Quot.mk _ (ρ.resolution N (insert z W)))) := by
  have hn : z ∉ ρ.zeros.erase z := Finset.notMem_erase z ρ.zeros
  rw [extension]
  refine Finset.sum_congr rfl fun N _ => ?_
  conv_lhs => rw [← Finset.insert_erase hz]
  rw [Finset.sum_powerset_insert hn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun W hW => ?_
  have hzW : z ∉ W := fun h => hn (Finset.mem_powerset.1 hW h)
  rw [Finset.card_insert_of_notMem hzW]
  ring

open Classical in
/-- The one-step skein relation of the extension at a double point `p` of `K`: the alternating sum
over the other singularities of `v` on the resolution positive at `p` minus `v` on the one
negative at `p` (a lemma on `FramedKnotType.IsVassilievOfOrder` of
`Canon.Topology.Knot.FiniteType.Order`).
Catalogue: qt-def-order-of-a-finite-type-invariant-of-framed-knots. -/
theorem extension_eq_sub_of_mem_doubles (ρ : K.Resolutions) (v : FramedKnotType → R)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ρ.doubles) :
    ρ.extension v = ∑ N ∈ (ρ.doubles.erase p).powerset, ∑ W ∈ ρ.zeros.powerset,
      (-1) ^ (N.card + W.card) * (v (Quot.mk _ (ρ.resolution N W)) -
        v (Quot.mk _ (ρ.resolution (insert p N) W))) := by
  have hn : p ∉ ρ.doubles.erase p := Finset.notMem_erase p ρ.doubles
  rw [extension]
  conv_lhs => rw [← Finset.insert_erase hp]
  rw [Finset.sum_powerset_insert hn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun N hN => ?_
  have hpN : p ∉ N := fun h => hn (Finset.mem_powerset.1 hN h)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [Finset.card_insert_of_notMem hpN]
  ring

end SingularFramedKnot.Resolutions
