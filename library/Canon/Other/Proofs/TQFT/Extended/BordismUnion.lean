import Canon.Other.Proofs.TQFT.Extended.DisjointUnion
import Canon.Other.Proofs.TQFT.Extended.TwoBordism

/-!
# Disjoint unions of Moore bordisms

Two Moore bordisms are placed side by side by the tags of points; the length of the union is the
larger of the two, the shorter bordism being continued by its cylinder.

## Main definitions

* `MooreBordism.disjUnion`: disjoint union of bordisms.
-/

open Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Canon

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε}

namespace MooreBordism

/-- The disjoint union of two bordisms. Its length is the larger of the two lengths, beyond which
both are cylinders.

-/
def disjUnion (M : MooreBordism X Y) (N : MooreBordism X' Y') :
    MooreBordism (X.disjUnion X') (Y.disjUnion Y') where
  length := max M.length N.length
  toSubmanifold := pointTags.prodId.union M.toSubmanifold N.toSubmanifold
  length_nonneg := M.length_nonneg.trans (le_max_left _ _)
  isCompact_slab := pointTags.prodId.isCompact_union_inter (M.isCompact_inter _ _)
    (N.isCompact_inter _ _)
  exists_collar := by
    obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
    obtain ⟨δ', hδ', hX', hY'⟩ := N.exists_collar
    refine ⟨min δ δ', lt_min hδ hδ', ?_, ?_⟩
    · show AgreeOn _ _ (pointTags.union X.toSubmanifold X'.toSubmanifold).cylinder
      rw [Tagging.cylinder_union]
      exact (pointTags.prodId.agreeOn_union hX hX').mono fun q hq =>
        ⟨⟨(mem_Iio.1 hq.1).trans_le (min_le_left _ _), trivial⟩,
          ⟨(mem_Iio.1 hq.1).trans_le (min_le_right _ _), trivial⟩⟩
    · show AgreeOn _ _ (pointTags.union Y.toSubmanifold Y'.toSubmanifold).cylinder
      rw [Tagging.cylinder_union]
      refine (pointTags.prodId.agreeOn_union hY hY').mono fun q hq => ?_
      have hq' : max M.length N.length - min δ δ' < q.1 := hq.1
      exact ⟨⟨show M.length - δ < q.1 by
          linarith [le_max_left M.length N.length, min_le_left δ δ'], trivial⟩,
        ⟨show N.length - δ' < q.1 by
          linarith [le_max_right M.length N.length, min_le_right δ δ'], trivial⟩⟩

end MooreBordism

end Canon
