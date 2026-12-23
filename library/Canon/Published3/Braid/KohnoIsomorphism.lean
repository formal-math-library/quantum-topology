/-
Kohno's isomorphism between the graded Lie algebra of the pure braid group and the Drinfeld–Kohno
Lie algebra.
-/
import Canon.Braid.Pure
import Canon.ChordDiagram.DrinfeldKohno
import Canon.GroupTheory.LowerCentralGraded
import Canon.Lemmas.Braid.Pure

/-!
# Kohno's isomorphism

The quotients `Γ_k / Γ_{k+1}` of the lower central series of the pure braid group `P_n`, with
coefficients in a field of characteristic zero, form a graded Lie algebra.  Kohno's isomorphism
identifies it with the Drinfeld–Kohno Lie algebra `t_n`, and so gives every pure braid in `Γ_k` a
class in the part of degree `k` of `t_n`.

## Main definitions

* `Published3.IsKohnoIsomorphism φ`: the isomorphism `φ` from the graded Lie algebra to `t_n` is
  Kohno's isomorphism.
-/

namespace Published3

open Braid ChordDiagram Group

/-- An isomorphism of Lie algebras from the graded Lie algebra of the lower central series of the
pure braid group `P_n` to the Drinfeld–Kohno Lie algebra `t_n` is **Kohno's isomorphism** if it
sends the class of the braid `A_ij`, in which the strands `i` and `j` make one full twist around
each other, to the generator `t_ij`.  For a pure braid `g` in the term `Γ_k` of the lower central
series, the image of the class of `g` modulo `Γ_{k+1}` is the class of `g` in `t_n`.

See more: massuyeau-formal-descriptions-turaev p.33
Convention: the page says that the two Lie algebras are canonically isomorphic; the braids `A_ij` generate `P_n`, so their images determine the isomorphism.  The twist is positive: `A_ij` is `σ_i ^ 2` for neighbouring strands. -/
def IsKohnoIsomorphism {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (φ : LowerCentralGraded F (PureBraidGroup n) ≃ₗ⁅F⁆ DrinfeldKohnoLieAlgebra F n) : Prop :=
  ∀ (i j : Fin n) (h : i ≠ j), φ (LowerCentralGraded.classOf F 1
    ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ (Subgroup.mem_top _)) =
      DrinfeldKohnoLieAlgebra.gen F i j h

end Published3
