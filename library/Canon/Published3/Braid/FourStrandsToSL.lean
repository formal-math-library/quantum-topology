import Canon.Lemmas.Braid.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The braid group on four strands and the mapping class group of the torus

The torus is the double cover of the sphere branched at four points. The half twists that exchange
neighbouring points lift to Dehn twists of the torus, so that the braid group on four strands acts
on the first homology group of the torus.

## Main definition

* `Published3.Braid.fourStrandsToSL`: the homomorphism from the braid group on four strands to
  `SL(2, ℤ)`.
-/

open scoped MatrixGroups

namespace Published3.Braid

open _root_.Braid

/-- The homomorphism from the braid group on four strands onto `SL(2, ℤ)`, the mapping class group
of the torus. The two outer generators go to the same Dehn twist, the shear `(p, q) ↦ (p + q, q)`
of the homology of the torus, and the middle generator goes to the Dehn twist along a curve that
meets the first one once, the shear `(p, q) ↦ (p, q - p)`.

See more: margalit-winarski-birman-hilden-theory p.9
Convention: the basis of the homology consists of the two curves; the generators are numbered from 0. -/
def fourStrandsToSL : BraidGroup 4 →* SL(2, ℤ) :=
  BraidGroup.lift ![⟨!![1, 1; 0, 1], by simp⟩, ⟨!![1, 0; -1, 1], by simp⟩, ⟨!![1, 1; 0, 1], by simp⟩]
    (by decide) (by decide)

end Published3.Braid
