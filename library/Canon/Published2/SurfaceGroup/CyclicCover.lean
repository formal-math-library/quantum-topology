/-
The homomorphism of surface groups that a cyclic covering induces.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.Links2.SurfaceGroup.CyclicRelation

/-!
# Cyclic coverings of a closed surface

Cut the closed oriented surface of genus `g + 1` along a curve that crosses its first handle, and
glue `m` copies of the result in a ring. This is a covering of degree `m`, by a surface of genus
`m g + 1`: of the first handles only one is left, and of each of the others there are `m`. So the
group of each closed oriented surface of genus at least two is a subgroup of finite index of the
group in genus two.

## Main definition

* `Published2.SurfaceGroup.cyclicCover m g`: the homomorphism that the covering induces on the
  groups.
-/

namespace Published2.SurfaceGroup

/-- The homomorphism of fundamental groups that the **cyclic covering** of degree `m` of the closed
oriented surface of genus `g + 1` induces, from genus `m g + 1` to genus `g + 1`. With the standard
generators `a i`, `b i` of both groups, it sends `a 0` to `(a 0) ^ m` and `b 0` to `b 0`, and the
generators of the handle `1 + k g + j` of the covering surface, for `k < m` and `j < g`, to the
conjugates by `(a 0) ^ k` of those of the handle `1 + j`.

Original citation: Massey, Algebraic Topology.
See more: standard notion (Dey, Dhanwani, Patil, Rajeevsarathy, Generating the liftable mapping class groups of
regular cyclic covers, arXiv:2111.01626, Section 1)
Convention: the covering unwinds the first handle along `a 0`; for `m = 0` there is no covering. -/
def cyclicCover (m g : ℕ) : SurfaceGroup (m * g + 1) →* SurfaceGroup (g + 1) :=
  let a : SurfaceGroup (g + 1) := PresentedGroup.of (.inl 0)
  PresentedGroup.toGroup (f := Sum.elim
      (Fin.cons (a ^ m) fun i =>
        MulAut.conj (a ^ (i.divNat : ℕ)) (PresentedGroup.of (.inl i.modNat.succ)))
      (Fin.cons (PresentedGroup.of (.inr 0)) fun i =>
        MulAut.conj (a ^ (i.divNat : ℕ)) (PresentedGroup.of (.inr i.modNat.succ)))) <| by
    rintro _ rfl
    rw [lift_relator_succ]
    exact relation_cyclic _ _ (relation_succ g) m

end Published2.SurfaceGroup
