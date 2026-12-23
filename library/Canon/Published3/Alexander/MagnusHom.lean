/-
The Magnus homomorphism of a free group, given by the Fox derivatives.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The Magnus homomorphism

The free differential of a free group `F`, read in the group ring of a group `G` along a
homomorphism `f : F → G`, is a crossed homomorphism. Together with `f` it is a homomorphism to the
semidirect product with `G` of the module of the families of elements of the group ring, one for
each generator of `F`.

## Main definition

* `Published3.magnusHom f`: this homomorphism.
-/

noncomputable section

namespace Published3

variable {α G : Type*} [Group G]

variable (α G) in
/-- The group `G` acts on the families of elements of its integral group ring, indexed by `α`, by
multiplication from the left. -/
def groupRingAction : G →* MulAut (Multiplicative (α → MonoidAlgebra ℤ G)) :=
  (MulAutMultiplicative _).symm.toMonoidHom.comp
    ((DistribMulAction.toAddAut (MonoidAlgebra ℤ G)ˣ (α → MonoidAlgebra ℤ G)).comp
      (MonoidAlgebra.of ℤ G).toHomUnits)

variable [DecidableEq α]

/-- **The Magnus homomorphism** of a homomorphism `f` from the free group on the generators `x j` to
a group `G`: it sends a word `w` to the pair of its row of Fox derivatives `∂w/∂x_j`, read in the
group ring `ℤ[G]` along `f`, and of its image `f w`. It is a homomorphism to the semidirect product
with `G` of the module over `ℤ[G]` of the families of elements of `ℤ[G]` indexed by the generators,
on which `G` acts by multiplication from the left. For finitely many generators this module is free,
with one basis vector for each generator.

See more: Sale, Metric behaviour of the Magnus embedding, arXiv:1202.5343, §2.2; §3.1 (after Fox, 1953)
Original citation: Magnus, On a theorem of Marshall Hall.
See more: Sale, Metric behaviour of the Magnus embedding, arXiv:1202.5343, §3.1 (after Magnus, 1939);
Satoh, A survey of the Johnson homomorphisms of the automorphism groups of free groups,
arXiv:1204.0876, Definition 7.1; Druţu, Kapovich, Geometric Group Theory, Lemma 5.122
Convention: Fox's left derivatives, `∂(u v) = ∂u + u ∂v`. -/
def magnusHom (f : FreeGroup α →* G) :
    FreeGroup α →* Multiplicative (α → MonoidAlgebra ℤ G) ⋊[groupRingAction α G] G where
  toFun w := ⟨Multiplicative.ofAdd (Alexander.foxRow f w), f w⟩
  map_one' := by
    rw [Alexander.foxRow_one, map_one]
    rfl
  map_mul' u v := by
    rw [Alexander.foxRow_mul, map_mul]
    rfl

end Published3
