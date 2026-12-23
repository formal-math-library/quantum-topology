/-
The maps that link cobordisms induce on Lee homology.
-/
import Canon.BarNatan.MovieHomology
import Canon.Lemmas.BarNatan.ParityFunctor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The maps of link cobordisms on Lee homology

Lee's link homology `Kh′` comes from the cube of smoothings of a diagram and from a topological
field theory `A′`, a deformation of Khovanov's.  A link cobordism, cut into elementary ones, induces
a map of Lee homology: the births, the deaths and the saddles act through the field theory, and the
Reidemeister moves by the chain maps that show the invariance of the homology.

## Main definitions

* `AdditionalLemmas.leeTQFT`: Lee's topological field theory `A′`, with rational coefficients.
* `AdditionalLemmas.leeCobordismMap`: the map of a link cobordism on Lee homology.
-/

open BarNatan CategoryTheory

noncomputable section

namespace AdditionalLemmas

/-- **Lee's topological field theory** `A′` with rational coefficients, as a functor on Bar-Natan's
category `Cob³/l(∅)`.  A collection of `n` loops is sent to the `n`-th tensor power of the space `V`
with the basis `v₊`, `v₋`.  The birth of a circle is `ι′ : 1 ↦ v₊` and its death is
`ε′ : v₊ ↦ 0, v₋ ↦ 1`, as for Khovanov.  Two circles merge by `m′` and one circle splits by `Δ′`,
which differ from Khovanov's maps in `m′(v₋ ⊗ v₋) = v₊` and `Δ′(v₋) = v₋ ⊗ v₋ + v₊ ⊗ v₊`.

See more: rasmussen-slice-genus p.4
Convention: the theory is taken over the integers, where `BarNatan.parityFunctor` gives it by its matrices in the bases of pure tensors of `v₊` and `v₋`, and then tensored with the rational numbers. -/
def leeTQFT : Cob3l 0 ⥤ ModuleCat.{0} ℚ :=
  parityFunctor ⋙ ModuleCat.extendScalars (Int.castRingHom ℚ)

instance : leeTQFT.Additive :=
  have : (ModuleCat.extendScalars.{0} (Int.castRingHom ℚ)).Additive :=
    (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ)).left_adjoint_additive
  inferInstanceAs (parityFunctor ⋙ ModuleCat.extendScalars (Int.castRingHom ℚ)).Additive

/-- The **map `φ_S : Kh′(L₀) → Kh′(L₁)` of a link cobordism on Lee homology**, in the homological
degree `r`.  The cobordism is given by a movie `m` of link diagrams from `X` to `Y`, which cuts it
into elementary cobordisms.  A birth, a death or a saddle acts at every vertex of the cube of
smoothings, by `ι′`, by `ε′`, or by `m′` where the saddle merges two circles and by `Δ′` where it
splits one.  A Reidemeister move acts by the isomorphism that shows the invariance of the homology.
The map of the movie is the composite of those of its steps.  The homology groups are isomorphic to
the groups `KhovanovB.leeHomologyDegree` of the codes of `X` and `Y`.

See more: standard textbooks
See more: rasmussen-slice-genus p.10
Convention: the value depends on the movie, as in the source, which does not prove more. A Reidemeister move acts by Bar-Natan's chain map in place of Lee's `ρ′ᵢ`; the two agree on homology up to sign. The states of a diagram `Z` are ordered by `so Z`, to write its complex down. -/
def leeCobordismMap
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) (r : ℤ) :
    (homology leeTQFT r).obj ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩ ⟶
      (homology leeTQFT r).obj ⟨(toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))⟩ :=
  m.homologyMap leeTQFT so r

end AdditionalLemmas
