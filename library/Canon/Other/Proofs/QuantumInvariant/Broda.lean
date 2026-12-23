import Canon.Other.Proofs.Manifold.KirbyDiagram
import Canon.Other.Proofs.QuantumInvariant.RTInvariant
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The generalized Broda invariant of closed four-manifolds

For a ribbon fusion category the sum of the simple objects weighted by their dimensions gives a
link evaluation that is invariant under handle slides. Normalised by the values of the coloured
Hopf link and of the coloured unknot, it is an invariant of 4-manifolds given by Kirby diagrams.

## Main definitions

* `Canon.kirbyHopfValue`: the value of the Hopf link with both components coloured by this sum.
* `Canon.IsThreeConformed`, `Canon.IsFourConformed`: the non-degeneracy conditions on the values.
* `Canon.IsBrodaValue`: the generalized Broda invariant, as a relation.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

universe w v u

/-- The nullity of the linking matrix of a framed link: the dimension of its kernel over `ℚ`. -/
def SpatialFramedLink.linkingNullity (L : SpatialFramedLink) : ℕ :=
  L.numComponents - (L.linkingMatrix.map (Int.cast : ℤ → ℚ)).rank

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]

/-- The value `b` of the Hopf link whose two components are both coloured by the sum of the
simple objects weighted by their dimensions.


-/
def kirbyHopfValue : k :=
  ∑ s : SimpleClass C, ∑ t : SimpleClass C, qdim k s.rep * qdim k t.rep * sMatrix k C s t

/-- A category is 3-conformed when the values of the unknots with framings `+1` and `-1`, coloured
by the weighted sum of the simple objects, are non-zero. These values are the two Gauss sums.

-/
def IsThreeConformed : Prop :=
  gaussSum k C ≠ 0 ∧ gaussSumInv k C ≠ 0

/-- A category is 4-conformed when the value `b` of the coloured Hopf link and the sum `N` of the
squares of the dimensions of the simple objects are non-zero.

-/
def IsFourConformed : Prop :=
  kirbyHopfValue k C ≠ 0 ∧ sphericalDim k C ≠ 0

/-- The number of Broda's formula at a framed link `L` and a diagram of it labelled by its `m`
components: the weighted sum, times `r ^ (ν - m)`, times `N ^ (-ν)`, where `ν` is the nullity of
the linking matrix and `r` stands for the square root of the value `b` of the Hopf link. -/
def brodaFormula (r : k) (L : SpatialFramedLink) {m : ℕ}
    (d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] [])
    (hd : d.IsComponentLabelled) : k :=
  colouringSum k C d hd * r ^ ((L.linkingNullity : ℤ) - m) *
    sphericalDim k C ^ (-(L.linkingNullity : ℤ))

/-- The generalized Broda invariant for a root `r` of the value `b` of the coloured Hopf link, as
a relation between a closed oriented 4-manifold and a number: for some Kirby diagram of the
manifold and some labelled diagram of its link, every component coloured by the weighted sum of
the simple objects, the number is `ω(L) r ^ (ν - |L|) N ^ (-ν)`.
Only connected manifolds have Kirby diagrams.


-/
def IsBrodaValue [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] (r : k) {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
    [T2Space W] [CompactSpace W] (o : ManifoldOrientation (𝓡 4) W) (x : k) : Prop :=
  r ^ 2 = kirbyHopfValue k C ∧ IsFourConformed k C ∧
    ∃ (L : SpatialFramedLink) (S : Finset (Fin L.numComponents)) (m : ℕ)
      (d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] [])
      (hd : d.IsComponentLabelled),
      L.IsKirbyDiagram S o ∧ d.linkDiagram.RepresentsFramed L ∧
      x = brodaFormula k C r L d hd

end Canon

end
