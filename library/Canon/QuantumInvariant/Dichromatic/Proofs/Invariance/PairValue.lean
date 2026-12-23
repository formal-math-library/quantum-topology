/-
Values of oriented three-manifolds with weighted framed loops.
-/
import Canon.Bridge.Proofs.Kirby.PairPresentation
import Canon.Bridge.Proofs.SpinModular.Pair.SphereFormula

/-!
# Values of three-manifolds with weighted framed loops

A surgery link `F` with framed loops `K` off it gets the number of `F` in the Kirby colour and of
`K` in given weighted colours, divided by the two Gauss sums to the powers of the indices of
inertia of `F`.  A closed oriented three-manifold with framed loops has the value of every surgery
link glued onto it, the loops being read alike.  No square root of the dimension and no modularity
enter.

## Main definitions

* `HandleCalculus.pairSum`, `HandleCalculus.pairValue`: the numbers of a link with loops beside it.
* `HandleCalculus.HasPairValue`: a manifold with weighted loops has the value.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)
open Canon.RibbonValue (surgeryFactor withLoops emptyGraph disjoint_emptyGraph)

namespace HandleCalculus

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]

open Canon Canon.RibbonValue in
/-- The number of the link `F` in the Kirby colour beside the loops `K` in the weighted colours
`W`, expanded linearly. -/
def pairSum (F K : SpatialFramedLink) (W : Fin K.numComponents → SimpleClass C → k) : k :=
  ∑ ψ : Fin K.numComponents → SimpleClass C, (∏ i, W i (ψ i)) *
    valueWithLoops k (withLoops (emptyGraph C) K.toFramedLink (fun i => (ψ i).rep)
      (disjoint_emptyGraph _)) F.toFramedLink (fun s : SimpleClass C => s.rep)
      fun _ s => qdim k s.rep

variable [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- The number of a surgery link with weighted loops divided by the Gauss sums to the powers of
the indices of inertia. -/
def pairValue (F K : SpatialFramedLink) (W : Fin K.numComponents → SimpleClass C → k) : k :=
  pairSum k F K W / surgeryFactor k C F

variable {k}

/-- The manifold `Y` with the framed loops `T`, the loop `i` weighted by `W i`, has the value `z`:
some link with loops glued onto it has it. -/
def HasPairValue (Y : ClosedOrientedManifold 3) {m : ℕ}
    (T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier) (W : Fin m → SimpleClass C → k) (z : k) :
    Prop :=
  ∃ (F K : SpatialFramedLink) (e : Fin m ≃ Fin K.numComponents),
    IsPairPresentation Y T F K e ∧ z = pairValue k F K fun i => W (e.symm i)

end HandleCalculus

end
