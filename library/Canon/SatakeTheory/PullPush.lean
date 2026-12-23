import Canon.LanglandsStatement.HeckeFunctorsAct
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Pull-push of canonical equivalences

In a family over a base with edges `w ← t → v`, an object over `w` is pulled back to `t` and pushed
forward to `v`.  A canonical equivalence compares two transports to `w`, and its pull-push compares
two transports to `v`.

## Main definitions

* `SatakeTheory.IsPullPush`: a family of arrows is the pull-push of another one with the same start.
* `SatakeTheory.CanonicalEquivalence.IsPullPushOf`: a canonical equivalence is the pull-push of
  another one, after a map of families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {X Y S : SSet.{u}} {s t t' v w w' : S _⦋0⦌} {f : Edge s t} {d : Edge t w} {g : Edge t v}
  {x : Edge s w} {e : Edge s v}

/-- The family `c` of arrows is the family `m` followed by the family `h`, over the triangle `σ`. -/
def IsComposite (q : Y ⟶ S) (σ : Edge.CompStruct f g e) {K : SSet.{u}} (m h c : K ⊗ Δ[1] ⟶ Y) :
    Prop :=
  ∃ z : K ⊗ Δ[2] ⟶ Y, z ≫ q = snd _ _ ≫ yonedaEquiv.symm σ.simplex ∧
    K ◁ stdSimplex.δ 2 ≫ z = m ∧ K ◁ stdSimplex.δ 0 ≫ z = h ∧ K ◁ stdSimplex.δ 1 ≫ z = c

/-- **Pull-push** along `w ← t → v`: pull back along the one edge, push forward along the other.
The arrows `a` lead from the objects of a family over `s` to objects over `w`, and the arrows `c`
from the same objects to the pull-push of these: for some arrows `m` to objects over `t` the `a` are
`m` followed by Cartesian edges over `d`, and the `c` are `m` followed by coCartesian edges over
`g`.

See more: standard textbooks
Convention: objects are pulled back by Cartesian edges, those whose opposites are coCartesian, and pushed forward by coCartesian ones; the object that is pulled back comes with an arrow from one over `s`, and so does its pull-push. -/
def IsPullPush (q : Y ⟶ S) (τ : Edge.CompStruct f d x) (σ : Edge.CompStruct f g e) {K : SSet.{u}}
    (a c : K ⊗ Δ[1] ⟶ Y) : Prop :=
  ∃ m h k : K ⊗ Δ[1] ⟶ Y, IsComposite q τ m h a ∧ IsComposite q σ m k c ∧
    (∀ i, IsCoCartesianEdge (opFunctor.map q)
      (opObjEquiv.symm (yonedaEquiv (lift (const i) (𝟙 Δ[1]) ≫ h)))) ∧
    ∀ i, IsCoCartesianEdge q (yonedaEquiv (lift (const i) (𝟙 Δ[1]) ≫ k))

variable {p : X ⟶ S} {f' : Edge s t'} {g' : Edge t' v} {b : Edge s w'} {i : Edge w' w}
  {σ : Edge.CompStruct f g e} {σ' : Edge.CompStruct f' g' e}
  {τ : Edge.CompStruct f d x} {τ' : Edge.CompStruct b i x}

/-- The transformation `c` goes from the one to the other transport that the canonical equivalence
`E` compares: it is constant at their start and `E` at their end. -/
def CanonicalEquivalence.IsComparison (E : CanonicalEquivalence p σ σ')
    (c : ((fibre p s : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) : Prop :=
  ι₀ ▷ Δ[1] ≫ c = E.transport ∧ ι₁ ▷ Δ[1] ≫ c = E.transport' ∧
    ι₀ ≫ c = fst _ _ ≫ (fibre p s).ι ∧ ι₁ ≫ c = E.hom ≫ (fibre p v).ι

/-- **Pull-push** along `w ← t → v`: pull back along the one edge, push forward along the other.
In the family that `R` goes to, the functor that pulls back along `d` and pushes forward along `g`
carries the canonical equivalence `D` to `E`.  Its values at the two transports that `D` compares
are the two that `E` compares, under the objects that are transported.

See more: standard textbooks
Convention: objects are pulled back by Cartesian edges and pushed forward by coCartesian ones, in the family that `R` goes to; the literature does this with objects and functors, and has no name for the relation between two canonical equivalences. -/
def CanonicalEquivalence.IsPullPushOf (E : CanonicalEquivalence p σ σ')
    (D : CanonicalEquivalence p τ τ') (R : Under (Over.mk p)) : Prop :=
  ∃ a c, D.IsComparison a ∧ E.IsComparison c ∧
    IsPullPush R.right.hom τ σ (a ≫ R.hom.left) (c ≫ R.hom.left)

end SatakeTheory
