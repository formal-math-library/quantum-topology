import Canon.BarNatan.ElementaryCobordism
import Canon.BraidRep.Basic
import Canon.Lemmas.CategoryTheory.MonoidBimodules
import Canon.Published3.Frobenius.Handle

/-!
# The values of a two-dimensional field theory at cobordisms

A commutative Frobenius object `A` of a symmetric monoidal category is the value at the circle of a
two-dimensional topological field theory. The theory gives every cobordism from `l` to `m` numbered
circles a morphism `A^{⊗l} ⟶ A^{⊗m}`. If there are no ingoing circles, it is the state
`𝟙 ⟶ A^{⊗m}` of the surface.

The surfaces are given by the invariants which classify them: the partition of the boundary circles
among the components and the genus of every component.

## Main definition

* `Published3.Frobenius.cobordismState A l m S`: the value of the theory at the cobordism `S`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BarNatan BraidRep

open BarNatan.Smoothing (circles)

namespace Published3.Frobenius

universe v u

/-- The outgoing boundary circle `i` of a cobordism from `l` to `m` circles. -/
def circle {l m : ℕ} (i : Fin m) : Port (circles l) (circles m) :=
  Sum.inr (Sum.inr i)

/-- The ingoing boundary circle `i` of a cobordism from `l` to `m` circles. -/
def ingoingCircle {l m : ℕ} (i : Fin l) : Port (circles l) (circles m) :=
  Sum.inr (Sum.inl i)

/-- The surface `S` without its boundary circle `0`: if the component of this circle has other
boundary circles, the circle is closed by a disc, and if not, the component is left out. The other
circles keep their order. -/
def dropFirst {m : ℕ} (S : Cobordism (circles 0) (circles (m + 1))) :
    Cobordism (circles 0) (circles m) where
  rel := S.rel.comap (Sum.map id (Sum.map id Fin.succ))
  decRel _ _ := S.decRel _ _
  rel_pair i := i.elim0
  rel_pair' i := i.elim0
  genus x := S.genus (Sum.map id (Sum.map id Fin.succ) x)
  genus_congr _ _ h := S.genus_congr _ _ h
  closed := S.closed

/-- The boundary circles of a cobordism from `l` to `m + 1` circles among those of a cobordism from
`l + 1` to `m` circles: the outgoing circle `0` is the ingoing circle `0`, and the others keep their
order. -/
def turnedPort {l m : ℕ} : Port (circles l) (circles (m + 1)) → Port (circles (l + 1)) (circles m)
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl i) => ingoingCircle (Fin.succ i)
  | Sum.inr (Sum.inr i) => Fin.cases (ingoingCircle 0) circle i

/-- The surface `S` with its ingoing circle `0` taken as outgoing: it becomes the outgoing circle
`0`, and the other circles keep their order. -/
def turnFirst {l m : ℕ} (S : Cobordism (circles (l + 1)) (circles m)) :
    Cobordism (circles l) (circles (m + 1)) where
  rel := S.rel.comap turnedPort
  decRel _ _ := S.decRel _ _
  rel_pair i := i.elim0
  rel_pair' i := i.elim0
  genus x := S.genus (turnedPort x)
  genus_congr _ _ h := S.genus_congr _ _ h
  closed := S.closed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism `X^{⊗m} ⟶ X^{⊗(m+1)}` that applies the comultiplication to the factor `j` and moves
the first of the two new factors to the front. -/
def splitFactor [BraidedCategory C] (X : C) [ComonObj X] :
    (m : ℕ) → Fin m → (tensorPow X m ⟶ tensorPow X (m + 1))
  | 0, j => j.elim0
  | m + 1, j => Fin.cases (Δ[X] ▷ tensorPow X m ≫ (α_ X X (tensorPow X m)).hom)
      (fun i => X ◁ splitFactor X m i ≫ (braidFirst X (tensorPow X m)).hom) j

/-- The endomorphisms of the unit object form a commutative monoid. -/
abbrev endUnitCommMonoid : CommMonoid (End (𝟙_ C)) where
  mul_comm f g := MonoidBimodules.unit_end_comm g f

variable [SymmetricCategory C] (A : CommFrob.Obj C)

/-- The **state** `𝟙 ⟶ A^{⊗m}` of a surface `S` with `m` outgoing boundary circles and no ingoing
ones.

A component of genus `g` without boundary gives the unit of `A`, followed by `g` handles and the
counit, and a component of genus `g` with boundary circles gives the unit, followed by `g` handles
and by one comultiplication for every circle but one. These morphisms are tensored together, and
their factors are put into the order of the circles. The recursion removes the circle `0`, whose
factor is split from that of the next circle of the same component. -/
def outgoingState : (m : ℕ) → Cobordism (circles 0) (circles m) → (𝟙_ C ⟶ tensorPow A.X m)
  | 0, S =>
    letI := endUnitCommMonoid (C := C)
    Multiset.prod (M := End (𝟙_ C)) (S.closed.map fun g => genusState A.X g ≫ ε[A.X])
  | m + 1, S =>
    if h : ∃ j : Fin m, S.rel.r (circle 0) (circle j.succ) then
      outgoingState m (dropFirst S) ≫ splitFactor A.X m (Fin.find _ h)
    else
      (λ_ (𝟙_ C)).inv ≫ (genusState A.X (S.genus (circle 0)) ⊗ₘ outgoingState m (dropFirst S))

/-- The **value** `A^{⊗l} ⟶ A^{⊗m}` of the two-dimensional topological field theory of the
commutative Frobenius object `A` at a cobordism `S` from `l` to `m` numbered circles.

An ingoing circle is an outgoing one to which a cylinder with two ingoing ends is sewn; the value of
this cylinder is the pairing of `A`, the multiplication followed by the counit. So the value at `S`
is obtained from the state of the same surface all of whose boundary circles are outgoing, and this
state is the unit, followed by handles and comultiplications, for every component.

See more: kock-frobenius-algebras-2d-tqft-notes p.46
See more: kock-frobenius-algebras-2d-tqft-notes p.14
See more: teleman-structure-2d-semi p.2
Convention: the cobordisms are taken up to diffeomorphism, as those of `BarNatan.Cobordism` without corners. -/
def cobordismState : (l m : ℕ) → Cobordism (circles l) (circles m) →
    (tensorPow A.X l ⟶ tensorPow A.X m)
  | 0, m, S => outgoingState A m S
  | l + 1, m, S => A.X ◁ cobordismState l (m + 1) (turnFirst S) ≫
      (α_ A.X A.X (tensorPow A.X m)).inv ≫ (μ[A.X] ≫ ε[A.X]) ▷ tensorPow A.X m ≫
        (λ_ (tensorPow A.X m)).hom

end Published3.Frobenius
