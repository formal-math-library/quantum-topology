/-
Framings of the points of a character stack.
-/
import Canon.CharacterStack.Basic

/-!
# Framings of local systems

A point of the character stack of a space `X` is a local system on `X`. With a trivialisation of
its fibres at the base points it is the same as a homomorphism from the fundamental group to the
structure group `G`, its monodromy: the scheme of these homomorphisms is the space of local systems
with a framing, and it covers the character stack.

## Main definitions

* `Published2.CharacterStack.Framing x f`: the framings over `f : R ⟶ S` of the point `x` of the
  character stack over `R`.
* `Published2.CharacterStack.Framing.monodromy`: the monodromy of a local system with a framing.
-/

open CategoryTheory AffineGroup

universe u w

noncomputable section

namespace Published2.CharacterStack

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [TopologicalSpace X]

/-- A **framing** of a local system `x` on `X`, that is a point of the character stack of `X` with
values in an algebra `R`, over an algebra map `f : R ⟶ S`: a trivialisation over `S` of the fibres
of `x` at the base points, one in every path component of `X`. The fibre at a base point is a torsor
under the structure group, and a trivialisation of it is given by a point.

See more: bzbj-quantum-character-varieties p.6
Convention: the point corresponds to the unit section of the trivial torsor; the base points are those chosen in the definition of the character stack. -/
@[ext]
structure Framing (x : (CharacterStack k H X).obj) {S : CommAlgCat.{u} k}
    (f : (CharacterStack k H X).p.obj x ⟶ S) where
  /-- The point with values in `S` of the fibre at the base point of `c`. -/
  point (c : ZerothHomotopy X) : (x.2 c).torsor.carrier →ₐ[k] S
  /-- It lies over `f`. -/
  comp_str (c : ZerothHomotopy X) : (point c).comp (x.2 c).torsor.str = f.hom

/-- The **monodromy** of a local system with a framing over `S`: at the base point of every path
component of `X`, a homomorphism from the fundamental group to the points of the structure group
with values in `S`.

See more: bzbj-quantum-character-varieties p.6 -/
def Framing.monodromy {x : (CharacterStack k H X).obj} {S : CommAlgCat.{u} k}
    {f : (CharacterStack k H X).p.obj x ⟶ S} (F : Framing x f) (c : ZerothHomotopy X) :
    FundamentalGroup X c.out →* Points k H S :=
  (Points.map (F.point c)).comp (x.2 c).rep

end Published2.CharacterStack
