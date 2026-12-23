/-
The value of a field theory on a closed 4-manifold as a scalar, for a presentation of the
Morita 4-category of braided tensor categories.
-/
import Canon.HigherCat.ClosedValue
import Canon.Lemmas.PrTensor.CenteredScalar
import Canon.PrTensor.Presentation
import Canon.PrTensor.RegularAlgebra

/-!
# The scalar that a field theory assigns to a closed 4-manifold

In the Morita 4-category of braided tensor categories over a field `k`, and in its
sub-4-category of braided fusion categories, the unit object is the category of vector
spaces, and the 4-endomorphisms of the identity 3-morphism of the identity 2-morphism of the
identity 1-morphism of the unit object are the scalars of `k`. A field theory with values in
such a 4-category sends a closed 4-manifold to a 4-dimensional endomorphism of the unit, so
to a scalar. This file says when that value is a given scalar, for a functor `A` from Segal's
category `Γ` with a presentation `P` (`PrTensor.BrTensPresentation`) and a homotopy coherent
map `Z` of `Γ`-objects into `A`.

A closed manifold is a 4-morphism with the faces of the unit cell under it, a bordism from
the empty manifold to itself in each direction, and the value of `Z` at it is a 4-fold loop
of `A⟨1⟩` at the image of an object of the unit part `A⟨0⟩`, by
`HigherCat.symmMonoidalFun.IsLoopValue`. The presentation gives a 4-morphism for
each scalar `z`, the one that it assigns to `z` times the identity transformation of the
identity functor of the category of vector spaces; it lies in the iterated spaces of arrows
between the cells that `P` assigns to the unit object and its identities. To read it as a
4-fold loop at the unit, the presentation is asked to be strict at the unit: these four cells
are the image of an object of `A⟨0⟩` and its iterated identity arrows, on the nose.

## Main definitions

* `PrTensor.BrTensPresentation.IsStrictAtUnit P`: the presentation `P` is strict at the unit,
  so that the scalars are 4-fold loops at the unit.
* `PrTensor.BrTensPresentation.IsScalarValue P hP Z p z`: for a presentation `P` that is strict
  at the unit, the value of `Z` at the 4-morphism `p` is the scalar `z`.
-/

namespace PrTensor

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace BrTensPresentation.IsScalarValue

section Scalar

variable {k : Type u} [Field k]

/-- The identity 2-morphism of the identity 1-morphism of the unit object of the Morita
4-category of braided tensor categories: the identity centered bimodule category of the
regular central algebra of the category of vector spaces. -/
noncomputable abbrev unitBimod (k : Type u) [Field k] :
    CenteredBimod (CentralAlg.regular (BrTensCat.vect k)) (CentralAlg.regular (BrTensCat.vect k)) :=
  CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k))

/-- The unit object, the category of vector spaces, as an object of the sub-4-category
`S`. -/
abbrev unitObj (S : SubBrTens k) : S.Obj :=
  ⟨BrTensCat.vect k, S.obj_vect⟩

/-- The identity 1-morphism of the unit object, the regular central algebra of the category
of vector spaces, as a 1-morphism of the sub-4-category `S`. -/
noncomputable abbrev unitOne (S : SubBrTens k) : S.One (unitObj S) (unitObj S) :=
  ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩

/-- The identity 2-morphism of the identity 1-morphism of the unit object as a 2-morphism of
the sub-4-category `S`. -/
noncomputable abbrev unitTwo (S : SubBrTens k) : S.Two (unitOne S) (unitOne S) :=
  ⟨unitBimod k, S.two_regular (S.one_regular S.obj_vect)⟩

/-- The identity 3-morphism of the identity 2-morphism of the identity 1-morphism of the
unit object, the identity functor of the category of vector spaces, as a 3-morphism of the
sub-4-category `S`. -/
noncomputable abbrev unitThree (S : SubBrTens k) : S.Three (unitTwo S) (unitTwo S) :=
  ⟨𝟙 (unitBimod k), S.three_id (S.two_regular (S.one_regular S.obj_vect))⟩

/-- The scalar `z` as a 4-morphism of the Morita 4-category of braided tensor categories, from
the identity 3-morphism of the identity 2-morphism of the identity 1-morphism of the unit
object to itself: `z` times the identity transformation of the identity functor of the
category of vector spaces. -/
noncomputable abbrev unitFour (k : Type u) [Field k] (z : k) :
    (𝟙 (unitBimod k) : unitBimod k ⟶ unitBimod k) ⟶ 𝟙 (unitBimod k) :=
  CenteredBimod.scalar (unitBimod k) z

end Scalar

/-- The arrows of `A⟨1⟩` from the object `x` to itself. -/
abbrev EndOne (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4) (x : (A.obj (1 : ℕ)).Obj) : Type u :=
  ((A.obj (1 : ℕ)).homSpace x x).Obj

/-- The arrows from `f` to itself, for an arrow `f` of `A⟨1⟩` from an object to itself. -/
abbrev EndTwo (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4) {x : (A.obj (1 : ℕ)).Obj}
    (f : EndOne A x) : Type u :=
  (((A.obj (1 : ℕ)).homSpace x x).homSpace f f).Obj

/-- The arrows from `g` to itself, for an arrow `g` from `f` to `f`. -/
abbrev EndThree (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4) {x : (A.obj (1 : ℕ)).Obj}
    {f : EndOne A x} (g : EndTwo A f) : Type u :=
  ((((A.obj (1 : ℕ)).homSpace x x).homSpace f f).homSpace g g).Obj

/-- The arrows from `h` to itself, for an arrow `h` from `g` to `g`. -/
abbrev EndFour (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4) {x : (A.obj (1 : ℕ)).Obj}
    {f : EndOne A x} {g : EndTwo A f} (h : EndThree A g) : Type u :=
  (((((A.obj (1 : ℕ)).homSpace x x).homSpace f f).homSpace g g).homSpace h h).Obj

/-- The cells `x`, `f`, `g`, `h` of `A⟨1⟩` are the unit and its identities at the object `e`
of `A⟨0⟩`: the object `x` is the image of `e` in `A⟨1⟩`, and `f` is the identity arrow of
`x`, `g` the identity arrow of `f` and `h` the identity arrow of `g`, as equalities. -/
def IsUnitCellsAt (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4) (e : (A.obj (0 : ℕ)).Obj)
    (x : (A.obj (1 : ℕ)).Obj) (f : EndOne A x) (g : EndTwo A f) (h : EndThree A g) : Prop :=
  x = gammaBase A e (1 : ℕ) ∧ f = (A.obj (1 : ℕ)).idHom x ∧
    g = ((A.obj (1 : ℕ)).homSpace x x).idHom f ∧
    h = (((A.obj (1 : ℕ)).homSpace x x).homSpace f f).idHom g

/-- The cells `x`, `f`, `g`, `h` of `A⟨1⟩` are the unit and its identities: they are so at
some object of the unit part `A⟨0⟩`. -/
def _root_.PrTensor.BrTensPresentation.IsStrictAtUnit.IsUnitCells
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4) (x : (A.obj (1 : ℕ)).Obj)
    (f : EndOne A x) (g : EndTwo A f) (h : EndThree A g) : Prop :=
  ∃ e : (A.obj (0 : ℕ)).Obj, IsUnitCellsAt A e x f g h

/-- The `k`-fold loops of `A⟨1⟩` at the image of the object `e` of `A⟨0⟩`, for a functor `A`
from Segal's category to (n+k)-uple simplicial spaces: the objects of the `k`-fold looping of
`A⟨1⟩` at that image. -/
abbrev UnitLoop (k : ℕ) {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (e : (A.obj (0 : ℕ)).Obj) : Type u :=
  (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj

/-- An arrow from `h` to `h`, for cells `x`, `f`, `g`, `h` of `A⟨1⟩` that are the unit and its
identities at the object `e` of `A⟨0⟩`, is a 4-fold loop of `A⟨1⟩` at the image of `e`: the
same arrow, read along the four equalities. -/
def loopOfEq (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4) (e : (A.obj (0 : ℕ)).Obj)
    (x : (A.obj (1 : ℕ)).Obj) (f : EndOne A x) (g : EndTwo A f) (h : EndThree A g)
    (hp : IsUnitCellsAt A e x f g h) (y : EndFour A h) :
    UnitLoop 4 (n := 0) A e :=
  cast (by
    obtain ⟨hx, hf, hg, hh⟩ := hp
    subst hx hf hg hh
    exact congrArg NUpleSimplicialSpace.Obj rfl) y

/-- A 4-morphism of a 4-uple simplicial space `X`, a vertex of its level `(1, 1, 1, 1)`, as
a vertex of the level under the points of the 4-fold loopings, which is the same level with
its multi-index written as four entries `1` put before the empty multi-index. -/
noncomputable def loopCell {X : NUpleSimplicialSpace.{u} 4}
    (p : (X.obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) :
    (X.obj (op (loopIndex 4 (zeroIndex 0)))) _⦋0⦌ :=
  (X.map (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p

variable {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}

/-- The value of the homotopy coherent map `Z` at the 4-morphism `p` of `F⟨1⟩` is the arrow
`y` from `h` to `h`, for cells `x`, `f`, `g`, `h` of `A⟨1⟩` that are the unit and its
identities: they are so at an object `e` of `A⟨0⟩`, and the 4-fold loop at the image of `e`
that `y` then is, is the value of `Z` at `p`. Between cells that are not unit cells no arrow
is a value. -/
def IsCellValue (Z : (symmMonoidalFun F A).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (x : (A.obj (1 : ℕ)).Obj) (f : EndOne A x) (g : EndTwo A f) (h : EndThree A g)
    (y : EndFour A h) : Prop :=
  ∃ (e : (A.obj (0 : ℕ)).Obj) (hp : IsUnitCellsAt A e x f g h),
    symmMonoidalFun.IsLoopValue 4 (n := 0) Z (loopCell (X := F.obj (1 : ℕ)) p) e
      (loopOfEq A e x f g h hp y)

end BrTensPresentation.IsScalarValue

/-- The presentation `P` of `A` as a symmetric monoidal sub-4-category `S` of the Morita
4-category of braided tensor categories over `k` is strict at the unit: some object `e` of
the unit part `A⟨0⟩` has as its image in `A⟨1⟩` the object that `P` assigns to the unit
object, the category of vector spaces, and the cells that `P` assigns to the identity
1-morphism of the unit object, to the identity 2-morphism of that and to the identity
3-morphism of this one are the identity arrow of that object, the identity arrow of this
arrow and the identity arrow of the latter, all as equalities.

For such a presentation the 4-morphisms that `P` assigns to the scalars of `k`, the bimodule
transformations of the identity functor of the category of vector spaces, are 4-fold loops of
`A⟨1⟩` at the unit, which is where a field theory with values in `A` takes a closed
4-manifold: this is the form of a presentation for which
`PrTensor.BrTensPresentation.IsScalarValue` states the scalar of a field theory at a closed
4-manifold.

See more: brochier-jordan-snyder-dualizability p.18
Convention: the source chooses no model of BrFus; here a model is a functor from `Γ` with a presentation, strict at the unit if the unit object and its identity 1-, 2- and 3-morphisms are presented on the nose, by equalities, not equivalences; the 4-morphisms over them are the scalars, read up to paths. -/
def BrTensPresentation.IsStrictAtUnit {k : Type u} [Field k] {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} (P : BrTensPresentation S A) : Prop :=
  IsStrictAtUnit.IsUnitCells A (P.obj (IsScalarValue.unitObj S))
    (P.one (IsScalarValue.unitOne S)) (P.two (IsScalarValue.unitTwo S))
    (P.three (IsScalarValue.unitThree S))

/-- For a presentation `P` of `A` as a symmetric monoidal sub-4-category `S` of the Morita
4-category of braided tensor categories over `k` that is strict at the unit, and a homotopy
coherent map `Z` of `Γ`-objects from `F` to `A`, a field theory when `F` is a bordism
category, the value of `Z` at the 4-morphism `p` of `F⟨1⟩` is the scalar `z` of `k`: for a
closed 4-manifold `p`, its numerical invariant under the field theory `Z` is `z`.

A field theory assigns to a closed manifold an endomorphism of its value at the empty
manifold, and such an endomorphism is a scalar. The scalar `z` is here the 4-morphism `y`
that `P` assigns to `z` times the identity transformation of the identity functor of the
category of vector spaces, a centered bimodule category over its regular central algebra; it
is an arrow from `h` to `h`, where `x`, `f`, `g`, `h` are the cells that `P` assigns to the
unit object, to its identity 1-morphism, to the identity 2-morphism of that and to the
identity 3-morphism of this one. As `P` is strict at the unit, `x` is the image in `A⟨1⟩` of
an object `e` of `A⟨0⟩` and `f`, `g`, `h` are the identity arrows of `x`, `f`, `g`, so that
`y` is a 4-fold loop of `A⟨1⟩` at the image of `e`; there is one such object `e`, as the
morphism `⟨0⟩ ⟶ ⟨1⟩` has a left inverse. The relation says that the value of `Z` at `p` is
that loop, in the sense of `HigherCat.symmMonoidalFun.IsLoopValue`; so `p` is closed, with the faces of the unit cell
under it in each of its four directions, as a closed manifold is a bordism from the empty
manifold to itself, and `Z` sends `p` to the loop.

See more: brochier-jordan-snyder-dualizability p.18
Convention: false at a 4-morphism not closed on the nose, outside the source's domain. The source chooses no model of BrFus: a presentation strict at the unit is the datum identifying `A` with it, and the scalar is relative to it; another changes all scalars by one bijection respecting products, so `0` and `1` stay. -/
def BrTensPresentation.IsScalarValue {k : Type u} [Field k] {S : SubBrTens k}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} (P : BrTensPresentation S A)
    (_hP : BrTensPresentation.IsStrictAtUnit P) (Z : (symmMonoidalFun F A).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) (z : k) :
    Prop :=
  IsScalarValue.IsCellValue Z p (P.obj (IsScalarValue.unitObj S))
    (P.one (IsScalarValue.unitOne S)) (P.two (IsScalarValue.unitTwo S))
    (P.three (IsScalarValue.unitThree S))
    (P.four (f := IsScalarValue.unitThree S) (g := IsScalarValue.unitThree S)
      (IsScalarValue.unitFour k z))

end PrTensor
