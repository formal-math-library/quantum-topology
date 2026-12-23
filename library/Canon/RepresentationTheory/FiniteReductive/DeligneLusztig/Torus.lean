import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Induction

/-!
# Maximal tori stable under a Frobenius endomorphism

Let `G = Spec H` be a connected reductive group over an algebraically closed field `k`. A cocharacter `l`
of `G` gives the parabolic subgroup `P(l)` of the points `g` for which `l(t) g l(t)⁻¹` has a limit for
`t → 0`; its unipotent radical `U(l)` consists of the points with the limit `1`, and the centraliser
`L(l)` of `l` is a Levi subgroup of `P(l)`. All parabolic subgroups with their Levi subgroups arise in
this way, and `L(l)` is a maximal torus, `P(l)` a Borel subgroup, if and only if `L(l)` is commutative.

* `ComplementaryLemmas.dynamicRadical`: the unipotent radical `U(l)`.
* `ComplementaryLemmas.FrobeniusTorus φ`: a maximal torus that is stable under `F`, with a Borel subgroup
  containing it, and the Deligne–Lusztig induction from it.
* `ComplementaryLemmas.DualTori`: a maximal torus of `G` and one of a dual group, in duality.
-/

noncomputable section

universe u

open HopfAlgebra

namespace ComplementaryLemmas

section Cocharacter

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The unipotent radical of the parabolic subgroup `dynamicParabolic l` of a cocharacter `l` of `G`,
with the Levi complement `dynamicLevi l`: the points `g` for which `l(t) g l(t)⁻¹` extends to `t = 0`
with the value `1` there. -/
def dynamicRadical (l : H →ₐc[k] LaurentPolynomial k) (R : Type*) [CommRing R] [Algebra k R] :
    Subgroup (Points k H R) :=
  ((pointsMap k H ((Polynomial.aeval (0 : R)).restrictScalars k)).ker.map
    (pointsMap k H ((Polynomial.toLaurentAlg (R := R)).restrictScalars k))).comap
      (conjByCocharacter l R)

end Cocharacter

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- An `F`-stable maximal torus `T` of a connected reductive group `G = Spec H` over an algebraically
closed field, together with a Borel subgroup `B` that contains `T` and need not be `F`-stable; `φ` is
the comorphism of `F`. The pair is given by a cocharacter with a commutative centraliser: this
centraliser is `T`, and `B` is the parabolic subgroup of the cocharacter. Every maximal torus with a
Borel subgroup containing it arises in this way. -/
structure FrobeniusTorus (φ : H →ₐc[k] H) where
  /-- The cocharacter. -/
  cocharacter : H →ₐc[k] LaurentPolynomial k
  /-- Its centraliser is commutative. -/
  comm : ∀ a ∈ dynamicLevi cocharacter k, ∀ b ∈ dynamicLevi cocharacter k, a * b = b * a
  /-- Its centraliser is `F`-stable. -/
  map_torus : (dynamicLevi cocharacter k).map (pointsEnd φ k) = dynamicLevi cocharacter k

namespace FrobeniusTorus

variable {φ : H →ₐc[k] H} (T : FrobeniusTorus φ)

/-- The points of the torus `T`. -/
def torus : Subgroup (Points k H k) := dynamicLevi T.cocharacter k

/-- The points of the unipotent radical of the Borel subgroup `B`. -/
def radical : Subgroup (Points k H k) := dynamicRadical T.cocharacter k

/-- The finite torus `T^F`, as a subgroup of `G^F`. -/
abbrev fixed : Subgroup ((pointsEnd φ k).eqLocus (MonoidHom.id _)) := T.torus.subgroupOf _

/-- The Deligne–Lusztig induction `R_T^G` from the functions on `T^F` to those on `G^F`. -/
def induction (K : Type*) [Field K] [Finite ((pointsEnd φ k).eqLocus (MonoidHom.id _))] :
    (T.fixed → K) →ₗ[K] ((pointsEnd φ k).eqLocus (MonoidHom.id _) → K) :=
  deligneLusztigInduction (pointsEnd φ k) T.radical T.torus K

end FrobeniusTorus

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H']

/-- Maximal tori `T = Spec k[X]` of `G` and `T* = Spec k[Y]` of `G*` that are stable under the
Frobenius endomorphisms `F` and `F*`, with the comorphisms `φ` and `φ'`, and in duality: the characters
of each torus are the cocharacters of the other, the roots of `G` are the coroots of `G*` and
conversely, and the actions of `F` on `X` and of `F*` on `Y` are adjoint. -/
structure DualTori (φ : H →ₐc[k] H) (φ' : H' →ₐc[k] H') (ι X Y : Type u) [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] where
  /-- The torus `T` with the root datum of `G`. -/
  splitting : SplitReductiveGroup k H ι X Y
  /-- The torus `T*` with the root datum of `G*`. -/
  splitting' : SplitReductiveGroup k H' ι Y X
  /-- The root data are dual. -/
  rootDatum_eq : splitting'.rootDatum = splitting.rootDatum.flip
  /-- The action of `F` on the characters of `T`. -/
  frobenius : X →+ X
  /-- The action of `F*` on the characters of `T*`. -/
  frobenius' : Y →+ Y
  /-- `F` maps `T` to itself, with this action. -/
  torus_apply : ∀ h, splitting.torus (φ h) = AddMonoidAlgebra.mapDomain frobenius (splitting.torus h)
  /-- `F*` maps `T*` to itself, with this action. -/
  torus_apply' : ∀ h,
    splitting'.torus (φ' h) = AddMonoidAlgebra.mapDomain frobenius' (splitting'.torus h)
  /-- The two actions are adjoint. -/
  adjoint : ∀ x y, splitting.rootDatum.toLinearMap (frobenius x) y =
    splitting.rootDatum.toLinearMap x (frobenius' y)

namespace DualTori

variable {φ : H →ₐc[k] H} {φ' : H' →ₐc[k] H'} {ι X Y : Type u} [Finite ι] [AddCommGroup X]
  [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] (P : DualTori φ φ' ι X Y)

/-- The point of `T` at which the characters have the values `t`. -/
def point (t : Multiplicative X →* k) : Points k H k :=
  torusPoint (P.splitting.torus : H →ₐ[k] AddMonoidAlgebra k X) t

/-- The point of `T*` at which the characters have the values `t`. -/
def point' (t : Multiplicative Y →* k) : Points k H' k :=
  torusPoint (P.splitting'.torus : H' →ₐ[k] AddMonoidAlgebra k Y) t

/-- The dual tori `Q` arise from `P` by conjugation with an element of `L` and one of `L'`, so that the
characters of `T` are matched with the cocharacters of `T*` in the same way up to the Weyl group. -/
def IsConj (P Q : DualTori φ φ' ι X Y) (L : Subgroup (Points k H k))
    (L' : Subgroup (Points k H' k)) : Prop :=
  Q.splitting.rootDatum = P.splitting.rootDatum ∧
    (∃ g ∈ L, ∀ t, Q.point t = g * P.point t * g⁻¹) ∧
      ∃ g ∈ L', ∀ t, Q.point' t = g * P.point' t * g⁻¹

/-- The centraliser in `G` of the cocharacter `y` of `T`, a Levi subgroup of `G`. -/
def levi (y : Y) : Subgroup (Points k H k) :=
  dynamicLevi ((P.splitting.cocharacter y).comp P.splitting.torus) k

/-- The centraliser in `G*` of the cocharacter `x` of `T*`, a Levi subgroup of `G*`. -/
def levi' (x : X) : Subgroup (Points k H' k) :=
  dynamicLevi ((P.splitting'.cocharacter x).comp P.splitting'.torus) k

end DualTori

end ComplementaryLemmas
