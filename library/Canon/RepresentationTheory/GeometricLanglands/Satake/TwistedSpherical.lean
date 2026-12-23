import Canon.ClassicalLanglands.LoopQuotient
import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.SatakeTheory.Existence.QuotientGroups
import Canon.RepresentationTheory.GeometricLanglands.AffineFlag
import Mathlib.Algebra.Torsor.Basic

/-!
# Twisted spherical categories

Let `M → G` be a map of affine group schemes over `k`, for example the inclusion of a Levi subgroup,
and `P` a torsor under the arc group `L⁺M`.  The arc group `L⁺G` and the affine Grassmannian `Gr_G`
are twisted by `P`, and the twisted group acts on the twisted space.  The D-modules on the quotient
form the twisted spherical category `Sph_{G,P}`.

## Main definitions

* `MulAction.DiagonalTwist K P Y`: the twist `P ×^K Y` of a set.
* `ComplementaryLemmas.IsSimplyTransitive P`: a functor with a simply transitive action.
* `ComplementaryLemmas.twistedGroup ι P`, `ComplementaryLemmas.twisted ι P A`: the twists of a functor of groups
  and of a functor it acts on.
* `AlgebraicGeometry.AffineGrassmannian.TwistedSphericalHecke ι P`: the twisted spherical category.
-/

universe u

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian CategoryTheory DerivedGeometry
  HopfAlgebra

namespace MulAction

/-- The twist `P ×^K Y = (P × Y)/K` of a `K`-set `Y` by a `K`-set `P`, for the diagonal action; the
source's `P` is a `K`-torsor.
See more: glc-iii-parabolic-induction, §1.6.1.
Catalogue: rt-con-pm-twisted-versions-grm-grg-l-twisted-categories-sphm-pm-sph. -/
def DiagonalTwist (K P Y : Type*) [Group K] [MulAction K P] [MulAction K Y] : Type _ :=
  orbitRel.Quotient K (P × Y)

/-- The class `[p, y] ∈ P ×^K Y`.
See more: glc-iii-parabolic-induction, §1.6.1.
Catalogue: rt-con-pm-twisted-versions-grm-grg-l-twisted-categories-sphm-pm-sph. -/
def DiagonalTwist.mk {K P Y : Type*} [Group K] [MulAction K P] [MulAction K Y] (p : P) (y : Y) :
    DiagonalTwist K P Y := Quotient.mk _ (p, y)

end MulAction

namespace ComplementaryLemmas.DiagonalTwist

open MulAction MulAction.DiagonalTwist

variable {K P Y Z : Type*} [Group K] [Torsor K P]

theorem mk_smul [MulAction K Y] (g : K) (p : P) (y : Y) :
    (mk (g • p) (g • y) : DiagonalTwist K P Y) = mk p y :=
  Quotient.sound ⟨g, rfl⟩

theorem mk_eq_mk [MulAction K Y] (p q : P) (y : Y) :
    (mk p y : DiagonalTwist K P Y) = mk q ((q /ₛ p) • y) := by
  rw [← mk_smul (q /ₛ p) p y, sdiv_smul]

/-- Every element of the twist by a torsor is `[p, y]` with a given `p`. -/
theorem exists_mk [MulAction K Y] (p : P) (a : DiagonalTwist K P Y) : ∃ y, mk p y = a := by
  obtain ⟨⟨q, y⟩, rfl⟩ := Quotient.exists_rep a
  exact ⟨_, (mk_eq_mk q p y).symm⟩

variable [Group Y] [MulDistribMulAction K Y] [MulAction K Z] [MulAction Y Z]
  [SMulDistribClass K Y Z]

/-- The product `[p, y] · [q, z] = [p, y (p/q) z]` of elements of two twists by a torsor, for a
group `Y` that acts on `Z`. -/
def smul : DiagonalTwist K P Y → DiagonalTwist K P Z → DiagonalTwist K P Z :=
  Quotient.map₂ (fun a b => (a.1, a.2 • (a.1 /ₛ b.1) • b.2)) (by
    rintro _ a ⟨g, rfl⟩ _ b ⟨h, rfl⟩
    refine ⟨g, Prod.ext rfl ?_⟩
    change g • a.2 • (a.1 /ₛ b.1) • b.2 = (g • a.2) • ((g • a.1) /ₛ (h • b.1)) • h • b.2
    rw [smul_distrib_smul, smul_sdiv_assoc, sdiv_smul_eq_sdiv_div]
    simp [smul_smul, mul_assoc])

theorem smul_mk (p : P) (y : Y) (z : Z) :
    smul (mk p y : DiagonalTwist K P Y) (mk p z) = mk p (y • z) := by
  change (mk p (y • (p /ₛ p) • z) : DiagonalTwist K P Z) = _
  rw [sdiv_self, one_smul]

/-- Maps of torsors, groups and sets that respect the action respect the product of the twists. -/
theorem map_smul {K' P' Y' Z' : Type*} [Group K'] [Torsor K' P'] [Group Y']
    [MulDistribMulAction K' Y'] [MulAction K' Z'] [MulAction Y' Z'] [SMulDistribClass K' Y' Z']
    (φ : P → P') {ψ : Y → Y'} {χ : Z → Z'} (h : ∀ y z, χ (y • z) = ψ y • χ z)
    {F : DiagonalTwist K P Y → DiagonalTwist K' P' Y'}
    {E : DiagonalTwist K P Z → DiagonalTwist K' P' Z'} (hF : ∀ p y, F (mk p y) = mk (φ p) (ψ y))
    (hE : ∀ p z, E (mk p z) = mk (φ p) (χ z)) (a : DiagonalTwist K P Y) (b : DiagonalTwist K P Z) :
    E (smul a b) = smul (F a) (E b) := by
  let p : P := Classical.arbitrary P
  obtain ⟨y, rfl⟩ := exists_mk p a
  obtain ⟨z, rfl⟩ := exists_mk p b
  rw [smul_mk, hF, hE, hE, smul_mk, h]

theorem smulDistribClass_self : SMulDistribClass K Y Y := ⟨fun g y z => smul_mul' g y z⟩

attribute [local instance] smulDistribClass_self

/-- The twist of a group by a torsor is a group: `[p, y] · [p, z] = [p, y z]`. -/
@[reducible] def group : Group (DiagonalTwist K P Y) where
  mul := smul
  one := mk (Classical.arbitrary P) 1
  inv := Quotient.map (fun a => (a.1, a.2⁻¹)) (by
    rintro _ a ⟨g, rfl⟩
    exact ⟨g, Prod.ext rfl (smul_inv' g a.2)⟩)
  mul_assoc a b c := by
    let p : P := Classical.arbitrary P
    obtain ⟨a, rfl⟩ := exists_mk p a
    obtain ⟨b, rfl⟩ := exists_mk p b
    obtain ⟨c, rfl⟩ := exists_mk p c
    change smul (smul _ _) _ = smul _ (smul _ _)
    rw [smul_mk, smul_mk, smul_mk, smul_mk, smul_assoc]
  one_mul a := by
    obtain ⟨a, rfl⟩ := exists_mk (Classical.arbitrary P) a
    exact (smul_mk _ _ _).trans (congrArg _ (one_mul a))
  mul_one a := by
    obtain ⟨a, rfl⟩ := exists_mk (Classical.arbitrary P) a
    exact (smul_mk _ _ _).trans (congrArg _ (mul_one a))
  inv_mul_cancel a := by
    obtain ⟨a, rfl⟩ := exists_mk (Classical.arbitrary P) a
    exact (smul_mk _ _ _).trans (congrArg _ (inv_mul_cancel a))

attribute [local instance] group

theorem one_eq_mk (p : P) : (1 : DiagonalTwist K P Y) = mk p 1 := by
  change (mk _ 1 : DiagonalTwist K P Y) = _
  rw [mk_eq_mk _ p, smul_one]

theorem mk_mul_mk (p : P) (y z : Y) : (mk p y * mk p z : DiagonalTwist K P Y) = mk p (y * z) :=
  smul_mk p y z

/-- The twist of a group acts on the twist of a set it acts on: `[p, y] · [p, z] = [p, y z]`. -/
@[reducible] def mulAction : MulAction (DiagonalTwist K P Y) (DiagonalTwist K P Z) where
  smul := smul
  one_smul b := by
    obtain ⟨b, rfl⟩ := exists_mk (Classical.arbitrary P) b
    exact (smul_mk _ _ _).trans (congrArg _ (one_smul Y b))
  mul_smul a b c := by
    let p : P := Classical.arbitrary P
    obtain ⟨a, rfl⟩ := exists_mk p a
    obtain ⟨b, rfl⟩ := exists_mk p b
    obtain ⟨c, rfl⟩ := exists_mk p c
    change smul (_ * _) _ = smul _ (smul _ _)
    rw [mk_mul_mk, smul_mk, smul_mk, smul_mk, mul_smul]

end ComplementaryLemmas.DiagonalTwist

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {K G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The functor of groups `K` acts simply transitively on `P`: over every algebra `R` the set `P(R)`
is not empty and `K(R)` acts simply transitively on it.  So `P` is a trivial torsor under `K`. -/
class IsSimplyTransitive (P : ActedFunctor K) : Prop where
  nonempty (R : CommAlgCat.{u} k) : Nonempty (P.space.obj R)
  existsUnique (R : CommAlgCat.{u} k) (p q : P.space.obj R) : ∃! g, P.act R g q = p

/-- The torsor of the points over an algebra. -/
@[reducible] def IsSimplyTransitive.torsor (P : ActedFunctor K) [h : IsSimplyTransitive P]
    (R : CommAlgCat.{u} k) : Torsor (K.obj R) (P.space.obj R) :=
  { MulAction.ofEndHom (P.act R) with
    sdiv := fun p q => (h.existsUnique R p q).choose
    nonempty := h.nonempty R
    sdiv_smul' := fun p q => (h.existsUnique R p q).choose_spec.1
    smul_sdiv' := fun g p => ((h.existsUnique R _ p).choose_spec.2 g rfl).symm }

/-- The action of the points over an algebra. -/
@[reducible] def pointsMulAction (X : ActedFunctor K) (R : CommAlgCat.{u} k) :
    MulAction (K.obj R) (X.space.obj R) :=
  .ofEndHom (X.act R)

section Twist

attribute [local instance] pointsMulAction

/-- The twist `R ↦ P(R) ×^{K(R)} X(R)` of a functor `X` by a functor `P`, on both of which `K` acts.
-/
def twistedSpace (P X : ActedFunctor K) : CommAlgCat.{u} k ⥤ Type u where
  obj R := MulAction.DiagonalTwist (K.obj R) (P.space.obj R) (X.space.obj R)
  map f := TypeCat.ofHom (Quotient.map (fun a => (P.space.map f a.1, X.space.map f a.2)) (by
    rintro _ a ⟨g, rfl⟩
    exact ⟨K.map f g, Prod.ext (P.natural f g a.1).symm (X.natural f g a.2).symm⟩))
  map_id R := ConcreteCategory.hom_ext _ _ fun a => by
    obtain ⟨⟨p, x⟩, rfl⟩ := Quotient.exists_rep a
    exact congrArg₂ MulAction.DiagonalTwist.mk (P.space.map_id_apply R p) (X.space.map_id_apply R x)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun a => by
    obtain ⟨⟨p, x⟩, rfl⟩ := Quotient.exists_rep a
    exact congrArg₂ MulAction.DiagonalTwist.mk (P.space.map_comp_apply f g p)
      (X.space.map_comp_apply f g x)

end Twist

variable (ι : K ⟶ G)

/-- `K` acts on `G` by conjugation through `ι`, as `g ↦ ι(m) g ι(m)⁻¹`. -/
@[reducible] def conjAction (R : CommAlgCat.{u} k) : MulDistribMulAction (K.obj R) (G.obj R) :=
  .compHom _ (MulAut.conj.comp (ι.app R).hom)

/-- `K` acts on `G` by conjugation, through a map `ι : K ⟶ G` of functors of groups. -/
def conjugation : ActedFunctor K where
  space := G ⋙ forget GrpCat
  act R := letI := conjAction ι R; MulAction.toEndHom (α := G.obj R)
  natural {R S} f g y := by
    have h : G.map f (ι.app R g) = ι.app S (K.map f g) := (ι.naturality_apply f g).symm
    change G.map f (ι.app R g * y * (ι.app R g)⁻¹) =
      ι.app S (K.map f g) * G.map f y * (ι.app S (K.map f g))⁻¹
    rw [map_mul, map_mul, map_inv, h]

variable (P : ActedFunctor K) [IsSimplyTransitive P]

instance (R : CommAlgCat.{u} k) : Group ((twistedSpace P (conjugation ι)).obj R) :=
  letI := conjAction ι R
  letI := IsSimplyTransitive.torsor P R
  DiagonalTwist.group (K := K.obj R) (P := P.space.obj R) (Y := G.obj R)

attribute [local instance] DiagonalTwist.smulDistribClass_self in
/-- The twist of a functor of groups `G` by a torsor `P`: the groups `P(R) ×^{K(R)} G(R)`, where `K`
acts on `G` by conjugation through `ι : K ⟶ G`, with `[p, g] · [p, h] = [p, g h]`. -/
def twistedGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of ((twistedSpace P (conjugation ι)).obj R)
  map {R S} f := GrpCat.ofHom (MonoidHom.mk' ((twistedSpace P (conjugation ι)).map f)
    (letI := conjAction ι R
    letI := conjAction ι S
    letI := IsSimplyTransitive.torsor P R
    letI := IsSimplyTransitive.torsor P S
    DiagonalTwist.map_smul (K := K.obj R) (K' := K.obj S) (P.space.map f) (ψ := (G.map f).hom)
      (map_mul (G.map f).hom) (fun _ _ => rfl) fun _ _ => rfl))
  map_id R := GrpCat.hom_ext (MonoidHom.ext ((twistedSpace P (conjugation ι)).map_id_apply R))
  map_comp f g :=
    GrpCat.hom_ext (MonoidHom.ext ((twistedSpace P (conjugation ι)).map_comp_apply f g))

/-- `m • (g • x) = (ι(m) g ι(m)⁻¹) • (m • x)`. -/
theorem smulDistribClass_comap (A : ActedFunctor G) (R : CommAlgCat.{u} k) :
    letI := conjAction ι R
    letI := pointsMulAction A R
    letI : MulAction (K.obj R) (A.space.obj R) := pointsMulAction (A.comap ι) R
    SMulDistribClass (K.obj R) (G.obj R) (A.space.obj R) := by
  let := conjAction ι R
  let := pointsMulAction A R
  let : MulAction (K.obj R) (A.space.obj R) := pointsMulAction (A.comap ι) R
  refine ⟨fun m g x => ?_⟩
  change ι.app R m • g • x = (ι.app R m * g * (ι.app R m)⁻¹) • ι.app R m • x
  rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]

/-- The twist of a functor `A` with an action of `G` by a torsor `P`: the sets `P(R) ×^{K(R)} A(R)`,
where `K` acts on `A` through `ι : K ⟶ G`.  The twist of `G` acts on it by `[p, g] · [p, x] = [p, g
x]`. -/
def twisted (A : ActedFunctor G) : ActedFunctor (twistedGroup ι P) where
  space := twistedSpace P (A.comap ι)
  act R :=
    letI := conjAction ι R
    letI := pointsMulAction A R
    letI : MulAction (K.obj R) (A.space.obj R) := pointsMulAction (A.comap ι) R
    letI := IsSimplyTransitive.torsor P R
    letI := smulDistribClass_comap ι A R
    letI := DiagonalTwist.group (K := K.obj R) (P := P.space.obj R) (Y := G.obj R)
    letI := DiagonalTwist.mulAction (K := K.obj R) (P := P.space.obj R) (Y := G.obj R)
      (Z := A.space.obj R)
    MulAction.toEndHom (M := MulAction.DiagonalTwist (K.obj R) (P.space.obj R) (G.obj R))
      (α := MulAction.DiagonalTwist (K.obj R) (P.space.obj R) (A.space.obj R))
  natural {R S} f :=
    letI := conjAction ι R
    letI := conjAction ι S
    letI := pointsMulAction A R
    letI := pointsMulAction A S
    letI : MulAction (K.obj R) (A.space.obj R) := pointsMulAction (A.comap ι) R
    letI : MulAction (K.obj S) (A.space.obj S) := pointsMulAction (A.comap ι) S
    letI := IsSimplyTransitive.torsor P R
    letI := IsSimplyTransitive.torsor P S
    letI := smulDistribClass_comap ι A R
    letI := smulDistribClass_comap ι A S
    DiagonalTwist.map_smul (K := K.obj R) (K' := K.obj S) (P.space.map f) (ψ := (G.map f).hom)
      (χ := A.space.map f) (F := (twistedSpace P (conjugation ι)).map f)
      (E := (twistedSpace P (A.comap ι)).map f) (A.natural f) (fun _ _ => rfl) fun _ _ => rfl

end ComplementaryLemmas

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {HG HM : Type u} [CommRing HG] [HopfAlgebra k HG] [CommRing HM]
  [HopfAlgebra k HM]

/-- The map `L⁺M ⟶ L⁺G` of arc groups induced by a map `M ⟶ G` of affine group schemes. -/
def arcGroupMap (ι : HG →ₐc[k] HM) : arcGroupFunctor k HM ⟶ arcGroupFunctor k HG where
  app R := GrpCat.ofHom (Points.comap k ι (PowerSeries R))
  naturality _ _ _ := rfl

variable (k HG) in
/-- The arc group `L⁺G` acts on the affine Grassmannian `Gr_G` by left translations. -/
def arcTranslations : ActedFunctor (arcGroupFunctor k HG) where
  space := loopCosetFunctor k HG
  act R := (MulAction.toEndHom (α := AffineGrassmannian k HG R)).comp (ArcGroup.toLoopGroup k HG R)
  natural {R S} f g x := by
    induction x using QuotientGroup.induction_on with | H y => ?_
    have h := ofPowerSeriesAlgHom_mapAlgHom k f
    refine congrArg (QuotientGroup.mk : LoopGroup k HG S → AffineGrassmannian k HG S)
      ((map_mul (pointsMap k HG (LaurentSeries.mapCoeffAlgHom f.hom)) _ y).trans
        (congrArg (· * _) ?_))
    exact (pointsMap_comp k HG _ _ g).symm.trans
      ((congrArg (fun f => pointsMap k HG f g) h).trans (pointsMap_comp k HG _ _ g))

end ComplementaryLemmas

namespace AlgebraicGeometry.AffineGrassmannian

open ComplementaryLemmas

variable {k : Type u} [CommRing k] {HG HM : Type u} [CommRing HG] [HopfAlgebra k HG] [CommRing HM]
  [HopfAlgebra k HM] (ι : HG →ₐc[k] HM) (P : ActedFunctor (arcGroupFunctor k HM))
  [IsSimplyTransitive P]

/-- The twisted arc group `L⁺(G)_P = P ×^{L⁺(M)} L⁺(G)`, where `L⁺(M)` acts on `L⁺(G)` by
conjugation through `ι : M → G`.
See more: glc-iii-parabolic-induction, §1.6.1.
Catalogue: rt-con-pm-twisted-versions-grm-grg-l-twisted-categories-sphm-pm-sph. -/
abbrev TwistedArcGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  twistedGroup (arcGroupMap ι) P

/-- The twisted affine Grassmannian `Gr_{G,P} = P ×^{L⁺(M)} Gr_G` with the action of `L⁺(G)_P`,
where `L⁺(M)` acts on `Gr_G` by left translations through `ι : M → G`; for `ι = id` it is
`Gr_{M,P}`.
See more: glc-iii-parabolic-induction, §1.6.1.
Catalogue: rt-con-pm-twisted-versions-grm-grg-l-twisted-categories-sphm-pm-sph. -/
abbrev ParabolicTwisted : ActedFunctor (TwistedArcGroup ι P) :=
  twisted (arcGroupMap ι) P (arcTranslations k HG)

/-- The twisted local Hecke stack `L⁺(G)_P \ Gr_{G,P}`, as a quotient prestack. -/
def _root_.ComplementaryLemmas.twistedHeckeStack : ClassicalPrestack k :=
  .quotient (ParabolicTwisted ι P)

/-- The twisted spherical category `Sph_{G,P}`: the `L⁺(G)_P`-equivariant D-modules on the twisted
affine Grassmannian `Gr_{G,P}`, that is the D-modules on the quotient `L⁺(G)_P \ Gr_{G,P}`, as an
infinity-category.  For `ι = id` it is `Sph_{M,P}`.
See more: glc-iii-parabolic-induction, §1.6.1.
Catalogue: rt-con-pm-twisted-versions-grm-grg-l-twisted-categories-sphm-pm-sph.
Convention: at one point of the curve, where the source lets the points move in the Ran space; plain D-modules, where the source takes half-twisted ones and renormalises; the torsor `P` has points over every `k`-algebra, as every torsor on the disc has if `k` is algebraically closed and `M` smooth. -/
def TwistedSphericalHecke [Algebra ℚ k] : SSet.{u + 1} :=
  Prestack.QCoh (twistedHeckeStack ι P).deRham

end AlgebraicGeometry.AffineGrassmannian

end
