import Canon.AlgebraicGeometry.AffineGrassmannian.IwahoriGroup
import Canon.InfinityCat.TStructure
import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ActedAtlas
import Canon.Lemmas.SatakeTheory.Existence.QuotientGroups

/-!
# Equivariant and monodromic D-modules, and D-modules with an action of the loop group

A D-module on a functor of points `Y` is a crystal, a quasi-coherent sheaf on the de Rham prestack
of `Y`, and the abelian category `D(Y)-mod` is that of the perverse crystals.  For a functor of
groups `K` acting on `Y` the equivariant D-modules are those that come from the quotient `Y/K`.  So
they depend on the group and its action, and not only on its orbits on the set of points.

## Main definitions

* `ComplementaryLemmas.EquivariantCrystal.SubgroupFunctor.cosets`: the cosets `G/S` of a subgroup `S` of a
  functor of groups `G`.
* `CategoryTheory.ShriekSheafFormalism.equivariantObjects`: the equivariant D-modules, and
  `CategoryTheory.ShriekSheafFormalism.monodromicObjects`: the monodromic ones.
* `AlgebraicGeometry.AffineFlag.iwahoriEquivariant`,
  `AlgebraicGeometry.AffineFlag.iwahoriMonodromic`: the case of the Iwahori group and the affine
  flag variety.
* `ComplementaryLemmas.EquivariantCrystal.actedCrystals`: the D-modules on `Y` with the action of `K`.
* `AlgebraicGeometry.LoopGroup.regularAction`, `AlgebraicGeometry.LoopGroup.quotientAction`: the
  D-modules on the loop group and on its quotients, with the action of the loop group.
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace ComplementaryLemmas.EquivariantCrystal

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

namespace SubgroupFunctor

variable (S : SubgroupFunctor G)

/-- The cosets `R ↦ G(R)/S(R)` with the action of `G` by left translation.  They are not sheafified:
the quotient `G/S` of sheaves is the sheaf associated with them. -/
def cosets : ActedFunctor G where
  space :=
    { obj := fun R => G.obj R ⧸ S.carrier R
      map := fun f => TypeCat.ofHom (Quotient.map' (G.map f) fun a b h => by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        exact (map_mul (G.map f).hom _ _).trans
          (congrArg (· * _) (map_inv (G.map f).hom a)) ▸ S.map_mem f h)
      map_id := fun R => ConcreteCategory.hom_ext _ _ fun a => by
        induction a using Quotient.inductionOn' with
        | h g => exact congrArg Quotient.mk'' (Functor.map_id_apply G R g)
      map_comp := fun f f' => ConcreteCategory.hom_ext _ _ fun a => by
        induction a using Quotient.inductionOn' with
        | h g => exact congrArg Quotient.mk'' (Functor.map_comp_apply G f f' g) }
  act R := MulAction.toEndHom
  natural f g x := by
    induction x using Quotient.inductionOn' with
    | h a => exact congrArg Quotient.mk'' (map_mul (G.map f).hom g a)

end SubgroupFunctor

variable (G) in
/-- A functor of groups acting on itself by left multiplication. -/
def leftMultiplication : ActedFunctor G where
  space := G ⋙ forget GrpCat
  act _ := MulAction.toEndHom
  natural f g x := map_mul (G.map f).hom g x

/-- The simplicial functor of an action of `G` on `Y`.  An `n`-simplex over `R` is a list of points
`y₀, …, yₙ` of `Y(R)` with elements `gᵢⱼ` of `G(R)` such that `gᵢⱼ yᵢ = yⱼ` and `gⱼₗ gᵢⱼ = gᵢₗ`.  As
`y₀` and the `gᵢ,ᵢ₊₁` are arbitrary and give the rest, the functor of `n`-simplices is `Gⁿ × Y`. -/
def actionNerve (A : ActedFunctor G) : SimplicialObject (CommAlgCat.{u} k ⥤ Type u) where
  obj n :=
    { obj := fun R => {p : (Fin (n.unop.len + 1) → A.space.obj R) ×
          (Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → G.obj R) //
        (∀ i j, A.act R (p.2 i j) (p.1 i) = p.1 j) ∧ ∀ i j l, p.2 j l * p.2 i j = p.2 i l}
      map := fun {R R'} f => TypeCat.ofHom fun p => ⟨(fun i => A.space.map f (p.1.1 i),
          fun i j => G.map f (p.1.2 i j)),
        fun i j => (A.natural f _ _).symm.trans (congrArg (A.space.map f) (p.2.1 i j)),
        fun i j l => (map_mul (G.map f).hom _ _).symm.trans (congrArg (G.map f) (p.2.2 i j l))⟩
      map_id := fun R => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext <| Prod.ext
        (funext fun i => Functor.map_id_apply A.space R (p.1.1 i))
        (funext fun i => funext fun j => Functor.map_id_apply G R (p.1.2 i j))
      map_comp := fun f f' => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext <| Prod.ext
        (funext fun i => Functor.map_comp_apply A.space f f' (p.1.1 i))
        (funext fun i => funext fun j => Functor.map_comp_apply G f f' (p.1.2 i j)) }
  map θ :=
    { app := fun R => TypeCat.ofHom fun p => ⟨(p.1.1 ∘ θ.unop.toOrderHom,
          fun i j => p.1.2 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j)),
        fun _ _ => p.2.1 _ _, fun _ _ _ => p.2.2 _ _ _⟩ }

/-- The D-modules `D(Y)` on a functor `Y` with an action of a functor of groups `G`, as a category
with an action of `G`: the cosimplicial infinity-category of the `D(Gⁿ × Y)`, with the inverse
images along the action, the multiplication and the projections.

The inverse image along the action `G × Y → Y` is a coaction of `D(G)`, with the inverse image along
the multiplication, on `D(Y)`.  The convolution product on `D(G)` is dual to this coproduct, and a
module for convolution is the same as a category with a coaction. -/
def actedCrystals [Algebra ℚ k] (A : ActedFunctor G) : CosimplicialObject SSet.{u + 1} where
  obj n := (Prestack.QCoh (ofFunctor ((actionNerve A).obj (.op n))).deRham : SSet.{u + 1})
  map θ := dmodPullback (ofFunctorMap ((actionNerve A).map θ.op))
  map_id _ := Prestack.underlyingPullback_id _
  map_comp θ θ' := Prestack.underlyingPullback_comp
    (deRhamMap (ofFunctorMap ((actionNerve A).map θ'.op)))
    (deRhamMap (ofFunctorMap ((actionNerve A).map θ.op)))

end ComplementaryLemmas.EquivariantCrystal

namespace CategoryTheory.ShriekSheafFormalism

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {K : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  (A : ActedFunctor K)

/-- `D(Y)-mod^K`: the `K`-equivariant D-modules on a functor `Y` with an action of a functor of
groups `K`.  They are the perverse crystals on `Y` that are equivalent to the inverse image of a
crystal on the quotient `Y/K`, that is, those with an equivalence between the inverse images along
the action and the projection `K × Y → Y` that satisfies the cocycle conditions.  For connected `K`,
as in the source, there is at most one such equivalence and this is a condition on the D-module; for
other groups the definition only asks that there be one.

The sheaves are all D-modules, over an algebraically closed field of characteristic zero.
See more: frenkel-gaitsgory-local-geometric-langlands, §6.2, p. 50, unnumbered.
Catalogue: rt-def-i-equivariant-i-0-equivariant-i-monodromic-d-modules-affine-. -/
def equivariantObjects : Set ((Prestack.QCoh (ofFunctor A.space).deRham : SSet.{u + 1}) _⦋0⦌) :=
  {F | LanglandsStatement.IsPerverse (ofFunctor A.space) F ∧
    ∃ E : (Prestack.QCoh (quotient A).deRham : SSet.{u + 1}) _⦋0⦌,
      Nonempty (hoObj F ≅ hoObj ((dmodPullback (SatakeTheory.actedAtlas A)).app _ E))}

/-- `D(Y)-mod^{K,m}`: the `K`-monodromic D-modules on a functor `Y` with an action of a functor of
groups `K`, the perverse crystals obtained from the `K`-equivariant ones by extensions and filtered
colimits.

The source asks for a filtration whose subquotients are `K`-equivariant.  A D-module with an
increasing exhaustive filtration of this kind is monodromic here.  For the Iwahori group `I` the
converse holds, since both conditions then say that the D-module is equivariant for the
pro-unipotent radical of `I`.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 49 and §6.2, p. 50, unnumbered.
Catalogue: rt-def-i-equivariant-i-0-equivariant-i-monodromic-d-modules-affine-. -/
def monodromicObjects : Set ((Prestack.QCoh (ofFunctor A.space).deRham : SSet.{u + 1}) _⦋0⦌) :=
  {F | LanglandsStatement.IsPerverse (ofFunctor A.space) F ∧
    ∀ P : Set ((Prestack.QCoh (ofFunctor A.space).deRham : SSet.{u + 1}) _⦋0⦌),
      equivariantObjects A ⊆ P → InfinityCat.IsClosedUnderFilteredColimits.{u} _ P →
        (∀ T, IsCoexactTriangle _ T → squareCorner _ T 0 0 ∈ P → squareCorner _ T 1 1 ∈ P →
          squareCorner _ T 1 0 ∈ P) → F ∈ P}

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry

open ComplementaryLemmas.EquivariantCrystal

section

variable {k H HB HQ : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [CommRing HB] [HopfAlgebra k HB] [CommRing HQ] [HopfAlgebra k HQ] (qB : H →ₐc[k] HB)

/-- `D(Fl_G)-mod^I` and `D(Fl_G)-mod^{I⁰}`: the D-modules on the affine flag variety `G((t))/I` that
are equivariant for the Iwahori group `I` (`q = qB`, for the inclusion of a Borel subgroup `B`) or
for its pro-unipotent radical `I⁰` (`q` the restriction to the unipotent radical of `B`).

The affine flag variety is taken as the functor of cosets `R ↦ G(R((t)))/I(R)`, not sheafified, and
the maps `qB` and `q` may be any maps of Hopf algebras.
See more: frenkel-gaitsgory-local-geometric-langlands, §6.2, p. 50, unnumbered.
Catalogue: rt-def-i-equivariant-i-0-equivariant-i-monodromic-d-modules-affine-. -/
abbrev AffineFlag.iwahoriEquivariant (q : H →ₐc[k] HQ) : Set ((Prestack.QCoh (ofFunctor
    (iwahori k qB).cosets.space).deRham : SSet.{u + 1}) _⦋0⦌) :=
  ShriekSheafFormalism.equivariantObjects
    ((iwahori k qB).cosets.comap (iwahori k q).ι)

/-- `D(Fl_G)-mod^{I,m}`: the `I`-monodromic D-modules on the affine flag variety `G((t))/I`, for the
Iwahori group `I` of the inclusion of a Borel subgroup.

The affine flag variety is taken as the functor of cosets `R ↦ G(R((t)))/I(R)`, not sheafified, and
the map `qB` may be any map of Hopf algebras.
See more: frenkel-gaitsgory-local-geometric-langlands, §6.2, p. 50, unnumbered.
Catalogue: rt-def-i-equivariant-i-0-equivariant-i-monodromic-d-modules-affine-. -/
abbrev AffineFlag.iwahoriMonodromic : Set ((Prestack.QCoh (ofFunctor
    (iwahori k qB).cosets.space).deRham : SSet.{u + 1}) _⦋0⦌) :=
  ShriekSheafFormalism.monodromicObjects
    ((iwahori k qB).cosets.comap (iwahori k qB).ι)

end

variable (k H : Type u) [CommRing k] [Algebra ℚ k] [CommRing H] [HopfAlgebra k H]

/-- (i) The D-modules `D(G((t)))` on the loop group, with `G((t))` acting on itself by left
multiplication, as an object of `G((t))-mod`.  It is given through the inverse images along the
multiplication, in place of the action of `D(G((t)))` by convolution.
See more: gaitsgory-recent-progress-bourbaki, §4.1.3, (i)-(ii) (p. 17).
Catalogue: rt-con-objects-g-mod-d-acting-itself-d-h-subgroup-h. -/
abbrev LoopGroup.regularAction : CosimplicialObject SSet.{u + 1} :=
  actedCrystals (leftMultiplication (loopGroupPresheaf k H))

variable {k H} in
/-- (ii) The D-modules `D(G((t))/S)` for a subgroup `S` of the loop group, with the action of
`G((t))` by left translation, as an object of `G((t))-mod`.  For the group of arcs `S` these are the
D-modules on the affine Grassmannian and for the Iwahori group those on the affine flag variety.
The object is given through the inverse images along the action, in place of the action of
`D(G((t)))` by convolution, and the quotient is the functor of cosets, not sheafified.
See more: gaitsgory-recent-progress-bourbaki, §4.1.3, (i)-(ii) (p. 17).
Catalogue: rt-con-objects-g-mod-d-acting-itself-d-h-subgroup-h. -/
abbrev LoopGroup.quotientAction (S : SubgroupFunctor (loopGroupPresheaf k H)) :
    CosimplicialObject SSet.{u + 1} :=
  actedCrystals S.cosets

end AlgebraicGeometry

end
