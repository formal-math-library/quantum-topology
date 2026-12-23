import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace
import Canon.AlgebraicTopology.KTheory.Equivariant.Bundle
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Mathlib.CategoryTheory.SingleObj
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.GroupAction.ConjAct

universe u v w

open CategoryTheory Limits
open scoped Pointwise

namespace MulAction

variable (G : Type u) [Group G] (X : Type v) [MulAction G X]

/-- The *orbit type* `(G_x)` of a point: the conjugacy class of its isotropy group `G_x`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Isotropy groups and universal spaces,
unnumbered, prose.
Catalogue: ht-def-orbit-type-stratification. -/
def orbitType (x : X) : orbitRel.Quotient (ConjAct G) (Subgroup G) :=
  Quotient.mk _ (stabilizer G x)

/-- The *pure stratum* `X_(H)` of the orbit type stratification: the points whose isotropy group
is conjugate to `H`. The strata partition `X`, and `X_(G) = X^G`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Isotropy groups and universal spaces,
unnumbered, prose.
Catalogue: ht-def-orbit-type-stratification. -/
def orbitTypeStratum (H : Subgroup G) : Set X :=
  {x | orbitType G X x = Quotient.mk _ H}

/-- The *singular subspace* `SX`: the set of points `x` whose stabilizer in `G` is nontrivial.
See more: Greenlees–May, Equivariant stable homotopy theory, p. 44, prose.
Catalogue: ht-def-singular-subspace-of-a-g-space. -/
def singularSubspace : Set X :=
  {x | stabilizer G x ≠ ⊥}

end MulAction

/-- The *coinduced space* `map_H(G, Y)`: the continuous `f : G → Y` with `f(g h⁻¹) = h f(g)`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Induced and coinduced spaces,
unnumbered.
Catalogue: ht-con-coinduced-space. -/
def CoinducedSpace (G : Type u) [Group G] [TopologicalSpace G] (H : Subgroup G) (Y : Type v)
    [TopologicalSpace Y] [MulAction H Y] : Type (max u v) :=
  {f : C(G, Y) // ∀ (h : H) (g : G), f (g * (h : G)⁻¹) = h • f g}

namespace CoinducedSpace

variable {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G) (Y : Type v)
  [TopologicalSpace Y] [MulAction H Y]

/-- The topology of `map_H(G, Y)`: the subspace topology of `C(G, Y)` (compact-open).
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Induced and coinduced spaces,
unnumbered.
Catalogue: ht-con-coinduced-space. -/
instance : TopologicalSpace (CoinducedSpace G H Y) := instTopologicalSpaceSubtype

/-- The action `(γ f)(g) = f(γ⁻¹ g)` of `G` on `map_H(G, Y)`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Induced and coinduced spaces,
unnumbered.
Catalogue: ht-con-coinduced-space. -/
instance [ContinuousMul G] : MulAction G (CoinducedSpace G H Y) where
  smul γ f := Subtype.mk (f.1.comp ⟨(γ⁻¹ * ·), continuous_const.mul continuous_id⟩) fun h g => by
    change f.1 (γ⁻¹ * (g * (h : G)⁻¹)) = h • f.1 (γ⁻¹ * g)
    rw [← mul_assoc]
    exact f.2 h _
  one_smul f := Subtype.ext <| ContinuousMap.ext fun g => by
    change f.1 (1⁻¹ * g) = f.1 g
    rw [inv_one, one_mul]
  mul_smul γ γ' f := Subtype.ext <| ContinuousMap.ext fun g => by
    change f.1 ((γ * γ')⁻¹ * g) = f.1 (γ'⁻¹ * (γ⁻¹ * g))
    rw [mul_inv_rev, mul_assoc]

end CoinducedSpace

namespace BasedGSpace

variable {G : Type} [Group G] [TopologicalSpace G] (K : Subgroup G)

/-- The *based induced space* `G₊ ∧_K Y = G ⋉_K Y` of a based `K`-space `Y`: the induced space
`G ×_K Y` with `G ×_K {y₀}` collapsed to the basepoint.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Induced and coinduced spaces,
unnumbered.
Catalogue: ht-not-based-induced-and-coinduced-g-space-notation. -/
def induced [ContinuousMul G] [LocallyCompactSpace G] (Y : BasedGSpace K) : BasedGSpace G where
  carrier := Quot fun a b : InducedSpace G K Y.carrier =>
    (∃ g : G, a = g • InducedSpace.incl K Y.carrier Y.base) ∧
      ∃ g : G, b = g • InducedSpace.incl K Y.carrier Y.base
  topology := instTopologicalSpaceQuot
  mulAction :=
    { smul := fun g => Quot.map (g • ·) fun _ _ ⟨⟨x, hx⟩, y, hy⟩ =>
        ⟨⟨g * x, by rw [hx, mul_smul]⟩, g * y, by rw [hy, mul_smul]⟩
      one_smul := Quot.ind fun a => congrArg (Quot.mk _) (one_smul G a)
      mul_smul := fun g g' => Quot.ind fun a => congrArg (Quot.mk _) (mul_smul g g' a) }
  continuousSMul := @ContinuousSMul.mk _ _ (_) _ (_) <|
    isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp continuous_smul)
  base := Quot.mk _ (InducedSpace.incl K Y.carrier Y.base)
  smul_base g := Quot.sound ⟨⟨g, rfl⟩, 1, (one_smul G _).symm⟩

/-- The *based coinduced space* `F_K(G₊, Y) = F_K[G, Y)` of a based `K`-space `Y`: `map_K(G, Y)`
based at the constant map at `y₀`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Induced and coinduced spaces,
unnumbered.
Catalogue: ht-not-based-induced-and-coinduced-g-space-notation. -/
def coinduced [IsTopologicalGroup G] [LocallyCompactSpace G] (Y : BasedGSpace K) :
    BasedGSpace G where
  carrier := CoinducedSpace G K Y.carrier
  continuousSMul := ⟨.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
      ((continuous_fst.comp continuous_fst).inv.mul continuous_snd))) _⟩
  base := Subtype.mk (ContinuousMap.const G Y.base) fun h _ => (Y.smul_base h).symm
  smul_base _ := rfl

end BasedGSpace

namespace PointedGSpace

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- Compactly generated weak Hausdorff based `G`-spaces with all based continuous maps, not only
the equivariant ones, as morphisms. -/
structure Arrows where
  /-- The underlying based `G`-space, with its two separation properties. -/
  obj : ObjectProperty.FullSubcategory fun X : ContAction.Based G =>
    CompactlyGeneratedSpace X.right.obj.V ∧ WeakHausdorffSpace.{u} X.right.obj.V

variable {G}

/-- Composition of based maps in `T_G`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered.
Catalogue: ht-def-topological-g-category. -/
instance : Category.{u} (Arrows G) where
  Hom X Y := {f : C(X.obj.obj.right.obj.V, Y.obj.obj.right.obj.V) //
    f (ContAction.Based.pt X.obj.obj) = ContAction.Based.pt Y.obj.obj}
  id _ := ⟨.id _, rfl⟩
  comp f g := ⟨g.1.comp f.1, by rw [ContinuousMap.comp_apply, f.2, g.2]⟩

/-- The zero morphism of `T_G(X, Y)`: the constant map at the basepoint of `Y`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered.
Catalogue: ht-def-topological-g-category. -/
instance : HasZeroMorphisms (Arrows G) where
  zero _ Y := ⟨⟨.const _ (ContAction.Based.pt Y.obj.obj), rfl⟩⟩
  comp_zero _ _ := rfl
  zero_comp _ _ _ f := Subtype.ext <| ContinuousMap.ext fun _ => f.2

/-- The topology of `T_G(X, Y)`: the subspace topology of the CGWH mapping space `map(X, Y)`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered.
Catalogue: ht-def-topological-g-category. -/
instance Arrows.homTopology (X Y : Arrows G) : TopologicalSpace (X ⟶ Y) :=
  .induced Subtype.val
    (TopCat.mappingSpace.{u, u} X.obj.obj.right.obj.V Y.obj.obj.right.obj.V).toTop.str

/-- The conjugation action `(g · f)(x) = g f(g⁻¹ x)` on `T_G(X, Y)`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered.
Catalogue: ht-def-topological-g-category. -/
instance (X Y : Arrows G) : MulAction G (X ⟶ Y) :=
  inferInstanceAs (MulAction G ((⟨X.obj.obj⟩ : ContAction.Based.Arrows G) ⟶ ⟨Y.obj.obj⟩))

end PointedGSpace

open Topology in
/-- A *topological `G`-category* (`G`-equivariant topological category), a category enriched over
`T^G`: the hom sets are compactly generated weak Hausdorff `G`-spaces based at the zero morphism,
composition `C(Y, Z) ∧ C(X, Y) → C(X, Z)` is continuous on the k-product and `G`-equivariant, and
identities are `G`-fixed. `T_G` (`PointedGSpace.Arrows`) is the motivating example.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §A.2.1,
unnumbered.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-topological-g-category. -/
class TopologicalGCategory (G : Type u) [Group G] [TopologicalSpace G] (C : Type v)
    [Category.{w} C] [HasZeroMorphisms C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    [∀ X Y : C, MulAction G (X ⟶ Y)] : Prop where
  continuousSMul (X Y : C) : ContinuousSMul G (X ⟶ Y)
  compactlyGenerated (X Y : C) : CompactlyGeneratedSpace (X ⟶ Y)
  weakHausdorff (X Y : C) : WeakHausdorffSpace.{w} (X ⟶ Y)
  smul_zero (g : G) (X Y : C) : g • (0 : X ⟶ Y) = 0
  smul_id (g : G) (X : C) : g • 𝟙 X = 𝟙 X
  smul_comp (g : G) {X Y Z : C} (f : X ⟶ Y) (f' : Y ⟶ Z) : g • (f ≫ f') = (g • f) ≫ (g • f')
  continuous_comp (X Y Z : C) :
    Continuous[(TopCat.kProd.{w, w} (.of (X ⟶ Y)) (.of (Y ⟶ Z))).toTop.str, _]
      fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2

/-- The *trivial action* functor `δ : C ⟶ Fun(BG, C)` induced by `BG ⟶ ∗`: an object of the
∞-category `C` equipped with the trivial `G`-action.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.2.3.
Catalogue: ht-con-trivial-group-action. -/
noncomputable def SSet.trivialAction (G : Type u) [Group G] (C : QCat.{u}) :
    C ⟶ SSet.localSystems (nerve (SingleObj G)) C :=
  SSet.constLocalSystem _ C

/-- The *singular complex on `G`-objects* `Fun(BG, Top) ⥤ Fun(BG, sSet)`, `X ↦ Sing ∘ X`: a space
with `G`-action goes to its singular simplicial set, `g` acting on simplices by postcomposition.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.2.6.
Catalogue: ht-con-singular-complex-functor-on-g-equivariant-objects-and-naive. -/
noncomputable def TopCat.toSSetEquivariant (G : Type u) [Group G] :
    (SingleObj G ⥤ TopCat.{u}) ⥤ (SingleObj G ⥤ SSet.{u}) :=
  (Functor.whiskeringRight (SingleObj G) TopCat.{u} SSet.{u}).obj TopCat.toSSet
