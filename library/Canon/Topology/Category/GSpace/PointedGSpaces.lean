/-
The closed symmetric monoidal topological category of pointed G-spaces.
-/
import Canon.Topology.Category.CompactlyGenerated.PointedClosed
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
import Mathlib.CategoryTheory.SingleObj

/-!
# Pointed `G`-spaces

For a finite group `G` a pointed `G`-space is a based compactly generated weak Hausdorff space
with an action of `G` by based homeomorphisms: a functor from the one-object groupoid of `G` to
`KTopStar.TObj`.  The based equivariant maps between two of them form a space, a subspace of the
based mapping space, with the compactly generated topology; composition is continuous.  The
smash product with the diagonal action makes the category closed symmetric monoidal: the unit
is `S⁰` with the trivial action and the internal hom is the based mapping space with the action
by conjugation.

## Main definitions

* `KTopStar.pointedGSpaces G`: the category, with its enrichment in k-spaces and its closed
  symmetric monoidal structure.
-/

universe u v

open CategoryTheory MonoidalCategory KTop Topology

noncomputable section

namespace KTopStar

attribute [local instance] instMonoidal instBraided instSymmetric instMonoidalT instSymmetricT
  monoidalClosed

variable {G : Type u} [Group G]

namespace PointedGSpaces

variable {P : ObjectProperty Obj.{u}}

/-- The based k-space under a pointed `G`-space. -/
abbrev space (X : SingleObj G ⥤ P.FullSubcategory) : Obj.{u} := (X.obj (SingleObj.star G)).obj

/-- The based map by which `g` acts on a pointed `G`-space. -/
abbrev act (X : SingleObj G ⥤ P.FullSubcategory) (g : G) : (space X).right → (space X).right :=
  ap (X.map (X := SingleObj.star G) (Y := SingleObj.star G) g).hom.right

/-- The based equivariant maps inside the space of all maps. -/
def IsEquivariant (X Y : SingleObj G ⥤ P.FullSubcategory)
    (v : Map (space X).right (space Y).right) : Prop :=
  fn v (base (space X)) = base (space Y) ∧ ∀ g x, fn v (act X g x) = act Y g (fn v x)

/-- The space of based equivariant maps: the subspace of the mapping space, k-ified. -/
abbrev homSpace (X Y : SingleObj G ⥤ P.FullSubcategory) : KTop.{u} :=
  kify {v : Map (space X).right (space Y).right // IsEquivariant X Y v}

/-- The inclusion of the equivariant maps in all maps. -/
def inclusion (X Y : SingleObj G ⥤ P.FullSubcategory) :
    homSpace X Y ⟶ Map (space X).right (space Y).right :=
  mk (fun v => (fromK v).1) (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)

theorem hom_ext_inclusion {A : KTop.{u}} {X Y : SingleObj G ⥤ P.FullSubcategory}
    {φ ψ : A ⟶ homSpace X Y}
    (h : ∀ a x, fn (ap (inclusion X Y) (ap φ a)) x = fn (ap (inclusion X Y) (ap ψ a)) x) : φ = ψ :=
  hom_ext' fun a => (WithGeneratedByTopology.equiv (X := KTest.{u})).injective
    (Subtype.ext (map_ext (h a)))

/-- Factor a map through the equivariant maps. -/
def liftHom {A : KTop.{u}} {X Y : SingleObj G ⥤ P.FullSubcategory}
    (φ : A ⟶ Map (space X).right (space Y).right) (h : ∀ a, IsEquivariant X Y (ap φ a)) :
    A ⟶ homSpace X Y :=
  mk (fun a => toK ⟨ap φ a, h a⟩) (continuous_toK_comp _ (φ.hom.hom.continuous.subtype_mk h))

/-- The identity map as a point of the hom space. -/
def idHom (X : SingleObj G ⥤ P.FullSubcategory) : 𝟙_ KTop.{u} ⟶ homSpace X X :=
  liftHom (mk (fun _ => toM ⟨id, continuous_id.continuousGeneratedBy⟩) continuous_const)
    fun _ => ⟨rfl, fun _ _ => rfl⟩

/-- Composition of all maps underlying two equivariant maps, continuous on the k-product. -/
def compMap (X Y Z : SingleObj G ⥤ P.FullSubcategory) :
    Pr (homSpace X Y) (homSpace Y Z) ⟶ Map (space X).right (space Z).right :=
  plift (pfst _ _ ≫ inclusion X Y) (psnd _ _ ≫ inclusion Y Z) ≫
    MonoidalClosed.comp (space X).right (space Y).right (space Z).right

theorem compMap_apply {X Y Z : SingleObj G ⥤ P.FullSubcategory}
    (w : Pr (homSpace X Y) (homSpace Y Z)) (x : (space X).right) :
    fn (ap (compMap X Y Z) w) x =
      fn (fromK (fromP w).2).1 (fn (fromK (fromP w).1).1 x) :=
  KTop.comp_apply (space X).right (space Y).right (space Z).right
    (ap (plift (pfst _ _ ≫ inclusion X Y) (psnd _ _ ≫ inclusion Y Z)) w) x

theorem isEquivariant_compMap {X Y Z : SingleObj G ⥤ P.FullSubcategory}
    (w : Pr (homSpace X Y) (homSpace Y Z)) : IsEquivariant X Z (ap (compMap X Y Z) w) := by
  obtain ⟨h₁, h₁'⟩ := (fromK (fromP w).1).2
  obtain ⟨h₂, h₂'⟩ := (fromK (fromP w).2).2
  refine ⟨?_, fun g x => ?_⟩
  · rw [compMap_apply, h₁, h₂]
  · rw [compMap_apply, compMap_apply, h₁', h₂']

/-- Composition of equivariant maps, continuous on the k-product. -/
def compHom (X Y Z : SingleObj G ⥤ P.FullSubcategory) :
    Pr (homSpace X Y) (homSpace Y Z) ⟶ homSpace X Z :=
  liftHom (compMap X Y Z) isEquivariant_compMap

theorem compHom_apply {X Y Z : SingleObj G ⥤ P.FullSubcategory}
    (w : Pr (homSpace X Y) (homSpace Y Z)) (x : (space X).right) :
    fn (ap (inclusion X Z) (ap (compHom X Y Z) w)) x =
      fn (fromK (fromP w).2).1 (fn (fromK (fromP w).1).1 x) :=
  compMap_apply w x

/-- The point of the hom space that belongs to an equivariant based map. -/
def homPoint {X Y : SingleObj G ⥤ P.FullSubcategory} (η : X ⟶ Y) : homSpace X Y :=
  toK ⟨toM ⟨ap (η.app (SingleObj.star G)).hom.right,
      (η.app (SingleObj.star G)).hom.right.hom.hom.continuous.continuousGeneratedBy⟩,
    ap_base (η.app (SingleObj.star G)).hom,
    fun g x => congrArg (fun k : X.obj (SingleObj.star G) ⟶ Y.obj (SingleObj.star G) =>
      ap k.hom.right x) (η.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g)⟩

/-- The equivariant based map that belongs to a point of the hom space. -/
def pointHom {X Y : SingleObj G ⥤ P.FullSubcategory} (v : homSpace X Y) : X ⟶ Y where
  app := fun _ => ObjectProperty.homMk (bmk (fn (fromK v).1)
    ((IsGeneratedBy.continuous_iff KTest.{u} _).2 (fn (fromK v).1).prop) (fromK v).2.1)
  naturality := fun _ _ g => ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
    (hom_ext' fun x => (fromK v).2.2 g x))

/-- The enrichment of pointed `G`-spaces in k-spaces. -/
@[instance_reducible] def enriched :
    EnrichedOrdinaryCategory KTop.{u} (SingleObj G ⥤ P.FullSubcategory) where
  Hom := homSpace
  id := idHom
  comp := compHom
  id_comp X Y := hom_ext_inclusion fun _ _ => rfl
  comp_id X Y := hom_ext_inclusion fun _ _ => rfl
  assoc W X Y Z := hom_ext_inclusion fun _ _ => rfl
  homEquiv {X Y} :=
    { toFun := fun η => mk (A := 𝟙_ KTop.{u}) (fun _ => homPoint η) continuous_const
      invFun := fun φ => pointHom (ap φ PUnit.unit)
      left_inv := fun η => NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _
        (Under.UnderMorphism.ext (hom_ext' fun _ => rfl)))
      right_inv := fun φ => hom_ext' fun _ => rfl }
  homEquiv_id X := hom_ext' fun _ => rfl
  homEquiv_comp f g := hom_ext_inclusion fun _ _ => rfl

end PointedGSpaces

/-- The category `T^G` of **pointed `G`-spaces** of a finite group `G`: based compactly generated
weak Hausdorff spaces with an action of `G` by based homeomorphisms, that is, functors from the
one-object groupoid of `G`, and based equivariant maps.  It is enriched in k-spaces by the
spaces of based equivariant maps (subspaces of the mapping spaces, k-ified), and it is closed
symmetric monoidal: the product is the smash product with the diagonal action, the unit is `S⁰`
with the trivial action, and the internal hom is the based mapping space with the conjugation
action.

See more: hhr-annals p.9
See more: hhr-annals p.122
See more: hhr-annals p.9
Convention: a finite group has the discrete topology, so a continuous action is a homomorphism into based self-homeomorphisms; compactly generated means k-space for compact Hausdorff test spaces in the universe of `G`, and mapping spaces and their subspaces carry the k-ified topology. -/
def pointedGSpaces (G : Type u) [Group G] [Finite G] :
    Σ (C : Type (u + 1)) (_ : Category.{u} C) (_ : EnrichedOrdinaryCategory KTop.{u} C)
      (_ : MonoidalCategory C) (_ : SymmetricCategory C), MonoidalClosed C :=
  ⟨SingleObj G ⥤ TObj.{u}, Functor.category, PointedGSpaces.enriched,
    Monoidal.functorCategoryMonoidal, Monoidal.functorCategorySymmetric, Functor.monoidalClosed⟩

namespace pointedGSpaces

variable (G : Type u) [Group G] [Finite G]

/-- The pointed `G`-spaces: the objects of `KTopStar.pointedGSpaces G`. -/
abbrev Carrier : Type (u + 1) := (pointedGSpaces G).1

instance category : Category.{u} (Carrier G) := (pointedGSpaces G).2.1

instance enrichedOrdinaryCategory : EnrichedOrdinaryCategory KTop.{u} (Carrier G) :=
  (pointedGSpaces G).2.2.1

instance monoidalCategory : MonoidalCategory (Carrier G) := (pointedGSpaces G).2.2.2.1

instance symmetricCategory : SymmetricCategory (Carrier G) := (pointedGSpaces G).2.2.2.2.1

instance monoidalClosed : MonoidalClosed (Carrier G) := (pointedGSpaces G).2.2.2.2.2

end pointedGSpaces

end KTopStar
