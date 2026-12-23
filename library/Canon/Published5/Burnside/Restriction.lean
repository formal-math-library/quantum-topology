/-
The restriction of a diagram in the Burnside category, and of its spatial refinements, to a
family of subsets.
-/
import Canon.Lemmas.Burnside.RefinementOfBoxes

/-!
# Restriction of diagrams in the Burnside category

Let `F` be a strictly unitary lax 2-functor to the Burnside category and let `S` be a family of
subsets `S b ⊆ F b`. The sets `S b` and the elements of the correspondences `F f` that begin and
end in them form a functor of the same kind when `S` is convex: a pair of composable elements
that begins in `S` and ends in `S` also passes through `S` in the middle. When every
correspondence leads from `S` into `S` this is a subfunctor of `F`, and when only elements of
`S` are led into `S` it is a quotient; the two parts of the Khovanov functor of a link diagram
with a marked point, whose marked circle carries one of the two labels, are of these kinds.

A spatial refinement of `F` gives one of the restriction: forget the spheres outside the
subsets, and the little boxes of the elements that do not begin and end in them.

## Main definitions

* `Published5.Burnside.IsConvex F S`: the family `S` of subsets is convex.
* `Published5.Burnside.restrict hS`: the restriction of `F` to a convex family.
* `Published5.Burnside.SpatialRefinement.restrict hS R`: the restriction of a spatial refinement.
-/

universe w v u₁ u

open CategoryTheory Bicategory BoxMap Burnside

namespace Published5

namespace Burnside

section Correspondence

variable {X Y Z : FiniteSet.{u}}

/-- The subset `S` of a finite set, as a finite set. -/
def restrictSet (X : FiniteSet.{u}) (S : Set X.carrier) : FiniteSet.{u} :=
  ⟨S, have := X.finite; inferInstance⟩

/-- The elements of a correspondence `A` that begin in `S` and end in `T`, as a correspondence
from `S` to `T`: the subset `s⁻¹(S) ∩ t⁻¹(T)` of `A`. -/
def restrictMap (A : X ⟶ Y) (S : Set X.carrier) (T : Set Y.carrier) :
    restrictSet X S ⟶ restrictSet Y T where
  carrier := {a : A.carrier // A.source a ∈ S ∧ A.target a ∈ T}
  finite := inferInstance
  source a := ⟨A.source a.1, a.2.1⟩
  target a := ⟨A.target a.1, a.2.2⟩

/-- The restriction of a bijection of correspondences to the elements that begin in `S` and end
in `T`. -/
def restrictHom {A B : X ⟶ Y} (η : A ⟶ B) (S : Set X.carrier) (T : Set Y.carrier) :
    restrictMap A S T ⟶ restrictMap B S T where
  toEquiv := η.toEquiv.subtypeEquiv fun a => by rw [η.source_comm, η.target_comm]
  source_comm a := Subtype.ext (η.source_comm a.1)
  target_comm a := Subtype.ext (η.target_comm a.1)

/-- The identity correspondence of a subset `S` is the restriction to `S` of the identity
correspondence. -/
theorem restrictMap_id (X : FiniteSet.{u}) (S : Set X.carrier) :
    restrictMap (𝟙 X) S S = 𝟙 (restrictSet X S) := by
  have key : ∀ (P : X.carrier → Prop) (_ : P = S) (h : ∀ a, P a → a ∈ S),
      (⟨{a // P a}, have := X.finite; inferInstance, fun a => ⟨a.1, h a.1 a.2⟩,
        fun a => ⟨a.1, h a.1 a.2⟩⟩ : Correspondence (restrictSet X S) (restrictSet X S)) =
        𝟙 (restrictSet X S) := by
    rintro _ rfl _
    rfl
  exact key (fun a => a ∈ S ∧ a ∈ S) (funext fun a => propext and_self_iff) fun _ h => h.1

/-- The bijection between the identity correspondence of a subset `S` and the restriction to `S`
of the identity correspondence: the identity map of `S`. -/
def restrictId (X : FiniteSet.{u}) (S : Set X.carrier) :
    𝟙 (restrictSet X S) ⟶ restrictMap (𝟙 X) S S where
  toEquiv := Equiv.subtypeEquivRight fun x => (and_self_iff (a := x ∈ S)).symm
  source_comm _ := rfl
  target_comm _ := rfl

/-- Two bijections from an identity correspondence to a correspondence that is equal to it are
equal. -/
theorem hom_ext_of_eq_id {A : X ⟶ X} (h : A = 𝟙 X) (η θ : 𝟙 X ⟶ A) : η = θ := by
  subst h
  exact Correspondence.hom_ext fun a => (η.source_comm a).trans (θ.source_comm a).symm

/-- The pairs of an element of `A` from `S` to `T` and an element of `B` from `T` to `U` are the
pairs of composable elements of `A` and `B` that begin in `S` and end in `U`, if all these pass
through `T`. -/
def restrictComp (A : X ⟶ Y) (B : Y ⟶ Z) (S : Set X.carrier) (T : Set Y.carrier)
    (U : Set Z.carrier)
    (h : ∀ p : (A ≫ B).carrier, (A ≫ B).source p ∈ S → (A ≫ B).target p ∈ U →
      A.target p.1.2 ∈ T) :
    restrictMap A S T ≫ restrictMap B T U ⟶ restrictMap (A ≫ B) S U where
  toEquiv :=
    { toFun := fun p => ⟨⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩, p.1.2.2.1, p.1.1.2.2⟩
      invFun := fun p =>
        ⟨(⟨p.1.1.1, p.1.2 ▸ h p.1 p.2.1 p.2.2, p.2.2⟩, ⟨p.1.1.2, p.2.1, h p.1 p.2.1 p.2.2⟩),
          Subtype.ext p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  source_comm _ := rfl
  target_comm _ := rfl

end Correspondence

section Functor

variable {B : Type u₁} [Bicategory.{w, v} B]

/-- A family `S` of subsets of the sets of a diagram `F` in the Burnside category is convex when
every pair of composable elements, one of `F f` and one of `F g`, that begins in `S` and ends in
`S` has its middle in `S`. -/
def IsConvex (F : StrictlyUnitaryLaxFunctor B FiniteSet.{u})
    (S : ∀ b : B, Set (F.obj b).carrier) : Prop :=
  ∀ ⦃a b c : B⦄ (f : a ⟶ b) (g : b ⟶ c) (p : (F.map f ≫ F.map g).carrier),
    (F.map f ≫ F.map g).source p ∈ S a → (F.map f ≫ F.map g).target p ∈ S c →
      (F.map f).target p.1.2 ∈ S b

variable {F : StrictlyUnitaryLaxFunctor B FiniteSet.{u}} {S : ∀ b : B, Set (F.obj b).carrier}

/-- The restriction of a diagram `F` in the Burnside category, a strictly unitary lax 2-functor,
to a convex family `S` of subsets `S b ⊆ F b`. Its set at `b` is `S b`, its correspondence for
`f : a ⟶ b` is the subset `s⁻¹(S a) ∩ t⁻¹(S b)` of `F f`, and its structure maps are those of `F`
on these elements.

See more: lawson-lipshitz-sarkar-burnside p.68
See more: lawson-lipshitz-sarkar-burnside p.70
See more: lawson-lipshitz-sarkar-burnside p.71
Convention: defined once, for any diagram and any family for which the formulas give a functor; the source restricts the Khovanov functor, to generators with one label on a marked circle (p.68), of a smaller link diagram (p.70), with given labels on two marked circles (p.71). -/
def restrict (hS : IsConvex F S) : StrictlyUnitaryLaxFunctor B FiniteSet.{u} where
  obj b := restrictSet (F.obj b) (S b)
  map f := restrictMap (F.map f) _ _
  map_id b := by rw [F.map_id, restrictMap_id]
  map₂ η := restrictHom (F.map₂ η) _ _
  map₂_id f := Correspondence.hom_ext fun a => Subtype.ext <|
    congrArg (fun η => η.toEquiv a.1) (F.map₂_id f)
  map₂_comp η θ := Correspondence.hom_ext fun a => Subtype.ext <|
    congrArg (fun η => η.toEquiv a.1) (F.map₂_comp η θ)
  mapId b := restrictId (F.obj b) (S b) ≫ restrictHom (F.mapId b) _ _
  mapId_eq_eqToHom b := hom_ext_of_eq_id (by rw [F.map_id, restrictMap_id]) _ _
  mapComp f g :=
    restrictComp (F.map f) (F.map g) _ _ _ (hS f g) ≫ restrictHom (F.mapComp f g) _ _
  mapComp_naturality_left η g := Correspondence.hom_ext fun a => Subtype.ext <|
    congrArg (fun θ => θ.toEquiv ⟨(a.1.1.1, a.1.2.1), congrArg Subtype.val a.2⟩)
      (F.mapComp_naturality_left η g)
  mapComp_naturality_right f _ _ η := Correspondence.hom_ext fun a => Subtype.ext <|
    congrArg (fun θ => θ.toEquiv ⟨(a.1.1.1, a.1.2.1), congrArg Subtype.val a.2⟩)
      (F.mapComp_naturality_right f η)
  map₂_associator f g h := Correspondence.hom_ext fun a => Subtype.ext <|
    congrArg (fun θ => θ.toEquiv ⟨(a.1.1.1, ⟨(a.1.2.1.1.1, a.1.2.1.2.1),
      congrArg Subtype.val a.1.2.2⟩), congrArg Subtype.val a.2⟩) (F.map₂_associator f g h)
  map₂_leftUnitor f := Correspondence.hom_ext fun a => Subtype.ext <|
    congrArg (fun θ => θ.toEquiv a.1) (F.map₂_leftUnitor f)
  map₂_rightUnitor f := Correspondence.hom_ext fun a => Subtype.ext <|
    congrArg (fun θ => θ.toEquiv a.1) (F.map₂_rightUnitor f)

end Functor

section Refinement

variable {k : ℕ}

/-- The little boxes of the elements of a correspondence that begin in `S` and end in `T`. -/
def restrictConfig {X Y : FiniteSet.{u}} {A : X ⟶ Y} (e : Config k A.source) (S : Set X.carrier)
    (T : Set Y.carrier) : Config k (restrictMap A S T).source :=
  e.reindex Subtype.val Subtype.val_injective _ fun _ _ h => congrArg Subtype.val h

variable {C : Type u₁} [Category.{v} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}
  {S : ∀ c : LocallyDiscrete C, Set (F.obj c).carrier}

/-- The 2-morphism of an equality of morphisms, for the restriction. -/
theorem castHom_restrict (hS : IsConvex F S) {x y : C} {f f' : x ⟶ y} (h : f = f') :
    castHom (restrict hS) h = restrictHom (castHom F h) _ _ := by
  subst h
  rfl

/-- The structure 2-morphism of two composable morphisms, for the restriction. -/
theorem compHom_restrict (hS : IsConvex F S) {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z)
    (h : f ≫ g = fg) :
    compHom (restrict hS) f g fg h =
      restrictComp (F.map f.toLoc) (F.map g.toLoc) _ _ _ (hS _ _) ≫
        restrictHom (compHom F f g fg h) _ _ := by
  subst h
  rfl

/-- The restriction of a family of collections of little boxes: for every sequence of composable
morphisms, the boxes of the elements that begin and end in the subsets. -/
def restrictBoxes (hS : IsConvex F S) (B : LittleBoxes F k) : LittleBoxes (restrict hS) k :=
  fun _ _ p => ⟨fun t => restrictConfig (B p t) _ _,
    (Config.continuous_reindex _ _ _ _).comp (B p).continuous⟩

/-- The restriction of a `k`-dimensional spatial refinement `R` of a diagram `F` in the Burnside
category to a convex family `S` of subsets `S c ⊆ F c`: the `k`-dimensional spatial refinement of
the restriction of `F` whose little boxes are those of `R` for the elements of the
correspondences that begin and end in `S`, and whose maps are the disjoint box maps of these.

See more: lawson-lipshitz-sarkar-burnside p.68
See more: lawson-lipshitz-sarkar-burnside p.70
Convention: the refinement that one of the whole functor induces on a restricted functor, for any diagram and any convex family; pointed refinements are a notion of their own. -/
noncomputable def SpatialRefinement.restrict (hS : IsConvex F S) (R : SpatialRefinement F k) :
    SpatialRefinement (restrict hS) k :=
  SpatialRefinement.ofBoxes (restrictBoxes hS R.boxes)
    (fun x t => congrArg (restrictConfig · _ _) (R.boxes_nil x t))
    (fun p f g q t ht => by
      rw [compHom_restrict]
      exact congrArg (restrictConfig · _ _) (R.boxes_zero p f g q t ht))
    (fun p f g q t ht => by
      rw [castHom_restrict]
      exact congrArg (restrictConfig · _ _) (R.boxes_one p f g q t ht))
    (fun q t => by
      rw [castHom_restrict]
      exact congrArg (restrictConfig · _ _) (R.boxes_id_first q t))
    (fun p q t hp hq => by
      rw [castHom_restrict]
      exact congrArg (restrictConfig · _ _) (R.boxes_id_middle p q t hp hq))
    (fun p t => by
      rw [castHom_restrict]
      exact congrArg (restrictConfig · _ _) (R.boxes_id_last p t))

end Refinement

end Burnside

end Published5
