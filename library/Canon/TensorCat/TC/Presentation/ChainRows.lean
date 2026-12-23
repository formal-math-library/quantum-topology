/-
The rows of a bicategory: its objects, with the chains of 2-cells as morphisms.
-/
import Canon.Lemmas.Links3.HigherCategory.DuskinNerve
import Canon.Published.HigherCategory.DoubleNerve
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# The rows of a bicategory

A bicategory `B`, regarded as an `(∞, 2)`-category, has a row for every ordinal `[l]`: the
`(∞, 1)`-category with the objects of `B` whose morphisms are the chains of `l` composable 2-cells
of `B`, composed horizontally.  The row is the Duskin nerve of the bicategory of chains, whose
2-cells are the natural transformations of chains, and it is strictly functorial in `[l]`.  Together
the rows form the 2-nerve of `B`.

## Main definitions

* `ComparisonTheorems.TCPresentation.Chains B l`: the bicategory of chains of `l` composable 2-cells.
* `ComparisonTheorems.TCPresentation.rows B`: the rows of `B`.
* `ComparisonTheorems.TCPresentation.rowsProj P`: for a functor `P` from `B` to a category `D`, the maps
  from the rows of `B` to the nerve of `D`.
-/

open CategoryTheory Bicategory Opposite Simplicial SSet
open Published.HigherCategory.ChainCategory (hcomp)
open Published2.DuskinNerve

universe w v u v' u'

namespace ComparisonTheorems.TCPresentation

/-- The objects of a bicategory `B`, as objects of the bicategory whose 1-cells are the chains of
`l` composable 2-cells of `B`. -/
def Chains (B : Type u) (_l : SimplexCategory) : Type u := B

namespace Chains

section

variable {B : Type u} [Bicategory.{w, v} B] {l : SimplexCategory} {x y z : B}

/-- The composite of a chain with a transformation of chains, on its left. -/
@[simps]
def whiskerLeft (F : Fin (l.len + 1) ⥤ (x ⟶ y)) {G H : Fin (l.len + 1) ⥤ (y ⟶ z)} (η : G ⟶ H) :
    hcomp F G ⟶ hcomp F H where
  app i := F.obj i ◁ η.app i
  naturality i j f := by
    simp only [hcomp, Category.assoc, whisker_exchange_assoc, ← whiskerLeft_comp, η.naturality]

/-- The composite of a chain with a transformation of chains, on its right. -/
@[simps]
def whiskerRight {F G : Fin (l.len + 1) ⥤ (x ⟶ y)} (η : F ⟶ G) (H : Fin (l.len + 1) ⥤ (y ⟶ z)) :
    hcomp F H ⟶ hcomp G H where
  app i := η.app i ▷ H.obj i
  naturality i j f := by
    simp only [hcomp, Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc, η.naturality]

end

variable {B : Type u} [Bicategory.{w, v} B]

/-- The object of `B` that an object of the bicategory of chains is. -/
abbrev as {l : SimplexCategory} (x : Chains B l) : B := x

/-- The bicategory with the objects of `B` whose 1-cells from `x` to `y` are the chains
`f₀ ⟶ ⋯ ⟶ f_l` of composable 2-cells of `B` between 1-cells from `x` to `y` and whose 2-cells are
the natural transformations of chains.  Chains are composed horizontally. -/
instance (l : SimplexCategory) : Bicategory (Chains B l) where
  Hom x y := Fin (l.len + 1) ⥤ (x.as ⟶ y.as)
  id x := (Functor.const _).obj (𝟙 x.as)
  comp F G := hcomp F G
  homCategory x y := inferInstanceAs (Category (Fin (l.len + 1) ⥤ (x.as ⟶ y.as)))
  whiskerLeft F _ _ η := whiskerLeft F η
  whiskerRight η H := whiskerRight η H
  associator F G H :=
    NatIso.ofComponents (fun i => α_ (F.obj i) (G.obj i) (H.obj i)) fun _ => by simp [hcomp]
  leftUnitor F := NatIso.ofComponents (fun i => λ_ (F.obj i)) fun _ => by simp [hcomp]
  rightUnitor F := NatIso.ofComponents (fun i => ρ_ (F.obj i)) fun _ => by simp [hcomp]
  whiskerLeft_id _ _ := NatTrans.ext (funext fun _ => whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ := NatTrans.ext (funext fun _ => whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := NatTrans.ext (funext fun _ => id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ := NatTrans.ext (funext fun _ => comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := NatTrans.ext (funext fun _ => id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := NatTrans.ext (funext fun _ => comp_whiskerRight _ _ _)
  whiskerRight_id _ := NatTrans.ext (funext fun _ => whiskerRight_id _)
  whiskerRight_comp _ _ _ := NatTrans.ext (funext fun _ => whiskerRight_comp _ _ _)
  whisker_assoc _ _ _ _ _ := NatTrans.ext (funext fun _ => whisker_assoc _ _ _)
  whisker_exchange _ _ := NatTrans.ext (funext fun _ => whisker_exchange _ _)
  pentagon _ _ _ _ := NatTrans.ext (funext fun _ => pentagon _ _ _ _)
  triangle _ _ := NatTrans.ext (funext fun _ => triangle _ _)

/-- The restriction of chains along a map of ordinals. -/
abbrev restrict {l m : SimplexCategory} (f : m ⟶ l) (x y : B) :
    (Fin (l.len + 1) ⥤ (x ⟶ y)) ⥤ (Fin (m.len + 1) ⥤ (x ⟶ y)) :=
  (Functor.whiskeringLeft _ _ _).obj f.toOrderHom.monotone.functor

/-- The diagram of chains of another length that a diagram of chains gives by restriction of its
chains along a map of ordinals. -/
def reindex {K : SSet.{u'}} {l m : SimplexCategory} (f : m ⟶ l) (X : Diagram K (Chains B l)) :
    Diagram K (Chains B m) where
  obj x := (X.obj x).as
  map e := (restrict f _ _).obj (X.map e)
  comp t := (restrict f _ _).mapIso (X.comp t)
  map_id x := congrArg (restrict f _ _).obj (X.map_id x)
  comp_idComp e := (congrArg (restrict f _ _).map (X.comp_idComp e)).trans
    (((restrict f _ _).map_comp _ _).trans
      (congrArg (· ≫ _) (eqToHom_map (restrict f _ _) _)))
  comp_compId e := (congrArg (restrict f _ _).map (X.comp_compId e)).trans
    (((restrict f _ _).map_comp _ _).trans
      (congrArg (· ≫ _) (eqToHom_map (restrict f _ _) _)))
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ :=
    congrArg (restrict f _ _).map (X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)

end Chains

section

variable (B : Type u) [Bicategory.{w, v} B]

/-- The functor sending an ordinal `[l]` to the Duskin nerve of the bicategory of chains of `l`
composable 2-cells of `B`. -/
def chainNerve : SimplexCategoryᵒᵖ ⥤ SSet.{max u v w} where
  obj l := duskinNerve (Chains B l.unop)
  map f := { app := fun _ => ↾Chains.reindex f.unop }

/-- The *rows* of a bicategory `B`, regarded as an `(∞, 2)`-category.  The row at the ordinal `[l]`
is the infinity-category with the objects of `B` whose morphisms are the chains of `l` composable
2-cells of `B`, composed horizontally, and a map of ordinals restricts the chains.  The rows are the
2-nerve of `B` (`ComparisonTheorems.TCPresentation.bijective_rows`): a simplex of dimension `n` of the row
at `[l]` is a strictly unitary pseudofunctor from `[n]` to the bicategory of chains of `l`
composable 2-cells.  It is a chain of `l` icons between normal pseudofunctors from `[n]` to `B`.
Each row is a quasicategory (`ComparisonTheorems.TCPresentation.quasicategory_rows_obj`), and the rows
satisfy the Segal condition (`ComparisonTheorems.TCPresentation.isHomotopyPullback_coreMap_rows`).

See more: schommer-pries-dualizability-low-dimensional p.18
Convention: the 2-nerve of Lack and Paoli with its two directions exchanged, first the length of the chains of 2-cells and then that of the strings of 1-cells. -/
def rows : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{max u v w} :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ chainNerve B

variable {B} {D : Type u'} [Category.{v'} D] (P : Pseudofunctor B (LocallyDiscrete D))

/-- The arrow of `D` under a 1-cell of `B`. -/
def baseMap {x y : B} (f : x ⟶ y) : (P.obj x).as ⟶ (P.obj y).as :=
  (P.map f).as

theorem baseMap_id (x : B) : baseMap P (𝟙 x) = 𝟙 _ :=
  Discrete.eq_of_hom (P.mapId x).hom

theorem baseMap_comp {x y z : B} (f : x ⟶ y) (g : y ⟶ z) :
    baseMap P (f ≫ g) = baseMap P f ≫ baseMap P g :=
  Discrete.eq_of_hom (P.mapComp f g).hom

theorem baseMap_eq {x y : B} {f g : x ⟶ y} (α : f ⟶ g) : baseMap P f = baseMap P g :=
  Discrete.eq_of_hom (P.map₂ α)

/-- The string of arrows of `D` under a simplex of a row of `B`. -/
def baseString {l : SimplexCategory} {n : ℕ} (X : Diagram (Δ[n] : SSet.{u'}) (Chains B l)) :
    ComposableArrows D n where
  obj i := (P.obj (X.obj (stdSimplex.obj₀Equiv.symm i)).as).as
  map {i j} h := baseMap P ((X.map (stdEdge h.le)).obj 0)
  map_id i := by
    rw [stdEdge_refl, X.map_id]
    exact baseMap_id P _
  map_comp {i j k} f g :=
    (baseMap_eq P ((X.comp (stdTriangle f.le g.le)).inv.app 0)).trans (baseMap_comp P _ _)

end

section

variable {B : Type u} [Bicategory.{w, v} B] {D : Type (max u v w)} [Category.{0} D]
  (P : Pseudofunctor B (LocallyDiscrete D))

/-- The maps from the rows of `B` to the nerve of `D` given by a functor `P` from `B` to a category
`D`, which sends 2-cells to identities. -/
def rowsProj : rows B ⟶ (Functor.const _).obj (nerve D) where
  app l :=
    { app := fun n => ↾baseString P
      naturality := fun n m f => by
        ext X
        refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
        have : (stdEdge h.le).map (stdSimplex.map f.unop) =
            stdEdge (f.unop.toOrderHom.monotone h.le) :=
          Edge.ext (stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
        exact congrArg (fun e => baseMap P ((Diagram.map X e).obj 0)) this }
  naturality l m f := by
    ext n X
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq
      (baseMap_eq P ((Diagram.map X (stdEdge h.le)).map (homOfLE (Fin.zero_le _)))).symm

end

end ComparisonTheorems.TCPresentation
