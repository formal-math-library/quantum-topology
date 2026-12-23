import Canon.TangleGeneral.Glued.Proofs.SectionsPullback
import Canon.TangleGeneral.Local.Proofs.Prism

/-!
# Sections given by families over the simplices of a base

A family of maps from a cosimplicial diagram `G` to a cosimplicial diagram `D`, one in each degree
for each simplex of `T` and natural in it, pulls maps out of `D` back to maps out of `G` over `T`.
In particular maps out of a diagram `R` give sections of the product of `T` with the maps out of
families `D m × Δ[m]` when these families are read in `R` along the simplices of `T`.

## Main definitions

* `TangleGeneral.Glued.SimplexFamily T G D`: a family over the simplices of `T`, with
  `SimplexFamily.pull`, `SimplexFamily.read` and `SimplexFamily.graph`.
* `TangleGeneral.Glued.familySection`: the sections given by a family over the base.

## Main results

* `TangleGeneral.Glued.familySection_ι_map`: the values of these sections.
* `TangleGeneral.Glued.rlp_lift_fst_snd`: trivial fibrations stay such over a base.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits
open TangleGeneral.Local (Diagram sing singMap prism prismed)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Glued

variable {N : ℕ} {T : SSet.{0}} {G D E : SimplexCategory ⥤ Diagram N} {Z R A : Diagram N}

/-- Maps from `G` to `D` in each degree, one for each simplex of `T`, natural in the simplex. -/
structure SimplexFamily (T : SSet.{0}) (G D : SimplexCategory ⥤ Diagram N) where
  /-- The map of a simplex. -/
  app (m : SimplexCategory) (s : T.obj (op m)) : G.obj m ⟶ D.obj m
  /-- The maps commute with the maps of simplices. -/
  naturality {m n : SimplexCategory} (g : m ⟶ n) (s : T.obj (op n)) :
    G.map g ≫ app n s = app m (T.map g.op s) ≫ D.map g

namespace SimplexFamily

/-- A natural transformation as a family which ignores the simplices. -/
def ofNatTrans (T : SSet.{0}) (α : G ⟶ D) : SimplexFamily T G D where
  app m _ := α.app m
  naturality g _ := α.naturality g

/-- The composite of two families. -/
def comp (f : SimplexFamily T G D) (g : SimplexFamily T D E) : SimplexFamily T G E where
  app m s := f.app m s ≫ g.app m s
  naturality h s := by
    rw [← Category.assoc, f.naturality, Category.assoc, g.naturality, Category.assoc]

/-- Maps out of the families `D m × Δ[m]` given by reading `D` in a diagram along the simplices
of `T`. -/
def read (e : ∀ m, T.obj (op m) → (D.obj m ⟶ R))
    (he : ∀ {m n : SimplexCategory} (g : m ⟶ n) (s : T.obj (op n)),
      D.map g ≫ e n s = e m (T.map g.op s)) : SimplexFamily T (prismed D) (prism R) where
  app m s := Functor.whiskerRight (e m s) (tensorRight (SSet.stdSimplex.obj m))
  naturality g s := by
    ext K l z
    refine Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (he g s) K) l) z.1

/-- The graphs of a family out of the products with the simplices. -/
def graph (b : SimplexFamily T (prism A) D) : SimplexFamily T (prism A) (prismed D) where
  app m s := Local.graphApp (b.app m s)
  naturality g s := Local.map_comp_graphApp g (b.naturality g s)

/-- Maps out of `D` pulled back to maps out of `G` over `T`. -/
def pull (f : SimplexFamily T G D) (Z : Diagram N) : T ⊗ sing D Z ⟶ sing G Z where
  app l := ↾fun x ↦ f.app l.unop x.1 ≫ x.2
  naturality l l' a := by
    ext x
    change f.app l'.unop (T.map a x.1) ≫ D.map a.unop ≫ x.2 =
      G.map a.unop ≫ f.app l.unop x.1 ≫ x.2
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (x.2 : D.obj l.unop ⟶ Z)) (f.naturality a.unop x.1)).symm).trans
      (Category.assoc _ _ _)

/-- Restriction of pulled maps is pulling along the restricted family. -/
theorem pull_singMap (f : SimplexFamily T G D) (α : E ⟶ G) :
    f.pull Z ≫ singMap α Z = ((ofNatTrans T α).comp f).pull Z := by
  ext l x
  exact (Category.assoc _ _ _).symm

end SimplexFamily

/-- The sections of a product with `T` given by a family of maps parametrised by `T`. -/
def familySection {X Y : SSet.{0}} (F : T ⊗ X ⟶ Y) : X ⟶ sectionSpace (fst T Y) :=
  pullback.lift (curry (lift (fst T X) F)) (toUnit X) (by
    rw [← curry_natural_right, lift_fst, ← curry_natural_left, whiskerLeft_fst])

/-- The values of the sections given by a family. -/
@[reassoc]
theorem familySection_ι_map {X Y : SSet.{0}} (F : T ⊗ X ⟶ Y) {W : SSet.{0}} (a : T ⊗ Y ⟶ W) :
    familySection F ≫ sectionSpaceι _ ≫ (ihom T).map a = curry (lift (fst T X) F ≫ a) := by
  rw [familySection, pullback.lift_fst_assoc, curry_natural_right]

/-- A trivial fibration is one over every base. -/
theorem rlp_lift_fst_snd (T : SSet.{0}) {Y B : SSet.{0}} {p : Y ⟶ B}
    (h : (MorphismProperty.monomorphisms SSet.{0}).rlp p) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (lift (fst T Y) (snd T Y ≫ p)) := by
  intro A C i hi
  have : HasLiftingProperty i p := h i hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  have sq' : CommSq (u ≫ snd T Y) i p (v ≫ snd T B) := ⟨by
    simpa using sq.w =≫ snd T B⟩
  have hfst : i ≫ v ≫ fst T B = u ≫ fst T Y := by simpa using (sq.w =≫ fst T B).symm
  refine CommSq.HasLift.mk' ⟨lift (v ≫ fst T B) sq'.lift, ?_, ?_⟩
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using hfst) (by simp)
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

end TangleGeneral.Glued
