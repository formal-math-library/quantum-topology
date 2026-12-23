import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Graded
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridSpine
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelPoint

/-!
# Points of level diagrams are determined by their spines

The spine of a point of a level diagram consists of its cells of one colour at pairs of consecutive
indices.  A point is determined by its spine, and every family of cells is a spine.  So the points
are a chart of the finite family of these categories.

## Main definitions

* `BraidedDualizability.TensModel.LevelPoint.spine`: the spine of a point, an equivalence.
* `BraidedDualizability.TensModel.levelChart`: the points as a chart of a family of categories.
-/

universe u

noncomputable section

open CategoryTheory PrTensor

namespace BraidedDualizability.TensModel

open ComparisonTheorems.TCPresentation.Points (ColourTensor singleColour)

variable {k : Type u} [Field k] {n r N : ℕ} {P : Type} [Preorder P]

/-- The points of the collages of a level diagram, with their products. -/
def LevelData.pointTensor (L : LevelData k n P) :
    ColourTensor fun S => CollagePoint (L.collage S) where
  obj s x y := (L.prod s).point x y
  map s _ _ _ _ f g := (L.prod s).pointMap f g
  map_id s _ _ := CollagePoint.hom_ext fun _ _ h => (L.prod s).map_id h _ _
  map_comp s _ _ _ _ _ _ _ _ _ _ := CollagePoint.hom_ext fun _ _ h =>
    ((L.prod s).map_comp h _ _ _ _).symm
  one hE := L.one hE
  α a b c d x y z := L.pointAssoc a b c d x y z
  σ a b x y := L.pointSymm a b x y
  υ hE a x := L.pointUnitor hE a x
  α_naturality a b c d _ _ f _ _ g _ _ e := CollagePoint.hom_ext fun _ _ h =>
    L.α_naturality a b c d h (f.app _ _ h) (g.app _ _ h) (e.app _ _ h)
  σ_naturality a b _ _ f _ _ g := CollagePoint.hom_ext fun _ _ h =>
    L.σ_naturality a b h (f.app _ _ h) (g.app _ _ h)
  υ_naturality hE a _ _ f := CollagePoint.hom_ext fun _ _ h =>
    L.υ_naturality hE a h (f.app _ _ h)
  pentagon a b c d e f g p q r x y z o := CollagePoint.hom_ext fun _ _ h =>
    L.α_pentagon a b c d e f g p q r h (x.cell _ _ h) (y.cell _ _ h) (z.cell _ _ h) (o.cell _ _ h)
  hexagon a b c d e f g p q x y z := CollagePoint.hom_ext fun _ _ h =>
    L.σ_hexagon a b c d e f g p q h (x.cell _ _ h) (y.cell _ _ h) (z.cell _ _ h)
  σ_σ a b x y := CollagePoint.hom_ext fun _ _ h => L.σ_σ a b h (x.cell _ _ h) (y.cell _ _ h)
  α_υ hE a b c x y := CollagePoint.hom_ext fun _ _ h =>
    L.α_υ hE a b c h (x.cell _ _ h) (y.cell _ _ h)

namespace LevelPoint

/-- The points of a level diagram as compatible families of points of its collages. -/
def toFamily (L : LevelData k n P) : LevelPoint L ⥤ L.pointTensor.Family where
  obj x :=
    { obj := x.point
      mulIso := fun s => CollagePoint.isoMk (fun _ _ h => x.mulIso s h)
        (fun h h' => x.mulIso_comp s h h') fun i => x.mulIso_unit s i
      oneIso := fun hE => CollagePoint.isoMk (fun _ _ h => x.oneIso hE h)
        (fun h h' => x.oneIso_comp hE h h') fun i => x.oneIso_unit hE i
      mulIso_α := fun a b c d => CollagePoint.hom_ext fun _ _ h => x.mulIso_α a b c d h
      mulIso_σ := fun a b => CollagePoint.hom_ext fun _ _ h => x.mulIso_σ a b h
      mulIso_υ := fun hE a => CollagePoint.hom_ext fun _ _ h => x.mulIso_υ hE a h }
  map f :=
    { app := f.app
      mulIso_comm := fun s => CollagePoint.hom_ext fun _ _ h => f.mulIso_comm s h
      oneIso_comm := fun hE => CollagePoint.hom_ext fun _ _ h => f.oneIso_comm hE h }

instance (L : LevelData k n P) : (toFamily L).Faithful where
  map_injective w := hom_ext fun S => congrArg (fun f => ColourTensor.Family.Hom.app f S) w

instance (L : LevelData k n P) : (toFamily L).Full where
  map_surjective g :=
    ⟨{ app := g.app
       mulIso_comm := fun s _ _ h =>
         congrArg (fun f => CollagePoint.Hom.app f _ _ h) (g.mulIso_comm s)
       oneIso_comm := fun hE _ _ h =>
         congrArg (fun f => CollagePoint.Hom.app f _ _ h) (g.oneIso_comm hE) }, rfl⟩

/-- The cells of an isomorphism of points of a collage. -/
def cellIso {A : Collage k P} {x y : CollagePoint A} (α : x ≅ y) {i j : P} (h : i ≤ j) :
    x.cell i j h ≅ y.cell i j h :=
  (CollagePoint.cellFunctor A i j h).mapIso α

/-- A compatible family of points of the collages of a level diagram, as a point of it. -/
def ofFamily {L : LevelData k n P} (x : L.pointTensor.Family) : LevelPoint L where
  point := x.obj
  mulIso s _ _ h := cellIso (x.mulIso s) h
  oneIso hE _ _ h := cellIso (x.oneIso hE) h
  mulIso_comp s _ _ _ h h' := (x.mulIso s).hom.comp_comm h h'
  mulIso_unit s i := (x.mulIso s).hom.unit_comm i
  oneIso_comp hE _ _ _ h h' := (x.oneIso hE).hom.comp_comm h h'
  oneIso_unit hE i := (x.oneIso hE).hom.unit_comm i
  mulIso_α a b c d _ _ h := congrArg (fun f => CollagePoint.Hom.app f _ _ h) (x.mulIso_α a b c d)
  mulIso_σ a b _ _ h := congrArg (fun f => CollagePoint.Hom.app f _ _ h) (x.mulIso_σ a b)
  mulIso_υ hE a _ _ h := congrArg (fun f => CollagePoint.Hom.app f _ _ h) (x.mulIso_υ hE a)

instance (L : LevelData k n P) : (toFamily L).EssSurj where
  mem_essImage x := ⟨ofFamily x, ⟨eqToIso (by
    obtain ⟨o, m, e, hα, hσ, hυ⟩ := x
    rfl)⟩⟩

instance (L : LevelData k n P) : (toFamily L).IsEquivalence where

end LevelPoint

/-! ### Spines -/

variable (L : LevelData k n (Fin (r + 1))) (e : Fin N ≃ Fin n × Fin r)

/-- The category of the cells of one colour at a pair of consecutive indices. -/
abbrev stepCode (p : Fin n × Fin r) : PrCode k :=
  (L.collage (singleColour p.1)).hom p.2.castSucc p.2.succ Fin.castSucc_lt_succ.le

/-- The cells of one colour at the pairs of consecutive indices of a level diagram, numbered by `e`,
as a finite family of locally presentable categories. -/
abbrev levelFamily : PrOp2.{u} k :=
  ⟨N, fun c => (stepCode L (e c)).toPr⟩

/-- The *spine* of a point of a level diagram: its cells of one colour at the pairs of consecutive
indices. -/
@[simps]
def LevelPoint.spine : LevelPoint L ⥤ (levelFamily L e).total where
  obj x c := x.cell (singleColour (e c).1) (Fin.castSucc_lt_succ (i := (e c).2)).le
  map f c := (f.app (singleColour (e c).1)).app _ _ (Fin.castSucc_lt_succ (i := (e c).2)).le

/-- The cells of one colour at the pairs of consecutive indices, as a function of one variable. -/
def LevelPoint.curryFunctor : (∀ (t : Fin n) (p : Fin r), (stepCode L (t, p)).Obj) ⥤
    ∀ p : Fin n × Fin r, (stepCode L p).Obj where
  obj X p := X p.1 p.2
  map f p := f p.1 p.2

instance : (LevelPoint.curryFunctor L).IsEquivalence where
  faithful := ⟨fun h => funext fun t => funext fun p => congrFun h (t, p)⟩
  full := ⟨fun f => ⟨fun t p => f (t, p), rfl⟩⟩
  essSurj := ⟨fun X => ⟨fun t p => X (t, p), ⟨Iso.refl _⟩⟩⟩

/-- A point of a level diagram is determined by its spine, and all spines occur. -/
instance : (LevelPoint.spine L e).IsEquivalence :=
  have : (ColourTensor.Family.atoms L.pointTensor).IsEquivalence := { }
  inferInstanceAs (LevelPoint.toFamily L ⋙ ColourTensor.Family.atoms L.pointTensor ⋙
    Functor.pi (fun t => CollagePoint.spine (L.collage (singleColour t))) ⋙
      LevelPoint.curryFunctor L ⋙
        (Pi.equivalenceOfEquiv (fun p => (stepCode L p).Obj) e).inverse).IsEquivalence

/-- The points of a level diagram as a chart of the family of the cells at the pairs of consecutive
indices. -/
@[simps]
def levelChart : PrOp2.Chart k where
  carrier := LevelPoint L
  family := levelFamily L e
  spine := LevelPoint.spine L e

end BraidedDualizability.TensModel
