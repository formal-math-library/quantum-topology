import Canon.Lemmas.PrTensor.PrOp2.Charts
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridPoint
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridTensor

/-!
# Points of grids are determined by their spines

The spine of a point of a grid on `{0, …, r}` and `{0, …, s}` consists of its cells of one colour at
the unit boxes.  The functor that sends a point to its spine is an equivalence.  So the points of
the grid are a chart of the family of these cells.

## Main definitions

* `BraidedDualizability.BrTensModel.gridFamily`: the cells of one colour at the unit boxes.
* `BraidedDualizability.BrTensModel.GridPoint.spine`: the spine of a point, an equivalence.
* `BraidedDualizability.BrTensModel.gridChart`: the chart of the points of a grid.
-/

universe u

noncomputable section

open CategoryTheory PrTensor

namespace BraidedDualizability

variable {k : Type u} [Field k] {n r s N : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

/-- The locally presentable category of a code. -/
def TensModel.PrCode.toPr (A : PrCode k) : Pr.{u, u, u + 1} k where
  carrier := A.Obj

namespace BrTensModel

open TensModel
open ComparisonTheorems.TCPresentation.Points (ColourTensor singleColour)

namespace GridPoint

/-- The points of a grid as compatible families of points of its planes. -/
def toFamily (L : GridData k n P Q) : GridPoint L ⥤ L.pointTensor.Family where
  obj x :=
    { obj := x.point
      mulIso := fun s => PlanePoint.isoMk
        (fun _ _ g => CollagePoint.isoMk (fun _ _ h => x.mulIso s h g)
          (fun h h' => x.mulIso_comp s h h' g) fun i => x.mulIso_unit s i g)
        (fun g g' _ _ h => x.mulIso_vcomp s h g g') fun p _ _ h => x.mulIso_vunit s h p
      oneIso := fun hE => PlanePoint.isoMk
        (fun _ _ g => CollagePoint.isoMk (fun _ _ h => x.oneIso hE h g)
          (fun h h' => x.oneIso_comp hE h h' g) fun i => x.oneIso_unit hE i g)
        (fun g g' _ _ h => x.oneIso_vcomp hE h g g') fun p _ _ h => x.oneIso_vunit hE h p
      mulIso_α := fun a b c d => PlanePoint.hom_ext fun _ _ g _ _ h => x.mulIso_α a b c d h g
      mulIso_σ := fun a b => PlanePoint.hom_ext fun _ _ g _ _ h => x.mulIso_σ a b h g
      mulIso_υ := fun hE a => PlanePoint.hom_ext fun _ _ g _ _ h => x.mulIso_υ hE a h g }
  map f :=
    { app := f.app
      mulIso_comm := fun s => PlanePoint.hom_ext fun _ _ g _ _ h => f.mulIso_comm s h g
      oneIso_comm := fun hE => PlanePoint.hom_ext fun _ _ g _ _ h => f.oneIso_comm hE h g }

instance (L : GridData k n P Q) : (toFamily L).Faithful where
  map_injective w := hom_ext fun S => congrArg (fun f => ColourTensor.Family.Hom.app f S) w

instance (L : GridData k n P Q) : (toFamily L).Full where
  map_surjective g :=
    ⟨{ app := g.app
       mulIso_comm := fun s _ _ h _ _ e =>
         congrArg (fun f => PlanePoint.Hom.box f h e) (g.mulIso_comm s)
       oneIso_comm := fun hE _ _ h _ _ e =>
         congrArg (fun f => PlanePoint.Hom.box f h e) (g.oneIso_comm hE) }, rfl⟩

/-- The cells of an isomorphism of points of a plane. -/
def boxIso {A : Plane k P Q} {x y : PlanePoint A} (α : x ≅ y) {i j : P} (h : i ≤ j) {p q : Q}
    (g : p ≤ q) : x.cell i j h p q g ≅ y.cell i j h p q g where
  hom := PlanePoint.Hom.box α.hom h g
  inv := PlanePoint.Hom.box α.inv h g
  hom_inv_id := congrArg (fun f => PlanePoint.Hom.box f h g) α.hom_inv_id
  inv_hom_id := congrArg (fun f => PlanePoint.Hom.box f h g) α.inv_hom_id

/-- A compatible family of points of the planes of a grid, as a point of it. -/
def ofFamily {L : GridData k n P Q} (x : L.pointTensor.Family) : GridPoint L where
  point := x.obj
  mulIso s _ _ h _ _ g := boxIso (x.mulIso s) h g
  oneIso hE _ _ h _ _ g := boxIso (x.oneIso hE) h g
  mulIso_comp s _ _ _ h h' _ _ g := ((x.mulIso s).hom.app _ _ g).comp_comm h h'
  mulIso_unit s i _ _ g := ((x.mulIso s).hom.app _ _ g).unit_comm i
  mulIso_vcomp s _ _ h _ _ _ g g' := (x.mulIso s).hom.vcomp_comm g g' h
  mulIso_vunit s _ _ h p := (x.mulIso s).hom.vunit_comm p h
  oneIso_comp hE _ _ _ h h' _ _ g := ((x.oneIso hE).hom.app _ _ g).comp_comm h h'
  oneIso_unit hE i _ _ g := ((x.oneIso hE).hom.app _ _ g).unit_comm i
  oneIso_vcomp hE _ _ h _ _ _ g g' := (x.oneIso hE).hom.vcomp_comm g g' h
  oneIso_vunit hE _ _ h p := (x.oneIso hE).hom.vunit_comm p h
  mulIso_α a b c d _ _ h _ _ g := congrArg (fun f => PlanePoint.Hom.box f h g) (x.mulIso_α a b c d)
  mulIso_σ a b _ _ h _ _ g := congrArg (fun f => PlanePoint.Hom.box f h g) (x.mulIso_σ a b)
  mulIso_υ hE a _ _ h _ _ g := congrArg (fun f => PlanePoint.Hom.box f h g) (x.mulIso_υ hE a)

instance (L : GridData k n P Q) : (toFamily L).EssSurj where
  mem_essImage x := ⟨ofFamily x, ⟨eqToIso (by
    obtain ⟨o, m, e, hα, hσ, hυ⟩ := x
    rfl)⟩⟩

instance (L : GridData k n P Q) : (toFamily L).IsEquivalence where

end GridPoint

/-! ### Spines -/

variable (L : GridData k n (Fin (r + 1)) (Fin (s + 1))) (e : Fin N ≃ Fin n × Fin r × Fin s)

/-- The category of the cells of one colour at a unit box. -/
abbrev boxCode (p : Fin n × Fin r × Fin s) : PrCode k :=
  ((L.plane (singleColour p.1)).row p.2.2.castSucc p.2.2.succ Fin.castSucc_lt_succ.le).hom
    p.2.1.castSucc p.2.1.succ Fin.castSucc_lt_succ.le

/-- The cells of one colour at the unit boxes of a grid, numbered by `e`, as a finite family of
locally presentable categories. -/
abbrev gridFamily : PrOp2.{u} k :=
  ⟨N, fun c => (boxCode L (e c)).toPr⟩

/-- The *spine* of a point of a grid: its cells of one colour at the unit boxes. -/
@[simps]
def GridPoint.spine : GridPoint L ⥤ (gridFamily L e).total where
  obj x c := x.cell (singleColour (e c).1) (Fin.castSucc_lt_succ (i := (e c).2.1)).le
    (Fin.castSucc_lt_succ (i := (e c).2.2)).le
  map f c := GridPoint.Hom.box f (singleColour (e c).1) (Fin.castSucc_lt_succ (i := (e c).2.1)).le
    (Fin.castSucc_lt_succ (i := (e c).2.2)).le

/-- The cells of one colour at the unit boxes, as a function of one variable. -/
def GridPoint.curryFunctor : (∀ (t : Fin n) (q : Fin s) (p : Fin r), (boxCode L (t, p, q)).Obj) ⥤
    ∀ p : Fin n × Fin r × Fin s, (boxCode L p).Obj where
  obj X p := X p.1 p.2.2 p.2.1
  map f p := f p.1 p.2.2 p.2.1

instance : (GridPoint.curryFunctor L).IsEquivalence where
  faithful := ⟨fun h => funext fun t => funext fun q => funext fun p => congrFun h (t, p, q)⟩
  full := ⟨fun f => ⟨fun t q p => f (t, p, q), rfl⟩⟩
  essSurj := ⟨fun X => ⟨fun t q p => X (t, p, q), ⟨Iso.refl _⟩⟩⟩

/-- A point of a grid is determined by its spine, and all spines occur. -/
instance : (GridPoint.spine L e).IsEquivalence :=
  have : (ColourTensor.Family.atoms L.pointTensor).IsEquivalence := { }
  inferInstanceAs (GridPoint.toFamily L ⋙ ColourTensor.Family.atoms L.pointTensor ⋙
    Functor.pi (fun t => PlanePoint.spine (L.plane (singleColour t))) ⋙ GridPoint.curryFunctor L ⋙
      (Pi.equivalenceOfEquiv (fun p => (boxCode L p).Obj) e).inverse).IsEquivalence

/-- The points of a grid as a chart of the family of the cells at the unit boxes. -/
@[simps]
def gridChart : PrOp2.Chart k where
  carrier := GridPoint L
  family := gridFamily L e
  spine := GridPoint.spine L e

end BrTensModel

end BraidedDualizability
