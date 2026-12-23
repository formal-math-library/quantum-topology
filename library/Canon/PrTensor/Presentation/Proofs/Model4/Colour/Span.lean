import Canon.PrTensor.Presentation.Proofs.Model.CollageSpan
import Canon.PrTensor.Presentation.Proofs.Model4.Core.Plane

/-!
# Spans of planes at colours

For a family of planes and a colour, a span is a Morita plane that receives, box by box, the
tuples of boxes as pure cells, such that every row and every column becomes a span of collages
with these pure cells, and such that interchange and the comparisons of units of the plane are
the componentwise ones on pure cells.

## Main definitions

* `BraidedDualizability.BrTensModel.BoxTuple`: tuples of boxes at the points of a colour.
* `BraidedDualizability.BrTensModel.SpanStructure`: the structure making given pure cells a span.
* `BraidedDualizability.BrTensModel.PlaneSpan`: spans of planes, with their rows and columns.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ}

/-- A structure of span on a collage with given pure cells: composites and units of pure cells
are pure, coherently. -/
structure SpanStructure {P : Type} [Preorder P] (B : Fin m → Collage k P) (S : Fin m → Bool)
    (C : Collage k P) (pure : ∀ (i j : P) (h : i ≤ j), TupleCell B S i j h ⥤ C.Cell i j h) where
  /-- Composites of pure cells are pure. -/
  μ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : TupleCell B S i j h)
    (y : TupleCell B S j l h'), C.mul h h' ((pure i j h).obj x) ((pure j l h').obj y) ≅
      (pure i l (h.trans h')).obj (TupleCell.mul h h' x y)
  /-- The comparison of composites is natural. -/
  μ_naturality : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) {x x' : TupleCell B S i j h}
    (f : x ⟶ x') {y y' : TupleCell B S j l h'} (g : y ⟶ y'),
    C.mulHom h h' ((pure i j h).map f) ((pure j l h').map g) ≫ (μ h h' x' y').hom =
      (μ h h' x y).hom ≫ (pure i l (h.trans h')).map (TupleCell.mulHom h h' f g)
  /-- Units are pure. -/
  ε : ∀ i, C.unit i ≅ (pure i i le_rfl).obj (TupleCell.unit B S i)
  /-- The comparison of composites is associative. -/
  μ_assoc : ∀ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (x : TupleCell B S i j h)
    (y : TupleCell B S j l h') (z : TupleCell B S l p h''),
    C.mulHom (h.trans h') h'' (μ h h' x y).hom (𝟙 ((pure l p h'').obj z)) ≫
        (μ (h.trans h') h'' (TupleCell.mul h h' x y) z).hom ≫
          (pure i p ((h.trans h').trans h'')).map (TupleCell.assoc h h' h'' x y z).hom =
      (C.assoc h h' h'' _ _ _).hom ≫
        C.mulHom h (h'.trans h'') (𝟙 ((pure i j h).obj x)) (μ h' h'' y z).hom ≫
          (μ h (h'.trans h'') x (TupleCell.mul h' h'' y z)).hom
  /-- The comparison of composites is unital on the left. -/
  μ_lu : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B S i j h),
    C.mulHom le_rfl h (ε i).hom (𝟙 ((pure i j h).obj x)) ≫
        (μ le_rfl h (TupleCell.unit B S i) x).hom ≫ (pure i j h).map (TupleCell.lu h x).hom =
      (C.lu h ((pure i j h).obj x)).hom
  /-- The comparison of composites is unital on the right. -/
  μ_ru : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B S i j h),
    C.mulHom h le_rfl (𝟙 ((pure i j h).obj x)) (ε j).hom ≫
        (μ h le_rfl x (TupleCell.unit B S j)).hom ≫ (pure i j h).map (TupleCell.ru h x).hom =
      (C.ru h ((pure i j h).obj x)).hom

namespace SpanStructure

variable {P : Type} [Preorder P] {B : Fin m → Collage k P} {S : Fin m → Bool} {C : Collage k P}
  {pure : ∀ (i j : P) (h : i ≤ j), TupleCell B S i j h ⥤ C.Cell i j h}
  (σ : SpanStructure B S C pure)

/-- A structure of span on a Morita collage whose pure cells are bases is a span. -/
abbrev toSpan (hC : C.IsMoritaDiagram) (hb : ∀ i j h, IsBase k (pure i j h))
    (hs : ∀ i j h, IsSpanningBase k (pure i j h)) : CollageSpan B S where
  collage := C
  isMoritaDiagram := hC
  pure := pure
  μ := σ.μ
  μ_naturality := σ.μ_naturality
  ε := σ.ε
  μ_assoc := σ.μ_assoc
  μ_lu := σ.μ_lu
  μ_ru := σ.μ_ru
  isTransformationBase := hb
  isSpanningBase := hs

/-- The structure of a span of collages. -/
def ofSpan (X : CollageSpan B S) : SpanStructure B S X.collage X.pure where
  μ := X.μ
  μ_naturality := X.μ_naturality
  ε := X.ε
  μ_assoc := X.μ_assoc
  μ_lu := X.μ_lu
  μ_ru := X.μ_ru

end SpanStructure

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- The tuples of cells of planes at the points of a colour, over one box. -/
abbrev BoxTuple (B : Fin m → Plane k P Q) (S : Fin m → Bool) (i j : P) (h : i ≤ j) (p q : Q)
    (g : p ≤ q) : Type (u + 1) :=
  TupleCell (fun a ↦ (B a).row p q g) S i j h

namespace BoxTuple

variable {B : Fin m → Plane k P Q} {S : Fin m → Bool} {i j l : P} {p q r : Q}

/-- Composition along `P` of tuples of boxes. -/
abbrev hmul {g : p ≤ q} (h : i ≤ j) (h' : j ≤ l) (x : BoxTuple B S i j h p q g)
    (y : BoxTuple B S j l h' p q g) : BoxTuple B S i l (h.trans h') p q g :=
  TupleCell.mul h h' x y

/-- Composition along `Q` of tuples of boxes. -/
abbrev vmul {h : i ≤ j} (g : p ≤ q) (g' : q ≤ r) (x : BoxTuple B S i j h p q g)
    (y : BoxTuple B S i j h q r g') : BoxTuple B S i j h p r (g.trans g') :=
  TupleCell.mul (B := fun a ↦ (B a).col i j h) g g' x y

variable (B S)

/-- The tuple of units along `P`. -/
abbrev hunit (i : P) (g : p ≤ q) : BoxTuple B S i i le_rfl p q g :=
  TupleCell.unit (fun a ↦ (B a).row p q g) S i

/-- The tuple of units along `Q`. -/
abbrev vunit (h : i ≤ j) (p : Q) : BoxTuple B S i j h p p le_rfl :=
  TupleCell.unit (fun a ↦ (B a).col i j h) S p

variable {B S}

/-- The componentwise interchange. -/
def interchange (g : p ≤ q) (g' : q ≤ r) (h : i ≤ j) (h' : j ≤ l)
    (x : BoxTuple B S i j h p q g) (y : BoxTuple B S i j h q r g')
    (x' : BoxTuple B S j l h' p q g) (y' : BoxTuple B S j l h' q r g') :
    hmul h h' (vmul g g' x y) (vmul g g' x' y') ≅
      vmul g g' (hmul h h' x x') (hmul h h' y y') :=
  Pi.isoMk fun s ↦ ((B s.1).vprod g g').interchange h h' (x s) (y s) (x' s) (y' s)

variable (B S)

/-- The componentwise comparison of a unit along `P` with composition along `Q`. -/
def unitIso (i : P) (g : p ≤ q) (g' : q ≤ r) :
    hunit B S i (g.trans g') ≅ vmul g g' (hunit B S i g) (hunit B S i g') :=
  Pi.isoMk fun s ↦ ((B s.1).vprod g g').unitIso i

/-- The componentwise comparison of a unit along `Q` with composition along `P`. -/
def pointComp (p : Q) (h : i ≤ j) (h' : j ≤ l) :
    hmul h h' (vunit B S h p) (vunit B S h' p) ≅ vunit B S (h.trans h') p :=
  Pi.isoMk fun s ↦ ((B s.1).vpoint p).compIso h h'

/-- The componentwise comparison of the two units. -/
def pointUnit (i : P) (p : Q) :
    hunit B S i (le_refl p) ≅ vunit B S (le_refl i) p :=
  Pi.isoMk fun s ↦ ((B s.1).vpoint p).unitIso i

end BoxTuple

namespace PlaneSpan

variable {B : Fin m → Plane k P Q} {S : Fin m → Bool} (plane : Plane k P Q)
  (pure : ∀ (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q),
    BoxTuple B S i j h p q g ⥤ plane.Cell i j h p q g)
  (rowStr : ∀ p q g, SpanStructure (fun a ↦ (B a).row p q g) S (plane.row p q g)
    (fun i j h ↦ pure i j h p q g))
  (colStr : ∀ i j h, SpanStructure (fun a ↦ (B a).col i j h) S (plane.col i j h)
    (fun p q g ↦ pure i j h p q g))

/-! The laws of a span, each a named proposition. -/

/-- The law of pure cells that says interchange is componentwise. -/
def IsInterchangePure : Prop :=
  ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (x : BoxTuple B S i j h p q g) (y : BoxTuple B S i j h q r g')
    (x' : BoxTuple B S j l h' p q g) (y' : BoxTuple B S j l h' q r g'),
    ((plane.vprod g g').interchange h h' ((pure i j h p q g).obj x) ((pure i j h q r g').obj y)
          ((pure j l h' p q g).obj x') ((pure j l h' q r g').obj y')).hom ≫
        (plane.vprod g g').map (h.trans h') ((rowStr p q g).μ h h' x x').hom
            ((rowStr q r g').μ h h' y y').hom ≫
          ((colStr i l (h.trans h')).μ g g' (BoxTuple.hmul h h' x x')
            (BoxTuple.hmul h h' y y')).hom =
      (plane.row p r (g.trans g')).mulHom h h' ((colStr i j h).μ g g' x y).hom
          ((colStr j l h').μ g g' x' y').hom ≫
        ((rowStr p r (g.trans g')).μ h h' (BoxTuple.vmul g g' x y)
          (BoxTuple.vmul g g' x' y')).hom ≫
          (pure i l (h.trans h') p r (g.trans g')).map
            (BoxTuple.interchange g g' h h' x y x' y').hom

/-- The law of pure cells that says units along `P` compose componentwise along `Q`. -/
def IsUnitIsoPure : Prop :=
  ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (i : P),
    ((plane.vprod g g').unitIso i).hom ≫
        (plane.vprod g g').map le_rfl ((rowStr p q g).ε i).hom ((rowStr q r g').ε i).hom ≫
          ((colStr i i le_rfl).μ g g' (BoxTuple.hunit B S i g) (BoxTuple.hunit B S i g')).hom =
      ((rowStr p r (g.trans g')).ε i).hom ≫
        (pure i i le_rfl p r (g.trans g')).map (BoxTuple.unitIso B S i g g').hom

/-- The law of pure cells that says units along `Q` compose componentwise along `P`. -/
def IsCompIsoPure : Prop :=
  ∀ (p : Q) {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    ((plane.vpoint p).compIso h h').hom ≫ ((colStr i l (h.trans h')).ε p).hom =
      (plane.row p p le_rfl).mulHom h h' ((colStr i j h).ε p).hom ((colStr j l h').ε p).hom ≫
        ((rowStr p p le_rfl).μ h h' (BoxTuple.vunit B S h p) (BoxTuple.vunit B S h' p)).hom ≫
          (pure i l (h.trans h') p p le_rfl).map (BoxTuple.pointComp B S p h h').hom

/-- The law of pure cells that says the two units agree componentwise. -/
def IsPointUnitPure : Prop :=
  ∀ (p : Q) (i : P),
    ((plane.vpoint p).unitIso i).hom ≫ ((colStr i i le_rfl).ε p).hom =
      ((rowStr p p le_rfl).ε i).hom ≫
        (pure i i le_rfl p p le_rfl).map (BoxTuple.pointUnit B S i p).hom

end PlaneSpan

set_option genSizeOf false in
set_option genInjectivity false in
/-- A span of planes at a colour: a Morita plane with pure cells for the tuples of boxes, under
which every row and every column is a span and the exchanges are componentwise. -/
structure PlaneSpan (B : Fin m → Plane k P Q) (S : Fin m → Bool) where
  /-- The plane. -/
  plane : Plane k P Q
  /-- It is a diagram of the Morita 4-category. -/
  isMorita : plane.IsMorita
  /-- The pure cell of a tuple. -/
  pure : ∀ (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q),
    BoxTuple B S i j h p q g ⥤ plane.Cell i j h p q g
  /-- Transformations are determined and prescribed on pure cells. -/
  isBase : ∀ i j h p q g, IsBase k (pure i j h p q g)
  /-- Pure cells span. -/
  isSpanning : ∀ i j h p q g, IsSpanningBase k (pure i j h p q g)
  /-- Every row is a span. -/
  rowStr : ∀ p q g, SpanStructure (fun a ↦ (B a).row p q g) S (plane.row p q g)
    (fun i j h ↦ pure i j h p q g)
  /-- Every column is a span. -/
  colStr : ∀ i j h, SpanStructure (fun a ↦ (B a).col i j h) S (plane.col i j h)
    (fun p q g ↦ pure i j h p q g)
  /-- Interchange is componentwise on pure cells. -/
  interchange_pure : PlaneSpan.IsInterchangePure plane pure rowStr colStr
  /-- Units along `P` compose componentwise along `Q`. -/
  unitIso_pure : PlaneSpan.IsUnitIsoPure plane pure rowStr colStr
  /-- Units along `Q` compose componentwise along `P`. -/
  compIso_pure : PlaneSpan.IsCompIsoPure plane pure rowStr colStr
  /-- The two units agree componentwise. -/
  pointUnit_pure : PlaneSpan.IsPointUnitPure plane pure rowStr colStr

namespace PlaneSpan

variable {B : Fin m → Plane k P Q} {S : Fin m → Bool} (X : PlaneSpan B S)

/-- The span of a row. -/
abbrev rowSpan (p q : Q) (g : p ≤ q) : CollageSpan (fun a ↦ (B a).row p q g) S :=
  (X.rowStr p q g).toSpan (X.isMorita.row p q g) (fun i j h ↦ X.isBase i j h p q g)
    fun i j h ↦ X.isSpanning i j h p q g

/-- The span of a column. -/
abbrev colSpan (i j : P) (h : i ≤ j) : CollageSpan (fun a ↦ (B a).col i j h) S :=
  (X.colStr i j h).toSpan (X.isMorita.col i j h) (fun p q g ↦ X.isBase i j h p q g)
    fun p q g ↦ X.isSpanning i j h p q g

/-- A span is complete when the pure cells of every box are multilinear and a base for
multilinear functors. -/
structure IsComplete : Prop where
  /-- The spans of the rows are complete. -/
  row : ∀ p q g, (X.rowSpan p q g).IsComplete
  /-- The spans of the columns are complete. -/
  col : ∀ i j h, (X.colSpan i j h).IsComplete

end PlaneSpan

end BraidedDualizability.BrTensModel

end
