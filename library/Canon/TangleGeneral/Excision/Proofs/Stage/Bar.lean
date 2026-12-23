import Canon.TangleGeneral.Local.Proofs.Diagonal


/-!
# Bar diagrams of marked simplices

Let `X` be a diagram of spaces and let some of its simplices be marked by elements of an ordered
set.  For a fixed dimension, the marked simplices with a map out of their index form a category
over every index; its nerves form a simplicial diagram, which maps to that of the nerves of the
marked simplices over the index.

The file adapts `CobordismLow.Structured.Proofs.Stage.Bar` from diagrams with a monoidal direction
to diagrams in `N` directions alone.

## Main definitions

* `TangleGeneral.Local.Index N`: the multi-indices in `N` directions.
* `TangleGeneral.Local.Marking`, `StableMarking`: conditions on marked simplices.
* `TangleGeneral.Local.MarkedArrow`: the category of marked simplices over an index.
* `TangleGeneral.Local.barDiagram`: the simplicial diagram of its nerves.
* `TangleGeneral.Local.MarkedPoint`, `pointDiagram`: the marked simplices at an index.
* `TangleGeneral.Local.barToPoints`: the map between the simplicial diagrams.
-/

open CategoryTheory Simplicial Opposite

namespace TangleGeneral.Local

/-- The multi-indices of diagrams in `N` simplicial directions. -/
abbrev Index (N : ℕ) : Type := (Fin N → SimplexCategory)ᵒᵖ

/-- A condition on a simplex of a diagram and a mark, kept by faces and degeneracies. -/
structure Marking {N : ℕ} (X : Diagram N) (P : Type) where
  /-- The condition. -/
  Holds : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ}, (X.obj d).obj L → P → Prop
  pull : ∀ {d : Index N} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') {y : (X.obj d).obj L} {S : P},
    Holds y S → Holds ((X.obj d).map f y) S

/-- A marking kept also by the maps of the diagram. -/
structure StableMarking {N : ℕ} (X : Diagram N) (P : Type) extends Marking X P where
  map : ∀ {d d' : Index N} (u : d ⟶ d') {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
    Holds y S → Holds ((X.map u).app L y) S

variable {N : ℕ} {X : Diagram N} {P : Type} [PartialOrder P]

/-- A marked simplex at any index with a map out of it, whose image satisfies a condition. -/
structure MarkedArrow (G : Marking X P) (R : StableMarking X P) (L : SimplexCategoryᵒᵖ)
    (d : Index N) where
  /-- The index of the simplex. -/
  idx : (Index N)
  /-- The simplex. -/
  fam : (X.obj idx).obj L
  /-- The mark. -/
  mark : P
  /-- The map out of the index. -/
  out : idx ⟶ d
  source : G.Holds fam mark
  target : R.Holds ((X.map out).app L fam) mark

variable {G : Marking X P} {R R' V : StableMarking X P} {L L' L'' : SimplexCategoryᵒᵖ}
  {d d' d'' : Index N}

namespace MarkedArrow

/-- The image of the simplex at the given index. -/
def image (x : MarkedArrow G R L d) : (X.obj d).obj L :=
  (X.map x.out).app L x.fam

/-- Morphisms carry the simplex to the simplex over the given index, increasing the mark. -/
instance : Category (MarkedArrow G R L d) where
  Hom x y := {g : x.idx ⟶ y.idx //
    (X.map g).app L x.fam = y.fam ∧ g ≫ y.out = x.out ∧ x.mark ≤ y.mark}
  id x := ⟨𝟙 _, by rw [X.map_id]; rfl, Category.id_comp _, le_rfl⟩
  comp {x y z} g h := ⟨g.1 ≫ h.1, by
    rw [X.map_comp]
    exact (congrArg ((X.map h.1).app L) g.2.1).trans h.2.1,
    by rw [Category.assoc, h.2.2.1, g.2.2.1], g.2.2.2.trans h.2.2.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The image does not change along morphisms. -/
theorem image_eq {x y : MarkedArrow G R L d} (g : x ⟶ y) : x.image = y.image := by
  change (X.map x.out).app L x.fam = (X.map y.out).app L y.fam
  rw [← g.2.2.1, X.map_comp]
  exact congrArg ((X.map y.out).app L) g.2.1

/-- Morphisms between equal objects with equal underlying maps are equal. -/
theorem hom_heq {x x' y y' : MarkedArrow G R L d} (hx : x = x') (hy : y = y') {g : x ⟶ y}
    {g' : x' ⟶ y'} (h : HEq g.1 g'.1) : HEq g g' := by
  subst hx hy
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

/-- Functors into marked arrows are equal when their objects and underlying maps agree. -/
theorem functor_ext {C : Type} [SmallCategory C] {F F' : C ⥤ MarkedArrow G R L d}
    (h : ∀ x, F.obj x = F'.obj x)
    (h' : ∀ {x y} (g : x ⟶ y), HEq (F.map g).1 (F'.map g).1) : F = F' :=
  CategoryTheory.Functor.hext h fun x y g ↦ hom_heq (h x) (h y) (h' g)

/-- Composing the map out of the index. -/
def postcomp (u : d ⟶ d') : MarkedArrow G R L d ⥤ MarkedArrow G R L d' where
  obj x :=
    { idx := x.idx
      fam := x.fam
      mark := x.mark
      out := x.out ≫ u
      source := x.source
      target := by
        rw [X.map_comp]
        exact R.map u x.target }
  map g := ⟨g.1, g.2.1, by rw [← Category.assoc, g.2.2.1], g.2.2.2⟩

/-- Taking faces and degeneracies. -/
def pull (f : L ⟶ L') : MarkedArrow G R L d ⥤ MarkedArrow G R L' d where
  obj x :=
    { idx := x.idx
      fam := (X.obj x.idx).map f x.fam
      mark := x.mark
      out := x.out
      source := G.pull f x.source
      target := by
        rw [NatTrans.naturality_apply]
        exact R.pull f x.target }
  map {x y} g := ⟨g.1, (NatTrans.naturality_apply (X.map g.1) f x.fam).trans
    (congrArg ((X.obj y.idx).map f) g.2.1), g.2.2.1, g.2.2.2⟩

/-- Composing with an identity changes nothing. -/
theorem postcomp_id : postcomp (G := G) (R := R) (L := L) (𝟙 d) = 𝟭 _ :=
  functor_ext (fun x ↦ by simp [postcomp]) fun _ ↦ HEq.rfl

/-- Composing with a composite is composing twice. -/
theorem postcomp_comp (u : d ⟶ d') (v : d' ⟶ d'') :
    postcomp (G := G) (R := R) (L := L) (u ≫ v) = postcomp u ⋙ postcomp v :=
  functor_ext (fun x ↦ by simp [postcomp]) fun _ ↦ HEq.rfl

/-- An identity face changes nothing. -/
theorem pull_id : pull (G := G) (R := R) (d := d) (𝟙 L) = 𝟭 _ :=
  functor_ext (fun x ↦ by simp [pull]) fun _ ↦ HEq.rfl

/-- A composite face is taken in two steps. -/
theorem pull_comp (f : L ⟶ L') (g : L' ⟶ L'') :
    pull (G := G) (R := R) (d := d) (f ≫ g) = pull f ⋙ pull g :=
  functor_ext (fun x ↦ by simp [pull]) fun _ ↦ HEq.rfl

/-- A stronger condition on images gives fewer marked arrows. -/
def incl (hR : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
    R.Holds y S → R'.Holds y S) : MarkedArrow G R L d ⥤ MarkedArrow G R' L d where
  obj x := { x with target := hR x.target }
  map g := ⟨g.1, g.2⟩

end MarkedArrow

/-- The nerves of the marked arrows of one dimension, as a diagram. -/
def barLevel (G : Marking X P) (R : StableMarking X P) (L : SimplexCategoryᵒᵖ) : Diagram N where
  obj d := nerve (MarkedArrow G R L d)
  map u := nerveMap (MarkedArrow.postcomp u)
  map_id _ := congrArg nerveMap MarkedArrow.postcomp_id
  map_comp u v := congrArg nerveMap (MarkedArrow.postcomp_comp u v)

/-- The simplicial diagram of nerves of marked arrows. -/
def barDiagram (G : Marking X P) (R : StableMarking X P) : SimplexCategoryᵒᵖ ⥤ (Diagram N) where
  obj L := barLevel G R L
  map f :=
    { app := fun _ ↦ nerveMap (MarkedArrow.pull f)
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := NatTrans.ext (funext fun _ ↦ congrArg nerveMap MarkedArrow.pull_id)
  map_comp f g := NatTrans.ext (funext fun _ ↦ congrArg nerveMap (MarkedArrow.pull_comp f g))

/-- The map of bar diagrams for a stronger condition on images. -/
def barIncl (hR : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
    R.Holds y S → R'.Holds y S) : barDiagram G R ⟶ barDiagram G R' where
  app L :=
    { app := fun _ ↦ nerveMap (MarkedArrow.incl hR)
      naturality := fun _ _ _ ↦ rfl }

/-- A marked simplex at an index. -/
@[ext]
structure MarkedPoint (V : StableMarking X P) (L : SimplexCategoryᵒᵖ) (d : Index N) where
  /-- The simplex. -/
  fam : (X.obj d).obj L
  /-- The mark. -/
  mark : P
  holds : V.Holds fam mark

namespace MarkedPoint

/-- The marks of one simplex are compared. -/
instance : PartialOrder (MarkedPoint V L d) where
  le x y := x.fam = y.fam ∧ x.mark ≤ y.mark
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := MarkedPoint.ext h.1 (le_antisymm h.2 h'.2)

/-- The maps of indices carry marked points to marked points. -/
def map (u : d ⟶ d') : MarkedPoint V L d →o MarkedPoint V L d' where
  toFun x := ⟨(X.map u).app L x.fam, x.mark, V.map u x.holds⟩
  monotone' _ _ h := ⟨congrArg ((X.map u).app L) h.1, h.2⟩

/-- Faces and degeneracies of marked points are marked points. -/
def pull (f : L ⟶ L') : MarkedPoint V L d →o MarkedPoint V L' d where
  toFun x := ⟨(X.obj d).map f x.fam, x.mark, V.pull f x.holds⟩
  monotone' _ _ h := ⟨congrArg ((X.obj d).map f) h.1, h.2⟩

/-- The functor of a map of marked points. -/
abbrev mapFunctor (u : d ⟶ d') : MarkedPoint V L d ⥤ MarkedPoint V L d' :=
  (map u).monotone.functor

/-- The functor of a face or degeneracy of marked points. -/
abbrev pullFunctor (f : L ⟶ L') : MarkedPoint V L d ⥤ MarkedPoint V L' d :=
  (pull f).monotone.functor

/-- Functors into marked points are equal when their objects agree. -/
theorem functor_ext {C : Type} [SmallCategory C] {F F' : C ⥤ MarkedPoint V L d}
    (h : ∀ x, (F.obj x).fam = (F'.obj x).fam) (h' : ∀ x, (F.obj x).mark = (F'.obj x).mark) :
    F = F' :=
  CategoryTheory.Functor.ext (fun x ↦ MarkedPoint.ext (h x) (h' x))
    fun _ _ _ ↦ Subsingleton.elim _ _

/-- The identity of indices keeps marked points. -/
theorem map_id : mapFunctor (V := V) (L := L) (𝟙 d) = 𝟭 _ :=
  functor_ext (fun x ↦ by simp [map]) fun _ ↦ rfl

/-- A composite of indices acts by composition. -/
theorem map_comp (u : d ⟶ d') (v : d' ⟶ d'') :
    mapFunctor (V := V) (L := L) (u ≫ v) = mapFunctor u ⋙ mapFunctor v :=
  functor_ext
    (fun x ↦ show (X.map (u ≫ v)).app L x.fam = (X.map v).app L ((X.map u).app L x.fam) by
      rw [X.map_comp]
      rfl)
    fun _ ↦ rfl

/-- Faces commute with maps of indices. -/
theorem map_pull (u : d ⟶ d') (f : L ⟶ L') :
    mapFunctor (V := V) u ⋙ pullFunctor f = pullFunctor f ⋙ mapFunctor u :=
  functor_ext
    (fun x ↦ show (X.obj d').map f ((X.map u).app L x.fam) =
        (X.map u).app L' ((X.obj d).map f x.fam) from
      (NatTrans.naturality_apply (X.map u) f x.fam).symm)
    fun _ ↦ rfl

/-- An identity face keeps marked points. -/
theorem pull_id : pullFunctor (V := V) (d := d) (𝟙 L) = 𝟭 _ :=
  functor_ext (fun x ↦ by simp [pull]) fun _ ↦ rfl

/-- A composite face is taken in two steps. -/
theorem pull_comp (f : L ⟶ L') (g : L' ⟶ L'') :
    pullFunctor (V := V) (d := d) (f ≫ g) = pullFunctor f ⋙ pullFunctor g :=
  functor_ext
    (fun x ↦ show (X.obj d).map (f ≫ g) x.fam = (X.obj d).map g ((X.obj d).map f x.fam) from
      (X.obj d).map_comp_apply f g x.fam)
    fun _ ↦ rfl

end MarkedPoint

/-- The nerves of the marked points of one dimension, as a diagram. -/
def pointLevel (V : StableMarking X P) (L : SimplexCategoryᵒᵖ) : Diagram N where
  obj d := nerve (MarkedPoint V L d)
  map u := nerveMap (MarkedPoint.mapFunctor u)
  map_id _ := congrArg nerveMap MarkedPoint.map_id
  map_comp u v := congrArg nerveMap (MarkedPoint.map_comp u v)

/-- The simplicial diagram of nerves of marked points. -/
def pointDiagram (V : StableMarking X P) : SimplexCategoryᵒᵖ ⥤ (Diagram N) where
  obj L := pointLevel V L
  map f :=
    { app := fun _ ↦ nerveMap (MarkedPoint.pullFunctor f)
      naturality := fun _ _ u ↦ congrArg nerveMap (MarkedPoint.map_pull u f) }
  map_id _ := NatTrans.ext (funext fun _ ↦ congrArg nerveMap MarkedPoint.pull_id)
  map_comp f g := NatTrans.ext (funext fun _ ↦ congrArg nerveMap (MarkedPoint.pull_comp f g))

variable (hGV : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
  G.Holds y S → V.Holds y S)

/-- A marked arrow gives its image with its mark. -/
def arrowToPoint : MarkedArrow G R L d ⥤ MarkedPoint V L d where
  obj x := ⟨x.image, x.mark, V.map x.out (hGV x.source)⟩
  map g := homOfLE ⟨MarkedArrow.image_eq g, g.2.2.2⟩

/-- The map from the bar diagrams to the diagrams of marked points. -/
def barToPoints : barDiagram G R ⟶ pointDiagram V where
  app L :=
    { app := fun _ ↦ nerveMap (arrowToPoint hGV)
      naturality := fun _ _ u ↦ congrArg nerveMap
        (show MarkedArrow.postcomp u ⋙ arrowToPoint hGV =
          arrowToPoint hGV ⋙ MarkedPoint.mapFunctor u from
          MarkedPoint.functor_ext (fun x ↦ show (X.map (x.out ≫ u)).app L x.fam =
              (X.map u).app L ((X.map x.out).app L x.fam) by
            rw [X.map_comp]
            rfl)
            fun _ ↦ rfl) }
  naturality L L' f := NatTrans.ext (funext fun d ↦ congrArg nerveMap
    (show MarkedArrow.pull f ⋙ arrowToPoint hGV =
      arrowToPoint hGV ⋙ MarkedPoint.pullFunctor f from
      MarkedPoint.functor_ext (fun x ↦ show (X.map x.out).app L' ((X.obj x.idx).map f x.fam) =
          (X.obj d).map f ((X.map x.out).app L x.fam) from
        NatTrans.naturality_apply (X.map x.out) f x.fam)
        fun _ ↦ rfl))

end TangleGeneral.Local
