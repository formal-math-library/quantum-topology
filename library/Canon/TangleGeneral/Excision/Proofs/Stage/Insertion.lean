import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.TangleGeneral.Excision.Proofs.Stage.Bar

/-!
# Insertion systems

An insertion system assigns to every marked simplex of a diagram a simplex at another index, its
insertion, with the same mark and satisfying a stronger condition, naturally in maps of indices
and in the order of the marks, and a natural map of indices carrying the insertion back to the
simplex.  It makes the nerve of the marked arrows over an index equivalent to that of the marked
points: inserting the cuts of a marked point is inverse to taking images up to homotopy.

The file adapts `CobordismLow.Structured.Proofs.Stage.Insertion` from diagrams with a monoidal
direction to diagrams in `N` directions alone.

## Main definitions

* `TangleGeneral.Local.InsertionSystem G V`: the data of insertion.
* `TangleGeneral.Local.allMarking`: the marking that always holds.
* `TangleGeneral.Local.InsertionSystem.pointInsert`: insertion as a functor from marked points.

## Main results

* `TangleGeneral.Local.InsertionSystem.isWeakEquivalence_toPoint`: the marked arrows map by a weak
  equivalence to the marked points.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace TangleGeneral.Local

variable {N : ℕ} {X : Diagram N} {P : Type}

/-- The marking that always holds. -/
def allMarking : StableMarking X P where
  Holds _ _ := True
  pull _ _ _ _ := trivial
  map _ _ _ _ _ := trivial

variable [PartialOrder P]

/-- Insertion of the marks: every simplex with a mark satisfying `V` has an insertion satisfying
`G` with the same mark, functorially, with a natural map of indices back to the simplex. -/
structure InsertionSystem (G : Marking X P) (V : StableMarking X P) where
  /-- The stronger condition implies the weaker one. -/
  holds : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L} {S : P},
    G.Holds σ S → V.Holds σ S
  /-- The index of the insertion. -/
  idx : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L} {S : P},
    V.Holds σ S → Index N
  /-- The insertion. -/
  fam : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L} {S : P}
    (h : V.Holds σ S), (X.obj (idx h)).obj L
  source : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L} {S : P}
    (h : V.Holds σ S), G.Holds (fam h) S
  /-- The map of indices back. -/
  delete : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L} {S : P}
    (h : V.Holds σ S), idx h ⟶ d
  map_delete : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L} {S : P}
    (h : V.Holds σ S), (X.map (delete h)).app L (fam h) = σ
  /-- The maps of insertions. -/
  hom : ∀ {d d' : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L} {σ' : (X.obj d').obj L}
    {S S' : P} (u : d ⟶ d') (_ : (X.map u).app L σ = σ') (h : V.Holds σ S)
    (h' : V.Holds σ' S') (_ : S ≤ S'), idx h ⟶ idx h'
  map_hom : ∀ {d d' : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L}
    {σ' : (X.obj d').obj L} {S S' : P} (u : d ⟶ d') (e : (X.map u).app L σ = σ')
    (h : V.Holds σ S) (h' : V.Holds σ' S') (hS : S ≤ S'),
    (X.map (hom u e h h' hS)).app L (fam h) = fam h'
  hom_delete : ∀ {d d' : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L}
    {σ' : (X.obj d').obj L} {S S' : P} (u : d ⟶ d') (e : (X.map u).app L σ = σ')
    (h : V.Holds σ S) (h' : V.Holds σ' S') (hS : S ≤ S'),
    hom u e h h' hS ≫ delete h' = delete h ≫ u
  hom_id : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L} {S : P}
    (e : (X.map (𝟙 d)).app L σ = σ) (h : V.Holds σ S), hom (𝟙 d) e h h le_rfl = 𝟙 _
  hom_comp : ∀ {d d' d'' : Index N} {L : SimplexCategoryᵒᵖ} {σ : (X.obj d).obj L}
    {σ' : (X.obj d').obj L} {σ'' : (X.obj d'').obj L} {S S' S'' : P} (u : d ⟶ d')
    (e : (X.map u).app L σ = σ') (v : d' ⟶ d'') (e' : (X.map v).app L σ' = σ'')
    (e'' : (X.map (u ≫ v)).app L σ = σ'') (h : V.Holds σ S) (h' : V.Holds σ' S')
    (h'' : V.Holds σ'' S'') (hS : S ≤ S') (hS' : S' ≤ S''),
    hom u e h h' hS ≫ hom v e' h' h'' hS' = hom (u ≫ v) e'' h h'' (hS.trans hS')

namespace InsertionSystem

variable {G : Marking X P} {V : StableMarking X P} (I : InsertionSystem G V)
  {L : SimplexCategoryᵒᵖ} {d d' d'' : Index N} {S S' S'' : P} {σ : (X.obj d).obj L}
  {σ' : (X.obj d').obj L} {σ'' : (X.obj d'').obj L}

/-- Maps of insertions compose along equal maps. -/
theorem hom_comp_eq (u : d ⟶ d') (e : (X.map u).app L σ = σ') (v : d' ⟶ d'')
    (e' : (X.map v).app L σ' = σ'') (w : d ⟶ d'') (hw : u ≫ v = w)
    (e'' : (X.map w).app L σ = σ'') (h : V.Holds σ S) (h' : V.Holds σ' S')
    (h'' : V.Holds σ'' S'') (hS : S ≤ S') (hS' : S' ≤ S'') :
    I.hom u e h h' hS ≫ I.hom v e' h' h'' hS' = I.hom w e'' h h'' (hS.trans hS') := by
  subst hw
  exact I.hom_comp u e v e' e'' h h' h'' hS hS'

/-- An insertion with a map out of the original index. -/
def arrow (h : V.Holds σ S) (w : d ⟶ d') : MarkedArrow G allMarking L d' where
  idx := I.idx h
  fam := I.fam h
  mark := S
  out := I.delete h ≫ w
  source := I.source h
  target := trivial

/-- A map of marked simplices gives one of the insertions. -/
def arrowMap {w : d ⟶ d''} {w' : d' ⟶ d''} (u : d ⟶ d') (e : (X.map u).app L σ = σ')
    (hw : u ≫ w' = w) (h : V.Holds σ S) (h' : V.Holds σ' S') (hS : S ≤ S') :
    I.arrow h w ⟶ I.arrow h' w' :=
  ⟨I.hom u e h h' hS, I.map_hom u e h h' hS,
    show I.hom u e h h' hS ≫ I.delete h' ≫ w' = I.delete h ≫ w by
      rw [← Category.assoc, I.hom_delete, Category.assoc, hw], hS⟩

/-- Insertion, as a functor of marked arrows. -/
def insertArrows : MarkedArrow G allMarking L d ⥤ MarkedArrow G allMarking L d where
  obj x := I.arrow (I.holds x.source) x.out
  map g := I.arrowMap g.1 g.2.1 g.2.2.1 _ _ g.2.2.2
  map_id x := Subtype.ext (I.hom_id (𝟙 x : x ⟶ x).2.1 (I.holds x.source))
  map_comp {x y z} g g' := Subtype.ext (I.hom_comp_eq g.1 g.2.1 g'.1 g'.2.1 (g ≫ g').1 rfl
    (g ≫ g').2.1 (I.holds x.source) (I.holds y.source) (I.holds z.source) g.2.2.2 g'.2.2.2).symm

omit I in
/-- Comparable marked points have one simplex. -/
theorem map_id_fam_of_hom {x y : MarkedPoint V L d} (g : x ⟶ y) :
    (X.map (𝟙 d)).app L x.fam = y.fam := by
  rw [X.map_id]
  exact (leOfHom g).1

/-- Insertion of marked points. -/
def pointInsert : MarkedPoint V L d ⥤ MarkedArrow G allMarking L d where
  obj y := I.arrow y.holds (𝟙 d)
  map g := I.arrowMap (𝟙 d) (map_id_fam_of_hom g) (Category.id_comp _) _ _ (leOfHom g).2
  map_id y := Subtype.ext (I.hom_id (map_id_fam_of_hom (𝟙 y)) y.holds)
  map_comp {x y z} g g' := Subtype.ext (I.hom_comp_eq (𝟙 d) (map_id_fam_of_hom g) (𝟙 d)
    (map_id_fam_of_hom g') (𝟙 d) (Category.id_comp _) (map_id_fam_of_hom (g ≫ g')) x.holds
    y.holds z.holds (leOfHom g).2 (leOfHom g').2).symm

/-- Deleting the inserted marks is natural. -/
def insertArrowsToId : I.insertArrows (L := L) (d := d) ⟶ 𝟭 _ where
  app x := ⟨I.delete (I.holds x.source), I.map_delete (I.holds x.source), rfl, le_rfl⟩
  naturality _ _ g := Subtype.ext (I.hom_delete g.1 g.2.1 _ _ g.2.2.2)

/-- Inserting in a simplex and inserting in its image are compared. -/
def insertArrowsToPointInsert :
    I.insertArrows (L := L) (d := d) ⟶ arrowToPoint I.holds ⋙ I.pointInsert where
  app x := I.arrowMap x.out rfl (Category.comp_id _) (I.holds x.source)
    (V.map x.out (I.holds x.source)) le_rfl
  naturality x y g := Subtype.ext ((I.hom_comp_eq g.1 g.2.1 y.out rfl x.out g.2.2.1
    (MarkedArrow.image_eq g) (I.holds x.source) (I.holds y.source)
    (V.map y.out (I.holds y.source)) g.2.2.2 le_rfl).trans
    (I.hom_comp_eq x.out rfl (𝟙 d) (map_id_fam_of_hom ((arrowToPoint I.holds).map g)) x.out
      (Category.comp_id _) (MarkedArrow.image_eq g) (I.holds x.source)
      (V.map x.out (I.holds x.source)) (V.map y.out (I.holds y.source)) le_rfl g.2.2.2).symm)

/-- Taking images after inserting gives back a marked point. -/
theorem pointInsert_toPoint : I.pointInsert (L := L) (d := d) ⋙ arrowToPoint I.holds = 𝟭 _ :=
  MarkedPoint.functor_ext
    (fun y ↦ show (X.map (I.delete y.holds ≫ 𝟙 d)).app L (I.fam y.holds) = y.fam by
      rw [Category.comp_id]
      exact I.map_delete y.holds)
    fun _ ↦ rfl

/-- Over every index the marked arrows and the marked points have equivalent nerves. -/
theorem isWeakEquivalence_toPoint (L : SimplexCategoryᵒᵖ) (d : Index N) :
    IsWeakEquivalence (nerveMap (arrowToPoint (R := allMarking) (L := L) (d := d) I.holds)) :=
  isWeakEquivalence_of_homotopyInverse _ (nerveMap I.pointInsert)
    (by
      rw [← nerveMap_comp, ← nerveMap_id]
      exact (homotopyClass_nerveMap_eq I.insertArrowsToPointInsert).symm.trans
        (homotopyClass_nerveMap_eq I.insertArrowsToId))
    (by rw [← nerveMap_comp, ← nerveMap_id, I.pointInsert_toPoint])

end InsertionSystem

end TangleGeneral.Local
