/-
Chains of pointed objects and their markings by pointings.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Pointing

/-!
# Markings of chains of pointed objects

A chain in the homotopy bicategory of a marked space has objects with points, a 1-morphism for
each pair of indices in order and comparisons of identities and composites. A marking gives each
1-morphism a pointing, the identity pointing on identities and composites to composites. Chains
with maps of marked spaces and monotone maps form a category, and markings are a functor on it.

## Main definitions

* `BraidedDualizability.FFT.PointedChain`: chains of pointed objects, a category.
* `BraidedDualizability.FFT.ChainData.Marking`, `PointedChain.marking`: markings and their
  functor.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FFT

section Identity

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} (h : IsMarked σ)

/-- The identity of a marked space. -/
noncomputable def markMapId : MarkMap h h where
  space := 𝟙 W
  marks := id
  markOf_mapPoint _ := rfl

variable {h} {a b c : MarkedBicat h}

/-- Under the identity a cell is its own image. -/
theorem mapCell_id_space (hW : IsPinned W) {n : ℕ} {x y : levelPoint W n}
    (hx : mapPoint (𝟙 W) x = x) (hy : mapPoint (𝟙 W) y = y) (α : hW.Cell x y) :
    hW.mapCell hW (𝟙 W) hx hy α = α := by
  apply HoPoint.arrow_injective
  rw [IsPinned.arrow_mapCell]
  exact HoPoint.map_id_arrow_eq _

/-- The comparison of composites of the identity is the identity. -/
theorem compCell_markMapId (p : MarkedArr h a b) (f : MarkedArr h b c) :
    (markMapId h).compCell p f = 𝟙 _ := by
  refine Eq.trans (congrArg₂ (· ≫ ·) (mapCell_id_space _ _ _ _)
    (congrArg₂ (bracket _ _) (mapCell_id_space _ _ _ _) (mapCell_id_space _ _ _ _))) ?_
  exact (Category.id_comp _).trans (bracket_filler p f)

/-- Under the identity a pointing is its own image. -/
theorem mapPointing_markMapId {p : MarkedArr h a b} {q : MarkedArr h a c} {f : MarkedArr h b c}
    (π : Pointing p q f) : mapPointing (markMapId h) π = π := by
  refine Eq.trans (congrArg₂ (· ≫ ·) (mapCell_id_space _ _ _ π) (compCell_markMapId p f)) ?_
  exact Category.comp_id _

/-- Under the identity a cell is its own image. -/
theorem cell_markMapId {f g : MarkedArr h a b} (α : f.point ⟶ g.point) :
    (markMapId h).cell α = α :=
  mapCell_id_space _ _ _ α

/-- The comparison of identities of the identity is the identity. -/
theorem idCell_markMapId (a : MarkedBicat h) : (markMapId h).idCell a = 𝟙 _ := by
  refine Eq.trans (congrArg₂ (· ≫ ·) (mapCell_id_space _ _ _ _)
    (?_ : _ = 𝟙 (⟨edgeOf W (basePoint a) 0 0⟩ : HoPoint (h.isPinned.segal 1))))
    (Category.id_comp _)
  exact (congrArg (h.isPinned.face _ _ _) (h.isPinned.cell_zero_eq _ (𝟙 _))).trans
    (h.isPinned.face_id _ _)

end Identity

/-- Two invertible comparisons related by a first factor, with cells after them. -/
theorem inv_comp_eq_inv_comp {C : Type*} [Category C] {x y z w : C} {c : x ⟶ z} {a : x ⟶ y}
    {b : y ⟶ z} {_ : IsIso b} {_ : IsIso c} (e : c = a ≫ b) {u : y ⟶ w} {v : x ⟶ w}
    (hv : a ≫ u = v) : inv b ≫ u = inv c ≫ v := by
  subst e hv
  have : IsIso a := IsIso.of_isIso_comp_right a b
  simp

section Comp

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {h' : IsMarked σ'} {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h'' : IsMarked σ''}
  (F : MarkMap h h') (G : MarkMap h' h'') {a b : MarkedBicat h}

/-- The image of a cell under a composite is the image of the image. -/
theorem cell_markMapComp {f g : MarkedArr h a b} (α : f.point ⟶ g.point) :
    (markMapComp F G).cell α = G.cell (F.cell α) :=
  (mapCell_mapCell _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- The comparison of identities of a composite is the composite of the comparisons. -/
theorem idCell_markMapComp (a : MarkedBicat h) :
    (markMapComp F G).idCell a = G.cell (F.idCell a) ≫ G.idCell (F.obj a) := by
  have hc : G.cell (F.idCell a) =
      h'.isPinned.mapCell h''.isPinned G.space rfl (IsPinned.mapPoint_edgeOf G.space _ 0 0)
          (F.sideCell (basePoint a) 0 0) ≫
        G.toArr (unitCell (mapPoint F.space (basePoint a)) 0
          (F.markAt_mapPoint (markAt_basePoint a))) :=
    h'.isPinned.mapCell_comp h''.isPinned G.space _ _
  refine Eq.symm ((congrArg (· ≫ _) hc).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (G.toArr_unitCell _)).trans (Eq.symm ?_))))
  exact congrArg₂ (· ≫ ·) (mapCell_mapCell _ _ _ _ _ _ _ _ _ _ _ _).symm rfl

/-- The comparisons of identities of a composite, with a cell after them. -/
theorem inv_idCell_markMapComp {f : MarkedArr h a a} (u : (idArr a).point ⟶ f.point) :
    inv (G.idCell (F.obj a)) ≫ G.cell (inv (F.idCell a) ≫ F.cell u) =
      inv ((markMapComp F G).idCell a) ≫ (markMapComp F G).cell u := by
  refine inv_comp_eq_inv_comp (idCell_markMapComp F G a) ?_
  exact ((G.cell_comp _ _).symm.trans (congrArg G.cell (IsIso.hom_inv_id_assoc _ _))).trans
    (cell_markMapComp F G u).symm

/-- The comparisons of composites of a composite, with a cell after them. -/
theorem inv_compCell_markMapComp {c : MarkedBicat h} {p : MarkedArr h a b}
    {f : MarkedArr h b c} {g : MarkedArr h a c} (u : (compArr p f).point ⟶ g.point) :
    inv (G.compCell (F.arr p) (F.arr f)) ≫ G.cell (inv (F.compCell p f) ≫ F.cell u) =
      inv ((markMapComp F G).compCell p f) ≫ (markMapComp F G).cell u := by
  refine inv_comp_eq_inv_comp (compCell_markMapComp F G p f) ?_
  exact ((G.cell_comp _ _).symm.trans (congrArg G.cell (IsIso.hom_inv_id_assoc _ _))).trans
    (cell_markMapComp F G u).symm

/-- The image of the pointing of an identity moved along a cell. -/
theorem mapPointing_moveTo_idPointing (p : MarkedArr h a b) {f : MarkedArr h b b}
    (u : (idArr b).point ⟶ f.point) :
    mapPointing F (moveTo (idPointing p) u) =
      moveTo (idPointing (F.arr p)) (inv (F.idCell b) ≫ F.cell u) := by
  rw [mapPointing_moveTo, mapPointing_idPointing, moveTo_moveTo]

/-- The image of a composite of pointings moved along a cell. -/
theorem mapPointing_moveTo_compPointing {c d : MarkedBicat h} {p : MarkedArr h a b}
    {q : MarkedArr h a c} {r : MarkedArr h a d} {f : MarkedArr h b c} {g : MarkedArr h c d}
    {k : MarkedArr h b d} (π : Pointing p q f) (π' : Pointing q r g)
    (u : (compArr f g).point ⟶ k.point) :
    mapPointing F (moveTo (compPointing π π') u) =
      moveTo (compPointing (mapPointing F π) (mapPointing F π'))
        (inv (F.compCell f g) ≫ F.cell u) := by
  rw [mapPointing_moveTo, ← mapPointing_compPointing, moveTo_moveTo, IsIso.hom_inv_id_assoc]

end Comp

/-- Edges between marks with the same underlying edge are equal. -/
theorem markedArr_ext {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}
    {f g : MarkedArr h a b} (e : f.edge = g.edge) : f = g := by
  cases f
  cases g
  cases e
  rfl

/-- A chain of pointed objects in the homotopy bicategory of a marked space. -/
structure ChainData {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} (h : IsMarked σ) (n : ℕ) where
  /-- The base object. -/
  base : MarkedBicat h
  /-- The objects. -/
  obj : Fin (n + 1) → MarkedBicat h
  /-- Their points. -/
  point : ∀ i, MarkedArr h base (obj i)
  /-- The 1-morphisms. -/
  arr : ∀ i j, i ≤ j → MarkedArr h (obj i) (obj j)
  /-- The comparisons of identities. -/
  unit : ∀ i, (idArr (obj i)).point ≅ (arr i i le_rfl).point
  /-- The comparisons of composites. -/
  comp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
    (compArr (arr i j hij) (arr j l hjl)).point ≅ (arr i l (hij.trans hjl)).point

namespace ChainData

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {h' : IsMarked σ'} {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h'' : IsMarked σ''}
  {n n' n'' : ℕ}

/-- Chains with the same marks, edges and arrows of comparisons are equal. -/
theorem ext' {P Q : ChainData h n} (hbase : P.base = Q.base) (hobj : P.obj = Q.obj)
    (hpoint : ∀ i, (P.point i).edge = (Q.point i).edge)
    (harr : ∀ i j hij, (P.arr i j hij).edge = (Q.arr i j hij).edge)
    (hunit : ∀ i, HoPoint.arrow (P.unit i).hom = HoPoint.arrow (Q.unit i).hom)
    (hcomp : ∀ i j l hij hjl,
      HoPoint.arrow (P.comp i j l hij hjl).hom = HoPoint.arrow (Q.comp i j l hij hjl).hom) :
    P = Q := by
  obtain ⟨b, o, p, f, e, c⟩ := P
  obtain ⟨b', o', p', f', e', c'⟩ := Q
  dsimp only at hbase hobj hpoint harr hunit hcomp
  subst hbase hobj
  obtain rfl : p = p' := funext fun i ↦ markedArr_ext (hpoint i)
  obtain rfl : f = f' := funext fun i ↦ funext fun j ↦ funext fun hij ↦
    markedArr_ext (harr i j hij)
  obtain rfl : e = e' := funext fun i ↦ Iso.ext (HoPoint.arrow_injective (hunit i))
  obtain rfl : c = c' := funext fun i ↦ funext fun j ↦ funext fun l ↦ funext fun hij ↦
    funext fun hjl ↦ Iso.ext (HoPoint.arrow_injective (hcomp i j l hij hjl))
  rfl

/-- The image of a chain under a map of marked spaces, read along a monotone map of indices. -/
noncomputable def image (P : ChainData h n) (F : MarkMap h h')
    (θ : Fin (n' + 1) →o Fin (n + 1)) : ChainData h' n' where
  base := F.obj P.base
  obj i := F.obj (P.obj (θ i))
  point i := F.arr (P.point (θ i))
  arr i j hij := F.arr (P.arr _ _ (θ.monotone hij))
  unit i :=
    { hom := inv (F.idCell _) ≫ F.cell (P.unit (θ i)).hom
      inv := F.cell (P.unit (θ i)).inv ≫ F.idCell _
      hom_inv_id := by
        simp [← Category.assoc (F.cell (P.unit (θ i)).hom), ← F.cell_comp, F.cell_id]
      inv_hom_id := by simp [← F.cell_comp, F.cell_id] }
  comp i j l hij hjl :=
    { hom := inv (F.compCell _ _) ≫
        F.cell (P.comp _ _ _ (θ.monotone hij) (θ.monotone hjl)).hom
      inv := F.cell (P.comp _ _ _ (θ.monotone hij) (θ.monotone hjl)).inv ≫ F.compCell _ _
      hom_inv_id := by
        simp [← Category.assoc (F.cell (P.comp _ _ _ (θ.monotone hij) (θ.monotone hjl)).hom),
          ← F.cell_comp, F.cell_id]
      inv_hom_id := by simp [← F.cell_comp, F.cell_id] }

/-- A chain is its image under the identities. -/
theorem image_id (P : ChainData h n) : P.image (markMapId h) OrderHom.id = P :=
  ext' rfl rfl (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun i ↦ congrArg HoPoint.arrow (by
      change inv ((markMapId h).idCell _) ≫ (markMapId h).cell _ = _
      simp only [idCell_markMapId, cell_markMapId]
      erw [IsIso.inv_id, Category.id_comp]
      rfl))
    fun i j l hij hjl ↦ congrArg HoPoint.arrow (by
      change inv ((markMapId h).compCell _ _) ≫ (markMapId h).cell _ = _
      simp only [compCell_markMapId, cell_markMapId]
      erw [IsIso.inv_id, Category.id_comp]
      rfl)

/-- An image of an image is the image under the composites. -/
theorem image_image (P : ChainData h n) (F : MarkMap h h') (G : MarkMap h' h'')
    (θ : Fin (n' + 1) →o Fin (n + 1)) (θ' : Fin (n'' + 1) →o Fin (n' + 1)) :
    (P.image F θ).image G θ' = P.image (markMapComp F G) (θ.comp θ') :=
  ext' rfl rfl (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun i ↦ congrArg HoPoint.arrow (inv_idCell_markMapComp F G (P.unit (θ (θ' i))).hom))
    fun _ _ _ hij hjl ↦ congrArg HoPoint.arrow (inv_compCell_markMapComp F G
      (P.comp _ _ _ (θ.monotone (θ'.monotone hij)) (θ.monotone (θ'.monotone hjl))).hom)

/-- A marking: a pointing of every 1-morphism, the identity pointing on identities and composite
on composites. -/
@[ext]
structure Marking (P : ChainData h n) : Type u where
  /-- The pointings. -/
  pointing : ∀ i j (hij : i ≤ j), Pointing (P.point i) (P.point j) (P.arr i j hij)
  pointing_unit : ∀ i, pointing i i le_rfl = moveTo (idPointing (P.point i)) (P.unit i).hom
  pointing_comp : ∀ i j l hij hjl, pointing i l (le_trans hij hjl) =
    moveTo (compPointing (pointing i j hij) (pointing j l hjl)) (P.comp i j l hij hjl).hom

variable {P : ChainData h n}

/-- The image of a marking. -/
noncomputable def Marking.image (m : P.Marking) (F : MarkMap h h')
    (θ : Fin (n' + 1) →o Fin (n + 1)) : (P.image F θ).Marking where
  pointing _ _ hij := mapPointing F (m.pointing _ _ (θ.monotone hij))
  pointing_unit i :=
    (congrArg (mapPointing F) (m.pointing_unit (θ i))).trans
      (mapPointing_moveTo_idPointing F _ (P.unit (θ i)).hom)
  pointing_comp _ _ _ hij hjl :=
    (congrArg (mapPointing F)
      (m.pointing_comp _ _ _ (θ.monotone hij) (θ.monotone hjl))).trans
      (mapPointing_moveTo_compPointing F _ _
        (P.comp _ _ _ (θ.monotone hij) (θ.monotone hjl)).hom)

end ChainData

/-- A chain of pointed objects in some marked space, of some length. -/
structure PointedChain where
  /-- The space. -/
  space : SimplicialObject (SimplicialObject SSet.{u})
  /-- Its marks. -/
  Mark : Type u
  /-- The marks of its objects. -/
  mark : space _⦋0⦌ ⟶ discreteSpace Mark
  /-- It is marked. -/
  isMarked : IsMarked mark
  /-- The length. -/
  length : ℕ
  /-- The chain. -/
  data : ChainData isMarked length

namespace PointedChain

/-- A map of chains: a map of marked spaces and a monotone map of indices under which the
target is the image of the source. -/
@[ext]
structure Hom (P Q : PointedChain.{u}) where
  /-- The map of marked spaces. -/
  map : MarkMap P.isMarked Q.isMarked
  /-- The map of indices. -/
  index : Fin (Q.length + 1) →o Fin (P.length + 1)
  image_eq : P.data.image map index = Q.data

noncomputable instance : Category.{u} PointedChain.{u} where
  Hom := Hom
  id P := ⟨markMapId _, OrderHom.id, P.data.image_id⟩
  comp f g := ⟨markMapComp f.map g.map, f.index.comp g.index, by
    rw [← ChainData.image_image, f.image_eq, g.image_eq]⟩
  id_comp _ := Hom.ext rfl rfl
  comp_id _ := Hom.ext rfl rfl
  assoc _ _ _ := Hom.ext rfl rfl

variable {P Q R : PointedChain.{u}}

/-- A marking of a chain as one of an equal chain. -/
def transportMarking {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {n : ℕ} {C C' : ChainData h n} (e : C = C')
    (m : C.Marking) : C'.Marking :=
  e ▸ m

/-- A marking transported along an equality of chains is the marking. -/
theorem transportMarking_heq {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {n : ℕ} {C C' : ChainData h n} (e : C = C')
    (m : C.Marking) : transportMarking e m ≍ m := by
  subst e
  rfl

/-- The markings of a chain, carried along a map of chains. -/
noncomputable def Hom.mapMarking (f : P.Hom Q) (m : P.data.Marking) : Q.data.Marking :=
  transportMarking f.image_eq (m.image f.map f.index)

/-- Two markings in chains equal as data are the same when their pointings are. -/
theorem heq_marking {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {n : ℕ} {C C' : ChainData h n} (e : C = C')
    {m : C.Marking} {m' : C'.Marking}
    (hm : ∀ i j hij, m.pointing i j hij ≍ m'.pointing i j hij) : m ≍ m' := by
  subst e
  exact heq_of_eq (ChainData.Marking.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦
    eq_of_heq (hm i j hij)))

theorem mapMarking_id (m : P.data.Marking) : Hom.mapMarking (𝟙 P) m = m :=
  eq_of_heq ((transportMarking_heq _ _).trans (heq_marking P.data.image_id fun _ _ _ ↦
    heq_of_eq (mapPointing_markMapId _)))

theorem heq_image_image {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})}
    {S S' S'' : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}
    {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'} {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''}
    {h'' : IsMarked σ''} {n n' n'' : ℕ} {C : ChainData h n} (m : C.Marking) {F : MarkMap h h'}
    {G : MarkMap h' h''} {θ : Fin (n' + 1) →o Fin (n + 1)} {θ' : Fin (n'' + 1) →o Fin (n' + 1)}
    {D : ChainData h' n'} {E : ChainData h'' n''} (hD : C.image F θ = D) (hE : D.image G θ' = E) :
    m.image (markMapComp F G) (θ.comp θ') ≍
      transportMarking hE ((transportMarking hD (m.image F θ)).image G θ') := by
  subst hD hE
  exact heq_marking (C.image_image F G θ θ').symm fun _ _ _ ↦
    heq_of_eq (mapPointing_markMapComp F G _)

theorem mapMarking_comp (f : P ⟶ Q) (g : Q ⟶ R) (m : P.data.Marking) :
    Hom.mapMarking (f ≫ g) m = g.mapMarking (f.mapMarking m) :=
  eq_of_heq ((transportMarking_heq _ _).trans (heq_image_image m f.image_eq g.image_eq))

/-- The markings, as a functor on chains. -/
noncomputable def marking : PointedChain.{u} ⥤ Type u where
  obj P := P.data.Marking
  map f := ↾Hom.mapMarking f
  map_id _ := ConcreteCategory.hom_ext _ _ mapMarking_id
  map_comp f g := ConcreteCategory.hom_ext _ _ (mapMarking_comp f g)

end PointedChain

end BraidedDualizability.FFT
