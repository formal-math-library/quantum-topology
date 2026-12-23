/-
The labelled 3-morphisms of a sub-4-category inside a space presented as BrTens.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsComparison

/-!
# Labelled 3-morphisms of a sub-4-category

Let a space be presented as `BrTens`. The labels that lie in a sub-4-category `S` form a locally
full sub-bicategory of the labelled 3-morphisms between two 1-morphisms of `S`. It has the 1- and
2-morphisms of the cells of `S`, composed in the same way on pairs.

* `BraidedDualizability.FFT.SubCells`: the sub-bicategory.
* `BraidedDualizability.FFT.subReadBack`, `subComparison`: the two directions.
-/

noncomputable section

universe v w w' u u'

open CategoryTheory Bicategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading BraidedDualizability.ThreeCells

namespace BraidedDualizability.FFT

variable {k : Type u} [Field k] {S : SubBrTens k}

/-- An object of a sub-4-category as one of `BrTens`. -/
abbrev objTop (X : S.Obj) : (⊤ : SubBrTens k).Obj :=
  ⟨X.1, trivial⟩

/-- A 1-morphism of a sub-4-category as one of `BrTens`. -/
abbrev oneTop {X Y : S.Obj} (C : S.One X Y) : (⊤ : SubBrTens k).One (objTop X) (objTop Y) :=
  ⟨C.1, trivial⟩

/-- A 2-morphism of a sub-4-category as one of `BrTens`. -/
abbrev twoTop {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) :
    (⊤ : SubBrTens k).Two (oneTop C) (oneTop D) :=
  ⟨M.1, trivial⟩

/-- A 3-morphism of a sub-4-category as one of `BrTens`. -/
abbrev threeTop {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N) :
    (⊤ : SubBrTens k).Three (twoTop M) (twoTop N) :=
  ⟨f.1, trivial⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {X Y : S.Obj} {C D : S.One X Y}
  {T : Type u'} [Bicategory.{w, w'} T]
  (K : Comparison (n := 0) (isComplete_twoHom P (oneTop C) (oneTop D)) T)

/-- A 2-morphism of `S` as a label of the space. -/
abbrev topObj (M : S.Two C D) : (threeLabels P (oneTop C) (oneTop D)).Bicat K :=
  ⟨twoTop M⟩

/-- A 3-morphism of `S` as a label of the space. -/
abbrev topHom {M N : S.Two C D} (f : S.Three M N) : topObj K M ⟶ topObj K N :=
  threeTop f

/-- The labels in `S`, inside the labelled 3-morphisms. -/
def subData : TransportData.{v, u + 1, u + 2, v, u + 1, u + 2}
    ((threeLabels P (oneTop C) (oneTop D)).Bicat K) (S.Two C D) where
  obj M := topObj K M
  Hom M N := InducedCategory (topObj K M ⟶ topObj K N) (topHom K : S.Three M N → _)
  category _ _ := inferInstance
  toHom _ _ := inducedFunctor _
  full _ _ := inferInstance
  faithful _ _ := inferInstance
  id M := ⟨𝟙 M.1, S.three_id M.2⟩
  idIso _ := Iso.refl _
  comp f g := ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩
  compIso _ _ := Iso.refl _

/-- The bicategory of the labels in `S`. -/
abbrev SubCells : Type (u + 2) :=
  (subData K).Index

/-- Inclusion is strict on whiskering on the left. -/
theorem subData_whiskerLeft {i j l : SubCells K} (f : i ⟶ j) {g g' : j ⟶ l} (φ : g ⟶ g') :
    ((subData K).map i l).map (f ◁ φ) =
      ((subData K).map i j).obj f ◁ ((subData K).map j l).map φ := by
  rw [TransportData.map_whiskerLeft]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Inclusion is strict on whiskering on the right. -/
theorem subData_whiskerRight {i j l : SubCells K} {f f' : i ⟶ j} (φ : f ⟶ f') (g : j ⟶ l) :
    ((subData K).map i l).map (φ ▷ g) =
      ((subData K).map i j).map φ ▷ ((subData K).map j l).obj g := by
  rw [TransportData.map_whiskerRight]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The labels in `S`, read as cells of `S`. -/
def subReadBack (i j : SubCells K) : (i ⟶ j) ⥤ ((⟨i.val⟩ : Cells C D) ⟶ ⟨j.val⟩) where
  obj f := f
  map φ := (readBack K (topObj K i.val) (topObj K j.val)).map (((subData K).map i j).map φ)
  map_id f := (congrArg _ (((subData K).map i j).map_id f)).trans
    ((readBack K (topObj K i.val) (topObj K j.val)).map_id _)
  map_comp φ ψ := (congrArg _ (((subData K).map i j).map_comp φ ψ)).trans
    ((readBack K (topObj K i.val) (topObj K j.val)).map_comp _ _)

/-- The reading is fully faithful. -/
def fullyFaithfulSubReadBack (i j : SubCells K) : (subReadBack K i j).FullyFaithful where
  preimage {f g} η := @Functor.preimage _ _ _ _ f g ((subData K).map i j)
    ((subData K).full i.val j.val)
    ((fullyFaithfulReadBack K (topObj K i.val) (topObj K j.val)).preimage
      (X := ((subData K).map i j).obj f) (Y := ((subData K).map i j).obj g) η)
  map_preimage {f g} η :=
    (congrArg (readBack K (topObj K i.val) (topObj K j.val)).map (@Functor.map_preimage _ _ _ _
      ((subData K).map i j) ((subData K).full i.val j.val) f g _)).trans
      ((fullyFaithfulReadBack K (topObj K i.val) (topObj K j.val)).map_preimage _)
  preimage_map {f g} φ := by
    apply ((subData K).map i j).map_injective
    exact (@Functor.map_preimage _ _ _ _ ((subData K).map i j) ((subData K).full i.val j.val) f g
      _).trans
      ((fullyFaithfulReadBack K (topObj K i.val) (topObj K j.val)).preimage_map _)

instance (i j : SubCells K) : (subReadBack K i j).Faithful :=
  (fullyFaithfulSubReadBack K i j).faithful

/-- The reading commutes with whiskering on the left. -/
theorem subReadBack_whiskerLeft {i j l : SubCells K} (f : i ⟶ j) {g g' : j ⟶ l} (φ : g ⟶ g') :
    (subReadBack K i l).map (f ◁ φ) =
      (subReadBack K i j).obj f ◁ (subReadBack K j l).map φ := by
  refine ((cellsData C D).map ⟨i.val⟩ ⟨l.val⟩).map_injective ?_
  refine Eq.trans ?_ (Cells.transformation_whiskerLeft (M := ⟨i.val⟩) (N := ⟨j.val⟩) (P := ⟨l.val⟩)
    ((subReadBack K i j).obj f) _).symm
  exact ((congrArg (readBack K (topObj K i.val) (topObj K l.val)).map (subData_whiskerLeft K f φ)).trans
    (readBack_whiskerLeft K _ _)).trans
      (Cells.transformation_whiskerLeft (M := ⟨twoTop i.val⟩) (N := ⟨twoTop j.val⟩)
        (P := ⟨twoTop l.val⟩) _ _)

/-- The reading commutes with whiskering on the right. -/
theorem subReadBack_whiskerRight {i j l : SubCells K} {f f' : i ⟶ j} (φ : f ⟶ f') (g : j ⟶ l) :
    (subReadBack K i l).map (φ ▷ g) =
      (subReadBack K i j).map φ ▷ (subReadBack K j l).obj g := by
  refine ((cellsData C D).map ⟨i.val⟩ ⟨l.val⟩).map_injective ?_
  refine Eq.trans ?_ (Cells.transformation_whiskerRight (M := ⟨i.val⟩) (N := ⟨j.val⟩)
    (P := ⟨l.val⟩) _ ((subReadBack K j l).obj g)).symm
  exact ((congrArg (readBack K (topObj K i.val) (topObj K l.val)).map (subData_whiskerRight K φ g)).trans
    (readBack_whiskerRight K _ _)).trans
      (Cells.transformation_whiskerRight (M := ⟨twoTop i.val⟩) (N := ⟨twoTop j.val⟩)
        (P := ⟨twoTop l.val⟩) _ _)

/-- Sums of 2-morphisms of `SubCells`. -/
instance subPreadditive (i j : SubCells K) : Preadditive (i ⟶ j) :=
  Preadditive.ofFullyFaithful (fullyFaithfulSubReadBack K i j)

instance (i j : SubCells K) : (subReadBack K i j).Additive :=
  (fullyFaithfulSubReadBack K i j).additive_ofFullyFaithful

/-- Multiples of one 2-morphism of `SubCells`. -/
instance subModule {i j : SubCells K} (f g : i ⟶ j) : Module k (f ⟶ g) :=
  (fullyFaithfulSubReadBack K i j).homEquiv.module k

/-- The reading is homogeneous. -/
theorem subReadBack_smul {i j : SubCells K} {f g : i ⟶ j} (r : k) (φ : f ⟶ g) :
    (subReadBack K i j).map (r • φ) = r • (subReadBack K i j).map φ :=
  ((fullyFaithfulSubReadBack K i j).homEquiv (X := f) (Y := g)).apply_symm_apply _

/-- Multiples of 2-morphisms of `SubCells`. -/
instance subLinear (i j : SubCells K) : Linear k (i ⟶ j) where
  homModule f g := subModule K f g
  smul_comp f g h r φ ψ := (subReadBack K i j).map_injective <| by
    rw [subReadBack_smul, Functor.map_comp, Functor.map_comp, subReadBack_smul, Linear.smul_comp]
  comp_smul f g h φ r ψ := (subReadBack K i j).map_injective <| by
    rw [subReadBack_smul, Functor.map_comp, Functor.map_comp, subReadBack_smul, Linear.comp_smul]

/-- Whiskering on the left is additive. -/
theorem sub_whiskerLeft_add {i j l : SubCells K} (f : i ⟶ j) {g g' : j ⟶ l} (φ ψ : g ⟶ g') :
    f ◁ (φ + ψ) = f ◁ φ + f ◁ ψ := by
  refine (subReadBack K i l).map_injective ?_
  rw [subReadBack_whiskerLeft, Functor.map_add, Functor.map_add, subReadBack_whiskerLeft,
    subReadBack_whiskerLeft]
  exact Cells.whiskerLeft_add ((subReadBack K i j).obj f) _ _

/-- Whiskering on the right is additive. -/
theorem sub_add_whiskerRight {i j l : SubCells K} {f f' : i ⟶ j} (φ ψ : f ⟶ f') (g : j ⟶ l) :
    (φ + ψ) ▷ g = φ ▷ g + ψ ▷ g := by
  refine (subReadBack K i l).map_injective ?_
  rw [subReadBack_whiskerRight, Functor.map_add, Functor.map_add, subReadBack_whiskerRight,
    subReadBack_whiskerRight]
  exact Cells.add_whiskerRight _ _ ((subReadBack K j l).obj g)

/-- Cells of `S`, compared with the labels in `S` through composites of two 1-morphisms. -/
def subComparison : BinaryComparison (Cells C D) (SubCells K) where
  obj a := ⟨a.val⟩
  hom a b :=
    { obj := fun f => f
      map := fun η => (fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).preimage η
      map_id := fun f => (subReadBack K ⟨a.val⟩ ⟨b.val⟩).map_injective
        (((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).map_preimage _).trans
          ((subReadBack K ⟨a.val⟩ ⟨b.val⟩).map_id f).symm)
      map_comp := fun η θ => (subReadBack K ⟨a.val⟩ ⟨b.val⟩).map_injective
        (((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).map_preimage _).trans
          (((subReadBack K ⟨a.val⟩ ⟨b.val⟩).map_comp _ _).trans (congrArg₂ (· ≫ ·)
            ((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).map_preimage η)
            ((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).map_preimage θ))).symm) }
  isEquivalence a b :=
    { faithful := ⟨fun h =>
        (((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).map_preimage _).symm.trans
          (congrArg (subReadBack K ⟨a.val⟩ ⟨b.val⟩).map h)).trans
            ((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).map_preimage _)⟩
      full := ⟨fun φ => ⟨(subReadBack K ⟨a.val⟩ ⟨b.val⟩).map φ,
        (fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).preimage_map φ⟩⟩
      essSurj := ⟨fun f => ⟨f, ⟨Iso.refl _⟩⟩⟩ }
  idIso _ := Iso.refl _
  compIso _ _ := Iso.refl _
  map_whiskerRight {a b c _ _} θ g := (subReadBack K ⟨a.val⟩ ⟨c.val⟩).map_injective (by
    refine (congrArg _ (Category.comp_id _)).trans (Eq.trans ?_
      (congrArg _ (Category.id_comp _)).symm)
    exact ((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨c.val⟩).map_preimage _).trans
      ((congrArg (· ▷ g) ((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).map_preimage θ).symm).trans
        (subReadBack_whiskerRight K (i := ⟨a.val⟩) (j := ⟨b.val⟩) (l := ⟨c.val⟩) _ _).symm))
  map_whiskerLeft {a b c} f {_ _} θ := (subReadBack K ⟨a.val⟩ ⟨c.val⟩).map_injective (by
    refine (congrArg _ (Category.comp_id _)).trans (Eq.trans ?_
      (congrArg _ (Category.id_comp _)).symm)
    exact ((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨c.val⟩).map_preimage _).trans
      ((congrArg (f ◁ ·) ((fullyFaithfulSubReadBack K ⟨b.val⟩ ⟨c.val⟩).map_preimage θ).symm).trans
        (subReadBack_whiskerLeft K (i := ⟨a.val⟩) (j := ⟨b.val⟩) (l := ⟨c.val⟩) _ _).symm))

instance (a b : Cells C D) : ((subComparison K).hom a b).Additive where
  map_add {_ _} η θ :=
    (subReadBack K ⟨a.val⟩ ⟨b.val⟩).map_injective
      (((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).map_preimage _).trans
        ((congrArg₂ (· + ·)
          ((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).map_preimage η).symm
          ((fullyFaithfulSubReadBack K ⟨a.val⟩ ⟨b.val⟩).map_preimage θ).symm).trans
        (subReadBack K ⟨a.val⟩ ⟨b.val⟩).map_add.symm))

end BraidedDualizability.FFT

end
