/-
Markings of a marked space over the pinned 1-cells with marks at the new objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkMapComposites
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingClassMap
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.AlikePointings
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedProducts
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedSpace

/-!
# Pointings of a marked space over the pinned cells

Let a marked space, marked by vertices of the space of points, map to the pinned 1-cells of a
presented space, and let each of its simplices of level `(a, 0)` have, naturally, a marked row
over its image. Then each of its 1-morphisms has the pointing of its image read from the marking,
identities have unit pointings and composites composite pointings up to good identities, as soon
as its 2-morphisms are good for these pointings.

* `BraidedDualizability.RigidField.endMark`, `witnessMap`: the marks and the map.
* `BraidedDualizability.RigidField.IsWitnessMarking`: the marked rows.
* `BraidedDualizability.RigidField.IsWitnessMarking.pointing`, `markingLaws`: the pointings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {m : SegalGamma} {a a' : ℕ}

/-- Restricting a marked vertex along an operator restricts its pointings. -/
theorem arrow_pointing_valueMarking_restrict (hA : ∀ m, IsNUpleSegal (A.obj m))
    (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    {x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋a⦌), op ⦋0⦌)}
    {x' : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋a'⦌), op ⦋0⦌)}
    (hx : (simplices (rowObjects (repointed A (pointingTarget τ)))).map
      (Prod.mkHom (Prod.mkHom (𝟙 m) θ.op) (𝟙 _)) x = x')
    {y : (readingMarks hA).obj (vertexElement x)} {y' : (readingMarks hA).obj (vertexElement x')}
    (hy : y' = (readingMarks hA).map (vertexElementMap (𝟙 m) θ hx) y) (i j : Fin (a' + 1))
    (hij : i ≤ j) :
    HoPoint.arrow ((valueMarking x' hA y').pointing i j hij) =
      HoPoint.arrow ((valueMarking x hA y).pointing (θ.toOrderHom i) (θ.toOrderHom j)
        (θ.toOrderHom.monotone hij)) := by
  subst hy
  refine (arrow_pointing_valueMarking_map (𝟙 m) θ hx hA y i j hij).trans ?_
  have e : cellsMarkMap (𝟙 m) hA = ThreeCells.markMapId (cellsMarked hA m) := by
    rw [cellsMarkMap, A.map_id]
    exact ThreeCells.cellsMarkMap_id (hA m)
  rw [e]
  exact congrArg HoPoint.arrow (FFT.mapPointing_markMapId _)

/-- The mark of a marked simplex moved along an operator is the moved mark. -/
theorem exists_mark_eq_map
    (F : (simplices (rowObjects (repointed A (pointingTarget τ)))).Elements ⥤ Type u)
    (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) {s : (markedSimplices F).obj ((m, op ⦋a⦌), op ⦋0⦌)}
    {s' : (markedSimplices F).obj ((m, op ⦋a'⦌), op ⦋0⦌)}
    (h : s' = (markedSimplices F).map (Prod.mkHom (Prod.mkHom (𝟙 m) θ.op) (𝟙 _)) s) :
    ∃ hx, s'.2 = F.map (vertexElementMap (x := s.1) (x' := s'.1) (𝟙 m) θ hx) s.2 := by
  subst h
  exact ⟨rfl, rfl⟩

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} (hA : IsSymmetricMonoidal A)

/-- Identifications of a composite compatible with invertible cells to two factors, both ways. -/
theorem composite_iso_laws {B : Type*} [Bicategory B] {x y z : B} {f f' : x ⟶ y} {g g' : y ⟶ z}
    {t : x ⟶ z} (I : f ≅ f') (J : g ≅ g') (c : f ≫ g ≅ t) (m : t ≅ f' ≫ g')
    (h : c.hom ≫ m.hom = I.hom ▷ g ≫ f' ◁ J.hom) :
    (I.hom ▷ g ≫ f' ◁ J.hom) ≫ m.symm.hom = c.hom ≫ 𝟙 t ∧
      (I.inv ▷ g' ≫ f ◁ J.inv) ≫ c.hom = m.symm.hom ≫ 𝟙 t := by
  refine ⟨by rw [← h]; simp, ?_⟩
  have e : (I.hom ▷ g ≫ f' ◁ J.hom) ≫ I.inv ▷ g' ≫ f ◁ J.inv = 𝟙 _ := by
    simp [whisker_exchange_assoc]
  rw [← cancel_epi (c.hom ≫ m.hom)]
  conv_lhs => rw [h, ← Category.assoc, e, Category.id_comp]
  simp

variable (P hP R) in
/-- The end of a vertex of the space of points. -/
abbrev endMark (q : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :
    levelPoint ((A.obj (1 : ℕ)).cells 1) 0 :=
  pointEnd (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) q)

/-- The 1-morphism out of the unit of a vertex of the space of points. -/
abbrev markPoint (q : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :
    labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
      (⟨endMark P hP R q⟩ : levelHomotopyBicat P.complete.1.1) :=
  unitArr P hP (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) q)

variable {W : SimplicialObject (SimplicialObject SSet.{u + 1})}
  {σ : W _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)} {hW : IsMarked σ}

variable (hW) in
/-- A map to the pinned 1-cells over the ends, as a map of marked spaces. -/
def witnessMap (Φ : W ⟶ pinned ((A.obj (1 : ℕ)).cells 1))
    (hΦ : ∀ x : levelPoint W 0, markOf (pinnedMark _) (mapPoint Φ x) =
      endMark P hP R (markOf σ x)) :
    MarkMap hW (isMarked_levelCells P.complete.1.1) where
  space := Φ
  marks := endMark P hP R
  markOf_mapPoint := hΦ

variable (P hP R) in
/-- The marked rows at `⟨1⟩` of length `a`. -/
abbrev markedRow (a : ℕ) : Type (u + 1) :=
  (markedSimplices (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)).obj
    ((((1 : ℕ) : SegalGamma), op ⦋a⦌), op ⦋0⦌)

/-- Marked rows over the images of the simplices, with their marks, naturally. -/
structure IsWitnessMarking (σ : W _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌))
    (Φ : W ⟶ pinned ((A.obj (1 : ℕ)).cells 1))
    (mark : ∀ a : ℕ, levelPoint W a → markedRow P hP R hA a) : Prop where
  pin {a : ℕ} (w : levelPoint W a) : repointedPin (rowCell (mark a w).1) = mapPoint Φ w
  obj {a : ℕ} (w : levelPoint W a) (v : Fin (a + 1)) :
    repointedObject (rowCell (mark a w).1) v = markAt σ w v
  natural {a a' : ℕ} (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (w : levelPoint W a) :
    mark a' (levelMap θ w) =
      (markedSimplices _).map (Prod.mkHom (Prod.mkHom (𝟙 _) θ.op) (𝟙 _)) (mark a w)

variable {hA} {Φ : W ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
  {hΦ : ∀ x : levelPoint W 0, markOf (pinnedMark _) (mapPoint Φ x) =
    endMark P hP R (markOf σ x)}
  {mark : ∀ a : ℕ, levelPoint W a → markedRow P hP R hA a}
  (H : IsWitnessMarking hA σ Φ mark) {a : ℕ} (w : levelPoint W a)

variable (mark) in
/-- The pointed simplex of a marked simplex. -/
abbrev witnessSimplex : FFT.PointedSimplex (cellsMarked (fun m => (hA.1 m).1) (1 : ℕ)) a :=
  valueSimplex (mark a w).1 fun m => (hA.1 m).1

variable (mark) in
/-- Its marking. -/
abbrev witnessChainMarking : (witnessSimplex mark w).chain.Marking :=
  valueMarking (mark a w).1 (fun m => (hA.1 m).1) (mark a w).2

include H

/-- The simplex of a marked simplex is its image. -/
theorem IsWitnessMarking.simplex_eq : (witnessSimplex mark w).simplex = mapPoint Φ w :=
  (valueSimplex_simplex _ _).trans (H.pin w)

/-- The points of a marked simplex are those of its marks. -/
theorem IsWitnessMarking.point_eq (v : Fin (a + 1)) :
    (witnessSimplex mark w).point v = (markPoint (markAt σ w v)).edge := by
  rw [← H.obj w v]
  exact valueSimplex_point _ _ v

include hΦ

/-- The object at a vertex of a marked simplex is the end of its mark. -/
theorem IsWitnessMarking.obj_eq (v : Fin (a + 1)) :
    ((witnessSimplex mark w).chain.obj v : levelHomotopyBicat P.complete.1.1) =
      ⟨endMark P hP R (markAt σ w v)⟩ := by
  refine congrArg MarkedBicat.mk ?_
  rw [H.simplex_eq]
  exact (congrArg (markOf _) (levelMap_mapPoint Φ _ w)).trans (hΦ _)

/-- Between two vertices of a marked simplex there is one pointing with the arrow of the
marking, for a given name of the side. -/
theorem IsWitnessMarking.exists_pointing {i j : Fin (a + 1)} (hij : i ≤ j)
    {qi qj : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌} (hi : markAt σ w i = qi)
    (hj : markAt σ w j = qj)
    (g : (⟨endMark P hP R qi⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨endMark P hP R qj⟩)
    (hg : g.edge = edgeOf _ (mapPoint Φ w) i j) :
    ∃ π : markPoint qj ⟶ markPoint qi ≫ g,
      HoPoint.arrow π = HoPoint.arrow ((witnessChainMarking mark w).pointing i j hij) := by
  subst hi hj
  obtain ⟨π, hπ, -⟩ := FFT.exists_pointing_congr
    (a' := labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)))
    (congrArg MarkedBicat.mk ((valueSimplex_base _ _).trans (baseVertex_one P hP)))
    (H.obj_eq (hΦ := hΦ) w i) (H.obj_eq (hΦ := hΦ) w j)
    (p' := markPoint (markAt σ w i)) (q' := markPoint (markAt σ w j)) (f' := g)
    (H.point_eq w i) (H.point_eq w j)
    ((congrArg (fun t => edgeOf _ t i j) (H.simplex_eq w)).trans hg.symm)
    ((witnessChainMarking mark w).pointing i j hij)
  exact ⟨π, hπ⟩

omit hΦ

/-- The pointings of a face of a marked simplex are those of the simplex. -/
theorem IsWitnessMarking.arrow_pointing_face {a' : ℕ} (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (i j : Fin (a' + 1)) (hij : i ≤ j) :
    HoPoint.arrow ((witnessChainMarking mark (levelMap θ w)).pointing i j hij) =
      HoPoint.arrow ((witnessChainMarking mark w).pointing (θ.toOrderHom i) (θ.toOrderHom j)
        (θ.toOrderHom.monotone hij)) := by
  obtain ⟨hx, hy⟩ := exists_mark_eq_map
    (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1) θ (H.natural θ w)
  exact arrow_pointing_valueMarking_restrict (fun m => (hA.1 m).1) θ hx hy i j hij

include hΦ

/-- The pointing of the image of a 1-morphism. -/
theorem IsWitnessMarking.exists_pointing_arr {a b : MarkedBicat hW} (f : a ⟶ b) :
    ∃ π : markPoint b.mark ⟶ markPoint a.mark ≫ (witnessMap hW Φ hΦ).pseudofunctor.map f,
      HoPoint.arrow π =
        HoPoint.arrow ((witnessChainMarking mark f.edge).pointing 0 1 (Fin.zero_le _)) :=
  H.exists_pointing (hΦ := hΦ) f.edge (Fin.zero_le _)
    ((congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => markOf σ (levelMap θ f.edge))
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2))).trans
        f.start_eq)
    ((congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => markOf σ (levelMap θ f.edge))
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2))).trans
        f.end_eq)
    _ (CobordismLow.DimensionTwo.DualPart.edgeOf_self _).symm

/-- **The pointing of a 1-morphism read from its marking.** -/
def IsWitnessMarking.pointing {a b : MarkedBicat hW} (f : a ⟶ b) :
    markPoint b.mark ⟶ markPoint a.mark ≫ (witnessMap hW Φ hΦ).pseudofunctor.map f :=
  (H.exists_pointing_arr (hΦ := hΦ) f).choose

/-- Its arrow is that of the marking. -/
theorem IsWitnessMarking.arrow_pointing {a b : MarkedBicat hW} (f : a ⟶ b) :
    HoPoint.arrow (H.pointing (hΦ := hΦ) f) =
      HoPoint.arrow ((witnessChainMarking mark f.edge).pointing 0 1 (Fin.zero_le _)) :=
  (H.exists_pointing_arr (hΦ := hΦ) f).choose_spec

/-- **The pointing of an identity is the unit pointing.** -/
theorem IsWitnessMarking.pointing_id (a : MarkedBicat hW) :
    H.pointing (hΦ := hΦ) (𝟙 a) = (ρ_ (markPoint a.mark)).inv ≫
      markPoint a.mark ◁ ((witnessMap hW Φ hΦ).pseudofunctor.mapId a).inv := by
  let bp := CobordismLow.DimensionTwo.DualPart.basePoint a
  have hp : (markPoint a.mark).edge = (witnessSimplex mark bp).point 0 :=
    ((H.point_eq bp 0).trans (congrArg (fun q => (markPoint q).edge) (markAt_basePoint a))).symm
  obtain ⟨hb, f₁, c, hf₁, hc, hc'⟩ :=
    FFT.PointedSimplex.exists_unit_pointing _ (witnessChainMarking mark bp) hp
  obtain rfl : f₁ = (witnessMap hW Φ hΦ).pseudofunctor.map (𝟙 a) :=
    FFT.markedArr_ext (hf₁.trans ((congrArg (fun t => edgeOf _ t 0 0) (H.simplex_eq bp)).trans
      (IsPinned.mapPoint_edgeOf _ bp 0 0).symm))
  have e : c.inv = ((witnessMap hW Φ hΦ).pseudofunctor.mapId a).hom :=
    HoPoint.arrow_injective (hc'.trans ((FFT.arrow_unitCell_congr rfl
      (congrArg (levelMap _) (H.simplex_eq bp)) hb _).trans
        (FFT.idCell_arrow (witnessMap hW Φ hΦ) a).symm))
  obtain rfl : c = ((witnessMap hW Φ hΦ).pseudofunctor.mapId a).symm :=
    Iso.symm_eq_iff.1 (Iso.ext e)
  refine HoPoint.arrow_injective ((H.arrow_pointing (hΦ := hΦ) _).trans (Eq.trans ?_ hc.symm))
  exact H.arrow_pointing_face bp _ 0 1 (Fin.zero_le _)

/-- **The pointing of a composite is a composite pointing of two arrows with invertible cells
to the two factors.** -/
theorem IsWitnessMarking.exists_pointing_comp {a b c : MarkedBicat hW} (f : a ⟶ b) (g : b ⟶ c) :
    ∃ (f' : a ⟶ b) (g' : b ⟶ c) (φ : f' ≅ f) (ψ : g' ≅ g)
      (e : (witnessMap hW Φ hΦ).pseudofunctor.map f' ≫ (witnessMap hW Φ hΦ).pseudofunctor.map g' ≅
        (witnessMap hW Φ hΦ).pseudofunctor.map (f ≫ g)),
      H.pointing (hΦ := hΦ) (f ≫ g) = H.pointing (hΦ := hΦ) g' ≫
          H.pointing (hΦ := hΦ) f' ▷ (witnessMap hW Φ hΦ).pseudofunctor.map g' ≫
            (α_ (markPoint a.mark) _ _).hom ≫ markPoint a.mark ◁ e.hom ∧
        e.hom ≫ ((witnessMap hW Φ hΦ).pseudofunctor.mapComp f g).hom =
          (witnessMap hW Φ hΦ).pseudofunctor.map₂ φ.hom ▷
              (witnessMap hW Φ hΦ).pseudofunctor.map g' ≫
            (witnessMap hW Φ hΦ).pseudofunctor.map f ◁
              (witnessMap hW Φ hΦ).pseudofunctor.map₂ ψ.hom := by
  let t := filler f g
  have h₀ := markAt_eq_of_cell (by decide) (fillerFirst f g).hom
  have h₂ := markAt_eq_of_cell (by decide) (fillerSecond f g).hom
  let f' : MarkedArr hW a b := ⟨edgeOf W t 0 1,
    (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).1).trans h₀.1,
    (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).2).trans h₀.2⟩
  let g' : MarkedArr hW b c := ⟨edgeOf W t 1 2,
    (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).1).trans h₂.1,
    (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).2).trans h₂.2⟩
  let φ : f' ≅ f := isoOfCell (fillerFirst f g)
  let ψ : g' ≅ g := isoOfCell (fillerSecond f g)
  have hp : ∀ (i : Fin 3) (x : MarkedBicat hW), markAt σ t i = x.mark →
      (markPoint x.mark).edge = (witnessSimplex mark t).point i := fun i x hx =>
    ((H.point_eq t i).trans (congrArg (fun q => (markPoint q).edge) hx)).symm
  have hface : ∀ {i j : Fin 3} (hij : i ≤ j) {x y : MarkedBicat hW} (r : x ⟶ y),
      r.edge = edgeOf W t i j → HoPoint.arrow (H.pointing (hΦ := hΦ) r) =
        HoPoint.arrow ((witnessChainMarking mark t).pointing i j hij) := by
    intro i j hij x y r hr
    refine (H.arrow_pointing (hΦ := hΦ) r).trans ((congrArg (fun w => HoPoint.arrow
      ((witnessChainMarking mark w).pointing 0 1 (Fin.zero_le _))) hr).trans ?_)
    have congr : ∀ (k l : Fin 3) (hkl : k ≤ l), k = i → l = j →
        HoPoint.arrow ((witnessChainMarking mark t).pointing k l hkl) =
          HoPoint.arrow ((witnessChainMarking mark t).pointing i j hij) := by
      rintro k l hkl rfl rfl
      rfl
    exact (H.arrow_pointing_face t _ 0 1 (Fin.zero_le _)).trans
      (congr _ _ _ rfl (sup_of_le_right hij))
  obtain ⟨e, he, he'⟩ := FFT.exists_composite_filler_pointing (witnessMap hW Φ hΦ)
    (witnessChainMarking mark t) f g (H.simplex_eq t) (f' := f') (g' := g') rfl rfl φ.hom ψ.hom
    (Category.id_comp _) (Category.id_comp _) (hp 0 a h₀.1) (hp 1 b h₀.2) (hp 2 c h₂.2)
    (hface (by decide) f' rfl) (hface (by decide) g' rfl)
  exact ⟨f', g', φ, ψ, e,
    HoPoint.arrow_injective ((hface (by decide) (f ≫ g) rfl).trans he.symm), he'⟩

omit H hΦ in
/-- A vertex of the space of points is a point. -/
theorem isPoint_markPoint (q : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :
    IsPoint P (markedComparison P.complete) R (markPoint q) := by
  have h := (mem_range_pointSpaceι P hP R).1 ⟨q, rfl⟩ (𝟙 _)
  rwa [CategoryTheory.Functor.map_id] at h

/-- **The laws of the pointings**, when the images of all 2-morphisms are good for them: valid
pointings that are pointings after isomorphisms and good 2-morphisms that are images give the
laws of markings. -/
theorem IsWitnessMarking.markingLaws (hC : Closed P (markedComparison P.complete) R)
    (hgood : ∀ {a b : MarkedBicat hW} {f g : a ⟶ b} (η : f ⟶ g),
      IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) f)
        (H.pointing (hΦ := hΦ) g)
        (markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ η))
    (hlift : ∀ {a b : MarkedBicat hW}
      (g : (witnessMap hW Φ hΦ).pseudofunctor.obj a ⟶ (witnessMap hW Φ hΦ).pseudofunctor.obj b)
      {τ : markPoint b.mark ⟶ markPoint a.mark ≫ g},
      IsValid P (markedComparison P.complete) R τ →
        ∃ (g' : a ⟶ b) (i : (witnessMap hW Φ hΦ).pseudofunctor.map g' ≅ g),
          AlikePointings P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) g')
            (τ ≫ markPoint a.mark ◁ i.inv))
    (hfull : ∀ {a b : MarkedBicat hW} {f g : a ⟶ b}
      {θ : (witnessMap hW Φ hΦ).pseudofunctor.map f ⟶ (witnessMap hW Φ hΦ).pseudofunctor.map g},
      IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) f)
        (H.pointing (hΦ := hΦ) g) (markPoint a.mark ◁ θ) →
          ∃ η : f ⟶ g, (witnessMap hW Φ hΦ).pseudofunctor.map₂ η = θ) :
    MarkingLaws P (markedComparison P.complete) R (witnessMap hW Φ hΦ).pseudofunctor
      (fun a => markPoint a.mark)
      fun {_ _} f π => AlikePointings P (markedComparison P.complete) R
        (H.pointing (hΦ := hΦ) f) π := by
  refine markingLaws_of_pointings (M := MarkedBicat hW) (G := (witnessMap hW Φ hΦ).pseudofunctor)
    (pt := fun a => markPoint a.mark) hC (fun f => H.pointing (hΦ := hΦ) f)
    (fun a => isPoint_markPoint a.mark) (fun a => ?_) (fun {a b c} f g => ?_) hlift hfull
  · exact (congrArg (AlikePointings P (markedComparison P.complete) R
      (H.pointing (hΦ := hΦ) (𝟙 a))) (H.pointing_id (hΦ := hΦ) a)).mp
        (hgood (𝟙 (𝟙 a))).source.alikePointings
  · let G := (witnessMap hW Φ hΦ).pseudofunctor
    obtain ⟨f', g', φ, ψ, e, he, he'⟩ := H.exists_pointing_comp (hΦ := hΦ) f g
    obtain ⟨h₁, h₂⟩ := composite_iso_laws (G.map₂Iso φ) (G.map₂Iso ψ) e (G.mapComp f g) he'
    rw [he]
    exact ⟨hC.isGood_composite (hgood φ.hom) (hgood ψ.hom) e (G.mapComp f g).symm (ν := 𝟙 _) h₁,
      hC.isGood_composite (hgood φ.inv) (hgood ψ.inv) (G.mapComp f g).symm e (ν := 𝟙 _) h₂⟩

end BraidedDualizability.RigidField
