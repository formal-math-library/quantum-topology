/-
Pointings of the arrows of a part over the arrows between the images of new objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PartChain
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreFull
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PinFibreGood
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PointedHom
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.ThreeValues
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.ArrowClasses

/-!
# Pointings over the arrows between new objects

Let labelled pins read the arrows between new objects as pointed cells, and let the points over
the pins have a witness marking with good 2-morphisms, which holds every good 2-morphism between
their images. Then the cells over the arrows between two new objects have pointings for which
their arrows are good, and every good 2-morphism between two of them is that of an arrow.

* `BraidedDualizability.RigidField.IsWitnessMarking.exists_arrow_pointings`: pointings of arrows
  read from a witness marking.
* `BraidedDualizability.RigidField.HomFibrePointings`: pointings of the cells over arrows, with
  good arrows and lifts of good 2-morphisms.
* `BraidedDualizability.RigidField.IsWitnessMarking.exists_homFibre_pointings`: those of the cells
  over arrows.
* `BraidedDualizability.RigidField.IsWitnessMarking.exists_pinFibre_pointings`: those of a part
  of the marked space.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismProgram.Noncompact
open CobordismGeneral.Algebras

namespace BraidedDualizability.FramedPart

section Below

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
  {Y : NUpleSimplicialSpace.{u} (n + 1)} (F : Y ⟶ X.homSpace x y) {Z : SimplicialObject SSet.{u}}
  (T : Y.zeroSlice ⟶ Z) (Ψ : Z ⟶ (pinned (X.cells 1)).obj (op ⦋1⦌))
  (hT : T ≫ Ψ = zeroSliceMap' F ≫ Reading.pinHom X x y)

include hT

/-- Along a factorisation of the pinned edges of arrows, the edge of the arrow below a point. -/
theorem edge_markedHom_objMap (a : Y.Obj) :
    ((Reading.markedHom hX x y).obj (hoCat.mk (objMap F a))).edge =
      (Ψ.app (op ⦋0⦌)).app (op ⦋0⦌) ((T.app (op ⦋0⦌)).app (op ⦋0⦌) (Y.objZero a)) := by
  refine (Reading.edge_markedHom hX _).trans (Eq.trans ?_
    (congrArg (fun s => (s.app (op ⦋0⦌)).app (op ⦋0⦌) (Y.objZero a)) hT).symm)
  exact congrArg (((Reading.pinHom X x y).app (op ⦋0⦌)).app (op ⦋0⦌))
    (congrArg (fun s => s.app (op ⦋0⦌) a)
      (F.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)).symm

/-- Along such a factorisation, the arrow of the 2-morphism below an arrow. -/
theorem arrow_markedHom_objMap {a b : Y.Obj} (d : (Y.homSpace a b).Obj) :
    HoPoint.arrow ((Reading.markedHom hX x y).map
        (hoCat.homMk (objMap (homSpaceMap F a b) d))) =
      HoArrow.map Ψ (HoArrow.map T
        (⟨Y.objZero a, Y.objZero b, SSet.π₀.mk d⟩ : HoArrow Y.zeroSlice)) := by
  refine Eq.trans ?_ (HoArrow.map_map T Ψ _).symm
  refine Eq.trans ?_ (congrArg (fun s => HoArrow.map s
    (⟨Y.objZero a, Y.objZero b, SSet.π₀.mk d⟩ : HoArrow Y.zeroSlice)) hT).symm
  refine Eq.trans ?_ (HoArrow.map_map (zeroSliceMap' F) (Reading.pinHom X x y) _)
  refine (HoPoint.arrow_map _ _).trans (congrArg (HoArrow.map _) ?_)
  refine (congrArg HoPoint.arrow (toPoints_map_homMk _ _)).trans ?_
  exact (FramedPointing.map_zeroSliceMap' F d).symm

end Below

/-- The points over a map of an arrow space, with labels, are the component of their labels, for
a name of the cells of the map. -/
theorem exists_componentInclusion_fibre {n : ℕ} {B D : NUpleSimplicialSpace.{u} (n + 2)}
    (G : D ⟶ B) {ψ : D.cells 1 ⟶ B.cells 1} (hψ : Bridge.cellsMap 1 G = ψ)
    {H : NUpleSimplicialSpace.{u} (n + 1)} (Φ : H ⟶ B.curry.obj (op ⦋1⦌))
    {E : SimplicialObject (SimplicialObject SSet.{u})} (θ : E ⟶ B.cells 1)
    {Λ : H.zeroSlice ⟶ E.obj (op ⦋1⦌)}
    (hΛ : ∀ b, Φ.app (placeIndex n b) ≫ (Reading.cellsLevel B (op ⦋1⦌)).app b =
      Λ.app b ≫ (θ.app (op ⦋1⦌)).app b) (hinc : ∀ b, IsComponentInclusion (Λ.app b)) :
    ∃ T : NUpleSimplicialSpace.zeroSlice (hoPullbackFunctor Φ ((curryMap G).app (op ⦋1⦌))) ⟶
        (hoPullbackRows θ ψ).obj (op ⦋1⦌),
      T ≫ (hoPullbackRows.fst θ ψ).app (op ⦋1⦌) =
          zeroSliceMap' (hoPullbackFunctor.fst Φ ((curryMap G).app (op ⦋1⦌))) ≫ Λ ∧
        (∀ b, IsComponentInclusion (T.app b)) ∧
        ∀ b (c : (((hoPullbackRows θ ψ).obj (op ⦋1⦌)).obj b) _⦋0⦌),
          (((hoPullbackRows.fst θ ψ).app (op ⦋1⦌)).app b).app (op ⦋0⦌) c ∈
              Set.range ((Λ.app b).app (op ⦋0⦌)) →
            c ∈ Set.range ((T.app b).app (op ⦋0⦌)) := by
  subst hψ
  exact ⟨fibreHom G Φ θ Λ hΛ, fibreHom_comp_fst G Φ θ Λ hΛ,
    isComponentInclusion_fibreHom G Φ θ hΛ hinc,
    fun _ c => mem_range_fibreHom G Φ θ hΛ hinc c⟩

/-- The same for the cells of a map of 4-fold spaces. -/
theorem exists_componentInclusion_fibreFour {B D : NUpleSimplicialSpace.{u} 4} (G : D ⟶ B)
    {ψ : D.cells 1 ⟶ B.cells 1} (hψ : Bridge.cellsMap 1 G = ψ) {H : NUpleSimplicialSpace.{u} 3}
    (Φ : H ⟶ B.curry.obj (op ⦋1⦌)) {E : SimplicialObject (SimplicialObject SSet.{u})}
    (θ : E ⟶ B.cells 1) {Λ : H.zeroSlice ⟶ E.obj (op ⦋1⦌)}
    (hΛ : ∀ b, Φ.app (placeIndex 2 b) ≫ (Reading.cellsLevel B (op ⦋1⦌)).app b =
      Λ.app b ≫ (θ.app (op ⦋1⦌)).app b) (hinc : ∀ b, IsComponentInclusion (Λ.app b)) :
    ∃ T : NUpleSimplicialSpace.zeroSlice (hoPullbackFunctor Φ ((curryMap G).app (op ⦋1⦌))) ⟶
        (hoPullbackRows θ ψ).obj (op ⦋1⦌),
      T ≫ (hoPullbackRows.fst θ ψ).app (op ⦋1⦌) =
          zeroSliceMap' (hoPullbackFunctor.fst Φ ((curryMap G).app (op ⦋1⦌))) ≫ Λ ∧
        (∀ b, IsComponentInclusion (T.app b)) ∧
        ∀ b (c : (((hoPullbackRows θ ψ).obj (op ⦋1⦌)).obj b) _⦋0⦌),
          (((hoPullbackRows.fst θ ψ).app (op ⦋1⦌)).app b).app (op ⦋0⦌) c ∈
              Set.range ((Λ.app b).app (op ⦋0⦌)) →
            c ∈ Set.range ((T.app b).app (op ⦋0⦌)) :=
  exists_componentInclusion_fibre (n := 2) G hψ Φ θ hΛ hinc

/-- A class of arrows in the target of a component inclusion whose representing points start at
the images of two points comes from one as soon as all these points are images. -/
theorem exists_arrow_eq_of_componentInclusion {Y Z : SimplicialObject SSet.{u}} {T : Y ⟶ Z}
    (hT : ∀ l, IsComponentInclusion (T.app l)) {x y : (Y _⦋0⦌) _⦋0⦌}
    (η : SSet.π₀ (mapSpace Z ((T.app (op ⦋0⦌)).app (op ⦋0⦌) x)
      ((T.app (op ⦋0⦌)).app (op ⦋0⦌) y)))
    (h : ∀ w : (Z _⦋1⦌) _⦋0⦌, edgeSource Z w ∈ Set.range ((T.app (op ⦋0⦌)).app (op ⦋0⦌)) →
      w ∈ Set.range ((T.app (op ⦋1⦌)).app (op ⦋0⦌))) :
    ∃ s : (mapSpace Y x y) _⦋0⦌, SSet.mapπ₀ (mapSpace.map T x y) (SSet.π₀.mk s) = η := by
  obtain ⟨t, rfl⟩ := η.mk_surjective
  obtain ⟨c, hc⟩ := exists_mapπ₀_eq hT t (h _ (mem_range_ends hT t).1)
  obtain ⟨s, rfl⟩ := c.mk_surjective
  exact ⟨s, hc⟩

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}

section Witness

variable {W : SimplicialObject (SimplicialObject SSet.{u + 1})}
  {σ : W _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)} {hW : IsMarked σ}
  {Φ : W ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
  {hΦ : ∀ x : levelPoint W 0, markOf (pinnedMark _) (mapPoint Φ x) =
    endMark P hP R (markOf σ x)}
  {mark : ∀ a : ℕ, levelPoint W a → markedRow P hP R hA a}

/-- **Pointings of arrows read from a witness marking.** Arrows with the edges of 1-morphisms
between two marks get pointings from these, for which the images of 2-morphisms are good, and
good 2-morphisms between them are images. -/
theorem IsWitnessMarking.exists_arrow_pointings (H : IsWitnessMarking hA σ Φ mark)
    (hgood : ∀ {a b : MarkedBicat hW} {f g : a ⟶ b} (η : f ⟶ g),
      IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) f)
        (H.pointing (hΦ := hΦ) g)
        (markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ η))
    (hfull : ∀ {a b : MarkedBicat hW} {f g : a ⟶ b}
      {θ : (witnessMap hW Φ hΦ).pseudofunctor.map f ⟶ (witnessMap hW Φ hΦ).pseudofunctor.map g},
      IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) f)
        (H.pointing (hΦ := hΦ) g) (markPoint a.mark ◁ θ) →
          ∃ η : f ⟶ g, (witnessMap hW Φ hΦ).pseudofunctor.map₂ η = θ)
    {qa qb : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌} {u v : levelHomotopyBicat P.complete.1.1}
    (hu : u = ⟨endMark P hP R qa⟩) (hv : v = ⟨endMark P hP R qb⟩) {I : Type*}
    (f : I → ((⟨qa⟩ : MarkedBicat hW) ⟶ ⟨qb⟩)) (g : I → (u ⟶ v))
    (he : ∀ i, (g i).edge = mapPoint Φ (f i).edge) :
    ∃ (p : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶ u)
      (p' : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶ v)
      (pointing : ∀ i, p' ⟶ p ≫ g i),
      IsPoint P (markedComparison P.complete) R p ∧ IsPoint P (markedComparison P.complete) R p' ∧
        (∀ i j (η : f i ⟶ f j) (ν : g i ⟶ g j),
          HoPoint.arrow ν = (HoPoint.arrow η).map (Φ.app (op ⦋1⦌)) →
            IsGood P (markedComparison P.complete) R (pointing i) (pointing j) (p ◁ ν)) ∧
        ∀ i j (ν : g i ⟶ g j),
          IsGood P (markedComparison P.complete) R (pointing i) (pointing j) (p ◁ ν) →
            ∃ η : f i ⟶ f j, HoPoint.arrow ν = (HoPoint.arrow η).map (Φ.app (op ⦋1⦌)) := by
  subst hu hv
  let G := (witnessMap hW Φ hΦ).pseudofunctor
  obtain rfl : g = fun i => G.map (f i) := funext fun i => FFT.markedArr_ext (he i)
  refine ⟨markPoint qa, markPoint qb, fun i => H.pointing (hΦ := hΦ) (f i), isPoint_markPoint qa,
    isPoint_markPoint qb, fun i j η ν h => ?_, fun i j ν h => ?_⟩
  · obtain rfl : ν = G.map₂ η := HoPoint.arrow_injective (h.trans (IsPinned.arrow_mapCell
      hW.isPinned (isMarked_levelCells P.complete.1.1).isPinned Φ (hx := rfl) (hy := rfl) η).symm)
    exact hgood η
  · obtain ⟨η, rfl⟩ := hfull h
    exact ⟨η, IsPinned.arrow_mapCell hW.isPinned (isMarked_levelCells P.complete.1.1).isPinned Φ
      (hx := rfl) (hy := rfl) η⟩

end Witness

/-- The marks of the two ends of an edge are those at its two vertices. -/
theorem markOf_ends_eq {W : SimplicialObject (SimplicialObject SSet.{u + 1})} {S : Type (u + 1)}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {w : levelPoint W 1} {s₀ s₁ : S} (h₀ : markAt σ w 0 = s₀)
    (h₁ : markAt σ w 1 = s₁) :
    markOf σ (levelMap (SimplexCategory.δ (1 : Fin 2)) w) = s₀ ∧
      markOf σ (levelMap (SimplexCategory.δ (0 : Fin 2)) w) = s₁ :=
  ⟨(congrArg (fun δ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => markOf σ (levelMap δ w))
      (by decide : SimplexCategory.δ (1 : Fin 2) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))).trans h₀,
    (congrArg (fun δ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => markOf σ (levelMap δ w))
      (by decide : SimplexCategory.δ (0 : Fin 2) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))).trans h₁⟩

/-- Along a map to labelled pins an edge has the labels of its source. -/
theorem labelsOf_app_eq {Y : SimplicialObject (SimplicialObject SSet.{u + 1})}
    {S : Type (u + 1)} {π : S → levelPoint Y 0} {a : SimplexCategoryᵒᵖ}
    {Z : SimplicialObject SSet.{u + 1}} (f : Z ⟶ (labelledPins π).obj a) (w : (Z _⦋1⦌) _⦋0⦌) :
    labelsOf ((f.app (op ⦋1⦌)).app (op ⦋0⦌) w) =
      labelsOf ((f.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeSource Z w)) :=
  ((congrArg labelsOf (congrArg (fun t => t.app (op ⦋0⦌) w)
    (f.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op))).trans (labelsOf_map _ _)).symm

/-- The mark at a vertex of a point over labelled pins is the label there. -/
theorem markAt_fibreMark {Y Z : SimplicialObject (SimplicialObject SSet.{u + 1})}
    {θ : labelledPins (endMark P hP R) ⟶ Z} {φ : Y ⟶ Z} {a : ℕ}
    (w : levelPoint (hoPullbackRows θ φ) a) (v : Fin (a + 1)) :
    markAt (fibreMark (labelMark (endMark P hP R)) θ φ) w v =
      labelsOf (mapPoint (hoPullbackRows.fst θ φ) w) v :=
  (congrArg (markOf (labelMark (endMark P hP R)))
    (levelMap_mapPoint (hoPullbackRows.fst θ φ) _ w).symm).trans
    (congrFun (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)
        (mapPoint (hoPullbackRows.fst θ φ) w))
      ((labelsLeg (endMark P hP R)).naturality (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op)) (0 : Fin 1))

/-- Pointings of the cells over the arrows between two new objects, for which their arrows are
good and good 2-morphisms are arrows. -/
abbrev HomFibrePointings {D : NUpleSimplicialSpace.{u + 1} 4} (G : D ⟶ (pointed P hP R).obj (1 : ℕ))
    (q : Fin 2 → ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) : Prop :=
  ∃ (p : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
      markedObj P.complete (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 0)))
    (p' : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
      markedObj P.complete (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 1)))
    (pointing : ∀ a : (arrowFibre (pointSpaceTarget P hP R) G (pointedHom P hP R) q).Obj,
      p' ⟶ p ≫ (markedHom P.complete _ _).obj (hoCat.mk
        (objMap (arrowFibreFst (pointSpaceTarget P hP R) G (pointedHom P hP R) q) a))),
    IsPoint P (markedComparison P.complete) R p ∧
      (∀ a b (d : ((arrowFibre (pointSpaceTarget P hP R) G (pointedHom P hP R) q).homSpace
          a b).Obj),
        IsGood P (markedComparison P.complete) R (pointing a) (pointing b)
          (p ◁ (markedHom P.complete _ _).map (hoCat.homMk (objMap (homSpaceMap
            (arrowFibreFst (pointSpaceTarget P hP R) G (pointedHom P hP R) q) a b) d)))) ∧
      ∀ a b (φ : hoCat.mk (objMap (arrowFibreFst (pointSpaceTarget P hP R) G
          (pointedHom P hP R) q) a) ⟶
          hoCat.mk (objMap (arrowFibreFst (pointSpaceTarget P hP R) G (pointedHom P hP R) q) b)),
        IsGood P (markedComparison P.complete) R (pointing a) (pointing b)
            (p ◁ (markedHom P.complete _ _).map φ) →
          ∃ d : ((arrowFibre (pointSpaceTarget P hP R) G (pointedHom P hP R) q).homSpace a b).Obj,
            hoCat.homMk (objMap (homSpaceMap
              (arrowFibreFst (pointSpaceTarget P hP R) G (pointedHom P hP R) q) a b) d) = φ

variable {D : NUpleSimplicialSpace.{u + 1} 4} (G : D ⟶ (pointed P hP R).obj (1 : ℕ))
  {θ : labelledPins (endMark P hP R) ⟶ ((pointed P hP R).obj (1 : ℕ)).cells 1}
  {ψ : D.cells 1 ⟶ ((pointed P hP R).obj (1 : ℕ)).cells 1}

/-- **Pointings of the cells over the arrows between two new objects.** -/
theorem IsWitnessMarking.exists_homFibre_pointings (hψ : Bridge.cellsMap 1 G = ψ)
    {q : Fin 2 → ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
    {Λ : ((A.obj (1 : ℕ)).homSpace (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 0))
        (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 1))).zeroSlice ⟶
      (labelledPins (endMark P hP R)).obj (op ⦋1⦌)}
    (hΛ : ∀ b, (pointedHom P hP R q).app (placeIndex 2 b) ≫
        (cellsLevel ((pointed P hP R).obj (1 : ℕ)) (op ⦋1⦌)).app b =
      Λ.app b ≫ (θ.app (op ⦋1⦌)).app b)
    (hpins : Λ ≫ (labelsToMarks (endMark P hP R)).app (op ⦋1⦌) =
      pinHom (A.obj (1 : ℕ)) (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 0))
        (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 1)))
    (hinc : ∀ b, IsComponentInclusion (Λ.app b))
    (hlab : ∀ b (y : (((labelledPins (endMark P hP R)).obj (op ⦋1⦌)).obj b) _⦋0⦌),
      y ∈ Set.range ((Λ.app b).app (op ⦋0⦌)) ↔ labelsOf y = q)
    {Φ : hoPullbackRows θ ψ ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
    (hr : Φ = hoPullbackRows.fst θ ψ ≫ labelsToMarks (endMark P hP R))
    {hW : IsMarked (fibreMark (labelMark (endMark P hP R)) θ ψ)}
    {hΦ : ∀ x : levelPoint (hoPullbackRows θ ψ) 0, markOf (pinnedMark _) (mapPoint Φ x) =
      endMark P hP R (markOf (fibreMark (labelMark (endMark P hP R)) θ ψ) x)}
    {mark : ∀ a : ℕ, levelPoint (hoPullbackRows θ ψ) a → markedRow P hP R hA a}
    (H : IsWitnessMarking hA (fibreMark (labelMark (endMark P hP R)) θ ψ) Φ mark)
    (hgood : ∀ {a b : MarkedBicat hW} {f g : a ⟶ b} (η : f ⟶ g),
      IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) f)
        (H.pointing (hΦ := hΦ) g)
        (markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ η))
    (hfull : ∀ {a b : MarkedBicat hW} {f g : a ⟶ b}
      {ν : (witnessMap hW Φ hΦ).pseudofunctor.map f ⟶ (witnessMap hW Φ hΦ).pseudofunctor.map g},
      IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) f)
        (H.pointing (hΦ := hΦ) g) (markPoint a.mark ◁ ν) →
          ∃ η : f ⟶ g, (witnessMap hW Φ hΦ).pseudofunctor.map₂ η = ν) :
    HomFibrePointings G q := by
  subst hr
  obtain ⟨T, hT₁, hTinc, hTrange⟩ : ∃ T : NUpleSimplicialSpace.zeroSlice
      (arrowFibre (pointSpaceTarget P hP R) G (pointedHom P hP R) q) ⟶
        (hoPullbackRows θ ψ).obj (op ⦋1⦌),
      T ≫ (hoPullbackRows.fst θ ψ).app (op ⦋1⦌) = zeroSliceMap'
          (arrowFibreFst (pointSpaceTarget P hP R) G (pointedHom P hP R) q) ≫ Λ ∧
        (∀ b, IsComponentInclusion (T.app b)) ∧
        ∀ b (c : (((hoPullbackRows θ ψ).obj (op ⦋1⦌)).obj b) _⦋0⦌),
          (((hoPullbackRows.fst θ ψ).app (op ⦋1⦌)).app b).app (op ⦋0⦌) c ∈
              Set.range ((Λ.app b).app (op ⦋0⦌)) →
            c ∈ Set.range ((T.app b).app (op ⦋0⦌)) := by
    exact exists_componentInclusion_fibreFour G hψ (pointedHom P hP R q) θ hΛ hinc
  let F₃ := arrowFibreFst (pointSpaceTarget P hP R) G (pointedHom P hP R) q
  let W₃ := arrowFibre (pointSpaceTarget P hP R) G (pointedHom P hP R) q
  let W := hoPullbackRows θ ψ
  let Φ := hoPullbackRows.fst θ ψ ≫ labelsToMarks (endMark P hP R)
  have hT : T ≫ Φ.app (op ⦋1⦌) = zeroSliceMap' F₃ ≫ pinHom (A.obj (1 : ℕ))
      (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 0))
      (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 1)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hT₁).trans
      ((Category.assoc _ _ _).trans (congrArg (zeroSliceMap' F₃ ≫ ·) hpins)))
  let t : W₃.Obj → levelPoint W 1 := fun a =>
    (T.app (op ⦋0⦌)).app (op ⦋0⦌) (W₃.objZero a)
  have hlabels : ∀ (b : SimplexCategoryᵒᵖ) (y : ((zeroSlice W₃).obj b) _⦋0⦌),
      labelsOf ((((hoPullbackRows.fst θ ψ).app (op ⦋1⦌)).app b).app (op ⦋0⦌)
        ((T.app b).app (op ⦋0⦌) y)) = q := fun b y => by
    refine (hlab b _).1 ⟨((zeroSliceMap' F₃).app b).app (op ⦋0⦌) y, ?_⟩
    exact (congrArg (fun s => (s.app b).app (op ⦋0⦌) y) hT₁).symm
  have hends : ∀ (a : W₃.Obj) (v : Fin 2),
      markAt (fibreMark (labelMark (endMark P hP R)) θ ψ) (t a) v = q v :=
    fun a v => (markAt_fibreMark (t a) v).trans (congrFun (hlabels _ _) v)
  have hf₀ := fun a => markOf_ends_eq (hends a 0) (hends a 1)
  let f : W₃.Obj → ((⟨q 0⟩ : MarkedBicat hW) ⟶ ⟨q 1⟩) := fun a =>
    { edge := t a
      start_eq := (hf₀ a).1
      end_eq := (hf₀ a).2 }
  obtain ⟨p, p', pointing, hp, -, hg, hf⟩ := H.exists_arrow_pointings (hW := hW) (hΦ := hΦ)
    hgood hfull (markedObj_markedEnd_endMark (q 0)) (markedObj_markedEnd_endMark (q 1)) f
    (fun a => (markedHom P.complete _ _).obj (hoCat.mk (objMap F₃ a)))
    fun a => edge_markedHom_objMap P.complete F₃ T (Φ.app (op ⦋1⦌)) hT a
  refine ⟨p, p', pointing, hp, fun a b d => ?_, fun a b φ hφ => ?_⟩
  · exact hg a b (SSet.mapπ₀ (mapSpace.map T _ _) (SSet.π₀.mk d)) _
      (arrow_markedHom_objMap P.complete F₃ T (Φ.app (op ⦋1⦌)) hT (a := a) (b := b) d)
  · obtain ⟨η, hη⟩ := hf a b _ hφ
    obtain ⟨d, hd⟩ := exists_arrow_eq_of_componentInclusion hTinc
      (x := W₃.objZero a) (y := W₃.objZero b) η fun w hw => by
        obtain ⟨y, hy⟩ := hw
        refine hTrange _ w ((hlab _ _).2 ?_)
        refine (labelsOf_app_eq ((hoPullbackRows.fst θ ψ).app (op ⦋1⦌)) w).trans ?_
        rw [← hy]
        exact hlabels _ y
    have := faithful_markedHom P.complete (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 0))
      (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 1))
    refine ⟨d, (markedHom P.complete _ _).map_injective (HoPoint.arrow_injective
      ((arrow_markedHom_objMap P.complete F₃ T (Φ.app (op ⦋1⦌)) hT
        (a := a) (b := b) d).trans (Eq.trans ?_ hη.symm)))⟩
    exact congrArg (fun k => HoArrow.map (Φ.app (op ⦋1⦌))
      (⟨t a, t b, k⟩ : HoArrow (W _⦋1⦌))) hd

section Part

/-- For a map of functors along the pointed space, under another name of the pointed space. -/
theorem IsWitnessMarking.exists_homFibre_pointings_comp
    {B M D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (hB : B = pointed P hP R) {μ : M ⟶ B}
    {μ' : M ⟶ pointed P hP R} (hμ : HEq μ μ') (ι : D ⟶ M)
    {θ : labelledPins (endMark P hP R) ⟶ (B.obj (1 : ℕ)).cells 1}
    {θ' : labelledPins (endMark P hP R) ⟶ ((pointed P hP R).obj (1 : ℕ)).cells 1} (hθ : HEq θ θ')
    {q : Fin 2 → ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
    {Λ : ((A.obj (1 : ℕ)).homSpace (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 0))
        (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 1))).zeroSlice ⟶
      (labelledPins (endMark P hP R)).obj (op ⦋1⦌)}
    (hΛ : ∀ b, (pointedHom P hP R q).app (placeIndex 2 b) ≫
        (cellsLevel ((pointed P hP R).obj (1 : ℕ)) (op ⦋1⦌)).app b =
      Λ.app b ≫ (θ'.app (op ⦋1⦌)).app b)
    (hpins : Λ ≫ (labelsToMarks (endMark P hP R)).app (op ⦋1⦌) =
      pinHom (A.obj (1 : ℕ)) (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 0))
        (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 1)))
    (hinc : ∀ b, IsComponentInclusion (Λ.app b))
    (hlab : ∀ b (y : (((labelledPins (endMark P hP R)).obj (op ⦋1⦌)).obj b) _⦋0⦌),
      y ∈ Set.range ((Λ.app b).app (op ⦋0⦌)) ↔ labelsOf y = q)
    {ψ : (D.obj (1 : ℕ)).cells 1 ⟶ (B.obj (1 : ℕ)).cells 1}
    (hψ : ψ = Bridge.cellsMap 1 (ι.app (1 : ℕ)) ≫ Bridge.cellsMap 1 (μ.app (1 : ℕ)))
    {Φ : hoPullbackRows θ ψ ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
    (hr : Φ = hoPullbackRows.fst θ ψ ≫ labelsToMarks (endMark P hP R))
    {hW : IsMarked (fibreMark (labelMark (endMark P hP R)) θ ψ)}
    {hΦ : ∀ x : levelPoint (hoPullbackRows θ ψ) 0, markOf (pinnedMark _) (mapPoint Φ x) =
      endMark P hP R (markOf (fibreMark (labelMark (endMark P hP R)) θ ψ) x)}
    {mark : ∀ a : ℕ, levelPoint (hoPullbackRows θ ψ) a → markedRow P hP R hA a}
    (H : IsWitnessMarking hA (fibreMark (labelMark (endMark P hP R)) θ ψ) Φ mark)
    (hgood : ∀ {a b : MarkedBicat hW} {f g : a ⟶ b} (η : f ⟶ g),
      IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) f)
        (H.pointing (hΦ := hΦ) g)
        (markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ η))
    (hfull : ∀ {a b : MarkedBicat hW} {f g : a ⟶ b}
      {ν : (witnessMap hW Φ hΦ).pseudofunctor.map f ⟶ (witnessMap hW Φ hΦ).pseudofunctor.map g},
      IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) f)
        (H.pointing (hΦ := hΦ) g) (markPoint a.mark ◁ ν) →
          ∃ η : f ⟶ g, (witnessMap hW Φ hΦ).pseudofunctor.map₂ η = ν) :
    HomFibrePointings ((ι ≫ μ').app (1 : ℕ)) q := by
  subst hB hμ hθ
  exact IsWitnessMarking.exists_homFibre_pointings _
    ((cellsMap_comp (ι.app (1 : ℕ)) (μ.app (1 : ℕ))).trans hψ.symm) hΛ hpins hinc hlab hr H
    hgood hfull

variable {θ : labelledPins (endMark P hP R) ⟶
    ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ markedSpace P hP R hA}
  {hW : IsMarked (pinFibreMark hA θ)} {hW' : IsMarked (pinFibreOverMark hA θ ι)}

include hW' in
/-- **Pointings of a part of the marked space over the arrows between new objects.** -/
theorem IsWitnessMarking.exists_pinFibre_pointings
    (H : IsWitnessMarking hA (pinFibreMark hA θ) (fibrePinned hA θ) (fibreRow hA θ))
    (hpath : ∀ {a b : MarkedBicat hW} (f₀ f₁ : a ⟶ b) (φ : f₀ ⟶ f₁)
      (R' : (Δ[1] : SSet.{u + 1}) ⟶ ((pinFibre hA θ) _⦋1⦌) _⦋0⦌),
      intervalVertex 0 ≫ R' = SSet.const f₀.edge → intervalVertex 1 ≫ R' = SSet.const f₁.edge →
      HoPoint.arrow φ = (pathArrow R').map (constMap ((pinFibre hA θ) _⦋1⦌)) →
      H.pointing (hΦ := markOf_fibrePinned hA θ) f₁ =
        H.pointing (hΦ := markOf_fibrePinned hA θ) f₀ ≫ markPoint a.mark ◁
          (witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).pseudofunctor.map₂ φ)
    (hcell : ∀ {a b : MarkedBicat hW} {s t : a ⟶ b} (μ : s ⟶ t)
      (c : (((pinFibre hA θ) _⦋1⦌) _⦋1⦌) _⦋0⦌), HoPoint.arrow μ = HoArrow.ofEdge c →
        (c ∈ cellsPreimage (pinFibreSnd hA θ) (goodMarked P hP R hA) ↔
          IsGood P (markedComparison P.complete) R
            (H.pointing (hΦ := markOf_fibrePinned hA θ) s)
            (H.pointing (hΦ := markOf_fibrePinned hA θ) t)
            (markPoint a.mark ◁ (witnessMap hW (fibrePinned hA θ)
              (markOf_fibrePinned hA θ)).pseudofunctor.map₂ μ)))
    (hinc : ∀ a b, IsComponentInclusion (((pinFibreIncl hA θ ι).app a).app b))
    (hrange : ∀ c : (((pinFibre hA θ) _⦋1⦌) _⦋1⦌) _⦋0⦌,
      edgeSource ((pinFibre hA θ) _⦋1⦌) c ∈
        Set.range ((((pinFibreIncl hA θ ι).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
      edgeTarget ((pinFibre hA θ) _⦋1⦌) c ∈
        Set.range ((((pinFibreIncl hA θ ι).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
      (c ∈ Set.range ((((pinFibreIncl hA θ ι).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) ↔
        c ∈ cellsPreimage (pinFibreSnd hA θ) (goodMarked P hP R hA)))
    {q : Fin 2 → ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
    {Λ : ((A.obj (1 : ℕ)).homSpace (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 0))
        (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 1))).zeroSlice ⟶
      (labelledPins (endMark P hP R)).obj (op ⦋1⦌)}
    (hΛ : ∀ b, (pointedHom P hP R q).app (placeIndex 2 b) ≫
        (cellsLevel ((pointed P hP R).obj (1 : ℕ)) (op ⦋1⦌)).app b =
      Λ.app b ≫ (θ.app (op ⦋1⦌)).app b)
    (hpins : Λ ≫ (labelsToMarks (endMark P hP R)).app (op ⦋1⦌) =
      pinHom (A.obj (1 : ℕ)) (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 0))
        (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 1)))
    (hlinc : ∀ b, IsComponentInclusion (Λ.app b))
    (hlab : ∀ b (y : (((labelledPins (endMark P hP R)).obj (op ⦋1⦌)).obj b) _⦋0⦌),
      y ∈ Set.range ((Λ.app b).app (op ⦋0⦌)) ↔ labelsOf y = q) :
    HomFibrePointings ((ι ≫ markedSpaceι P hP R hA).app (1 : ℕ)) q := by
  refine IsWitnessMarking.exists_homFibre_pointings_comp (hA := hA)
    (B := repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)))
    (μ := markedPartι (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)))
      (markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)))
    (μ' := markedSpaceι P hP R hA) rfl HEq.rfl ι (θ := θ) (θ' := θ) HEq.rfl hΛ hpins hlinc hlab
    (ψ := Bridge.cellsMap 1 (ι.app (1 : ℕ)) ≫ markedCellsMap P hP R hA) rfl
    (Φ := pinFibreIncl hA θ ι ≫ fibrePinned hA θ) ?hr
    (hW := hW') (hΦ := markOf_pinFibreIncl_fibrePinned) (mark := ?mark) ?H ?good ?full
  case mark => exact fun a w => fibreRow hA θ a (mapPoint (pinFibreIncl hA θ ι) w)
  case hr =>
    with_reducible
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ labelsToMarks (endMark P hP R)) pinFibreIncl_pinFibrePin)
  case H => with_reducible exact H.precomp _ markOf_pinFibreIncl
  case good =>
    with_reducible exact fun η => H.isGood_map₂_pinFibreIncl hpath hcell hinc hrange η
  case full =>
    with_reducible
      exact fun hν => H.exists_map₂_eq_pinFibreIncl hpath hcell hinc hrange
        (fun _ _ β => exists_map₂_witnessMap_fibre_eq hA θ β) hν

end Part

end BraidedDualizability.RigidField

end
