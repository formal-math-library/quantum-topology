import Canon.TangleGeneral.Local.Proofs.PointedTensor
import Canon.TangleGeneral.Values.Proofs.BirthPath.Edge
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.AlignedBirths
import Canon.TangleGeneral.Values.Proofs.Pointed.Components

/-!
# Configurations from pairs of fillers

A pair of fillers of a maximum and of the birth above it gives, over the old data of the maximum,
a map out of the configuration whose long box is, up to a path, the value at the far end of the
cell of paths.

## Main definitions

* `TangleGeneral.Values.farCell`: the cell at the far end.
* `TangleGeneral.Values.longValue`: the long box of the configuration over the cube.

## Main results

* `TangleGeneral.Values.exists_reading_of_pair`: a vertex read as the boundary of a path.
* `TangleGeneral.Values.mk_precomp_insertAt_eq`: the ends of a path lie in one component.
* `TangleGeneral.Values.exists_region_of_pair`: **configurations from pairs of fillers.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open HigherCat.Bridge
open SSet.modelCategoryQuillen
open CobordismLow.Local (hullBoundary pairRegion pairOld pairOld_le_long pairLong_le
  longVertices)
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open CobordismGeneral.Generation (cubeBox cubeIndex cubeOld cubeRegion cubeFaces cubeOld_le
  cubeCell_le cubeLong_le)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (relBoundary)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Values

section Pair

variable {J : Type} [SmallCategory J] {Z O B R₁ R D A B' : J ⥤ SSet.{0}} {i₀ : O ⟶ B}
  {bd : O ⟶ R₁} {r₁ : R₁ ⟶ R} {cell : B ⟶ R} {r : R ⟶ D} {i : A ⟶ B'}

/-- **A vertex read as the boundary of a path.**  If over a configuration `a` the fillers are read
through `G`, up to homotopy, as fillers of the near end with the values `c` at the far one, a pair
of fillers over `a` gives a vertex of `G` whose near end extends with `c`. -/
theorem exists_reading_of_pair (hZ : IsInjectivelyFibrant Z) [Mono r] (sq : IsPushout bd i₀ r₁ cell)
    {Q : SSet.{0}} {β : Q ⟶ mapSpace A Z} {φ : pullback β (mapSpace.precomp i Z) ⟶ mapSpace R Z}
    (a : Q _⦋0⦌) {G : SSet.{0}}
    {e : G ⟶ pullback (mapSpace.precomp i Z) (SSet.const (X := Δ[0]) (β.app _ a))}
    (he : Canon.IsWeakEquivalence e) {c : (mapSpace R₁ Z) _⦋0⦌}
    {read : G ⟶ pullback (mapSpace.precomp i₀ Z)
      (SSet.const (X := Δ[0]) ((mapSpace.precomp bd Z).app _ c))}
    (hψ : Canon.IsHomotopic (e ≫ fillersAt i β a ≫ φ) (read ≫ withFarEnd sq c))
    (hpair : ∃ z, (pullback.fst φ (mapSpace.precomp r Z) ≫
      pullback.fst β (mapSpace.precomp i Z)).app (op ⦋0⦌) z = a) :
    ∃ (y : G _⦋0⦌) (d : (mapSpace D Z) _⦋0⦌),
      (mapSpace.precomp (r₁ ≫ r) Z).app _ d = c ∧
        (mapSpace.precomp (cell ≫ r) Z).app _ d = (read ≫ pullback.fst _ _).app _ y := by
  obtain ⟨z, hz⟩ := hpair
  have := Canon.mapSpace.kanComplex (X := R) hZ
  have := Canon.mapSpace.fibration_precomp r hZ
  let f := (pullback.fst φ (mapSpace.precomp r Z)).app _ z
  let g := (pullback.snd φ (mapSpace.precomp r Z)).app _ z
  have hfa : (pullback.fst β (mapSpace.precomp i Z)).app _ f = a := by
    rw [← hz, NatTrans.comp_app_apply]
  have hb : (mapSpace.precomp i Z).app _ ((pullback.snd β (mapSpace.precomp i Z)).app _ f) =
      β.app _ a := by
    rw [← NatTrans.comp_app_apply, ← pullback.condition, NatTrans.comp_app_apply, hfa]
  let F : (pullback (mapSpace.precomp i Z) (SSet.const (X := Δ[0]) (β.app _ a)) : SSet.{0}) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift
      (SSet.const (X := Δ[0]) ((pullback.snd β (mapSpace.precomp i Z)).app _ f)) (𝟙 _)
      (by rw [SSet.const_comp, hb, Category.id_comp]))
  have hF : (fillersAt i β a).app _ F = f := by
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
    · rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Category.assoc, pullback.lift_fst,
        pullback.lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_symm_zero, SSet.const_comp, hfa]
    · rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Category.assoc, pullback.lift_snd,
        pullback.lift_fst, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨q, hq⟩ := ((HigherCat.Bridge.isWeakEquivalence_iff _).1 he).bijective_mapπ₀.2
    (SSet.π₀.mk F)
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective q
  rw [SSet.mapπ₀_mk] at hq
  have hg : (mapSpace.precomp r Z).app _ g = φ.app _ f := by
    rw [← NatTrans.comp_app_apply, ← pullback.condition, NatTrans.comp_app_apply]
  have hclass : SSet.π₀.mk ((read ≫ withFarEnd sq c).app _ y) =
      SSet.π₀.mk ((mapSpace.precomp r Z).app _ g) := by
    have h := congrArg (SSet.mapπ₀ (fillersAt i β a ≫ φ)) hq
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, NatTrans.comp_app_apply _ φ _ F, hF, ← hg,
      ← NatTrans.comp_app_apply] at h
    exact (hψ.π₀_mk_eq y).symm.trans h
  obtain ⟨d, hd⟩ := (mk_mem_range_mapπ₀_iff (mapSpace.precomp r Z) _).1
    ⟨SSet.π₀.mk g, by rw [SSet.mapπ₀_mk, hclass]⟩
  refine ⟨y, d, ?_, ?_⟩
  · rw [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, hd, ← NatTrans.comp_app_apply,
      Category.assoc, withFarEnd_far, SSet.comp_const, SSet.const_app]
    exact map_const_self c
  · rw [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, hd, ← NatTrans.comp_app_apply,
      Category.assoc, withFarEnd_near]

/-- **The ends of a path lie in one component.** -/
theorem mk_precomp_insertAt_eq {X : J ⥤ SSet.{0}}
    (d : (mapSpace (X ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌) (u v : (Δ[1] : SSet.{0}) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp (Local.insertAt X u) Z).app _ d) =
      SSet.π₀.mk ((mapSpace.precomp (Local.insertAt X v) Z).app _ d) := by
  let w : (Δ[1] : SSet.{0}) ⟶ mapSpace X Z :=
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const d) ≫ Local.member X Z Δ[1]
  have key : ∀ t, w.app (op ⦋0⦌) t = (mapSpace.precomp (Local.insertAt X t) Z).app _ d := by
    intro t
    rw [← member_app_vertex t d, NatTrans.comp_app_apply]
    exact congrArg _ (Prod.ext rfl (map_const_self d))
  have h := congrArg (SSet.mapπ₀ w) (Subsingleton.elim (SSet.π₀.mk u) (SSet.π₀.mk v))
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, key, key] at h

end Pair

variable {N : ℕ} (a : Fin N → SimplexCategory)

/-- The cell at the far end, in the boundary relative to that end. -/
def farCell (e : Fin 2) :
    HigherCat.representable.{0} a ⟶ (relBoundary a (endPart e)).toDiagram :=
  (pointParamsIso _).hom ≫ nearCell a (Subfunctor.toRange (edgeVertex e))

/-- The cell at the far end is the copy there. -/
theorem farCell_ι (e : Fin 2) :
    farCell a e ≫ (relBoundary a (endPart e)).ι =
      Local.insertAt _ (SSet.stdSimplex.obj₀Equiv.symm e) :=
  rfl

/-- The cell at the other end is the copy there. -/
theorem otherEndCell_ι (e : Fin 2) :
    otherEndCell a e ≫ (relBoundary a (SSet.boundary 1)).ι =
      Local.insertAt _ (SSet.stdSimplex.obj₀Equiv.symm (1 - e)) :=
  rfl

variable {j : ℕ} {Z : Diagram (j + 2)}

/-- The long box of the configuration over the cube. -/
def longValue (j : ℕ) :
    HigherCat.representable.{0} (cubeIndex (j + 2)) ⟶ (shape (cubeRegion j)).toDiagram :=
  cellCorep (cubeIndex (j + 2)) ≫ faceBox (cubeBox j longVertices) cubeBox_long.1 ≫
    shapeMap (cubeLong_le j)

variable {Q : SSet.{0}}
  {β : Q ⟶ mapSpace (HigherCat.representableBoundary (cubeIndex (j + 2))) Z}
  {φ : pullback β (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z) ⟶
    mapSpace (relBoundary (cubeIndex (j + 2)) (SSet.boundary 1)).toDiagram Z}
  (v : Q _⦋0⦌) {o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌}
  (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z) (hc : SatisfiesCSS Z (Fin.last (j + 1)))
  {u : regionOver o ⟶ pullback
    (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z)
    (SSet.const (X := Δ[0]) (β.app _ v))} (hu : Canon.IsWeakEquivalence u)
  (e : Fin 2) {c : (mapSpace (relBoundary (cubeIndex (j + 2)) (endPart e)).toDiagram Z) _⦋0⦌}
  (hc₀ : (mapSpace.precomp (boundaryCorner j) Z).app _ ((mapSpace.precomp (faceBoxBoundary
    (cubeBox j longVertices) fun G hG ↦ (cubeBox_long.2.1 G).2 hG) Z).app _ o) =
      (mapSpace.precomp (otherEndBoundary (cubeIndex (j + 2)) e) Z).app _ c)
  (hψ : Canon.IsHomotopic
    (u ≫ fillersAt (HigherCat.representableBoundaryι (cubeIndex (j + 2))) β v ≫ φ)
    (regionLong o ≫ fillersMap (boundaryCorner_ι j) hc₀ ≫
      withFarEnd (isPushout_otherEnd (cubeIndex (j + 2)) e) c))
  (hpair : ∃ z, (pullback.fst φ
      (mapSpace.precomp (relBoundary (cubeIndex (j + 2)) (SSet.boundary 1)).ι Z) ≫
        pullback.fst β (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z)
      ).app (op ⦋0⦌) z = v)

include hf hu hψ hpair in
/-- **Configurations from pairs of fillers.**  A pair of fillers over a configuration gives, over
its old data, a map out of the configuration whose long box is up to a path the value at the far
end. -/
theorem exists_region_of_pair :
    ∃ y : (mapSpace (shape (cubeRegion j)).toDiagram Z) _⦋0⦌,
      (mapSpace.precomp (shapeMap ((cubeOld_le j).trans (cubeCell_le j))) Z).app _ y = o ∧
        SSet.π₀.mk ((mapSpace.precomp (longValue j) Z).app _ y) =
          SSet.π₀.mk ((mapSpace.precomp (farCell (cubeIndex (j + 2)) e) Z).app _ c) := by
  obtain ⟨y, d, hd₁, hd₂⟩ := exists_reading_of_pair hf
    (isPushout_otherEnd (cubeIndex (j + 2)) e) v hu
    (read := regionLong o ≫ fillersMap (boundaryCorner_ι j) hc₀)
    (by rw [Category.assoc]; exact hψ) hpair
  refine ⟨(pullback.fst (mapSpace.precomp (shapeMap ((cubeOld_le j).trans (cubeCell_le j))) Z)
    (SSet.const (X := Δ[0]) o)).app _ y, ?_, ?_⟩
  · rw [← NatTrans.comp_app_apply, pullback.condition, SSet.comp_const, SSet.const_app]
    exact map_const_self o
  have hlong : ((regionLong o ≫ fillersMap (boundaryCorner_ι j) hc₀) ≫ pullback.fst _ _) =
      pullback.fst _ _ ≫ mapSpace.precomp (longValue j) Z := by
    rw [longValue, Canon.mapSpace.precomp_comp]
    simp [regionLong, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]
  rw [← NatTrans.comp_app_apply, ← hlong, ← hd₂, ← hd₁, otherEndCell_ι,
    ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, Local.Sub.homOfLE_ι, farCell_ι]
  exact mk_precomp_insertAt_eq d _ _

end TangleGeneral.Values
