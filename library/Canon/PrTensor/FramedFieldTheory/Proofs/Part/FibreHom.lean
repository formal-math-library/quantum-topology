/-
Arrows over a space mapped into its homotopy fibre products over labelled pinned edges.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFibre
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFaithful
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFibre
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedHom

/-!
# Arrows over a space, in fibre products over labelled pinned edges

Let `Φ` map a space of arrows to the first level of `B`, and let labels `Λ` of its points read
this map at one place as cells. Then the points over `G : D ⟶ B` map to the homotopy fibre
product of the cells of `B` and of `D`, by a component inclusion onto the points with such labels.

## Main definitions and results

* `BraidedDualizability.FramedPart.fibreHom`: the map.
* `BraidedDualizability.FramedPart.isComponentInclusion_fibreHom`, `mem_range_fibreHom`
* `BraidedDualizability.FramedPart.isComponentInclusion_labelledHom`, `mem_range_labelledHom`: the
  labels of arrows between the images of new objects.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.Algebras BraidedDualizability.Reading CobordismProgram.Noncompact
open CobordismLow.DualLink

noncomputable section

namespace BraidedDualizability.FramedPart

/-- A constant point followed by a map has the value of the map at each vertex. -/
theorem const_comp_app_vertex {X Y : SSet.{u}} (c : X _⦋0⦌) (h : X ⟶ Y)
    (t : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ((SSet.const c : Δ[0] ⟶ X) ≫ h).app (op ⦋0⦌) t = h.app (op ⦋0⦌) c :=
  (congrArg (fun u : Δ[0] ⟶ Y => u.app (op ⦋0⦌) t) (SSet.const_comp c h)).trans
    (const_app_vertex _ t)

section Comparison

variable {n : ℕ} {B D : NUpleSimplicialSpace.{u} (n + 2)} (G : D ⟶ B)
  {H : NUpleSimplicialSpace.{u} (n + 1)} (Φ : H ⟶ B.curry.obj (op ⦋1⦌))
  {E : SimplicialObject (SimplicialObject SSet.{u})} (θ : E ⟶ B.cells 1)
  (Λ : H.zeroSlice ⟶ E.obj (op ⦋1⦌))
  (hΛ : ∀ b, Φ.app (placeIndex n b) ≫ (cellsLevel B (op ⦋1⦌)).app b =
    Λ.app b ≫ (θ.app (op ⦋1⦌)).app b)

/-- The first level of a map, read as cells at one place. -/
theorem curryMap_comp_cellsLevel (a : SimplexCategoryᵒᵖ) :
    Functor.whiskerLeft (onePlace n).op ((curryMap G).app a) ≫ cellsLevel B a =
      cellsLevel D a ≫ (Bridge.cellsMap 1 G).app a := by
  refine (Iso.comp_inv_eq ((cellsPlace B).app a)).2 ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (cellsLevel D a ≫ ·)
    (congrArg (fun t => t.app a) (cellsMap_comp_cellsPlace G)).symm)
  exact (((cellsPlace D).app a).inv_hom_id_assoc _).symm

/-- **The points over `G` of an arrow, with their labels.** -/
def fibreHom : NUpleSimplicialSpace.zeroSlice (hoPullbackFunctor Φ ((curryMap G).app (op ⦋1⦌))) ⟶
    (hoPullbackRows θ (Bridge.cellsMap 1 G)).obj (op ⦋1⦌) :=
  hoPullbackFunctor.map (f := Functor.whiskerLeft (onePlace n).op Φ)
    (g := Functor.whiskerLeft (onePlace n).op ((curryMap G).app (op ⦋1⦌)))
    (f' := θ.app (op ⦋1⦌)) (g' := (Bridge.cellsMap 1 G).app (op ⦋1⦌))
    Λ (cellsLevel D (op ⦋1⦌)) (cellsLevel B (op ⦋1⦌)) (NatTrans.ext (funext hΛ))
    (curryMap_comp_cellsLevel G _)

/-- Its labelled pin is the label of the arrow. -/
theorem fibreHom_comp_fst :
    fibreHom G Φ θ Λ hΛ ≫ (hoPullbackRows.fst θ (Bridge.cellsMap 1 G)).app (op ⦋1⦌) =
      zeroSliceMap' (hoPullbackFunctor.fst Φ ((curryMap G).app (op ⦋1⦌))) ≫ Λ :=
  hoPullbackFunctor.map_fst _ _ _ _ _

variable {Λ} (hinc : ∀ b, IsComponentInclusion (Λ.app b))
include hinc

/-- It is a component inclusion at every level. -/
theorem isComponentInclusion_fibreHom (b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion ((fibreHom G Φ θ Λ hΛ).app b) := by
  have := isIso_cellsLevel_app D (op ⦋1⦌) b
  have := isIso_cellsLevel_app B (op ⦋1⦌) b
  exact (hinc b).hoPullback_map (.of_isIso _) (.of_isIso _) (hΛ b)
    (congrArg (fun t => t.app b) (curryMap_comp_cellsLevel G (op ⦋1⦌)))

/-- **It reaches every point whose pin is a label of an arrow.** -/
theorem mem_range_fibreHom {b : SimplexCategoryᵒᵖ}
    (c : (((hoPullbackRows θ (Bridge.cellsMap 1 G)).obj (op ⦋1⦌)).obj b) _⦋0⦌)
    (hc : (((hoPullbackRows.fst θ (Bridge.cellsMap 1 G)).app (op ⦋1⦌)).app b).app (op ⦋0⦌) c ∈
      Set.range ((Λ.app b).app (op ⦋0⦌))) :
    c ∈ Set.range (((fibreHom G Φ θ Λ hΛ).app b).app (op ⦋0⦌)) := by
  have iD := isIso_cellsLevel_app D (op ⦋1⦌) b
  have := isIso_cellsLevel_app B (op ⦋1⦌) b
  let f := (θ.app (op ⦋1⦌)).app b
  let g := ((Bridge.cellsMap 1 G).app (op ⦋1⦌)).app b
  obtain ⟨ψ, hψ⟩ := (hinc b).exists_lift_hoPullback (IsComponentInclusion.of_isIso _)
    (IsComponentInclusion.of_isIso _) (hΛ b)
    (congrArg (fun t => t.app b) (curryMap_comp_cellsLevel G (op ⦋1⦌)))
    (SSet.const c : Δ[0] ⟶ hoPullback f g)
    (fun t => (const_comp_app_vertex c _ t).symm ▸ hc)
    (fun t => (epi_iff_surjective _).1 (inferInstance : Epi
      (((cellsLevel D (op ⦋1⦌)).app b).app (op ⦋0⦌))) _)
  refine ⟨SSet.yonedaEquiv ψ, ?_⟩
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hψ).trans (SSet.yonedaEquiv_const c))

end Comparison

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J) (q : Fin 2 → (Q.obj j) _⦋0⦌)

/-- A pair of labels is a component of the pairs of labels. -/
theorem isComponentInclusion_labelsPoint (b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion ((labelsPoint (n := n) (Q := Q) j q).app b) where
  injective l _ _ _ := SSet.stdSimplex.objEquiv.injective
      (Subsingleton.elim (α := l.unop ⟶ ⦋0⦌) _ _)
  mem_range := fun {m} _ _ ⟨x, hx⟩ =>
    ⟨(Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op x, hx⟩

/-- The labels of an arrow are a component inclusion at every level. -/
theorem isComponentInclusion_labelledHom (b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion ((labelledHom g j q).app b) := by
  have := isIso_cellsLevel_app (A.obj j) (op ⦋1⦌) b
  have := isIso_endsBack_app (A.obj j) b
  exact (IsComponentInclusion.of_isIso _).hoPullback_map (isComponentInclusion_labelsPoint j q b)
    (.of_isIso _) (congrArg (fun t => t.app b) (ends_comp_endsBack (A.obj j)))
    (congrArg (fun t => t.app b) (objPoints_comp_endsBack_labels g j q))

/-- Every pinned edge with two given labels is that of an arrow. -/
theorem mem_range_labelledHom {b : SimplexCategoryᵒᵖ}
    (e : (((labelledPins (objectMark g j)).obj (op ⦋1⦌)).obj b) _⦋0⦌) (he : labelsOf e = q) :
    e ∈ Set.range (((labelledHom g j q).app b).app (op ⦋0⦌)) := by
  have iX := isIso_cellsLevel_app (A.obj j) (op ⦋1⦌) b
  have := isIso_endsBack_app (A.obj j) b
  let f := ((vertexLeg ((A.obj j).cells 1)).app (op ⦋1⦌)).app b
  let g' := ((labelLeg (objectMark g j)).app (op ⦋1⦌)).app b
  obtain ⟨ψ, hψ⟩ := (IsComponentInclusion.of_isIso
      ((cellsLevel (A.obj j) (op ⦋1⦌)).app b)).exists_lift_hoPullback
    (isComponentInclusion_labelsPoint j q b) (IsComponentInclusion.of_isIso _)
    (congrArg (fun t => t.app b) (ends_comp_endsBack (A.obj j)))
    (congrArg (fun t => t.app b) (objPoints_comp_endsBack_labels g j q))
    (SSet.const e : Δ[0] ⟶ hoPullback f g')
    (fun t => (epi_iff_surjective _).1 (inferInstance : Epi
      (((cellsLevel (A.obj j) (op ⦋1⦌)).app b).app (op ⦋0⦌))) _)
    (fun t => ⟨t, (const_app_vertex _ t).trans (he.symm.trans
      (const_comp_app_vertex e (hoPullback.snd f g') t).symm)⟩)
  refine ⟨SSet.yonedaEquiv ψ, ?_⟩
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hψ).trans (SSet.yonedaEquiv_const e))

end BraidedDualizability.FramedPart

end
