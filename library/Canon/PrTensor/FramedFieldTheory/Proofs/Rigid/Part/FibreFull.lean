/-
Fullness of the witness map of the points over the pins.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFaithful
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreVertices
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreWitness

/-!
# Cells of the points over the pins

The marked space is cartesian over the vertices on the row of 1-morphisms of the pointed cells,
and labels are determined by the marks of the sides. So the map of the points over the pins to
the pinned cells is bijective on the 2-morphisms between any two 1-morphisms.

* `BraidedDualizability.FramedPart.bijective_map₂_of_space_eq_comp`,
  `bijective_mapπ₀_markedFibre_fst`: the general forms.
* `BraidedDualizability.RigidField.bijective_map₂_witnessMap_fibre`: bijectivity.
* `BraidedDualizability.RigidField.exists_map₂_witnessMap_fibre_eq`: fullness.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismProgram.Noncompact

namespace BraidedDualizability.FramedPart

variable {W E V : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : E _⦋0⦌ ⟶ discreteSpace S'}
  {σ'' : V _⦋0⦌ ⟶ discreteSpace S''} {hW : IsMarked σ} {h : IsMarked σ'} {h' : IsMarked σ''}

/-- A map of marked spaces over the composite of a projection bijective on classes of arrows and
of a map bijective on cells is bijective on 2-morphisms. -/
theorem bijective_map₂_of_space_eq_comp (F : MarkMap hW h') (pr : MarkMap hW h) (G : MarkMap h h')
    (hs : F.space = pr.space ≫ G.space)
    (h₁ : ∀ x y, Function.Bijective (SSet.mapπ₀ (mapSpace.map (pr.space.app (op ⦋1⦌)) x y)))
    {a b : MarkedBicat hW} (f g : a ⟶ b)
    (h₂ : ∀ {s t : MarkedBicat h} (p q : MarkedArr h s t),
      Function.Bijective fun α : p.point ⟶ q.point => G.cell α) :
    Function.Bijective fun η : f ⟶ g => F.pseudofunctor.map₂ η := by
  obtain ⟨sp, mk, hm⟩ := F
  subst hs
  exact bijective_mapπ₀_mapSpace_map_comp (pr.space.app (op ⦋1⦌)) (G.space.app (op ⦋1⦌))
    (h₁ f.edge g.edge) (h₂ (pr.arr f) (pr.arr g))

/-- Along a map of uple spaces cartesian over the vertices on the row of 1-morphisms of its cells
the projection of a fibre product is bijective on classes of arrows on that row. -/
theorem bijective_mapπ₀_hoPullbackRows_cellsMap_fst {n : ℕ}
    {X X' : NUpleSimplicialSpace.{u} (n + 2)} (φ : X' ⟶ X)
    {E : SimplicialObject (SimplicialObject SSet.{u})} (θ : E ⟶ X.cells 1)
    (hE : IsSegalSpace (E.obj (op ⦋1⦌))) (hX : IsNUpleSegal X) (hX' : IsNUpleSegal X')
    (hφ : IsHomotopyPullback (((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋1⦌))
      (endsMap ((X'.cells 1).obj (op ⦋1⦌))) (endsMap ((X.cells 1).obj (op ⦋1⦌)))
      (((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
        ((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋0⦌)))
    (x y : ((hoPullbackRows θ (Bridge.cellsMap 1 φ)).obj (op ⦋1⦌) _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map
      ((hoPullbackRows.fst θ (Bridge.cellsMap 1 φ)).app (op ⦋1⦌)) x y)) :=
  bijective_mapπ₀_hoPullbackFunctor_fst (θ.app (op ⦋1⦌))
    ((Bridge.cellsMap 1 φ).app (op ⦋1⦌)) hE (hX'.isSegalSpace_cells_row (by omega) _)
    (hX.isSegalSpace_cells_row (by omega) _) hφ x y

/-- The projection of the points over a marked part to the first space is bijective on classes of
arrows on the row of 1-morphisms. -/
theorem bijective_mapπ₀_markedFibre_fst {n : ℕ}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    {M : SegalGamma × SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    {p : M ⟶ rowObjects B} {j : SegalGamma} {E : SimplicialObject (SimplicialObject SSet.{u})}
    (θ : E ⟶ (B.obj j).cells 1) (hE : IsSegalSpace (E.obj (op ⦋1⦌)))
    (hB : IsSymmetricMonoidal B) (hC : IsSymmetricMonoidal (markedPart B p))
    (hp : ∀ x, IsCovering (p.app x)) (x y : ((markedFibre θ p).obj (op ⦋1⦌) _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map
      ((hoPullbackRows.fst θ (Bridge.cellsMap 1 ((markedPartι B p).app j))).app (op ⦋1⦌)) x y)) :=
  bijective_mapπ₀_hoPullbackRows_cellsMap_fst (X := B.obj j) (X' := (markedPart B p).obj j)
    ((markedPartι B p).app j) θ hE (hB.1 j).1 (hC.1 j).1
    (isHomotopyPullback_cellsMap_markedPartι_one (hB.1 j) hp) x y

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} (hA : IsSymmetricMonoidal A)
  (θ : labelledPins (endMark P hP R) ⟶
    ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1)

/-- The projection to the pins is bijective on classes of arrows on the row of 1-morphisms. -/
theorem bijective_mapπ₀_pinFibrePin (x y : ((pinFibre hA θ).obj (op ⦋1⦌) _⦋0⦌) _⦋0⦌) :
    Function.Bijective
      (SSet.mapπ₀ (mapSpace.map ((pinFibrePin hA θ).app (op ⦋1⦌)) x y)) := by
  have hM := isSymmetricMonoidal_markedSpace (P := P) (hP := hP) (R := R) hA
    (isPointAt_of_segal hP)
  exact bijective_mapπ₀_markedFibre_fst
    (B := repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)))
    (p := markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)) θ
    (isSegalSpace_labelledPins_row
      (fun a => (hA.1 (1 : ℕ)).1.isSegalSpace_cells_row (j := 1) (by omega) a) _)
    (isSymmetricMonoidal_pointed hA) hM
    (isCovering_pointedMarks P hP R hA) x y

variable {hW : IsMarked (pinFibreMark hA θ)} {a b : MarkedBicat hW}

/-- **The map to the pinned cells is bijective on 2-morphisms.** -/
theorem bijective_map₂_witnessMap_fibre (f g : a ⟶ b) :
    Function.Bijective fun η : f ⟶ g =>
      (witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).pseudofunctor.map₂ η :=
  bijective_map₂_of_space_eq_comp (witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ))
    { space := pinFibrePin hA θ, marks := id, markOf_mapPoint := fun _ => rfl }
    (labelsMarkMap (endMark P hP R) (FramedPart.cellsRows (fun m => (hA.1 m).1) _)
      (FramedPart.cellsColumns (fun m => (hA.1 m).1) _))
    rfl (bijective_mapπ₀_pinFibrePin hA θ) f g fun p q => bijective_cell_labelsMarkMap _ _ p q

/-- **Every 2-morphism between images is an image.** -/
theorem exists_map₂_witnessMap_fibre_eq {f g : a ⟶ b}
    (α : (witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).pseudofunctor.map f ⟶
      (witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).pseudofunctor.map g) :
    ∃ η : f ⟶ g,
      (witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).pseudofunctor.map₂ η = α :=
  (bijective_map₂_witnessMap_fibre hA θ f g).2 α

end BraidedDualizability.RigidField

end
