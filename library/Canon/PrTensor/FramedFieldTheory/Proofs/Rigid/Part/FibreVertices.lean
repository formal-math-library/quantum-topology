/-
Vertices and cells of the labelled pins over a part of the marked space.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedAlong
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PinFibrePart
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFibre
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedAlong

/-!
# The labelled pins over a part of the marked space

Let `D` map by component inclusions, onto in the levels of length zero in the first direction, to
the marked space of pointed cells of a presented space, and let `θ` read labelled pins as pointed
cells. The points over the pins with marked cells in `D` are marked by their labels, every vertex
of the cells of `D` is the marked cell of one of their 1-morphisms, and forgetting down to the
pins is faithful on 2-morphisms.

* `BraidedDualizability.RigidField.isMarked_pinFibreOver`: the fibre product is marked.
* `BraidedDualizability.RigidField.exists_pinFibreOver_arr`: 1-morphisms over every vertex.
* `BraidedDualizability.RigidField.faithful_witnessMap_pinFibreIncl`: faithfulness.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismProgram.Noncompact

namespace BraidedDualizability.FramedPart

variable {X X' : NUpleSimplicialSpace.{u} 4} (f : X' ⟶ X)

/-- The cells of a componentwise component inclusion form one. -/
theorem isComponentInclusion_cellsMap (h : ∀ K, IsComponentInclusion (f.app K))
    (a b : SimplexCategoryᵒᵖ) : IsComponentInclusion (((Bridge.cellsMap 1 f).app a).app b) :=
  h _

/-- A map onto in the levels of length zero in the first direction is onto on the row of objects
of the cells. -/
theorem surjective_cellsMap_zero
    (h : ∀ K : Fin 4 → SimplexCategory, (K 0).len = 0 →
      Function.Surjective ((f.app (op K)).app (op ⦋0⦌))) (b : SimplexCategoryᵒᵖ) :
    Function.Surjective ((((Bridge.cellsMap 1 f).app (op ⦋0⦌)).app b).app (op ⦋0⦌)) :=
  h _ rfl

/-- A map full and faithful on the row of 1-morphisms stays one under another name. -/
theorem isHomotopyPullback_row_of_heq {Y Y' Z Z' : SimplicialObject (SimplicialObject SSet.{u})}
    {ψ : Y ⟶ Z} {ψ' : Y' ⟶ Z'} (h : Y = Y') (h' : Z = Z') (hψ : HEq ψ ψ')
    (h₁ : IsHomotopyPullback ((ψ.app (op ⦋1⦌)).app (op ⦋1⦌)) (endsMap _) (endsMap _)
      ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ (ψ.app (op ⦋1⦌)).app (op ⦋0⦌))) :
    IsHomotopyPullback ((ψ'.app (op ⦋1⦌)).app (op ⦋1⦌)) (endsMap _) (endsMap _)
      ((ψ'.app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ (ψ'.app (op ⦋1⦌)).app (op ⦋0⦌)) := by
  subst h h'
  cases hψ
  exact h₁

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}

/-- The pointed space is symmetric monoidal. -/
theorem isSymmetricMonoidal_pointed (hA : IsSymmetricMonoidal A) :
    IsSymmetricMonoidal (pointed P hP R) :=
  isSymmetricMonoidal_repointed hA (kanComplex_pointSpace P hP R hA)
    (isWeakEquivalence_pointSpace P hP R hA (isPointAt_of_segal hP))

/-- There is one marking over each object. -/
theorem bijective_pointedMarks_zero (hA : IsSymmetricMonoidal A) (j : SegalGamma) :
    Function.Bijective
      (((markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)).app
        (j, op ⦋0⦌)).app (op ⦋0⦌)) := by
  constructor
  · rintro ⟨z, y⟩ ⟨z', y'⟩ (h : z = z')
    subst h
    obtain ⟨u⟩ := nonempty_unique_readingMarks (τ := pointSpaceι P hP R) (fun m => (hA.1 m).1) j z
    exact congrArg (Sigma.mk z) ((u.uniq y).trans (u.uniq y').symm)
  · intro z
    obtain ⟨u⟩ := nonempty_unique_readingMarks (τ := pointSpaceι P hP R) (fun m => (hA.1 m).1) j z
    exact ⟨⟨z, u.default⟩, rfl⟩

/-- Forgetting the markings is an equivalence on the row of objects of the cells. -/
theorem isWeakEquivalence_spaceCellsMap_zero (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((spaceCellsMap P hP R hA).app (op ⦋0⦌)).app b) := by
  have key : ∀ {B B' D' : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
      {M : SegalGamma × SimplexCategoryᵒᵖ ⥤ SSet.{u + 1}} {p : M ⟶ rowObjects B}
      (ψ : (D'.obj (1 : ℕ)).cells 1 ⟶ (B'.obj (1 : ℕ)).cells 1),
      markedPart B p = D' → B = B' → HEq (Bridge.cellsMap 1 ((markedPartι B p).app (1 : ℕ))) ψ →
      IsNFoldSegal (B.obj (1 : ℕ)) → (∀ x, IsCovering (p.app x)) →
      Function.Bijective ((p.app (((1 : ℕ) : SegalGamma), op ⦋0⦌)).app (op ⦋0⦌)) →
        IsWeakEquivalence ((ψ.app (op ⦋0⦌)).app b) := by
    rintro B _ _ M p ψ rfl rfl ⟨⟩ hB hp h₀
    exact isWeakEquivalence_cellsMap_markedPartι_zero hB hp h₀ b
  have hB : IsSymmetricMonoidal (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))) :=
    isSymmetricMonoidal_pointed hA
  exact key (p := markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1))
    (spaceCellsMap P hP R hA) rfl rfl HEq.rfl (hB.1 (1 : ℕ)) (isCovering_pointedMarks P hP R hA)
    (bijective_pointedMarks_zero hA (1 : ℕ))

/-- Labelled pins read as pointed cells reach every vertex of the cells. -/
theorem exists_pointedCell_eq {θ : labelledPins (endMark P hP R) ⟶
      ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1}
    (hpin : ∀ (a : ℕ) (y : levelPoint (labelledPins (endMark P hP R)) a),
      repointedPin (mapPoint θ y) = mapPoint (labelsToMarks (endMark P hP R)) y)
    (hobj : ∀ (a : ℕ) (y : levelPoint (labelledPins (endMark P hP R)) a) (v : Fin (a + 1)),
      repointedObject (mapPoint θ y) v = labelsOf y v)
    (z : levelPoint
      (((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1) 1) :
    ∃ y, mapPoint θ y = z := by
  obtain ⟨y, hy, hl⟩ := exists_labelled (o := endMark P hP R) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (repointedPin z) (repointedObject z) fun v => by
      refine (congrFun ((SSet.yonedaEquiv_comp _ _).symm.trans
        (congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _))) v).trans ?_
      exact objectMark_pointSpaceTarget _
  exact ⟨y, repointedPin_ext ((hpin _ y).trans hy) fun v => (hobj _ y v).trans (congrFun hl v)⟩

section Part

variable {E Z : SimplicialObject (SimplicialObject SSet.{u + 1})} {S : Type (u + 1)}
  {σ : E _⦋0⦌ ⟶ discreteSpace S} {C D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ C}
  {θ : E ⟶ Z} {θ' : labelledPins (endMark P hP R) ⟶ Z} {ψ : (C.obj (1 : ℕ)).cells 1 ⟶ Z}

/-- **The fibre over a part is marked.** -/
theorem isMarked_partFibre (hE : IsMarked σ) (hD : IsSymmetricMonoidal D)
    (hrZ : ∀ a, IsSegalSpace (Z.obj a))
    (hcZ : ∀ b, IsSegalSpace (Z ⋙ (CategoryTheory.evaluation _ _).obj b))
    (hψ₀ : ∀ b, IsWeakEquivalence ((ψ.app (op ⦋0⦌)).app b))
    (hι : ∀ K, IsComponentInclusion ((ι.app (1 : ℕ)).app K))
    (hι₀ : ∀ K : Fin 4 → SimplexCategory, (K 0).len = 0 →
      Function.Surjective (((ι.app (1 : ℕ)).app (op K)).app (op ⦋0⦌))) :
    IsMarked (fibreMark σ θ (Bridge.cellsMap 1 (ι.app (1 : ℕ)) ≫ ψ)) :=
  isMarked_hoPullbackRows hE
    (fun a => (hD.1 (1 : ℕ)).1.isSegalSpace_cells_row (by omega) a)
    (fun b => (hD.1 (1 : ℕ)).1.isSegalSpace_cells_column one_pos (by omega) b) hrZ hcZ
    (isWeakEquivalence_comp_of_componentInclusion (isComponentInclusion_cellsMap _ hι _)
      (surjective_cellsMap_zero _ hι₀) hψ₀)

/-- **Every vertex of the second space is the second component of a 1-morphism of the fibre,
if `θ` reaches every vertex.** -/
theorem exists_partFibre_arr {Y : SimplicialObject (SimplicialObject SSet.{u + 1})} {φ : Y ⟶ Z}
    {hW : IsMarked (fibreMark σ θ φ)} (hrZ : ∀ a, IsSegalSpace (Z.obj a))
    (hθ : ∀ z : levelPoint Z 1, ∃ y, mapPoint θ y = z) (c : levelPoint Y 1) :
    ∃ (a b : MarkedBicat hW) (f : a ⟶ b),
      SSet.π₀.mk (mapPoint (hoPullbackRows.snd θ φ) f.edge) = SSet.π₀.mk c := by
  obtain ⟨y, hy⟩ := hθ (mapPoint φ c)
  obtain ⟨w, -, hw⟩ := exists_fibrePoint hrZ y c (congrArg SSet.π₀.mk hy)
  exact ⟨⟨_⟩, ⟨_⟩, ⟨w, rfl, rfl⟩, congrArg SSet.π₀.mk hw⟩

/-- **Forgetting down to the pins is faithful on 2-morphisms over a part.** -/
theorem faithful_witnessMap_partFibre (hA : IsSymmetricMonoidal A)
    {Y Y' : SimplicialObject (SimplicialObject SSet.{u + 1})} {χ : Y ⟶ Z} {υ : Y' ⟶ Y}
    (hY : ∀ a, IsSegalSpace (Y.obj a)) (hrZ : ∀ a, IsSegalSpace (Z.obj a))
    (hχ : IsHomotopyPullback ((χ.app (op ⦋1⦌)).app (op ⦋1⦌)) (endsMap _) (endsMap _)
      ((χ.app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ (χ.app (op ⦋1⦌)).app (op ⦋0⦌)))
    (hυ : ∀ a b, IsComponentInclusion ((υ.app a).app b))
    {hW : IsMarked (fibreMark (labelMark (endMark P hP R)) θ' (υ ≫ χ))}
    {Φ : hoPullbackRows θ' (υ ≫ χ) ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
    (hΦe : Φ = hoPullbackRows.fst θ' (υ ≫ χ) ≫ labelsToMarks (endMark P hP R))
    {hΦ : ∀ x : levelPoint (hoPullbackRows θ' (υ ≫ χ)) 0,
      markOf (pinnedMark _) (mapPoint Φ x) =
        endMark P hP R (markOf (fibreMark (labelMark (endMark P hP R)) θ' (υ ≫ χ)) x)}
    (a b : MarkedBicat hW) :
    ((witnessMap hW Φ hΦ).pseudofunctor.mapFunctor a b).Faithful := by
  subst hΦe
  refine ⟨fun {f g} α β h => ?_⟩
  have hr := fun a => (hA.1 (1 : ℕ)).1.isSegalSpace_cells_row (j := 1) (by omega) a
  have hc := fun b => (hA.1 (1 : ℕ)).1.isSegalSpace_cells_column (j := 1) one_pos (by omega) b
  let F := fibreMarkMap hW (isMarked_labelledPins (o := endMark P hP R) hr hc)
  refine injective_cell_fibreMarkMap hY hrZ hχ hυ (h := isMarked_labelledPins hr hc) f g ?_
  refine (bijective_mapπ₀_labelsToMarks hr (op ⦋1⦌) (F.arr f).edge (F.arr g).edge
    ((labelsOf_edge hr hc (F.arr f)).trans (labelsOf_edge hr hc (F.arr g)).symm)).1 ?_
  have key : ∀ γ : f ⟶ g,
      SSet.mapπ₀ (mapSpace.map
        ((hoPullbackRows.fst θ' _ ≫ labelsToMarks (endMark P hP R)).app (op ⦋1⦌))
          f.edge g.edge) γ =
      SSet.mapπ₀ (mapSpace.map ((labelsToMarks (endMark P hP R)).app (op ⦋1⦌)) _ _) (F.cell γ) :=
    fun γ => (congrArg (fun t => SSet.mapπ₀ t γ) (mapSpace.map_comp _ _ _ _).symm).trans
      (SSet.mapπ₀_comp_apply _ _ γ)
  exact (key α).symm.trans (h.trans (key β))

end Part

/-- The marked space at `⟨1⟩` is an n-uple Segal space. -/
theorem isNUpleSegal_markedSpace :
    IsNUpleSegal ((markedSpace P hP R hA).obj (1 : ℕ)) :=
  ((isSymmetricMonoidal_markedSpace hA (isPointAt_of_segal hP)).1 (1 : ℕ)).1

section Marked

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ markedSpace P hP R hA}
  {θ : labelledPins (endMark P hP R) ⟶
    ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1}

/-- **The points over the pins over a part are marked by their labels.** -/
theorem isMarked_pinFibreOver (hD : IsSymmetricMonoidal D)
    (hι : ∀ K, IsComponentInclusion ((ι.app (1 : ℕ)).app K))
    (hι₀ : ∀ K : Fin 4 → SimplexCategory, (K 0).len = 0 →
      Function.Surjective (((ι.app (1 : ℕ)).app (op K)).app (op ⦋0⦌))) :
    IsMarked (pinFibreOverMark hA θ ι) := by
  have hB : IsSymmetricMonoidal (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))) :=
    isSymmetricMonoidal_pointed hA
  exact isMarked_partFibre (C := markedSpace P hP R hA) (θ := θ) (ι := ι)
    (ψ := spaceCellsMap P hP R hA)
    (isMarked_labelledPins (o := endMark P hP R) (cellsRows (fun m => (hA.1 m).1) _)
      (cellsColumns (fun m => (hA.1 m).1) _))
    hD (fun a => (hB.1 (1 : ℕ)).1.isSegalSpace_cells_row (by omega) a)
    (fun b => (hB.1 (1 : ℕ)).1.isSegalSpace_cells_column one_pos (by omega) b)
    (fun b => isWeakEquivalence_spaceCellsMap_zero b) hι hι₀

/-- **Every vertex of the cells of a part is the second component of a 1-morphism of the points
over the pins over it.** -/
theorem exists_pinFibreOver_arr {hW : IsMarked (pinFibreOverMark hA θ ι)}
    (hpin : ∀ (a : ℕ) (y : levelPoint (labelledPins (endMark P hP R)) a),
      repointedPin (mapPoint θ y) = mapPoint (labelsToMarks (endMark P hP R)) y)
    (hobj : ∀ (a : ℕ) (y : levelPoint (labelledPins (endMark P hP R)) a) (v : Fin (a + 1)),
      repointedObject (mapPoint θ y) v = labelsOf y v)
    (c : levelPoint ((D.obj (1 : ℕ)).cells 1) 1) :
    ∃ (a b : MarkedBicat hW) (f : a ⟶ b), SSet.π₀.mk (mapPoint (hoPullbackRows.snd θ
      (Bridge.cellsMap 1 (ι.app (1 : ℕ)) ≫ markedCellsMap P hP R hA)) f.edge) = SSet.π₀.mk c := by
  have hB : IsSymmetricMonoidal (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))) :=
    isSymmetricMonoidal_pointed hA
  exact exists_partFibre_arr (fun a => (hB.1 (1 : ℕ)).1.isSegalSpace_cells_row (by omega) a)
    (exists_pointedCell_eq hpin hobj) c

/-- **Forgetting down to the pins is faithful on 2-morphisms over a part of the marked
space.** -/
theorem faithful_witnessMap_pinFibreIncl
    (hι : ∀ K, IsComponentInclusion ((ι.app (1 : ℕ)).app K))
    {hW : IsMarked (pinFibreOverMark hA θ ι)} (a b : MarkedBicat hW) :
    ((witnessMap hW (pinFibreIncl hA θ ι ≫ fibrePinned hA θ)
      markOf_pinFibreIncl_fibrePinned).pseudofunctor.mapFunctor a b).Faithful := by
  have hB : IsSymmetricMonoidal (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))) :=
    isSymmetricMonoidal_pointed hA
  refine faithful_witnessMap_partFibre hA ?_ ?_ ?_
    (isComponentInclusion_cellsMap _ hι)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ labelsToMarks (endMark P hP R)) pinFibreIncl_pinFibrePin)) a b
  · exact fun a => isNUpleSegal_markedSpace.isSegalSpace_cells_row (by omega) a
  · exact fun a => (hB.1 (1 : ℕ)).1.isSegalSpace_cells_row (by omega) a
  · refine isHomotopyPullback_row_of_heq (ψ := markedCellsMap P hP R hA) ?_ ?_ ?_ ?_
    · exact rfl
    · exact rfl
    · exact HEq.rfl
    · exact isHomotopyPullback_cellsMap_markedPartι_one (n := 2)
        (B := repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)))
        (p := markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1))
        (j := (1 : ℕ)) (hB.1 (1 : ℕ)) (isCovering_pointedMarks P hP R hA)

end Marked

end BraidedDualizability.RigidField

end
