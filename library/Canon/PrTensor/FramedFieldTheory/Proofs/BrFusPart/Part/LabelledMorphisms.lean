/-
Morphisms of the part over labelled morphisms between frames.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.PointFrames
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Values
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointsFaithful
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedEdges
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.DualPoints

/-!
# Morphisms of the part over labelled morphisms

In the part on valid 1-cells of the pointed space every object has a frame. A labelled morphism
of `R` between the objects of two frames gives, by a valid pointing, a 1-cell of the part over it.
The functor to the presented space is faithful.

* `BraidedDualizability.RigidField.isWeakEquivalence_part_objectNew`: every point is that of an
  object of the part.
* `BraidedDualizability.RigidField.exists_map_eq_of_label`: the morphism.
* `BraidedDualizability.RigidField.faithful_part`: faithfulness.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  HigherCat.HoPoint
  PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open Canon.Bridge.PrTensorCells
open BraidedDualizability.FramedPointing (line lineMap lineAct hoPointsMap)
open scoped Bicategory

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ pointed P hP R}

/-- A 1-morphism between marks of objects has the edge of an arrow up to isomorphism. -/
theorem exists_markedHom_edge {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {a b : levelHomotopyBicat hX.1.1}
    (hx : markedObj hX x = a) (hy : markedObj hX y = b) (g : a ⟶ b) :
    ∃ (c : (X.homSpace x y).Obj) (g' : a ⟶ b), markedClass hX hx hy g = hoCat.homMk c ∧
      g'.edge = ((markedHom hX x y).obj (hoCat.mk c)).edge ∧ Nonempty (g ≅ g') := by
  subst hx hy
  obtain ⟨c, hc, h⟩ := exists_markedClass_eq hX rfl rfl g
  exact ⟨c, _, hc, rfl, ⟨(h g rfl).some.symm⟩⟩

/-- Every object of the part has a frame. -/
theorem exists_objectFrame (b : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌) :
    ∃ (X : R.Obj) (v : Bicategory.Equivalence
        (labelObj P (markedComparison P.complete) (labelIndex P X))
        (⟨pointEnd (objectVertex ι b)⟩ : levelHomotopyBicat P.complete.1.1)),
      Nonempty (labelHom P (markedComparison P.complete)
        (pointLabel P (markedComparison P.complete) (labelIndex P X)) ≫ v.hom ≅
          unitArr P hP (objectVertex ι b)) := by
  have h : IsPointAt P hP R (objectVertex ι b) := (mem_range_pointSpaceι P hP R).1 ⟨_, rfl⟩
  have h' := h (𝟙 _)
  rw [CategoryTheory.Functor.map_id] at h'
  obtain ⟨f⟩ := h'
  exact ⟨⟨f.obj.val.1, f.mem⟩, f.equiv, ⟨f.iso⟩⟩

variable (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
  ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
    z ∈ cellPart partShapes (partSet P hP R (topSet A)) m K)
  (hR : DualLabels.HasBopCells R)

include hι hR in
/-- **Every point is that of an object of the part**: the new objects of the objects give an
equivalence with the space of points. -/
theorem isWeakEquivalence_part_objectNew (m : SegalGamma) :
    IsWeakEquivalence
      ((lineMap ι m).app (op ⦋0⦌) ≫ lineMark (pointSpaceTarget P hP R) m) := by
  have := kanComplex_pointSpace P hP R P.monoidal.1 m
  have hsurj : ∀ x : ((line (pointed P hP R) m) _⦋0⦌) _⦋0⦌,
      x ∈ Set.range (((lineMap ι m).app (op ⦋0⦌)).app (op ⦋0⦌)) :=
    exists_lineMap_eq ι fun y => ((hι m (op (zeroIndex 4))).2 y).2
      (mem_cellPart_zeroIndex P.monoidal (fun i hi => point_isOneIn_of_hasBopCells hR i hi) _)
  have : IsIso ((lineMap ι m).app (op ⦋0⦌)) := (hι m _).1.isIso hsurj
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_lineMark _ _)

include hι in
/-- **The functor of the part to the presented space is faithful.** -/
theorem faithful_part (hL : PartLaws P hP R (topSet A)) (hD : IsSymmetricMonoidal D) :
    (gammaFunctor (hoPointsMap hD P.monoidal.1 (ι ≫
        repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)))
      1).Faithful := by
  have hC := hL.isSymmetricMonoidal_pointed P.monoidal.1
  have := kanComplex_pointSpace P hP R P.monoidal.1 (1 : ℕ)
  have h₁ := faithful_map_of_componentInclusion
    (hZ := isSegalSpace_firstSlice hD (1 : ℕ)) (hZ' := isSegalSpace_firstSlice hC (1 : ℕ))
    (φ := lineMap ι (1 : ℕ)) fun l => (hι _ _).1
  have h₂ : (HoPoint.map (hZ := isSegalSpace_firstSlice hC (1 : ℕ))
      (hZ' := isSegalSpace_firstSlice P.monoidal.1 (1 : ℕ))
      (lineMap (repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)) (1 : ℕ))).Faithful :=
    ⟨fun {p q} _ _ h => (bijective_map_repointedι (n := 2 + 1)
      (fun K => (P.monoidal.1.1 _).1.kanComplex_obj 0 K.unop) p q).1 h⟩
  have he := HoPoint.map_comp (hZ := isSegalSpace_firstSlice hD (1 : ℕ))
    (hZ' := isSegalSpace_firstSlice hC (1 : ℕ))
    (hZ'' := isSegalSpace_firstSlice P.monoidal.1 (1 : ℕ))
    (lineMap ι (1 : ℕ)) (lineMap (repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)) (1 : ℕ))
  have h : (HoPoint.map (hZ := isSegalSpace_firstSlice hD (1 : ℕ))
      (hZ' := isSegalSpace_firstSlice P.monoidal.1 (1 : ℕ))
      (lineMap ι (1 : ℕ) ≫ lineMap
          (repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)) (1 : ℕ))).Faithful :=
    (congrArg Functor.Faithful he).mpr (@Functor.Faithful.comp _ _ _ _ _ _ _ _ h₁ h₂)
  exact h

variable (hL : PartLaws P hP R (topSet A))

include hι hR hL in
/-- A cell at `⟨1⟩` of the shape of 1-cells that is valid is in the part. -/
theorem mem_range_of_isValidCell (z : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)
    (hz : IsValidCell P hP R z) :
    z ∈ Set.range (((ι.app (1 : ℕ)).app (op arrShape)).app (op ⦋0⦌)) := by
  have hone : ∀ i : (oneLabels P).Bicat (markedComparison P.complete), R.obj i.val.1 →
      IsOneIn P (markedComparison P.complete) R (pointLabel P (markedComparison P.complete) i) :=
    fun i hi => point_isOneIn_of_hasBopCells hR i hi
  have hC := hL.isSymmetricMonoidal_pointed P.monoidal.1
  have hz' : IsValidCellAt P hP R z := fun φ => by
    rcases eq_id_or_eq_zeroHom_comp φ with rfl | rfl
    · rw [CategoryTheory.Functor.map_id]
      exact hz
    · rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app_apply]
      exact hL.valid_segal 0 _ (fun β => β.elim0) SegalGamma.fromZero
  have hmem : z ∈ partSet P hP R (topSet A) (1 : ℕ) arrShape :=
    (mem_partSet_arrShape P hP R (topSet A)).2 hz'
  have key : ∀ {σ : Fin 4 → SimplexCategory} (_ : arrShape = σ)
      (_ : ∀ z : (((pointed P hP R).obj (1 : ℕ)).obj (op σ)) _⦋0⦌,
        z ∈ partSet P hP R (topSet A) (1 : ℕ) σ →
          z ∈ cellPart partShapes (partSet P hP R (topSet A)) (1 : ℕ) (op σ)),
      z ∈ cellPart partShapes (partSet P hP R (topSet A)) (1 : ℕ) (op arrShape) := by
    rintro _ rfl h
    exact h z hmem
  refine ((hι _ _).2 z).2 (key arrShape_eq fun z hz => ?_)
  refine (mem_cellPart_globularShape_succ_iff (fun m => hC.1 m)
    (fun σ hσ => exists_eq_globularShape_of_mem_partShapes hσ)
    (fun m σ _ => hL.partSet_congr m σ)
    (fun m p hp y hy => globularProj_mem_partSet P.monoidal hone m p hp y hy)
    (0 : Fin 4)).2 ⟨fun _ => hz, fun e => ?_⟩
  have obj : ∀ {K : Fin 4 → SimplexCategory} (_ : K = zeroIndex 4)
      (y : (((pointed P hP R).obj (1 : ℕ)).obj (op K)) _⦋0⦌),
      y ∈ cellPart partShapes (partSet P hP R (topSet A)) (1 : ℕ) (op K) := by
    rintro _ rfl y
    exact mem_cellPart_zeroIndex P.monoidal hone y
  exact obj globularShape_zero _

include hι hR hL in
/-- **A labelled morphism between frames lifts to the part.** -/
theorem exists_map_eq_of_label (hD : IsSymmetricMonoidal D)
    {b b' : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌} {X Y : R.Obj}
    (v : Bicategory.Equivalence (labelObj P (markedComparison P.complete) (labelIndex P X))
      (⟨pointEnd (objectVertex ι b)⟩ : levelHomotopyBicat P.complete.1.1))
    (hv : labelHom P (markedComparison P.complete)
      (pointLabel P (markedComparison P.complete) (labelIndex P X)) ≫ v.hom ≅
        unitArr P hP (objectVertex ι b))
    (v' : Bicategory.Equivalence (labelObj P (markedComparison P.complete) (labelIndex P Y))
      (⟨pointEnd (objectVertex ι b')⟩ : levelHomotopyBicat P.complete.1.1))
    (hv' : labelHom P (markedComparison P.complete)
      (pointLabel P (markedComparison P.complete) (labelIndex P Y)) ≫ v'.hom ≅
        unitArr P hP (objectVertex ι b'))
    (E : R.One X Y) :
    ∃ f : (⟨b⟩ : gammaLevel (hoPointsDiagram hD) 1) ⟶ ⟨b'⟩,
      (objectFrameIso hD ι b v).hom ≫
        (gammaFunctor (hoPointsMap hD P.monoidal.1 (ι ≫
            repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)))
          1).map f =
      Objects.arrLabel P (⟨E.1, trivial⟩ : (⊤ : SubBrTens k).One _ _) ≫
        (objectFrameIso hD ι b' v').hom := by
  have := kanComplex_pointSpace P hP R P.monoidal.1 (1 : ℕ)
  have := kanComplex_line P 1
  let C₀ := markedComparison P.complete
  let hX := P.monoidal.2 (1 : ℕ)
  let bf : PointFrame P C₀ R (unitArr P hP (objectVertex ι b)) :=
    ⟨labelIndex P X, X.2, v, hv⟩
  let bf' : PointFrame P C₀ R (unitArr P hP (objectVertex ι b')) :=
    ⟨labelIndex P Y, Y.2, v', hv'⟩
  let l : bf.obj ⟶ bf'.obj :=
    (⟨E.1, trivial⟩ : (⊤ : SubBrTens k).One (labelIndex P X).val (labelIndex P Y).val)
  obtain ⟨g, ψ, σ, hσ⟩ := exists_isValid_of_label hR bf bf' (G := l) E.2
  let hx := markedObj_objectEnd ι b
  let hy := markedObj_objectEnd ι b'
  obtain ⟨c, g', hc, hedge, ⟨i⟩⟩ := exists_markedHom_edge hX hx hy g
  let q := ![objectNew (pointSpaceTarget P hP R) ι b, objectNew (pointSpaceTarget P hP R) ι b']
  have hmarks : (SSet.const g'.edge : Δ[0] ⟶ _) ≫ marksApp (op ⦋1⦌) (op ⦋0⦌) =
      vertexPower.lift _ (fun v => (SSet.const
          (objectMark (pointSpaceTarget P hP R) (1 : ℕ) (q v)) :
        Δ[0] ⟶ (discreteSpace (levelPoint ((A.obj (1 : ℕ)).cells 1) 0)).obj (op ⦋0⦌))) := by
    refine vertexPower.hom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      rw [Category.assoc, vertexPower.lift_π, ← vertexApp_marksApp, ← Category.assoc,
        SSet.const_comp]
    · refine (congrArg (fun t => (SSet.const t : Δ[0] ⟶ _) ≫ _)
        (levelMap_ends g'.edge).1).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
      exact g'.start_eq.trans (objectMark_pointSpaceTarget _).symm
    · refine (congrArg (fun t => (SSet.const t : Δ[0] ⟶ _) ≫ _)
        (levelMap_ends g'.edge).2).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
      exact g'.end_eq.trans (objectMark_pointSpaceTarget _).symm
  obtain ⟨z, hpin, hobj⟩ :=
    exists_repointed_of_pin (g := pointSpaceTarget P hP R) g'.edge q hmarks
  have hvalid : IsValidCell P hP R z :=
    isValidCell_of_edge z
      (congrArg (fun t => ((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) t) (hobj 0))
      (congrArg (fun t => ((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) t) (hobj 1))
      g' hpin.symm _ (hσ.comp_iso (Bicategory.whiskerLeftIso _ i))
  obtain ⟨w, rfl⟩ := mem_range_of_isValidCell hι hR hL z hvalid
  obtain ⟨f, hf⟩ := exists_hom_of_pin (ι := ι) (z := w) P.monoidal hD
    (isWeakEquivalence_part_objectNew hι hR _) c (hpin.trans hedge)
    (s := (⟨b⟩ : gammaLevel (hoPointsDiagram hD) 1)) (t := ⟨b'⟩) (hobj 0).symm (hobj 1).symm
    (u := (objectPath hD ι b).hom) (w := (objectPath hD ι b').hom)
    (arrow_objectPathIso _ _ hD ι (fun j => levelObject_markObj j) b)
    (arrow_objectPathIso _ _ hD ι (fun j => levelObject_markObj j) b')
  refine ⟨f, ?_⟩
  have key : markedClass hX rfl hx v.hom ≫ hoCat.homMk c =
      hoCat.homMk (P.one ((oneLabels P).label C₀ l)) ≫ markedClass hX rfl hy v'.hom :=
    (congrArg (_ ≫ ·) hc).symm.trans ((markedClass_comp hX rfl hx hy v.hom g).symm.trans
      ((markedClass_congr hX rfl hy ψ).symm.trans (markedClass_label_comp l v'.hom hy)))
  rw [← cancel_mono (objectPath hD ι b').hom, Category.assoc, Category.assoc, hf]
  simp only [objectFrameIso, markedClassIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
    (congrArg (hoPointsFunctor P.monoidal 1).map key)).trans (CategoryTheory.Functor.map_comp _ _ _)

end BraidedDualizability.RigidField

end
