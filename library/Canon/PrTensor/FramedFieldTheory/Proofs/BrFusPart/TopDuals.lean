/-
Adjoints of the 3-cells of the part of a pointed presented space with values in BrFus.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Assembly.Parts
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.TopClass
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Values
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.SecondAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.TopAdjoints

/-!
# Adjoints of the 3-cells of a part with values in BrFus

Let a part of a pointed presented space be cut out by its 1- and 2-cells and by the 3-cells with
adjointable lifts, and let its 3-cells go to labelled 3-morphisms of `BrFus`. An adjoint of such
a cell has adjoints itself and has its ends, so it is in the part. Hence all 3-cells of the part
have adjoints inside it.

* `BraidedDualizability.FFT.hasSecondAdjoints_of_lifts`: second adjoints do not depend on the
  lift to spaces of arrows.
* `BraidedDualizability.RigidField.mem_cellPart_threeShape`: 3-cells in the part.
* `BraidedDualizability.RigidField.admitsAdjointCells_homSpace_homSpace_pointedPart`: their adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open TensorCat.TCPresentation (homSpaceArrow arrowsFunctor)
open PrTensor.BrTensPresentation (arrowsOver)
open BraidedDualizability.Reading

namespace BraidedDualizability.FFT

/-- **Second adjoints do not depend on the lift**, for cells of spaces of arrows between arrows. -/
theorem hasSecondAdjoints_of_lifts {X : NUpleSimplicialSpace.{v} 4} (hX : IsCompleteNFoldSegal X)
    {x y x' y' : X.Obj} {c d : (X.homSpace x y).Obj} {c' d' : (X.homSpace x' y').Obj}
    (z : levelPoint (((X.homSpace x y).homSpace c d).cells 1) 1)
    (z' : levelPoint (((X.homSpace x' y').homSpace c' d').cells 1) 1)
    (h : SSet.π₀.mk (((arrowsOver (homSpaceArrow X x y) c d).app _).app (op ⦋0⦌) z) =
      SSet.π₀.mk (((arrowsOver (homSpaceArrow X x' y') c' d').app _).app (op ⦋0⦌) z'))
    (hz : HasSecondAdjoints (((X.homSpace x y).homSpace c d).cells 1) z) :
    HasSecondAdjoints (((X.homSpace x' y').homSpace c' d').cells 1) z' := by
  obtain ⟨W₁, W₂, W₃, u, u', w, w', kW, hw, e⟩ := exists_cospan_of_nested_lifts hX z z' h
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have kH : ∀ a b (e f : (X.homSpace a b).Obj) M,
      SSet.KanComplex (((X.homSpace a b).homSpace e f).obj M) := fun a b e f =>
    kanComplex_homSpace_obj (kanComplex_homSpace_obj kX a b) e f
  refine HasSecondAdjoints.of_map (Bridge.cellsMap 1 u') (fun _ _ => kH _ _ _ _ _)
    (fun _ _ => (kW _).2.1) (fun _ _ => (hw _).2.1) ?_
  refine HasSecondAdjoints.of_map (Bridge.cellsMap 1 w') (fun _ _ => (kW _).2.1)
    (fun _ _ => (kW _).2.2) (fun _ _ => (hw _).2.2.2) ?_
  exact ((hz.map (Bridge.cellsMap 1 u) (fun _ _ => kH _ _ _ _ _) (fun _ _ => (kW _).1)
    (fun _ _ => (hw _).1)).map (Bridge.cellsMap 1 w) (fun _ _ => (kW _).1) (fun _ _ => (kW _).2.2)
      (fun _ _ => (hw _).2.2.1)).congr e

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

/-- The image of the cell of an arrow under a map. -/
theorem map_objMap_arrowsOver {W Z : NUpleSimplicialSpace.{v} 2} (G : W ⟶ Z) {M N : W.Obj}
    (g : (W.homSpace M N).Obj) :
    (Z.map (simplexIndexIso 0 ⦋1⦌).hom.op).app (op ⦋0⦌) (objMap (arrowsOver G M N) g) =
      (G.app (op cellShape)).app (op ⦋0⦌) (cellOfArrowTwo g) :=
  (congrArg (fun t => t.app (op ⦋0⦌) (objMap (homSpaceArrow W M N) g))
    (G.naturality (simplexIndexIso 0 ⦋1⦌).hom.op)).symm

/-- A map of 1-simplices is the identity or factors through a point. -/
theorem eq_id_or_eq_const (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    f = 𝟙 _ ∨ ∃ i, f = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i := by
  rcases Fin.exists_fin_two.1 ⟨f.toOrderHom 0, rfl⟩ with h₀ | h₀ <;>
    rcases Fin.exists_fin_two.1 ⟨f.toOrderHom 1, rfl⟩ with h₁ | h₁
  · exact Or.inr ⟨0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)))⟩
  · exact Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      (Fin.forall_fin_two.2 ⟨h₀, h₁⟩))))
  · exact absurd (f.toOrderHom.monotone (Fin.zero_le 1)) (by rw [h₀, h₁]; decide)
  · exact Or.inr ⟨1, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)))⟩

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {e : (A.obj (0 : ℕ)).Obj}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (R : SubBrTens k)

/-- A 3-cell is in the part when its ends are and its image in `A⟨1⟩` has an adjointable lift. -/
theorem mem_cellPart_threeShape (hA : IsSymmetricMonoidalComplete A)
    {z : (((pointed P hP R).obj (1 : ℕ)).obj (op threeShape)) _⦋0⦌}
    (hends : ∀ i : Fin 2, (((pointed P hP R).obj (1 : ℕ)).map (threeEnd i).op).app (op ⦋0⦌) z ∈
      cellPart partShapes (partSet P hP R (topSet A)) (1 : ℕ) (op flatShape))
    (htop : HasAdjointLift (A.obj (1 : ℕ))
      ((((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)).app
          (op threeShape)).app (op ⦋0⦌)
        z)) :
    z ∈ cellPart partShapes (partSet P hP R (topSet A)) (1 : ℕ) (op threeShape) := by
  intro σ hσ v
  have flat : ∀ i : Fin 2, ∀ v' : σ ⟶ flatShape,
      v' ≫ threeEnd i = v →
      (((pointed P hP R).obj (1 : ℕ)).map v.op).app (op ⦋0⦌) z ∈
        partSet P hP R (topSet A) (1 : ℕ) σ := fun i v' h => by
    have := hends i σ hσ v'
    rw [map_map_point, h] at this
    exact this
  have degen : σ 2 = ⦋0⦌ → (((pointed P hP R).obj (1 : ℕ)).map v.op).app (op ⦋0⦌) z ∈
      partSet P hP R (topSet A) (1 : ℕ) σ := fun h2 => by
    refine flat ((eqToHom h2.symm ≫ v 2).toOrderHom 0)
      (Fin.cases (v 0) (Fin.cases (v 1) (Fin.cases (eqToHom h2)
        (Fin.cases (v 3) fun j => j.elim0)))) (funext (Fin.cases (Category.comp_id (v 0))
        (Fin.cases (Category.comp_id (v 1))
          (Fin.cases ?_ (Fin.cases (Category.comp_id (v 3)) fun j => j.elim0)))))
    refine (cancel_epi (eqToHom h2.symm)).1 ?_
    show eqToHom h2.symm ≫ eqToHom h2 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ _ = _
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    ext t : 3
    rw [Subsingleton.elim (α := Fin 1) t 0]
    rfl
  rcases mem_partShapes.1 hσ with rfl | rfl | rfl
  · exact degen rfl
  · exact degen rfl
  · rw [mem_partSet_top]
    intro φ
    rw [imageCellAt_map]
    have image : imageCellAt P hP R φ z = ((A.map φ).app (op threeShape)).app (op ⦋0⦌)
        ((((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)).app
            (op threeShape)).app
          (op ⦋0⦌) z) :=
      congrArg (fun t => (t.app _).app (op ⦋0⦌) z)
        ((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).naturality φ)
    have key : ∀ {σ' : Fin 4 → SimplexCategory} (p : globularShape 4 3 ⟶ σ')
        (q : σ' ⟶ threeShape), (σ' 0 = ⦋0⦌ ∨ σ' 1 = ⦋0⦌ ∨ σ' 2 = ⦋0⦌) → p ≫ q = v →
        ((A.obj (1 : ℕ)).map v.op).app (op ⦋0⦌) (imageCellAt P hP R φ z) ∈ topSet A :=
      fun p q h e => by
        rw [← e, ← map_map_point]
        exact hasAdjointLiftAt_of_flat (hA.2 _) p h _
    rcases eq_id_or_eq_const (v 0) with h0 | ⟨i, h0⟩
    · rcases eq_id_or_eq_const (v 1) with h1 | ⟨i, h1⟩
      · rcases eq_id_or_eq_const (v 2) with h2 | ⟨i, h2⟩
        · have hv : v = eqToHom threeShape_eq.symm := funext (Fin.cases
            (h0.trans (eqToHom_component threeShape_eq.symm 0).symm) (Fin.cases
              (h1.trans (eqToHom_component threeShape_eq.symm (Fin.succ 0)).symm) (Fin.cases
                (h2.trans ((eqToHom_refl ⦋1⦌ rfl).symm.trans
                  (eqToHom_component threeShape_eq.symm (Fin.succ 0).succ).symm))
                (Fin.cases (SimplexCategory.isTerminalZero.hom_ext _ _) fun j => j.elim0))))
          subst hv
          rw [image]
          intro _
          rw [map_map_point, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
          exact htop.map (A.map φ)
        · exact key (σ' := flatShape)
            (Fin.cases (v 0) (Fin.cases (v 1) (Fin.cases (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
              (Fin.cases (v 3) fun j => j.elim0))))
            (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
              (Fin.cases (𝟙 _) fun j => j.elim0)))) (Or.inr (Or.inr rfl))
            (funext (Fin.cases (Category.comp_id (v 0)) (Fin.cases (Category.comp_id (v 1))
              (Fin.cases h2.symm (Fin.cases (Category.comp_id (v 3)) fun j => j.elim0)))))
      · exact key (σ' := (consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋0⦌, cellShape)))
          (Fin.cases (v 0) (Fin.cases (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) fun j => v j.succ.succ))
          (Fin.cases (𝟙 _) (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) fun j => 𝟙 _))
          (Or.inr (Or.inl rfl))
          (funext (Fin.cases (Category.comp_id (v 0))
            (Fin.cases h1.symm fun j => Category.comp_id (v j.succ.succ))))
    · exact key (σ' := (consFunctor 3).obj (⦋0⦌, arrowShape))
        (Fin.cases (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) fun j => v j.succ)
        (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) fun j => 𝟙 _) (Or.inl rfl)
        (funext (Fin.cases h0.symm fun j => Category.comp_id (v j.succ)))

variable {P hP R} {S : SubBrTens k} {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {ι : D ⟶ pointed P hP R}

/-- In the spaces of `A⟨1⟩` an adjoint of a 3-cell going to a label of `BrFus` has adjoints. -/
theorem hasSecondAdjoints_image [CharZero k] (hA : IsSymmetricMonoidalComplete A) (hS : S.IsBrFus)
    (hF : FFT.IsBrTensPartMap P S (ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)))
    {x y : (A.obj (1 : ℕ)).Obj} {c d : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    (z : levelPoint ((((A.obj (1 : ℕ)).homSpace x y).homSpace c d).cells 1) 1)
    (w : ((D.obj (1 : ℕ)).obj (op threeShape)) _⦋0⦌)
    (hw : ((arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) x y) c d).app (op cellShape)).app (op ⦋0⦌) z =
      (((ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)).app
          (op threeShape)).app
        (op ⦋0⦌) w) :
    FFT.HasSecondAdjoints ((((A.obj (1 : ℕ)).homSpace x y).homSpace c d).cells 1) z := by
  let F := ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)
  let ξ : FFTEngine.threeIndex 1 ⟶ threeShape := (consFunctor 3).map ((𝟙 ⦋1⦌,
      (consFunctor 2).map ((𝟙 ⦋1⦌, (simplexIndexIso 0 ⦋1⦌).inv) :
        ((⦋1⦌, _) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, _))) :
    ((⦋1⦌, _) : SimplexCategory × (Fin 3 → SimplexCategory)) ⟶ (⦋1⦌, _))
  let ξ' : threeShape ⟶ FFTEngine.threeIndex 1 := (consFunctor 3).map ((𝟙 ⦋1⦌,
      (consFunctor 2).map ((𝟙 ⦋1⦌, (simplexIndexIso 0 ⦋1⦌).hom) :
        ((⦋1⦌, _) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, _))) :
    ((⦋1⦌, _) : SimplexCategory × (Fin 3 → SimplexCategory)) ⟶ (⦋1⦌, _))
  have hξ : ξ' ≫ ξ = 𝟙 _ := funext (Fin.cases (Category.id_comp (𝟙 ⦋1⦌))
    (Fin.cases (Category.id_comp (𝟙 ⦋1⦌))
      fun j => congrFun (simplexIndexIso 0 ⦋1⦌).hom_inv_id j))
  obtain ⟨X', Y', C, C', M, N, f, hf, he⟩ := hF.three (((D.obj (1 : ℕ)).map ξ.op).app (op ⦋0⦌) w)
  have c₁ := BrTensModel.isCompleteNFoldSegal_arrows (hA.2 (1 : ℕ)) ⦋1⦌
  have c₂ := BrTensModel.isCompleteNFoldSegal_arrows c₁ ⦋1⦌
  have c₃ := BrTensModel.isCompleteNFoldSegal_arrows c₂ ⦋1⦌
  have eq := (isEquivalentObj_iff_of_isCompleteNFoldSegal c₃ _ _).1 he
  have hM := S.two_source hf
  let X₀ : S.Obj := ⟨X'.1, S.obj_source (S.one_source hM)⟩
  let Y₀ : S.Obj := ⟨Y'.1, S.obj_target (S.one_source hM)⟩
  let C₀ : S.One X₀ Y₀ := ⟨C.1, S.one_source hM⟩
  let D₀ : S.One X₀ Y₀ := ⟨C'.1, S.one_target hM⟩
  refine FFT.hasSecondAdjoints_of_lifts (hA.2 _) (threeCell P f) z ?_
    (FFT.hasSecondAdjoints_threeTop P hS (C := C₀) (D := D₀) (M := ⟨M.1, hM⟩)
      (N := ⟨N.1, S.two_target hf⟩) ⟨f.1, hf⟩)
  refine (congrArg SSet.π₀.mk (map_objMap_arrowsOver
    (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) (P.obj X') (P.obj Y')) (P.one C) (P.one C'))
    (by with_reducible exact P.three f)).symm).trans (Eq.trans ?_ (congrArg SSet.π₀.mk hw).symm)
  refine (π₀_mk_app_eq ((A.obj (1 : ℕ)).map ξ'.op) eq.symm).trans (congrArg SSet.π₀.mk ?_)
  show ((A.obj (1 : ℕ)).map ξ'.op).app (op ⦋0⦌) (((F.app (1 : ℕ)).app (op _)).app (op ⦋0⦌)
    (((D.obj (1 : ℕ)).map ξ.op).app (op ⦋0⦌) w)) = _
  rw [show ((F.app (1 : ℕ)).app (op _)).app (op ⦋0⦌)
      (((D.obj (1 : ℕ)).map ξ.op).app (op ⦋0⦌) w) =
    ((A.obj (1 : ℕ)).map ξ.op).app (op ⦋0⦌) (((F.app (1 : ℕ)).app (op threeShape)).app (op ⦋0⦌) w)
    from congrArg (fun t => t.app (op ⦋0⦌) w) ((F.app (1 : ℕ)).naturality ξ.op), map_map_point, hξ,
    op_id, CategoryTheory.Functor.map_id]
  rfl

/-- **All 3-cells of the part have adjoints in it**, read in the spaces of arrows between
arrows. -/
theorem admitsAdjointCells_homSpace_homSpace_pointedPart [CharZero k]
    (hA : IsSymmetricMonoidalComplete A) (hS : S.IsBrFus)
    (hi : ∀ K, IsComponentInclusion ((ι.app (1 : ℕ)).app K))
    (hι : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      z ∈ cellPart partShapes (partSet P hP R (topSet A)) m K)
    (hD : IsNFoldSegal (D.obj (1 : ℕ)))
    (hF : FFT.IsBrTensPartMap P S (ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)))
    (x y : (D.obj (1 : ℕ)).Obj) (c d : ((D.obj (1 : ℕ)).homSpace x y).Obj) :
    AdmitsAdjointCells ((((D.obj (1 : ℕ)).homSpace x y).homSpace c d).cells 1) := by
  have kA : ∀ M, SSet.KanComplex ((A.obj (1 : ℕ)).obj M) := fun M => (hA.2 _).2.1 M.unop
  have : SSet.KanComplex ((pointSpace P hP R).obj (1 : ℕ)) := kanComplex_pointSpace P hP R hA.1 _
  refine admitsAdjointCells_homSpace_homSpace_of_map
    (ρ := (repointedι A (pointSpaceTarget P hP R)).app (1 : ℕ)) hi
    (mem_range_part_of_restrictions hι (1 : ℕ)) hD (hA.2 (1 : ℕ))
    (fun M => kanComplex_repointed kA M) (isWeakEquivalence_homSpaceMap_repointedι kA)
    (fun z hends hadj => (hι _ _ z).2
      (mem_cellPart_threeShape P hP R hA (fun i => (hι _ _ _).1 (hends i)) hadj))
    (fun w => ?_) (fun x y c d z w h => hasSecondAdjoints_image hA hS hF z w h) x y c d
  have h : imageCellAt P hP R (𝟙 _) (((ι.app (1 : ℕ)).app (op threeShape)).app (op ⦋0⦌) w) ∈
      {x | HasAdjointLift (A.obj (1 : ℕ)) x} := by
    have h := ((hι _ (op threeShape) _).1 ⟨w, rfl⟩ (globularShape 4 3)
      (mem_partShapes.2 (Or.inr (Or.inr rfl))) (eqToHom threeShape_eq.symm)).2.2 rfl (𝟙 _)
      threeShape_eq
    rw [imageCellAt_map, imageCellAt_map, map_map_point, map_map_point, eqToHom_trans,
      eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id] at h
    exact h
  simp only [imageCellAt, CategoryTheory.Functor.map_id] at h
  exact h

end BraidedDualizability.RigidField

end
