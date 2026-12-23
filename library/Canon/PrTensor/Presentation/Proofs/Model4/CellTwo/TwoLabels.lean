import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopLabels
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredPlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SquareCells
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SquareExhaustion

/-!
# The cells of dimension two, three and four of all of `BrTens` are exhaustive

Every square with degenerate sides between the edges of two central algebras is joined by an
invertible string to that of a centered bimodule category, every string between two such squares
is, up to a morphism fixing the ends, that of a centered functor, and the morphisms fixing the
ends are the transformations.

## Main results

* `BraidedDualizability.BrTensModel.exists_twoCell`;
* `BraidedDualizability.BrTensModel.exists_threeCell`;
* `BraidedDualizability.BrTensModel.fourCell_bijective`.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram GridCondition

universe u

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}

/-- The planes on the sides of the first direction of the squares between `A` and `B`. -/
abbrev squareSidesP (A B : PrTensor.BrTensCat k) : Fin 2 → Plane k (Fin 1) (Fin 2) :=
  ![objPlane B (Fin 2), objPlane A (Fin 2)]

/-- The planes on the sides of the second direction of the squares between `C` and `D`. -/
abbrev squareSidesQ (C D : PrTensor.CentralAlg A B) : Fin 2 → Plane k (Fin 2) (Fin 1) :=
  ![onePlane D, onePlane C]

/-- They are Morita. -/
theorem isMorita_squareSidesP (A B : PrTensor.BrTensCat k) :
    ∀ i, (squareSidesP A B i).IsMorita :=
  Fin.forall_fin_two.2 ⟨isMorita_objPlane B _, isMorita_objPlane A _⟩

/-- They are Morita. -/
theorem isMorita_squareSidesQ (C D : PrTensor.CentralAlg A B) :
    ∀ i, (squareSidesQ C D i).IsMorita :=
  Fin.forall_fin_two.2 ⟨isMorita_onePlane D, isMorita_onePlane C⟩

/-- The degenerate strings at a vertex of a braided tensor category on the side of a square. -/
theorem restrS_restrQ_objCell (A : PrTensor.BrTensCat k) :
    ((moritaGrids k).restrS 1 0 1 (SimplexCategory.σ 0)).obj
        (((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell A)) =
      planeObj (p := 0) (q := 1) (objPlane A (Fin 2)) (isMorita_objPlane A _) 1 :=
  (congrArg _ (restrQ_objCell A)).trans (restrS_planeObj _ _)

/-- The degenerate strings at the edge of a central algebra on the side of a square. -/
theorem restrS_oneCell (C : PrTensor.CentralAlg A B) :
    ((moritaGrids k).restrS 1 1 0 (SimplexCategory.σ 0)).obj (oneCell C) =
      planeObj (p := 1) (q := 0) (onePlane C) (isMorita_onePlane C) 1 :=
  restrS_planeObj _ _

/-- Up to equivalence, centered bimodule categories are all the squares between two edges whose
other two sides are degenerate. -/
theorem exists_twoCell (x : (moritaGrids k).cat 1 1 1 0)
    (hs : ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 1) 0).obj x = oneCell C)
    (ht : ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 0) 0).obj x = oneCell D)
    (hl : ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 1 0).obj x =
      ((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell A))
    (hr : ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 1 0).obj x =
      ((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell B)) :
    ∃ (M : PrTensor.CenteredBimod C D) (f : (moritaGrids k).cat 1 1 1 1),
      Universe.IsInvertibleString
          ((moritaGrids k).column (Canon.SegalGamma.mk 1) (op ⦋1⦌) (op ⦋1⦌)) f ∧
        ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 1)).obj f = x ∧
        ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 0)).obj f = twoCell M ∧
        ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 1) 1).obj f =
          ((moritaGrids k).restrS 1 1 0 (SimplexCategory.σ 0)).obj (oneCell C) ∧
        ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 0) 1).obj f =
          ((moritaGrids k).restrS 1 1 0 (SimplexCategory.σ 0)).obj (oneCell D) ∧
        ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 1 1).obj f =
          ((moritaGrids k).restrS 1 0 1 (SimplexCategory.σ 0)).obj
            (((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell A)) ∧
        ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 1 1).obj f =
          ((moritaGrids k).restrS 1 0 1 (SimplexCategory.σ 0)).obj
            (((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell B)) := by
  have xl := hl.trans (restrQ_objCell A)
  have xr := hr.trans (restrQ_objCell B)
  obtain ⟨M, F, hF, fl, fr, fs, ft⟩ := exists_planeHom_centeredPlane (C := C) (D := D)
    ((x.1 0).1.plane (fullColour 1))
    (congrArg (fun w : (moritaGrids k).cat 1 0 1 0 ↦ (w.1 0).1.plane (fullColour 1)) xl)
    (congrArg (fun w : (moritaGrids k).cat 1 0 1 0 ↦ (w.1 0).1.plane (fullColour 1)) xr)
    (congrArg (fun w : (moritaGrids k).cat 1 1 0 0 ↦ (w.1 0).1.plane (fullColour 1)) hs)
    (congrArg (fun w : (moritaGrids k).cat 1 1 0 0 ↦ (w.1 0).1.plane (fullColour 1)) ht)
  obtain ⟨f, hf, f₁, f₀, fP, fQ⟩ := exists_invertibleString_square (B := bimodPlane M) x
    (isMorita_bimodPlane M) (isMorita_squareSidesP A B) (isMorita_squareSidesQ C D)
    (Fin.forall_fin_two.2 ⟨xr, xl⟩) (Fin.forall_fin_two.2 ⟨ht, hs⟩)
    (Fin.forall_fin_two.2 ⟨bimodPlane_right M, bimodPlane_left M⟩)
    (Fin.forall_fin_two.2 ⟨bimodPlane_target M, bimodPlane_source M⟩) F hF
    (Fin.forall_fin_two.2 ⟨fr, fl⟩) (Fin.forall_fin_two.2 ⟨ft, fs⟩)
  exact ⟨M, f, hf, f₁, f₀, (fQ 1).trans (restrS_oneCell C).symm,
    (fQ 0).trans (restrS_oneCell D).symm, (fP 1).trans (restrS_restrQ_objCell A).symm,
    (fP 0).trans (restrS_restrQ_objCell B).symm⟩

variable {M N : PrTensor.CenteredBimod C D}

/-- A string between two squares of bimodule categories with degenerate sides is that of a
functor. -/
theorem exists_threeCell (x : (moritaGrids k).cat 1 1 1 1)
    (h₁ : ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 1)).obj x = twoCell M)
    (h₀ : ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 0)).obj x = twoCell N)
    (hs : ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 1) 1).obj x =
      ((moritaGrids k).restrS 1 1 0 (SimplexCategory.σ 0)).obj (oneCell C))
    (ht : ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 0) 1).obj x =
      ((moritaGrids k).restrS 1 1 0 (SimplexCategory.σ 0)).obj (oneCell D))
    (hl : ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 1 1).obj x =
      ((moritaGrids k).restrS 1 0 1 (SimplexCategory.σ 0)).obj
        (((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell A)))
    (hr : ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 1 1).obj x =
      ((moritaGrids k).restrS 1 0 1 (SimplexCategory.σ 0)).obj
        (((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell B))) :
    ∃ (f : M ⟶ N) (e : x ≅ threeCell f), FixesEnds e.hom := by
  refine exists_iso_homString_square (hA := isMorita_bimodPlane M) (hB := isMorita_bimodPlane N)
    (ha := isMorita_squareSidesP A B) (hc := isMorita_squareSidesQ C D)
    (Fin.forall_fin_two.2 ⟨bimodPlane_right M, bimodPlane_left M⟩)
    (Fin.forall_fin_two.2 ⟨bimodPlane_right N, bimodPlane_left N⟩)
    (Fin.forall_fin_two.2 ⟨bimodPlane_target M, bimodPlane_source M⟩)
    (Fin.forall_fin_two.2 ⟨bimodPlane_target N, bimodPlane_source N⟩)
    (centeredPlaneHomFunctor M N).obj
    (fun f ↦ Fin.forall_fin_two.2
      ⟨centeredPlaneHomFunctor_right f, centeredPlaneHomFunctor_left f⟩)
    (fun f ↦ Fin.forall_fin_two.2
      ⟨centeredPlaneHomFunctor_target f, centeredPlaneHomFunctor_source f⟩)
    (fun H hP hQ ↦ ?_) x h₁ h₀
    (Fin.forall_fin_two.2
      ⟨hr.trans (restrS_restrQ_objCell B), hl.trans (restrS_restrQ_objCell A)⟩)
    (Fin.forall_fin_two.2 ⟨ht.trans (restrS_oneCell D), hs.trans (restrS_oneCell C)⟩)
  have hP₁ := hP 1
  have hP₀ := hP 0
  have hQ₁ := hQ 1
  have hQ₀ := hQ 0
  rw [SimplexCategory.δ_one_eq_const] at hP₁ hQ₁
  rw [SimplexCategory.δ_zero_eq_const] at hP₀ hQ₀
  obtain ⟨f, u, hu⟩ := exists_centeredPlaneHomFunctor_iso H hP₁ hP₀ hQ₁ hQ₀
  exact ⟨f, u, hu.fixesP, hu.fixesQ⟩

/-- Transformations are the morphisms fixing the ends. -/
theorem fourCell_bijective (f g : M ⟶ N) :
    Function.Bijective fun η : f ⟶ g ↦
      (⟨fourCell η, fourCell_fixesEnds η⟩ :
        { v : threeCell f ⟶ threeCell g // FixesEnds v }) :=
  bijective_homStringMap_square (hA := isMorita_bimodPlane M) (hB := isMorita_bimodPlane N)
    (fun η ↦ (centeredPlaneHomFunctor M N).map η) (fun η ↦ isIsoDiag_centeredPlaneHom η)
    (fun _ _ h ↦ (centeredPlaneHomFunctor_map_bijective f g).1 (Subtype.ext h))
    fourCell_fixesEnds
    fun θ _ hP hQ ↦ by
      obtain ⟨η, hη⟩ := (centeredPlaneHomFunctor_map_bijective f g).2 ⟨θ, ⟨hP, hQ⟩⟩
      exact ⟨η, congrArg Subtype.val hη⟩

end BraidedDualizability.BrTensModel

end
