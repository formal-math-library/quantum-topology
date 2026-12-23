import Canon.PrTensor.Presentation.Proofs.Model4.Product.PairIcon
import Canon.PrTensor.Presentation.Proofs.Model4.Product.ThreeProductCell

/-!
# The cells of products of transformations

A product of transformations of centered bimodule functors is a morphism of the strings of pairs
of the two products of functors. It fixes the ends, and its components are the morphisms of
strings of the two factors and of the product.

## Main results

* `BraidedDualizability.BrTensModel.exists_fourProdCell`: the morphism.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel TensModel.UnitVect GridDiagram
open PrTensor.BimodCatB (ProductComparison IsProductVia IsProductTransformation)

universe u

variable {k : Type u} [Field k] {A A' AA B B' BB : PrTensor.BrTensCat k}
  {C D : PrTensor.CentralAlg A B} {C' D' : PrTensor.CentralAlg A' B'}
  {CC DD : PrTensor.CentralAlg AA BB} {PA : PrTensor.BrTensCat.Product A A' AA}
  {PB : PrTensor.BrTensCat.Product B B' BB} {PC : PrTensor.CentralAlg.Product C C' PA PB CC}
  {PD : PrTensor.CentralAlg.Product D D' PA PB DD} {M N : PrTensor.CenteredBimod C D}
  {M' N' : PrTensor.CenteredBimod C' D'} {R R' : PrTensor.CenteredBimod CC DD}
  {E : PrTensor.CenteredBimod.Product M M' PC PD R}
  {E' : PrTensor.CenteredBimod.Product N N' PC PD R'}
  {f f₁ : M ⟶ N} {f' f₁' : M' ⟶ N'} {g g₁ : R ⟶ R'}
  {e : ProductComparison E.toExternalProduct E'.toExternalProduct f.toHom f'.toHom g.toHom}
  {e₁ : ProductComparison E.toExternalProduct E'.toExternalProduct f₁.toHom f₁'.toHom g₁.toHom}

/-- Two morphisms of planes of centered functors agree on every side of the first direction. -/
theorem centeredPlaneHomFunctor_restrictP_eq (F F₁ : M ⟶ N) (i : Fin 2) :
    ((centeredPlaneHomFunctor M N).obj F₁).restrict (SimplexCategory.δ (n := 0) i).toOrderHom
        OrderHom.id =
      ((centeredPlaneHomFunctor M N).obj F).restrict (SimplexCategory.δ (n := 0) i).toOrderHom
        OrderHom.id := by
  fin_cases i
  · exact eq_of_heq ((centeredPlaneHomFunctor_right F₁).trans
      (centeredPlaneHomFunctor_right F).symm)
  · exact eq_of_heq ((centeredPlaneHomFunctor_left F₁).trans
      (centeredPlaneHomFunctor_left F).symm)

/-- Two morphisms of planes of centered functors agree on every side of the second direction. -/
theorem centeredPlaneHomFunctor_restrictQ_eq (F F₁ : M ⟶ N) (i : Fin 2) :
    ((centeredPlaneHomFunctor M N).obj F₁).restrict OrderHom.id
        (SimplexCategory.δ (n := 0) i).toOrderHom =
      ((centeredPlaneHomFunctor M N).obj F).restrict OrderHom.id
        (SimplexCategory.δ (n := 0) i).toOrderHom := by
  fin_cases i
  · exact eq_of_heq ((centeredPlaneHomFunctor_target F₁).trans
      (centeredPlaneHomFunctor_target F).symm)
  · exact eq_of_heq ((centeredPlaneHomFunctor_source F₁).trans
      (centeredPlaneHomFunctor_source F).symm)

/-- A product of transformations is a morphism of the strings of pairs that fixes the ends and
whose components are the morphisms of the transformations. -/
theorem exists_fourProdCell {η : f ⟶ f₁} {η' : f' ⟶ f₁'} {ζ : g ⟶ g₁}
    (hζ : IsProductTransformation E.toExternalProduct E'.toExternalProduct
      (F := f.toHom) (F' := f₁.toHom) (G := f'.toHom) (G' := f₁'.toHom)
      (H := g.toHom) (H' := g₁.toHom) e e₁ η η' ζ) :
    ∃ v : threeProdCell hζ.1 ⟶ threeProdCell hζ.2.1, FixesEnds v ∧
      HEq (((moritaGrids k).restrG fstMap 1 1 1).map v) (fourCell η) ∧
      HEq (((moritaGrids k).restrG sndMap 1 1 1).map v) (fourCell η') ∧
      HEq (((moritaGrids k).restrG mulMap 1 1 1).map v) (fourCell ζ) := by
  have he := fun {p q : Fin 2} (l : p ≤ q) {i j : Fin 2} (h : i ≤ j) X Y ↦
    bimodPlaneProductHom_comm hζ l h X Y
  obtain ⟨-, -, -, s₁, s₀, q₁, q₀, p₁, p₀⟩ := threeProdCell_faces hζ.1
  obtain ⟨-, -, -, s₁', s₀', q₁', q₀', p₁', p₀'⟩ := threeProdCell_faces hζ.2.1
  have hη := fixesSquare_centeredPlaneHomFunctor η
  have hη' := fixesSquare_centeredPlaneHomFunctor η'
  have hζ' := fixesSquare_centeredPlaneHomFunctor ζ
  have hP : ∀ i : Fin 2,
      ((moritaGrids k).restrP 2 (SimplexCategory.δ (n := 0) i) 1 1).obj (threeProdCell hζ.1) =
        ((moritaGrids k).restrP 2 (SimplexCategory.δ (n := 0) i) 1 1).obj (threeProdCell hζ.2.1) :=
    Fin.forall_fin_two.2 ⟨p₀.trans p₀'.symm, p₁.trans p₁'.symm⟩
  have hQ : ∀ i : Fin 2,
      ((moritaGrids k).restrQ 2 1 (SimplexCategory.δ (n := 0) i) 1).obj (threeProdCell hζ.1) =
        ((moritaGrids k).restrQ 2 1 (SimplexCategory.δ (n := 0) i) 1).obj (threeProdCell hζ.2.1) :=
    Fin.forall_fin_two.2 ⟨q₀.trans q₀'.symm, q₁.trans q₁'.symm⟩
  have hS : ∀ i : Fin 2,
      ((moritaGrids k).restrS 2 1 1 (SimplexCategory.δ (n := 0) i)).obj (threeProdCell hζ.1) =
        ((moritaGrids k).restrS 2 1 1 (SimplexCategory.δ (n := 0) i)).obj (threeProdCell hζ.2.1) :=
    Fin.forall_fin_two.2 ⟨s₀.trans s₀'.symm, s₁.trans s₁'.symm⟩
  refine ⟨productHomStringMap he (bimodPair E).2 (bimodPair E').2
    (isIsoDiag_centeredPlaneHom η) (isIsoDiag_centeredPlaneHom η') (isIsoDiag_centeredPlaneHom ζ),
    ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨hP i, eq_eqToHom_of_heq_id _ ?_⟩
    exact restrictStrings_productHomStringMap_eq_id he _ _ _ _ _
      (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id
      (centeredPlaneHomFunctor_restrictP_eq f f₁ i) (centeredPlaneHomFunctor_restrictP_eq f' f₁' i)
      (centeredPlaneHomFunctor_restrictP_eq g g₁ i) (hη.fixesP i) (hη'.fixesP i) (hζ'.fixesP i)
  · refine ⟨hQ i, eq_eqToHom_of_heq_id _ ?_⟩
    exact restrictStrings_productHomStringMap_eq_id he _ _ _ _ _
      OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom
      (centeredPlaneHomFunctor_restrictQ_eq f f₁ i) (centeredPlaneHomFunctor_restrictQ_eq f' f₁' i)
      (centeredPlaneHomFunctor_restrictQ_eq g g₁ i) (hη.fixesQ i) (hη'.fixesQ i) (hζ'.fixesQ i)
  · exact ⟨hS i,
      eq_eqToHom_of_heq_id _ (GridCondition.heq_id_of_subsingleton (R := Fin 1) _ (hS i))⟩
  · exact restrictStrings_productHomStringMap_colour he _ _ _ _ _ (colourMap fstMap) TwoPart.fst
      rfl (isMorita_bimodPlane M) (isMorita_bimodPlane N) _
  · exact restrictStrings_productHomStringMap_colour he _ _ _ _ _ (colourMap sndMap) TwoPart.snd
      rfl (isMorita_bimodPlane M') (isMorita_bimodPlane N') _
  · exact restrictStrings_productHomStringMap_colour he _ _ _ _ _ (colourMap mulMap) TwoPart.both
      rfl (isMorita_bimodPlane R) (isMorita_bimodPlane R') _

end BraidedDualizability.BrTensModel

end
