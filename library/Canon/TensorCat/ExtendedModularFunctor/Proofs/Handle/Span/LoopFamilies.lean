/-
Cobordisms which show expressions in the columns about the loop.
-/
import Canon.DGGPR.Proofs.Local.RowExistence
import Canon.DGGPR.Proofs.Local.VariationExistence
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Linear
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.BallExpression
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.LoopRests

/-!
# Families in the columns about the loop

Graphs on the space of a handle read backwards followed by the handle which are the same outside
one column about the loop form cube families.  A loop with an expression on it exists with the
plain loop, and the maps of two of them are compared by the evaluations.

## Main results

* `BordismPresentation.ModularFunctor.exists_graph_of_isCubeFamilyIn`: members on the space of
  the chart.
* `BordismPresentation.ModularFunctor.IsHandleMap.isCubeFamily_loop`,
  `isCubeFamily_pair`, `isCubeFamily_spare`: the three columns.
* `BordismPresentation.ModularFunctor.IsHandleMap.exists_loopMembers`, `exists_pairMembers`.
* `BordismPresentation.ModularFunctor.RespectsEval.map_eq_smul_of_eval`: two members.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Members

variable {S S' : DecoratedSurface C} {ι : Type} {X Y : FreeMonoidalCategory (C × Bool)}
  {E : ι → RibbonDiagramB C X Y} {B : BordismB S.surface S'.surface}
  {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} {rest : BordismFigure C B.carrier} {n : ℤ}

/-- A member of a cube family is a graph on the bordism of its chart. -/
theorem exists_graph_of_isCubeFamilyIn {W : ι → DecoratedCobordism S S'}
    (h : IsCubeFamilyIn W E B χ U rest n) (i : ι) :
    ∃ K : CobordismGraph (S := S) (S' := S') B,
      K.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i)) := by
  obtain ⟨ψ, hψ, -, hm⟩ := h.member i
  exact ⟨(W i).graph.map ψ hψ, ((W i).graph.figure_map ψ hψ).trans hm⟩

/-- Graphs on one bordism with these figures are a cube family. -/
theorem isCubeFamilyIn_graphs {K : ι → CobordismGraph (S := S) (S' := S') B} (hU : IsOpen U)
    (hcol : column ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U ∧ InjOn χ U ∧ ∀ p ∈ U,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt B.orientation χ p)
    (hr : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr' : ∀ w ∈ rest.2, ∀ r, w.1 r ∉ χ '' column)
    (hK : ∀ i, (K i).figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i))) (n : ℤ) :
    IsCubeFamilyIn (fun i => ⟨B, K i, n⟩) E B χ U rest n :=
  ⟨hU, hcol, hχ.1, hχ.2.1, hχ.2.2, hr, hr', fun i =>
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl B, rfl, by
      rw [Diffeomorph.coe_refl, BordismFigure.map_id_eq]
      exact hK i⟩⟩

end Members

section Loop

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T}
  {X : SmoothModel S} {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier} {l : T.index → C} {ι : Type}
  (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

/-- **Expressions on the loop**, in the long column moved by `s`, are a cube family. -/
theorem IsHandleMap.isCubeFamily_loop (s : ℝ) {x : C}
    {E : ι → RibbonDiagramB C (.of (x, true)) (.of (x, true))}
    {K : ι → CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z}
    (hK : ∀ i, (K i).figure = keepFigure X G q j₁ j₂ l ⊔
      (rod (loopLine X a b q j₁ j₂) (outsideHeights s) x, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ shiftedPlace s) (columnFigure (E i))) :
    IsCubeFamily (fun i => (⟨Z, K i, 0⟩ : DecoratedCobordism (Y.decorate l) (Y.decorate l))) E :=
  ⟨Z, _, _, _, _, isCubeFamilyIn_graphs isOpen_placeRegion column_subset_placeRegion
    (hq.isColumnChart_places hg s).1 (fun _ hz => hq.loopRest_notMem hg s l x hz)
    (fun w hw => by rcases hw with hw | hw <;> exact hw.elim) hK 0⟩

/-- **Expressions in the paired column** are a cube family. -/
theorem IsHandleMap.isCubeFamily_pair {x w : C}
    {f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (.of (w, true))}
    {g : RibbonDiagramB.obj (.of (w, true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))}
    {E : ι → RibbonDiagramB C (FreeMonoidalCategory.tensor (.of (x, true)) (.of (w, true)))
      (FreeMonoidalCategory.tensor (.of (x, true)) (.of (w, true)))}
    {K : ι → CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z}
    (hK : ∀ i, (K i).figure = pairRest X G q j₁ j₂ l x w f g ⊔
      Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace) (columnFigure (E i))) :
    IsCubeFamily (fun i => (⟨Z, K i, 0⟩ : DecoratedCobordism (Y.decorate l) (Y.decorate l))) E :=
  ⟨Z, _, _, _, _, isCubeFamilyIn_graphs isOpen_placeRegion column_subset_placeRegion
    (hq.isColumnChart_places hg 0).2.1 (hq.pairRest_notMem hg l x w f g).1
    (hq.pairRest_notMem hg l x w f g).2 hK 0⟩

/-- **A closed expression in the spare column** beside an expression on the loop: with and
without it a cube family. -/
theorem IsHandleMap.isCubeFamily_spare {x : C}
    {E : RibbonDiagramB C (.of (x, true)) (.of (x, true))}
    {u : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {K : Bool → CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z}
    (hK₁ : (K true).figure = keepFigure X G q j₁ j₂ l ⊔
      (rod (loopLine X a b q j₁ j₂) (outsideHeights 0) x, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace) (columnFigure E) ⊔
          Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ sparePlace) (columnFigure u))
    (hK₀ : (K false).figure = keepFigure X G q j₁ j₂ l ⊔
      (rod (loopLine X a b q j₁ j₂) (outsideHeights 0) x, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace) (columnFigure E)) :
    IsCubeFamily (fun i => (⟨Z, K i, 0⟩ : DecoratedCobordism (Y.decorate l) (Y.decorate l)))
      fun i => bif i then u else RibbonDiagramB.id FreeMonoidalCategory.unit := by
  refine ⟨Z, _, _, _, _, isCubeFamilyIn_graphs isOpen_placeRegion column_subset_placeRegion
    (hq.isColumnChart_places hg 0).2.2 (hq.spareRest_notMem hg l x E).1
    (hq.spareRest_notMem hg l x E).2 (fun i => ?_) 0⟩
  cases i
  · rw [hK₀, cond_false, columnFigure_id_unit,
      show Figure.image (𝓡∂ (2 + 1)) _ (⊥ : Figure C) = ⊥ from Prod.ext (image_empty _)
        (eq_empty_of_forall_notMem fun w ⟨_, h0, _⟩ => h0), sup_bot_eq]
  · exact hK₁

/-- **Expressions on a loop exist** with the plain loop. -/
theorem IsHandleMap.exists_loopMembers {x : C}
    {K₀ : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z}
    (hK₀ : K₀.figure = keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (Ico 0 4) x, ∅))
    (E : ι → RibbonDiagramB C (.of (x, true)) (.of (x, true))) :
    ∃ K : ι → CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z, ∀ i, (K i).figure =
      keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (outsideHeights 0) x, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace) (columnFigure (E i)) := by
  have h := isCubeFamilyIn_graphs (K := fun _ : Unit => K₀)
    (E := fun _ => RibbonDiagramB.id (FreeMonoidalCategory.of (x, true))) isOpen_placeRegion
    column_subset_placeRegion (hq.isColumnChart_places hg 0).1
    (rest := keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (outsideHeights 0) x, ∅))
    (fun _ hz => hq.loopRest_notMem hg 0 l x hz)
    (fun w hw => by rcases hw with hw | hw <;> exact hw.elim)
    (fun _ => by rw [sup_assoc, hq.rod_outside_sup_id hg, hK₀]) 0
  obtain ⟨W, hW, -⟩ := exists_isCubeFamilyIn_of_id h E
  choose K hK using fun i => exists_graph_of_isCubeFamilyIn hW (some i)
  exact ⟨K, fun i => by rw [hK i, shiftedPlace_zero]; rfl⟩

/-- **Expressions on the loop and a parallel strand exist** with the two parallel strands. -/
theorem IsHandleMap.exists_pairMembers {x w : C}
    {f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (.of (w, true))}
    {g : RibbonDiagramB.obj (.of (w, true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))}
    {K₀ : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z}
    (hK₀ : K₀.figure = keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (Ico 0 4) x, ∅) ⊔
      Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ sparePlace)
        (columnFigure ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (.of (w, true)) f).comp
          (RibbonDiagramB.coupon (.of (w, true)) FreeMonoidalCategory.unit g))))
    (E : ι → RibbonDiagramB C (FreeMonoidalCategory.tensor (.of (x, true)) (.of (w, true)))
      (FreeMonoidalCategory.tensor (.of (x, true)) (.of (w, true)))) :
    ∃ K : ι → CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z, ∀ i, (K i).figure =
      pairRest X G q j₁ j₂ l x w f g ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace) (columnFigure (E i)) := by
  have h := isCubeFamilyIn_graphs (K := fun _ : Unit => K₀)
    (E := fun _ => RibbonDiagramB.id
      (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (x, true))
        (FreeMonoidalCategory.of (w, true)))) isOpen_placeRegion column_subset_placeRegion
    (hq.isColumnChart_places hg 0).2.1 (hq.pairRest_notMem hg l x w f g).1
    (hq.pairRest_notMem hg l x w f g).2
    (fun _ => by rw [hK₀, hq.pairRest_sup_id hg]) 0
  obtain ⟨W, hW, -⟩ := exists_isCubeFamilyIn_of_row h E
  choose K hK using fun i => exists_graph_of_isCubeFamilyIn hW (some i)
  exact ⟨K, fun i => hK i⟩

end Loop

section Maps

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}

/-- **Two members of a family**: proportional evaluations give proportional maps. -/
theorem RespectsEval.map_eq_smul_of_eval (h : RespectsEval θ Th)
    {X Y : FreeMonoidalCategory (C × Bool)} {E₁ E₀ : RibbonDiagramB C X Y} {c : ℂ}
    (hends : RibbonDiagramB.ends X ++ RibbonDiagramB.ends Y ≠ [])
    (he : RibbonDiagramB.eval θ E₁ = c • RibbonDiagramB.eval θ E₀) {S T : Cob (cobordismLaws C)}
    {W : Bool → DecoratedCobordism S.surface T.surface}
    (hW : IsCubeFamily W fun i => bif i then E₁ else E₀) (hA : ∀ i, (W i).IsAdmissible)
    (x : Th.functor.obj S) :
    Th.functor.map (Cob.homMk (W true) (hA true)) x =
      c • Th.functor.map (Cob.homMk (W false) (hA false)) x := by
  have key := h.sum_smul_map_eq_zero (fun i => bif i then (1 : ℂ) else -c) hends
    (by simp [he]) hW hA x
  simpa [sub_eq_zero, ← sub_eq_add_neg] using key

end Maps

end BordismPresentation.ModularFunctor

end
