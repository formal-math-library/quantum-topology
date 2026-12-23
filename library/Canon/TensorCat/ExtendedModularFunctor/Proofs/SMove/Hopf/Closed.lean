/-
The value of the closed manifold of an S-move with its picture in the three-sphere.
-/
import Canon.DGGPR.Proofs.LawsHold.Support
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.SwapGluing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Correct
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.HalfPicture
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Match
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.PictureCharts
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Pieces
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Places
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Seam
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.SphereSeam

/-!
# The two halves glued

Two halves seen in the sphere, one in the straightened band and one in the band turned back,
glued by a representative of the quarter turn, make the 3-sphere; after the correction of the
representative away from the graph the graph is the picture of the S-move.

## Main results

* `BordismPresentation.ModularFunctor.figure_halves`: the graph of the glued manifold.
* `BordismPresentation.ModularFunctor.HasInvariantValue.value_of_halves`: its value.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Manifold TensorCat
open CGP.UnitBall (flipHeight contDiff_flipHeight flipHeight_flipHeight)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- A map from space is a local diffeomorphism at interior points only. -/
theorem notMem_outSeam_of_isLocalDiffeomorphAt {M N : ClosedOrientedManifold 2}
    (W : BordismB M N) {c : ℝ × ℝ × ℝ → W.carrier} {p : ℝ × ℝ × ℝ}
    (hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ c p) :
    c p ∉ W.outCollar '' {p | p.1.1 0 = 0} := fun h => by
  have hi := (hc.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  have hb : c p ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
    rw [W.boundary_eq]
    exact Or.inr h
  exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi hb

/-- The same at the incoming end. -/
theorem notMem_inSeam_of_isLocalDiffeomorphAt {M N : ClosedOrientedManifold 2}
    (W : BordismB M N) {c : ℝ × ℝ × ℝ → W.carrier} {p : ℝ × ℝ × ℝ}
    (hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ c p) :
    c p ∉ W.inCollar '' {p | p.1.1 0 = 0} :=
  notMem_outSeam_of_isLocalDiffeomorphAt (BordismB.reverse W) hc

/-- Upside down a chart is a chart. -/
theorem isLocalDiffeomorphAt_comp_flipHeight {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] {c : ℝ × ℝ × ℝ → Z} {p : ℝ × ℝ × ℝ}
    (hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ c (flipHeight p)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (c ∘ flipHeight) p :=
  IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z
    (({ toFun := flipHeight
        invFun := flipHeight
        left_inv := flipHeight_flipHeight
        right_inv := flipHeight_flipHeight
        contMDiff_toFun := contDiff_flipHeight.contMDiff
        contMDiff_invFun := contDiff_flipHeight.contMDiff } :
      (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)).isLocalDiffeomorph p) hc

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A part of a figure has no further points. -/
theorem figurePoints_mono {F F' : Figure C} (h : F ≤ F') : figurePoints F ⊆ figurePoints F' :=
  union_subset_union (image_mono h.1) (biUnion_subset_biUnion_left h.2)

/-- The image of a figure is in the points of the figure. -/
theorem mem_support_of_mem_figurePoints {R U : DecoratedSurface C} {N : DecoratedCobordism R U}
    {F : Figure C} {c : ℝ × ℝ × ℝ → N.toBordismB.carrier}
    (h : Figure.image (𝓡∂ (2 + 1)) c F ≤ N.graph.figure) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ figurePoints F) : c p ∈ N.graph.support := by
  refine Or.inl (Or.inl ?_)
  rw [N.graph.iUnion_chart_image_support_eq]
  rcases hp with ⟨z, hz, rfl⟩ | hp
  · exact Or.inl ⟨_, h.1 ⟨z, hz, rfl⟩, rfl⟩
  · obtain ⟨w, hw, s, rfl⟩ := mem_iUnion₂.1 hp
    exact Or.inr (mem_iUnion₂.2 ⟨(c ∘ w.1, w.2), h.2 ⟨w, hw, rfl, IsSameCoupon.refl _⟩, s, rfl⟩)

variable {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 1) (P.order 2) T} {Y Y' : SmoothModel T}
  {l : T.index → C} {σ : T.index ≃ T.index} {h : DiscHomeo σ}
  {d : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y'.surface.carrier} {hd : Y.Represents Y' h d}
  {N₁ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    (Y.decorate fun i => l (σ i))}
  {N₂ : DecoratedCobordism (Y'.decorate l) (DecoratedSurface.empty : DecoratedSurface C)}
  {K : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    (DecoratedSurface.empty : DecoratedSurface C)}
  {j₁ : N₁.toBordismB.carrier → K.toBordismB.carrier}
  {j₂ : N₂.toBordismB.carrier → K.toBordismB.carrier}
  {Θ Θ' : ℝ → ℂ → ℂ} {Ψ : N₁.toBordismB.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {Ψ' : N₂.toBordismB.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {c₁ a₁ : ℝ × ℝ × ℝ → N₁.toBordismB.carrier} {c₂ a₂ : ℝ × ℝ × ℝ → N₂.toBordismB.carrier}
  {B B' : Boundary C} {Da : Diagram (Boundary.empty : Boundary C) B}
  {Db : Diagram B' (Boundary.empty : Boundary C)} {la lb : Fin 3 → C} {V A A' U U' : C}
  {E : RibbonDiagramB C (.of (A', true)) (.of (A, false))}
  {F : RibbonDiagramB C (.of (U, false)) (.of (U', true))}

/-- **The graph of the glued manifold** in the charts of the pieces. -/
theorem figure_halves [Subsingleton T.index] (j : T.index) (hl : l (σ j) = V)
    (hg : BordismB.IsGluing (N₁.toBordismB.relabelOut d hd.preserves) N₂.toBordismB K.toBordismB
      j₁ j₂)
    (hfig : K.graph.figure = N₁.graph.figure.map j₁ ⊔ (N₂.graph.figure.map j₂ ⊔
      ((ribbonsOver (bicollar (N₁.toBordismB.relabelOut d hd.preserves) N₂.toBordismB j₁ j₂)
        (Y'.decorate l).marks {0}, ∅) : BordismFigure C K.toBordismB.carrier)))
    (h₁ : IsHalfPicture P (swapGluing G) Θ N₁.toBordismB Ψ c₁ a₁)
    (h₂ : IsHalfPicture P (swapGluing G) Θ' (BordismB.reverse N₂.toBordismB) Ψ' c₂ a₂)
    (hB : B.pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), la k, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB' : B'.pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lb k, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hf₁ : N₁.graph.figure = Figure.image (𝓡∂ (2 + 1)) c₁
        (Da.figure ⊔ (trackFigure 0 (Ioo 1 2) V ∪ trackFigure 1 (Ioc 1 (5 / 4)) A ∪
          trackFigure 2 (Ioc 1 (5 / 4)) A', ∅)) ⊔
      Figure.image (𝓡∂ (2 + 1)) a₁ (columnFigure E))
    (hf₂ : N₂.graph.figure = Figure.image (𝓡∂ (2 + 1)) (c₂ ∘ flipHeight)
        (Db.figure ⊔ (trackFigure 0 (Ioo (-1) 0) V ∪ trackFigure 1 (Ico (-(1 / 4)) 0) U ∪
          trackFigure 2 (Ico (-(1 / 4)) 0) U', ∅)) ⊔
      Figure.image (𝓡∂ (2 + 1)) (a₂ ∘ flipHeight) (columnFigure F)) :
    K.graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (middleChart j₁ j₂ c₁ c₂)
          (Da.figure ⊔ (trackFigure 0 (Ioc 1 2) V ∪ trackFigure 1 (Ioc 1 (5 / 4)) A ∪
            trackFigure 2 (Ioc 1 (5 / 4)) A', ∅)) ⊔
        Figure.image (𝓡∂ (2 + 1)) (j₁ ∘ a₁) (columnFigure E) ⊔
      (Figure.image (𝓡∂ (2 + 1)) (j₂ ∘ c₂ ∘ flipHeight)
          (Db.figure ⊔ (trackFigure 0 (Ioo (-1) 0) V ∪ trackFigure 1 (Ico (-(1 / 4)) 0) U ∪
            trackFigure 2 (Ico (-(1 / 4)) 0) U', ∅)) ⊔
        Figure.image (𝓡∂ (2 + 1)) (j₂ ∘ a₂ ∘ flipHeight) (columnFigure F)) := by
  have hj₁ : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ w := fun w =>
    (hg.contMDiff_left w).mdifferentiableAt (by simp)
  have hj₂ : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ w := fun w =>
    (hg.contMDiff_right w).mdifferentiableAt (by simp)
  set F₁ : Figure C := Da.figure ⊔ (trackFigure 0 (Ioo 1 2) V ∪ trackFigure 1 (Ioc 1 (5 / 4)) A ∪
    trackFigure 2 (Ioc 1 (5 / 4)) A', ∅) with hF₁
  set F₂ : Figure C := Db.figure ⊔ (trackFigure 0 (Ioo (-1) 0) V ∪
    trackFigure 1 (Ico (-(1 / 4)) 0) U ∪ trackFigure 2 (Ico (-(1 / 4)) 0) U', ∅)
  have hr₂ : ∀ p ∈ trackPlaces,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ c₂ p := h₂.regular
  have hra₂ : ∀ p ∈ column,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ a₂ p := h₂.regular_arc
  have hp₁ : ∀ p ∈ figurePoints F₁, p ∈ trackPlaces := fun p hp =>
    (mem_trackPlaces_bottom Da hB Ioo_subset_Ioc_self hp).resolve_right fun h => lt_irrefl _ h.1.2
  have hsplit : Da.figure ⊔ (trackFigure 0 (Ioc 1 2) V ∪ trackFigure 1 (Ioc 1 (5 / 4)) A ∪
      trackFigure 2 (Ioc 1 (5 / 4)) A', ∅) = F₁ ⊔ (trackFigure 0 {2} V, ∅) := by
    have : trackFigure 0 (Ioc (1 : ℝ) 2) V = trackFigure 0 (Ioo 1 2) V ∪ trackFigure 0 {2} V := by
      ext z
      simp only [trackFigure, ← Ioo_union_right (by norm_num : (1 : ℝ) < 2), mem_union,
        mem_ofPred_eq, or_and_right, exists_or]
    rw [this, hF₁]
    refine Prod.ext ?_ ?_
    · show Da.figure.1 ∪ (trackFigure 0 (Ioo 1 2) V ∪ trackFigure 0 {2} V ∪
          trackFigure 1 (Ioc 1 (5 / 4)) A ∪ trackFigure 2 (Ioc 1 (5 / 4)) A') =
        Da.figure.1 ∪ (trackFigure 0 (Ioo 1 2) V ∪ trackFigure 1 (Ioc 1 (5 / 4)) A ∪
          trackFigure 2 (Ioc 1 (5 / 4)) A') ∪ trackFigure 0 {2} V
      ac_rfl
    · show Da.figure.2 ∪ ∅ = (Da.figure.2 ∪ ∅) ∪ ∅
      simp
  have hribb : ((ribbonsOver (bicollar (N₁.toBordismB.relabelOut d hd.preserves) N₂.toBordismB
      j₁ j₂) (Y'.decorate l).marks {0}, ∅) : BordismFigure C K.toBordismB.carrier) =
      Figure.image (𝓡∂ (2 + 1)) (middleChart j₁ j₂ c₁ c₂) (trackFigure 0 {2} V, ∅) :=
    hl ▸ ribbonsOver_seam hd hg h₁.collar h₂.collar l j
  refine (hfig.trans (congrArg (fun R => _ ⊔ (_ ⊔ R)) hribb)).trans ?_
  rw [hf₁, hf₂, hsplit, BordismFigure.map_sup, BordismFigure.map_sup,
    map_figureImage _ j₁ F₁
      (fun z hz => (h₁.regular _ (hp₁ _ (Or.inl ⟨z, hz, rfl⟩))).mdifferentiableAt (by simp))
      fun z _ => hj₁ _,
    map_figureImage a₁ j₁ (columnFigure E)
      (fun z hz => (h₁.regular_arc _ (columnSlab_subset_column hz.2)).mdifferentiableAt (by simp))
      fun z _ => hj₁ _,
    map_figureImage _ j₂ F₂
      (fun z hz => (isLocalDiffeomorphAt_comp_flipHeight (hr₂ _
        (flipHeight_mem_trackPlaces Db hB' (Or.inl ⟨z, hz, rfl⟩)))).mdifferentiableAt (by simp))
      fun z _ => hj₂ _,
    map_figureImage _ j₂ (columnFigure F)
      (fun z hz => (isLocalDiffeomorphAt_comp_flipHeight (hra₂ _
        (flipHeight_mem_column (columnSlab_subset_column hz.2)))).mdifferentiableAt (by simp))
      fun z _ => hj₂ _]
  have hc : Figure.image (𝓡∂ (2 + 1)) (j₁ ∘ c₁) F₁ =
      Figure.image (𝓡∂ (2 + 1)) (middleChart j₁ j₂ c₁ c₂) F₁ := by
    have hev : ∀ p ∈ figurePoints F₁, j₁ ∘ c₁ =ᶠ[𝓝 p] middleChart j₁ j₂ c₁ c₂ := fun p hp => by
      filter_upwards [(isOpen_lt continuous_snd.snd continuous_const).mem_nhds
        (show p ∈ {q : ℝ × ℝ × ℝ | q.2.2 < 2} from (mem_Ioo_of_mem_trackPlaces (hp₁ p hp)).2)]
        with q hq
      exact (if_pos (le_of_lt hq)).symm
    exact image_congr_of_eventuallyEq _ (fun z hz => hev _ (Or.inl ⟨z, hz, rfl⟩)) fun w hw q =>
      (hev _ (Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩))).eq_of_nhds
  have hsup : Figure.image (𝓡∂ (2 + 1)) (middleChart j₁ j₂ c₁ c₂) (F₁ ⊔ (trackFigure 0 {2} V, ∅)) =
      Figure.image (𝓡∂ (2 + 1)) (middleChart j₁ j₂ c₁ c₂) F₁ ⊔
        Figure.image (𝓡∂ (2 + 1)) (middleChart j₁ j₂ c₁ c₂) (trackFigure 0 {2} V, ∅) := by
    refine Prod.ext (image_union _ _ _) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨w₀, hw₀ | hw₀, hh⟩
      exacts [Or.inl ⟨w₀, hw₀, hh⟩, Or.inr ⟨w₀, hw₀, hh⟩]
    · rintro (⟨w₀, hw₀, hh⟩ | ⟨w₀, hw₀, hh⟩)
      exacts [⟨w₀, Or.inl hw₀, hh⟩, ⟨w₀, Or.inr hw₀, hh⟩]
  rw [hc, hsup]
  ac_rfl

section Value

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {D : ℂ}
  {Th : GraphTheory C}
  {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 1) (P.order 2) T} {ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2}
  {Y Y' : SmoothModel T} {l : T.index → C} {σ : T.index ≃ T.index} {g : DiscHomeo σ}
  {d : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y'.surface.carrier} {hd : Y.Represents Y' g d}
  {N₁ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    (Y.decorate fun i => l (σ i))}
  {N₂ : DecoratedCobordism (Y'.decorate l) (DecoratedSurface.empty : DecoratedSurface C)}
  {K : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    (DecoratedSurface.empty : DecoratedSurface C)}
  {j₁ : N₁.toBordismB.carrier → K.toBordismB.carrier}
  {j₂ : N₂.toBordismB.carrier → K.toBordismB.carrier}
  {Ψ : N₁.toBordismB.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {Ψ' : N₂.toBordismB.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {c₁ a₁ : ℝ × ℝ × ℝ → N₁.toBordismB.carrier} {c₂ a₂ : ℝ × ℝ × ℝ → N₂.toBordismB.carrier}
  {B B' : Boundary C} {Da : Diagram (Boundary.empty : Boundary C) B}
  {Db : Diagram B' (Boundary.empty : Boundary C)} {la lb : Fin 3 → C} {V A A' U U' : C}
  {E : RibbonDiagramB C (.of (A', true)) (.of (A, false))}
  {F : RibbonDiagramB C (.of (U, false)) (.of (U', true))}

omit [MonoidalLinear ℂ C] in
/-- **The value of two glued halves**: glued by a representative of the quarter turn, two halves
with the graphs of the two balls and handles have the value of any diagram of the picture. -/
theorem HasInvariantValue.value_of_halves [Subsingleton T.index] (h : IsModular ℂ θ)
    (hT : HasInvariantValue I D Th) (hc : IsTorusChart P G ι)
    (hk : ∀ x, ι (g.1 x) = quarterTorus (ι x)) (j : T.index) (hl : l (σ j) = V)
    (hK : K.IsAdmissible) (hw : K.weight = 0)
    (hg : BordismB.IsGluing (N₁.toBordismB.relabelOut d hd.preserves) N₂.toBordismB K.toBordismB
      j₁ j₂)
    (hfig : K.graph.figure = N₁.graph.figure.map j₁ ⊔ (N₂.graph.figure.map j₂ ⊔
      ((ribbonsOver (bicollar (N₁.toBordismB.relabelOut d hd.preserves) N₂.toBordismB j₁ j₂)
        (Y'.decorate l).marks {0}, ∅) : BordismFigure C K.toBordismB.carrier)))
    (h₁ : IsHalfPicture P (swapGluing G) holeMotion N₁.toBordismB Ψ c₁ a₁)
    (h₂ : IsHalfPicture P (swapGluing G) turnedMotion (BordismB.reverse N₂.toBordismB) Ψ' c₂ a₂)
    (hB : B.pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), la k, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB' : B'.pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lb k, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hf₁ : N₁.graph.figure = Figure.image (𝓡∂ (2 + 1)) c₁
        (Da.figure ⊔ (trackFigure 0 (Ioo 1 2) V ∪ trackFigure 1 (Ioc 1 (5 / 4)) A ∪
          trackFigure 2 (Ioc 1 (5 / 4)) A', ∅)) ⊔
      Figure.image (𝓡∂ (2 + 1)) a₁ (columnFigure E))
    (hf₂ : N₂.graph.figure = Figure.image (𝓡∂ (2 + 1)) (c₂ ∘ flipHeight)
        (Db.figure ⊔ (trackFigure 0 (Ioo (-1) 0) V ∪ trackFigure 1 (Ico (-(1 / 4)) 0) U ∪
          trackFigure 2 (Ico (-(1 / 4)) 0) U', ∅)) ⊔
      Figure.image (𝓡∂ (2 + 1)) (a₂ ∘ flipHeight) (columnFigure F))
    {χ : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ coneSlab) (hinj : InjOn χ coneSlab)
    (hpos : ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt (Manifold.sphereOrientation 3) χ p)
    {H : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hH : Figure.image (𝓡 3) χ H.figure = hopfFigure holeMotion turnedMotion Da Db V E F)
    (hA : (Boundary.empty : Boundary C).IsCentred) {z : ℂ}
    (hz : H.presentedVal h.1.2 hA hA = z • 𝟙 _) :
    Th.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) K hK) = D⁻¹ * z := by
  have hemb : Topology.IsOpenEmbedding N₁.toBordismB.outCollar :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      N₁.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous
        N₁.toBordismB.injective_outCollar
      N₁.toBordismB.isLocalDiffeomorph_outCollar.isOpenMap
  obtain ⟨φ, hφ, hφK⟩ := exists_homeomorph_correct hd hemb
    (CobordismGraph.isClosed_support N₁.graph) fun y hy => by
      obtain ⟨_, ⟨i, rfl⟩, e⟩ := (N₁.graph.outEnd_mem_support_iff y).1 hy
      exact ⟨i, e.symm⟩
  obtain ⟨e, he₁, he₂⟩ := exists_matchHomeo (k := g.1) hc hk hg h₁.continuous h₁.injective
    h₁.range_eq h₁.body h₁.disc h₂.continuous h₂.injective h₂.range_eq h₂.body h₂.disc hφ
  have hcW : holeMotion 1 (holeCoord 0) = 0 := holeMotion_one_centre
  have hcT : turnedMotion 1 (holeCoord 0) = 0 := by
    rw [turnedMotion_centre, smoothStep_of_ge (by norm_num) (by norm_num)]
    exact holeMotion_one_centre
  have hΘ := isSupportedFamily_holeMotion
  have hΘ' := isSupportedFamily_turnedMotion
  have hr₂ : ∀ p ∈ trackPlaces,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ c₂ p := h₂.regular
  have hra₂ : ∀ p ∈ column,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ a₂ p := h₂.regular_arc
  set F₁ : Figure C := Da.figure ⊔ (trackFigure 0 (Ioc 1 2) V ∪ trackFigure 1 (Ioc 1 (5 / 4)) A ∪
    trackFigure 2 (Ioc 1 (5 / 4)) A', ∅) with hF₁
  set F₂ : Figure C := Db.figure ⊔ (trackFigure 0 (Ioo (-1) 0) V ∪
    trackFigure 1 (Ico (-(1 / 4)) 0) U ∪ trackFigure 2 (Ico (-(1 / 4)) 0) U', ∅) with hF₂
  have hN₁ : ∀ p ∈ figurePoints (Da.figure ⊔ ((trackFigure 0 (Ioo 1 2) V ∪
      trackFigure 1 (Ioc 1 (5 / 4)) A ∪ trackFigure 2 (Ioc 1 (5 / 4)) A', ∅) : Figure C)),
      c₁ p ∈ N₁.graph.support := fun p hp =>
    mem_support_of_mem_figurePoints (hf₁ ▸ le_sup_left) hp
  have hseam : c₁ (trackPlace 0 (0, 2)) = N₁.toBordismB.outEnd (Y.disc j 0) := by
    obtain ⟨δ, hδ, hcol⟩ := h₁.collar
    have := hcol j 0 (mem_ball_self hδ) 0 ⟨le_rfl, hδ⟩
    rw [sub_zero] at this
    exact this.symm
  have hfixed : ∀ p ∈ figurePoints F₁, φ =ᶠ[𝓝 (c₁ p)] id := by
    intro p hp
    refine hφK _ ?_
    rw [hF₁, figurePoints_sup] at hp
    rcases hp with hp | hp
    · exact hN₁ p (by rw [figurePoints_sup]; exact Or.inl hp)
    rcases mem_figurePoints_tracks hp with hp | hp
    · rcases mem_figurePoints_tracks hp with hp | hp
      · obtain ⟨t, ht, rfl⟩ := exists_of_mem_trackFigure (0 : Fin 3) hp
        rcases ht.2.eq_or_lt with rfl | h2
        · show c₁ (trackPlace 0 (0, 2)) ∈ _
          rw [hseam]
          exact (N₁.graph.outEnd_mem_support_iff _).2 ⟨_, ⟨j, rfl⟩, rfl⟩
        · refine hN₁ _ ?_
          rw [figurePoints_sup]
          refine Or.inr (Or.inl ⟨_, Or.inl (Or.inl
            ⟨t, ⟨ht.1, h2⟩, 1, one_pos, 1, one_pos, 0, rfl⟩), ?_⟩)
          exact (trackPlace_zero _ t).symm
      · exact hN₁ p (by
          rw [figurePoints_sup]
          exact Or.inr (figurePoints_mono (Prod.mk_le_mk.2 ⟨subset_union_of_subset_left
            subset_union_right _, le_rfl⟩) hp))
    · exact hN₁ p (by
        rw [figurePoints_sup]
        exact Or.inr (figurePoints_mono (Prod.mk_le_mk.2 ⟨subset_union_right, le_rfl⟩) hp))
  refine hT.value_of_pieces h K hK hw e
    (c := fun i : Bool × Bool => bif i.1
      then bif i.2 then middleChart j₁ j₂ c₁ c₂ else j₁ ∘ a₁
      else bif i.2 then j₂ ∘ c₂ ∘ flipHeight else j₂ ∘ a₂ ∘ flipHeight)
    (g := fun i => bif i.1
      then bif i.2 then hopfChart holeMotion else hopfColumn
      else bif i.2 then hopfCochart turnedMotion else hopfCocolumn)
    (F := fun i => bif i.1
      then bif i.2 then F₁ else columnFigure E
      else bif i.2 then F₂ else columnFigure F)
    ?_ ?_ (i₀ := (true, true)) (p₀ := trackPlace ((1 : Fin 3) : ℕ) (0, 65 / 64)) ?_ ?_ ?_
    hχ hinj hpos ?_ hA hz
  · refine (figure_halves (hd := hd) j hl hg hfig h₁ h₂ hB hB' hf₁ hf₂).trans ?_
    simp only [iSup_prod, iSup_bool_eq]
    rfl
  · rintro ⟨_ | _, _ | _⟩ p hp
    · have hm := flipHeight_mem_column (mem_column_of_mem_figurePoints F hp)
      have hreg := isLocalDiffeomorphAt_comp_flipHeight (hra₂ _ hm)
      refine ⟨IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) K.toBordismB.carrier hreg
          (hg.isLocalDiffeomorphAt_right _ (notMem_inSeam_of_isLocalDiffeomorphAt _ hreg)),
        isLocalDiffeomorphAt_hopfCocolumn (mem_column_of_mem_figurePoints F hp), ?_⟩
      filter_upwards [contDiff_flipHeight.continuous.continuousAt.eventually (h₂.arc_eq _ hm)]
        with q hq
      show e (j₂ (a₂ (flipHeight q))) = hopfCocolumn q
      rw [he₂]
      exact congrArg (Manifold.sphereEquiv swapTori) hq
    · have hm := flipHeight_mem_trackPlaces Db hB' hp
      have hreg := isLocalDiffeomorphAt_comp_flipHeight (hr₂ _ hm)
      refine ⟨IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) K.toBordismB.carrier hreg
          (hg.isLocalDiffeomorphAt_right _ (notMem_inSeam_of_isLocalDiffeomorphAt _ hreg)), ?_, ?_⟩
      · rcases hm with hm | ⟨k, t, ht, htp⟩
        · refine isLocalDiffeomorphAt_hopfCochart hΘ' ?_
          have := hm.2.1
          have := hm.2.2
          simp only [flipHeight] at *
          constructor <;> linarith
        · rw [← flipHeight_flipHeight p, ← htp,
            show flipHeight (trackPlace k (0, t)) = trackPlace k (0, 1 - t) from rfl]
          exact isLocalDiffeomorphAt_hopfCochart_trackPlace hΘ' hcT k
            ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · have hz := mem_Ioo_of_mem_trackPlaces hm
        filter_upwards [contDiff_flipHeight.continuous.continuousAt.eventually
          ((isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)).mem_nhds hz)] with q hq
        show e (j₂ (c₂ (flipHeight q))) = hopfCochart turnedMotion q
        rw [he₂]
        exact congrArg (Manifold.sphereEquiv swapTori)
          (h₂.chart_eq _ (Ioo_subset_Icc_self hq))
    · have hm := mem_column_of_mem_figurePoints E hp
      have hreg := h₁.regular_arc _ hm
      refine ⟨IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) K.toBordismB.carrier hreg
          (hg.isLocalDiffeomorphAt_left _ (notMem_outSeam_of_isLocalDiffeomorphAt _ hreg)),
        isLocalDiffeomorphAt_hopfColumn hm, ?_⟩
      have hfix := hφK _ (mem_support_of_mem_figurePoints (hf₁ ▸ le_sup_right) hp)
      filter_upwards [h₁.arc_eq _ hm, hreg.contMDiffAt.continuousAt.eventually hfix] with q hq hq'
      show e (j₁ (a₁ q)) = hopfColumn q
      rw [he₁, hq', id, ← hq]
      rfl
    · rcases mem_trackPlaces_bottom Da hB Subset.rfl hp with hm | ⟨-, rfl⟩
      · have hreg := h₁.regular _ hm
        have hz := mem_Ioo_of_mem_trackPlaces hm
        have hev : middleChart j₁ j₂ c₁ c₂ =ᶠ[𝓝 p] j₁ ∘ c₁ := by
          filter_upwards [(isOpen_lt continuous_snd.snd continuous_const).mem_nhds
            (show p ∈ {q : ℝ × ℝ × ℝ | q.2.2 < 2} from hz.2)] with q hq
          exact if_pos (le_of_lt hq)
        refine ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) K.toBordismB.carrier hreg
            (hg.isLocalDiffeomorphAt_left _ (notMem_outSeam_of_isLocalDiffeomorphAt _ hreg)))
          hev.symm, ?_, ?_⟩
        · rcases hm with hm | ⟨k, t, ht, rfl⟩
          · exact isLocalDiffeomorphAt_hopfChart hΘ ⟨hm.2.1, hm.2.2.trans (by norm_num)⟩
          · exact isLocalDiffeomorphAt_hopfChart_trackPlace hΘ hcW k ⟨ht.1, ht.2.le⟩
        · filter_upwards [hev, (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)).mem_nhds
            hz, hreg.contMDiffAt.continuousAt.eventually (hfixed p hp)] with q hq hq₂ hq₃
          show e (middleChart j₁ j₂ c₁ c₂ q) = hopfChart holeMotion q
          rw [hq]
          show e (j₁ (c₁ q)) = _
          rw [he₁, hq₃]
          exact h₁.chart_eq q (Ioo_subset_Icc_self hq₂)
      · refine ⟨isLocalDiffeomorphAt_middleChart hd hg h₁.collar h₂.collar j,
          isLocalDiffeomorphAt_hopfChart_trackPlace hΘ hcW 0 ⟨two_pos, le_rfl⟩, ?_⟩
        refine comp_middleChart_eventuallyEq he₁ he₂ ?_ (hfixed _ hp) ?_ ?_
        · refine (h₁.continuous.isClosedEmbedding h₁.injective).isInducing.continuousWithinAt_iff.2
            ?_
          have hg' := (isLocalDiffeomorphAt_hopfChart_trackPlace hΘ hcW 0
            (t := 2) ⟨two_pos, le_rfl⟩).contMDiffAt.continuousAt
          refine hg'.continuousWithinAt.congr_of_eventuallyEq ?_
            (h₁.chart_eq _ (by simp [trackPlace]))
          have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.2} :=
            isOpen_lt continuous_const continuous_snd.snd
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (x := trackPlace 0 ((0 : ℂ), (2 : ℝ)))
              (show (0 : ℝ) < (trackPlace 0 ((0 : ℂ), (2 : ℝ))).2.2 from two_pos))] with q hq hq'
          exact h₁.chart_eq q ⟨le_of_lt hq', hq⟩
        · have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.2} :=
            isOpen_lt continuous_const continuous_snd.snd
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (x := trackPlace 0 ((0 : ℂ), (2 : ℝ)))
              (show (0 : ℝ) < (trackPlace 0 ((0 : ℂ), (2 : ℝ))).2.2 from two_pos))] with q hq hq'
          exact h₁.chart_eq q ⟨le_of_lt hq', hq⟩
        · have hopen : IsOpen {q : ℝ × ℝ × ℝ | q.2.2 < 4} :=
            isOpen_lt continuous_snd.snd continuous_const
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (x := trackPlace 0 ((0 : ℂ), (2 : ℝ)))
              (by norm_num [trackPlace])),
            mem_nhdsWithin_of_mem_nhds eventually_hopfChart_eq_hopfCochart] with q hq hq' hq''
          have hq₁ : (2 : ℝ) ≤ q.2.2 := hq
          have hq₂ : q.2.2 < 4 := hq'
          have hm : (4 - q.2.2) ∈ Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
          show _ = hopfChart holeMotion q
          rw [h₂.chart_eq (q.1, q.2.1, 4 - q.2.2) hm, hq'',
            show (4 : ℝ) - q.2.2 = 1 - (q.2.2 - 3) by ring]
          rfl
  · show trackPlace ((1 : Fin 3) : ℕ) (0, 65 / 64) ∈ figurePoints F₁
    rw [hF₁, figurePoints_sup]
    exact Or.inr (Or.inl ⟨_, Or.inl (Or.inr
      ⟨65 / 64, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩),
      (trackPlace_zero _ _).symm⟩)
  · have hm : trackPlace ((1 : Fin 3) : ℕ) (0, 65 / 64) ∈ trackPlaces :=
      Or.inr ⟨1, 65 / 64, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hreg := h₁.regular _ hm
    have hns := notMem_outSeam_of_isLocalDiffeomorphAt
      (N₁.toBordismB.relabelOut d hd.preserves) hreg
    refine ((hg.preservesAt_left _ hns).comp
      (h₁.preserves 1 (65 / 64) ⟨by norm_num, by norm_num⟩)
      ((hg.isLocalDiffeomorphAt_left _ hns).mdifferentiableAt (by simp))
      (hreg.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_snd.snd continuous_const).mem_nhds
      (show trackPlace ((1 : Fin 3) : ℕ) ((0 : ℂ), (65 / 64 : ℝ)) ∈
        {q : ℝ × ℝ × ℝ | q.2.2 < 2} by norm_num [trackPlace])] with q hq
    show j₁ (c₁ q) = middleChart j₁ j₂ c₁ c₂ q
    exact (if_pos (le_of_lt hq)).symm
  · exact preservesAt_hopfChart hΘ (by norm_num [trackPlace])
  · rw [hH]
    simp only [iSup_prod, iSup_bool_eq]
    rfl

end Value

end BordismPresentation.ModularFunctor

end
