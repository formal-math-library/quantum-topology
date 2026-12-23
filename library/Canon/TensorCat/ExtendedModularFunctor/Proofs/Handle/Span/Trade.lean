/-
Surgery along the loop of two halves of a handle traded for a coupon.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Trade
import Canon.DGGPR.Proofs.ClosedInvariant.TradeLaw
import Canon.DGGPR.Proofs.Spanning.Compression.CarrySurgery
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.BallExpression
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Exchange
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.GraphsChart
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.GraphsLines
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.LoopRests
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.RespectsEval

/-!
# The trade at the loop of a handle

A handle space read backwards and followed by the handle space is, in the theory of a modular
category and after each filling, a multiple of the identity once a coupon sits beside the loop:
surgery along the loop gives the identity cylinder, and the coupon takes the place of the surgery.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.coreFigure_eq`: the core of the tube is the
  ribbon of the loop.
* `BordismPresentation.ModularFunctor.IsHandleMap.exists_isSurgeryTrade`: the data of the trade.
* `BordismPresentation.ModularFunctor.exists_trade`: the trade in the theory.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold
open TensorCat
open Canon.Link (tubeCover)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

namespace IsTubeSurgery

variable {P Q : ClosedOrientedManifold 2} {Z W : BordismB P Q} {τ : Circle × ℂ → Z.carrier}
  {σ : Fin 1 → Circle × ℂ → W.carrier} {ψ : Z.carrier → W.carrier}
  (h : IsTubeSurgery Z W τ σ ψ)

include h

/-- Off the core the gluing map keeps the orientation. -/
theorem preservesAt {x : Z.carrier} (hx : x ∉ Canon.coreCircle τ) :
    Z.orientation.PreservesAt W.orientation ψ x :=
  preservesAt_of_toOther ((h.isLocalDiffeomorphAt hx).mdifferentiableAt (by simp))
    (h.gluing.orientation _ fun _ ⟨z, hz⟩ => hx ⟨z, Z.toOtherPoint.injective hz⟩)

/-- Over one range of heights the gluing map carries both collars to collars. -/
theorem exists_collars :
    ∃ δ > (0 : ℝ), ∀ t ∈ Ico 0 δ,
      (∀ y, ψ (Z.inCollar (halfLineMk t, y)) = W.inCollar (halfLineMk t, y)) ∧
        ∀ y, ψ (Z.outCollar (halfLineMk t, y)) = W.outCollar (halfLineMk t, y) := by
  have h₁ := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := halfLineMk 0)
    (P := fun r y => ψ (Z.inCollar (r, y)) = W.inCollar (r, y))
    fun y _ => h.eventually_inCollar y
  have h₂ := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := halfLineMk 0)
    (P := fun r y => ψ (Z.outCollar (r, y)) = W.outCollar (r, y))
    fun y _ => h.eventually_outCollar y
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    ((continuous_halfLineMk.tendsto (0 : ℝ)).eventually (h₁.and h₂))
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have e := hδ' (by rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]; exact ht.2)
  exact ⟨fun y => e.1 y trivial, fun y => e.2 y trivial⟩

end IsTubeSurgery

section Geometry

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z Wb : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier} {τ : Circle × ℂ → Z.carrier}
  {σ : Fin 1 → Circle × ℂ → Wb.carrier} {ψ : Z.carrier → Wb.carrier}
  (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))
  (hτ : τ = loopTube X a b q j₁ j₂ ∨ τ = loopTube X a b q j₁ j₂ ∘ Canon.discConj)

include hg hq hτ

/-- Beside its axis the loop misses the core. -/
theorem IsHandleMap.loopLine_notMem_core {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) (h : ℝ) :
    loopLine X a b q j₁ j₂ (w, h) ∉ Canon.coreCircle τ := by
  rw [coreCircle_eq_of_eq hτ, coreCircle_loopTube]
  rintro ⟨s, hs⟩
  exact hw0 ((hq.loopLine_eq_iff hg hw (mem_ball_self one_pos)).1 hs.symm).1

/-- The lines of the circles which stay miss the core. -/
theorem IsHandleMap.keepLine_notMem_core (j : T.index) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-1 : ℝ) 1) :
    keepLine X G q j₁ j₂ j p ∉ Canon.coreCircle τ := by
  rw [coreCircle_eq_of_eq hτ, coreCircle_loopTube]
  rintro ⟨s, hs⟩
  exact hq.keepLine_ne_loopLine hg j (ball_subset_ball (by norm_num) hp.1) (mem_ball_self one_pos)
    (Ioo_subset_Icc_self hp.2) s hs.symm

/-- **The core of the tube is the ribbon of the loop**, also for the tube turned over. -/
theorem IsHandleMap.coreFigure_eq {C : Type u} [Category.{v} C] (x : C) :
    DGGPR.Spanning.coreFigure τ x = (rod (loopLine X a b q j₁ j₂) (Ico 0 4) x, ∅) := by
  obtain ⟨ρ, hρ1, he⟩ : ∃ ρ : ℂ →L[ℝ] ℂ, ρ 1 = 1 ∧
      τ ∘ tubeCover = loopLine X a b q j₁ j₂ ∘ fun p => loopPlace (p.1, ρ p.2) := by
    rcases hτ with rfl | rfl
    · exact ⟨ContinuousLinearMap.id ℝ ℂ, rfl, funext fun p => loopTube_tubeCover p⟩
    · exact ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ), by simp,
        funext fun p => loopTube_tubeCover (p.1, starRingEnd ℂ p.2)⟩
  set L : ℝ → (ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) := fun t =>
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂) ((0 : ℂ), t)
  have hP : ∀ s : ℝ, loopPlace (s, ρ 0) = ((0 : ℂ), 4 * s) := fun s => by
    rw [map_zero, loopPlace_zero]
  have key : ∀ s : ℝ,
      τ (tubeCover (s, 0)) = loopLine X a b q j₁ j₂ ((0 : ℂ), 4 * s) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ ∘ tubeCover) (s, 0) ((1 : ℝ), (0 : ℂ)) :
          EuclideanSpace ℝ (Fin (2 + 1))) = L (4 * s) ((0 : ℂ), 4) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ ∘ tubeCover) (s, 0) ((0 : ℝ), (1 : ℂ)) :
          EuclideanSpace ℝ (Fin (2 + 1))) = L (4 * s) ((1 / 8 : ℝ) • (-Complex.I : ℂ), 0) := by
    intro s
    have hU : HasFDerivAt (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8))
        ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ ℂ) (ρ ((s, 0) : ℝ × ℂ).2) := by
      rw [map_zero]
      exact Knot.hasFDerivAt_univBall_zero (by norm_num)
    have hd : HasFDerivAt (fun p : ℝ × ℂ => loopPlace (p.1, ρ p.2)) _ ((s, 0) : ℝ × ℂ) :=
      ((hU.comp ((s, 0) : ℝ × ℂ) (ρ.hasFDerivAt.comp ((s, 0) : ℝ × ℂ) hasFDerivAt_snd)).const_mul
        (-Complex.I)).prodMk ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul (4 : ℝ))
    have hL : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂)
        (loopPlace (s, ρ 0)) :=
      (hq.regular_loopLine hg (by rw [hP]; exact mem_ball_self (by norm_num))).mdifferentiableAt
        (by simp)
    refine ⟨(congrFun he (s, 0)).trans (congrArg _ (hP s)), ?_, ?_⟩
    · rw [he, mfderiv_comp ((s, 0) : ℝ × ℂ) hL hd.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hd.fderiv]
      show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂) (loopPlace (s, ρ 0))
        (-Complex.I • ((1 / 8 : ℝ) • ρ (0 : ℂ)), (4 : ℝ) * 1) = _
      rw [hP]
      refine congrArg (L (4 * s)) (Prod.ext ?_ ?_) <;> simp
    · rw [he, mfderiv_comp ((s, 0) : ℝ × ℂ) hL hd.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hd.fderiv]
      show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂) (loopPlace (s, ρ 0))
        (-Complex.I • ((1 / 8 : ℝ) • ρ (1 : ℂ)), (4 : ℝ) * 0) = _
      rw [hP]
      refine congrArg (L (4 * s)) (Prod.ext ?_ ?_) <;> simp [hρ1, mul_comm]
  have hmain : DGGPR.Spanning.coreFigure τ x = (rod (loopLine X a b q j₁ j₂) univ x, ∅) := by
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
    · rintro ⟨s, c₁, hc₁, d, hd, e, rfl⟩
      obtain ⟨h0, h1, h2⟩ := key s
      refine ⟨4 * s, trivial, 4 * c₁, by positivity, d / 8, by positivity, 4 * e,
        figurePoint_ext h0 ?_ ?_ _⟩
      · refine (congrArg (c₁ • ·) h1).trans ((map_smul (L (4 * s)) _ _).symm.trans ?_)
        exact congrArg (L (4 * s)) (by simp [mul_comm])
      · refine (congrArg₂ (fun v w => d • v + e • w) h2 h1).trans ?_
        refine (congrArg₂ (· + ·) (map_smul (L (4 * s)) d _).symm
          (map_smul (L (4 * s)) e _).symm).trans ((map_add (L (4 * s)) _ _).symm.trans ?_)
        exact congrArg (L (4 * s)) (Prod.ext (by simp; ring) (by simp; ring))
    · rintro ⟨t, -, c₁, hc₁, d, hd, e, rfl⟩
      obtain ⟨h0, h1, h2⟩ := key (t / 4)
      rw [mul_div_cancel₀ t (four_ne_zero (α := ℝ))] at h0 h1 h2
      refine ⟨t / 4, c₁ / 4, by positivity, 8 * d, by positivity, e / 4,
        figurePoint_ext h0.symm ?_ ?_ _⟩
      · refine Eq.symm ((congrArg ((c₁ / 4) • ·) h1).trans ((map_smul (L t) _ _).symm.trans ?_))
        exact congrArg (L t) (by simp)
      · refine Eq.symm ((congrArg₂ (fun v w => (8 * d) • v + (e / 4) • w) h2 h1).trans ?_)
        refine (congrArg₂ (· + ·) (map_smul (L t) (8 * d) _).symm
          (map_smul (L t) (e / 4) _).symm).trans ((map_add (L t) _ _).symm.trans ?_)
        exact congrArg (L t) (Prod.ext (by simp; ring) (by simp))
  rw [hmain, hq.rod_loop_congr hg x (I := univ) (J := Ico 0 4) (fun t _ => ?_)
    fun t _ => ⟨0, trivial⟩]
  refine ⟨-⌊t / 4⌋, ?_⟩
  have h1 := Int.floor_le (t / 4)
  have h2 := Int.lt_floor_add_one (t / 4)
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- **Every component after surgery along the loop meets the incoming end.** -/
theorem IsHandleMap.not_disjoint_inEnd_of_loopSurgery (ht : IsTubeSurgery Z Wb τ σ ψ)
    (w : Wb.carrier) : ¬ Disjoint (connectedComponent w) (range Wb.inEnd) := by
  obtain ⟨D, hD, hDe, hDd⟩ := exists_extendedDiscs S
  obtain ⟨F, hFc, hFi, hFb, hFs, hF⟩ := hq.exists_exchanged hg hτ ht hD hDe hDd
  obtain ⟨ε, hε, hgl⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y.surface.carrier,
      p.1.1 0 < ε → j₁ ((BordismB.reverse B).inCollar p) = Z.inCollar p := hg.2.2.2.2.2.2.1
  obtain ⟨x, hx, hxy⟩ := surjOn_cappedMap G (mem_univ (F w).1)
  have hseg : ({(F w).1} ×ˢ Icc (-1 : ℝ) 1 : Set (T.surface.carrier × ℝ)) ⊆ range F := by
    rintro ⟨y, H⟩ ⟨hy, hH⟩
    exact hFs y H (abs_le.2 hH)
  have hpre : IsPreconnected (F ⁻¹' ({(F w).1} ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [← (hFc.isClosedEmbedding hFi).isInducing.isPreconnected_image,
      image_preimage_eq_of_subset hseg]
    exact isPreconnected_singleton.prod isPreconnected_Icc
  have e : doublePoint X q j₁ j₂ (x, -1) =
      Z.inCollar (halfLineMk 0, Y.homeo (cappedMap G x)) := by
    rw [doublePoint_of_nonpos x (by norm_num), neg_neg,
      ← hgl (halfLineMk 0, Y.homeo (cappedMap G x))
        ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)]
    exact congrArg j₁ (hq.top_keepMap hx)
  have e' := (ht.eventually_inCollar (Y.homeo (cappedMap G x))).self_of_nhds
  rw [← e] at e'
  have hFx : F (ψ (doublePoint X q j₁ j₂ (x, -1))) = ((F w).1, -1) := by
    rw [hF _ (mem_offAxes_of_mem_pairBody hx (by norm_num)),
      pushed_of_abs_eq_one hD hDe hDd hx (by norm_num), hxy]
  refine not_disjoint_iff.2 ⟨ψ (doublePoint X q j₁ j₂ (x, -1)), ?_,
    Y.homeo (cappedMap G x), e'.symm⟩
  refine hpre.subset_connectedComponent ⟨rfl, abs_le.1 (hFb w)⟩ ?_
  show F (ψ (doublePoint X q j₁ j₂ (x, -1))) ∈
    ({(F w).1} ×ˢ Icc (-1 : ℝ) 1 : Set (T.surface.carrier × ℝ))
  rw [hFx]
  exact ⟨rfl, le_rfl, by norm_num⟩

end Geometry

section Strand

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A strand of the unit colour between two coupons coloured by the identity. -/
def unitStrand : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.coupon FreeMonoidalCategory.unit (.of (𝟙_ C, true)) (𝟙 (𝟙_ C))).comp
    (RibbonDiagramB.coupon (.of (𝟙_ C, true)) FreeMonoidalCategory.unit (𝟙 (𝟙_ C)))

/-- The strand evaluates to one. -/
theorem eval_unitStrand [Preadditive C] [Linear ℂ C] [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    RibbonDiagramB.eval θ (unitStrand C) = (1 : ℂ) • 𝟙 _ :=
  (Category.id_comp _).trans (one_smul _ _).symm

end Strand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}

/-- **The trade at the loop.** A graph with a coupon in the paired column about the loop is one
side of a trade; the other side is the identity, but for a closed strand of the unit colour. -/
theorem IsHandleMap.exists_isSurgeryTrade (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂)
    (hq : IsHandleMap G X Y B q (1 / 4)) (l : T.index → C) (x : C)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true))) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true))))
    (K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z)
    (hK : K.figure = pairRest X G q j₁ j₂ l x (𝟙_ C) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) ⊔
      Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace)
        (columnFigure (RibbonDiagramB.coupon
          (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true)))
          (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true))) f))) :
    ∃ (τ : Circle × ℂ → Z.carrier)
      (W : Bool → DecoratedCobordism (Y.decorate l) (Y.decorate l))
      (σ : Fin 1 → Circle × ℂ → (W true).toBordismB.carrier)
      (ψ : Z.carrier → (W true).toBordismB.carrier) (graph : BordismFigure C Z.carrier),
      IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true))) f x
        ⟨Z, K, 0⟩ (W true) (fun _ => τ) σ ψ (loopLine X a b q j₁ j₂ ∘ pairPlace) placeRegion graph
        (pairRest X G q j₁ j₂ l x (𝟙_ C) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C))) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2,
        loopLine X a b q j₁ j₂ (pairPlace (1 / 2, 1 / 4, t)) ∈ Canon.coreCircle τ ∧
          loopLine X a b q j₁ j₂ (pairPlace (1 / 2, 3 / 4, t)) ∉ Canon.coreCircle τ) ∧
      IsCubeFamily W
        (fun i => bif i then unitStrand C else RibbonDiagramB.id FreeMonoidalCategory.unit) ∧
      ∃ hW : ∀ i, (W i).IsAdmissible,
        Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩)
          (W false) (hW false) = 𝟙 _ := by
  obtain ⟨τ, Wb, σ, ψ, hτ, hs⟩ := hq.exists_loopSurgery hg
  have ht : IsTubeSurgery Z Wb τ σ ψ := hs
  obtain ⟨-, ⟨hpS, hpI, hpO⟩, hsS, hsI, hsO⟩ := hq.isColumnChart_places hg 0
  have hball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 8) → z ∈ ball (0 : ℂ) (1 / 4) := fun hz =>
    ball_subset_ball (by norm_num) hz
  -- the spare column is off the axis
  have hspare : ∀ p ∈ placeRegion, (sparePlace p).1 ∈ ball (0 : ℂ) 1 ∧ (sparePlace p).1 ≠ 0 := by
    intro p hp
    refine ⟨mem_ball_zero_iff.2 ((norm_loopCoord_le _).trans_lt ?_), fun h0 => ?_⟩
    · have h1 := hp.1
      have h2 := hp.2.1
      simp only [columnShape]
      refine lt_of_le_of_lt (add_le_add (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩))
        (show (1 / 4 : ℝ) + 1 / 4 < 1 by norm_num) <;>
        linarith [abs_lt.1 h1, abs_lt.1 h2]
    · have h := congrArg Complex.re h0
      simp [sparePlace, loopCoord_apply, columnShape] at h
      linarith [abs_lt.1 hp.2.1]
  have hSoff : ∀ p ∈ placeRegion,
      loopLine X a b q j₁ j₂ (sparePlace p) ∉ Canon.coreCircle τ := fun p hp =>
    hq.loopLine_notMem_core hg hτ (hspare p hp).1 (hspare p hp).2 _
  have hSd : ∀ p ∈ placeRegion, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (loopLine X a b q j₁ j₂ ∘ sparePlace) p := fun p hp =>
    (hsS.contMDiffAt (isOpen_placeRegion.mem_nhds hp)).mdifferentiableAt (by simp)
  -- the chart after surgery
  set χ := ψ ∘ (loopLine X a b q j₁ j₂ ∘ sparePlace) with hχ
  have hχS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ placeRegion := fun p hp =>
    ((ht.isLocalDiffeomorphAt (hSoff p hp)).contMDiffAt.comp p
      (hsS.contMDiffAt (isOpen_placeRegion.mem_nhds hp))).contMDiffWithinAt
  have hχI : InjOn χ placeRegion := fun p hp p' hp' e =>
    hsI hp hp' (ht.injOn (hSoff p hp) (hSoff p' hp') e)
  have hχO : ∀ p ∈ placeRegion,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        Wb.orientation χ p := fun p hp =>
    (ht.preservesAt (hSoff p hp)).comp (f := loopLine X a b q j₁ j₂ ∘ sparePlace) (hsO p hp)
      ((ht.isLocalDiffeomorphAt (hSoff p hp)).mdifferentiableAt (by simp)) (hSd p hp)
  -- the lines after surgery
  obtain ⟨KL, hKL, hKL'⟩ := exists_lineGraph (W := Wb)
    (Γ := fun j => ψ ∘ keepLine X G q j₁ j₂ j) l
    (fun j p hp => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Wb.carrier (hq.regular_keepLine hg j hp)
      (ht.isLocalDiffeomorphAt (hq.keepLine_notMem_core hg hτ j hp)))
    (fun i j p hp p' hp' e => hq.keepLine_inj hg hp hp'
      (ht.injOn (hq.keepLine_notMem_core hg hτ i hp) (hq.keepLine_notMem_core hg hτ j hp') e))
    (by
      obtain ⟨d, hd, hends⟩ := hq.keepLine_ends hg
      obtain ⟨δ, hδ, hcol⟩ := ht.exists_collars
      refine ⟨min d δ, lt_min hd hδ, fun j z hz s hs => ?_⟩
      obtain ⟨e₁, e₂⟩ := hends j z hz s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
      obtain ⟨c₁, c₂⟩ := hcol s ⟨hs.1.le, hs.2.trans_le (min_le_right _ _)⟩
      exact ⟨(congrArg ψ e₁).trans (c₁ _), (congrArg ψ e₂).trans (c₂ _)⟩)
  have hne : ∀ j, ∀ w ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-1 : ℝ) 1, ∀ p ∈ placeRegion,
      ψ (keepLine X G q j₁ j₂ j w) ≠ χ p := fun j w hw p hp e =>
    hq.keepLine_ne_loopLine hg j (ball_subset_ball (by norm_num) hw.1) (hspare p hp).1
      (Ioo_subset_Icc_self hw.2) _
      (ht.injOn (hq.keepLine_notMem_core hg hτ j hw) (hSoff p hp) e)
  let E : Bool → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit := fun i =>
    bif i then unitStrand C else RibbonDiagramB.id FreeMonoidalCategory.unit
  choose KC hKC hKC' using fun i => exists_chartGraph (S := Y.decorate l) (S' := Y.decorate l)
    (W := Wb) isOpen_placeRegion column_subset_placeRegion hχS hχI hχO (E i)
  choose Gr hGr₁ hGr₂ using fun i => CobordismGraph.exists_union KL (KC i)
    fun h₁ h₂ p hp p' hp' e => by
      obtain ⟨j, w, hw, ew⟩ := hKL' h₁ p hp
      obtain ⟨c, hc, ec⟩ := hKC' i h₂ p' hp'
      exact hne j w ⟨hball hw.1, hw.2⟩ c hc (ew.symm.trans (e.trans ec))
  -- the lines as a map of the lines before surgery
  have hlines : (keepFigure X G q j₁ j₂ l).map ψ = KL.figure := by
    rw [hKL, keepFigure]
    refine Prod.ext ?_ (image_empty _)
    show _ '' (⋃ _, _) = _
    rw [image_iUnion]
    refine iUnion_congr fun j => ?_
    have hm : ∀ t ∈ Ioo (-1 : ℝ) 1, ((0 : ℂ), t) ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-1 : ℝ) 1 :=
      fun t ht' => ⟨mem_ball_self (by norm_num), ht'⟩
    rw [image_rod (Γ' := ψ ∘ keepLine X G q j₁ j₂ j) (φ := id)
      (fun t ht' => (ht.isLocalDiffeomorphAt
        (hq.keepLine_notMem_core hg hτ j (hm t ht'))).mdifferentiableAt (by simp))
      (fun t ht' => (hq.regular_keepLine hg j (hm t ht')).mdifferentiableAt (by simp))
      (fun t ht' => (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Wb.carrier
        (hq.regular_keepLine hg j (hm t ht')) (ht.isLocalDiffeomorphAt
          (hq.keepLine_notMem_core hg hτ j (hm t ht')))).mdifferentiableAt (by simp))
      (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩)
      (fun t _ => Eventually.of_forall fun _ => rfl), image_id]
  have hfig : ∀ i, (Gr i).figure =
      (keepFigure X G q j₁ j₂ l).map ψ ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i)) :=
    fun i => by
      rw [hlines, ← hKC i]
      exact Prod.ext (hGr₁ i) (hGr₂ i)
  let W : Bool → DecoratedCobordism (Y.decorate l) (Y.decorate l) := fun i => ⟨Wb, Gr i, 0⟩
  have hW : ∀ i, (W i).IsAdmissible := fun i w hw =>
    absurd hw (hq.not_disjoint_inEnd_of_loopSurgery hg hτ ht w)
  -- what the column shows
  have hcol : ∀ (u : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit),
      ∀ v ∈ (columnFigure u).2, ∀ r, v.1 r ∈ placeRegion := fun u v hv r => by
    rw [columnFigure_closed] at hv
    exact column_subset_placeRegion (columnSlab_subset_column (closedCube_subset_columnSlab
      (Replace.openCube_subset_closedCube ((mem_openCube_of_closed u).2 v hv r))))
  have hslab : ∀ {p}, p ∈ columnSlab → p ∈ placeRegion := fun hp =>
    column_subset_placeRegion (columnSlab_subset_column hp)
  refine ⟨τ, W, σ, ψ, keepFigure X G q j₁ j₂ l ⊔
    Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ sparePlace)
      (columnFigure (unitStrand C)),
    ⟨ht, isOpen_placeRegion, column_subset_placeRegion, hpS, hpI, hpO,
      (hq.pairRest_notMem hg l x (𝟙_ C) _ _).1, (hq.pairRest_notMem hg l x (𝟙_ C) _ _).2,
      ?_, ?_, ?_, ?_, hK⟩, fun t _ => ⟨?_, ?_⟩, ?_, hW, ?_⟩
  · rintro z (hz | ⟨z₀, hz₀, rfl⟩)
    · obtain ⟨j, t, ht', e⟩ := exists_of_mem_keepFigure hz
      rw [e]
      exact hq.keepLine_notMem_core hg hτ j ⟨mem_ball_self (by norm_num), ht'⟩
    · exact hSoff _ (hslab hz₀.2)
  · rintro v (hv | ⟨v₀, hv₀, -, ⟨ρ, hρ, -⟩⟩) r
    · exact hv.elim
    · rw [hρ r]
      exact hSoff _ (hcol _ v₀ hv₀ _)
  · rw [map_sup_image (F := columnFigure (unitStrand C)) (fun z hz => hSd _ (hslab hz.2))
      (fun z hz => (ht.isLocalDiffeomorphAt (hSoff _ (hslab hz.2))).mdifferentiableAt (by simp))]
    exact (hfig true).symm
  · rw [hq.coreFigure_eq hg hτ, sup_right_comm]
    exact (hq.pairRest_sup_id hg l x (𝟙_ C) _ _).symm
  · rw [coreCircle_eq_of_eq hτ, coreCircle_loopTube]
    exact ⟨longHeight t, congrArg _ (by simp [pairPlace, loopCoord_apply, columnShape])⟩
  · refine hq.loopLine_notMem_core hg hτ (w := (pairPlace (1 / 2, 3 / 4, t)).1) ?_ ?_ _
    · simp [pairPlace, loopCoord_apply, columnShape]
      norm_num
    · simp [pairPlace, loopCoord_apply, columnShape]
      norm_num
  · refine ⟨Wb, χ, placeRegion, (keepFigure X G q j₁ j₂ l).map ψ, 0, isOpen_placeRegion,
      column_subset_placeRegion, hχS, hχI, hχO, ?_, ?_, fun i => ⟨Diffeomorph.refl _ _ _,
        ⟨fun w => Wb.orientation.preservesAt_id w, ⟨1, one_pos, fun _ _ => rfl⟩,
          ⟨1, one_pos, fun _ _ => rfl⟩⟩, rfl, (BordismFigure.map_id_eq _).trans (hfig i)⟩⟩
    · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
      obtain ⟨j, t, ht', e'⟩ := exists_of_mem_keepFigure hz
      exact hne j ((0 : ℂ), t) ⟨mem_ball_self (by norm_num), ht'⟩ p (hslab hp)
        ((congrArg ψ e').symm.trans e.symm)
    · rintro v ⟨v₀, hv₀, -⟩
      exact hv₀.elim
  · refine homMk_eq_id_of_loopSurgery hg hq hτ (W₀ := W false) ht ?_ (hW false) rfl
    refine (hfig false).trans ?_
    rw [show E false = RibbonDiagramB.id FreeMonoidalCategory.unit from rfl, columnFigure_id_unit,
      show Figure.image (𝓡∂ (2 + 1)) χ (⊥ : Figure C) = ⊥ from Prod.ext (image_empty _)
        (eq_empty_of_forall_notMem fun _ ⟨_, h0, _⟩ => h0), sup_bot_eq]

section Theory

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

/-- **The trade in the theory.**  For a modular category some coupon beside the loop of two halves
of a handle makes them, after each filling, a multiple of the identity. -/
theorem exists_trade (h : IsModular ℂ θ) (I : InvariantData θ) {D : ℂ}
    (hD : D ^ 2 = premodularDim ℂ θ) {Th : GraphTheory C} (hT : HasInvariantValue I D Th) :
    ∃ (x : C)
      (f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true))) ⟶
        RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true)))),
      ∀ {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
        {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
        {Z : BordismB Y.surface Y.surface}
        {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
        {q : X.surface.carrier × ℝ → B.carrier},
        IsGluing (BordismB.reverse B) B Z j₁ j₂ → IsHandleMap G X Y B q (1 / 4) →
        ∀ (l : T.index → C) (K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z),
          K.figure = pairRest X G q j₁ j₂ l x (𝟙_ C) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) ⊔
            Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace)
              (columnFigure (RibbonDiagramB.coupon
                (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true)))
                (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true))) f)) →
          ∀ (hV : (⟨Z, K, 0⟩ :
              DecoratedCobordism (Y.decorate l) (Y.decorate l)).IsAdmissible)
            (v : 𝟙_ (Cob (cobordismLaws C)) ⟶ ⟨Y.decorate l⟩),
            ∃ c : ℂ, Th.functor.map v =
              c • Th.functor.map (v ≫ Cob.homMk (T := ⟨Y.decorate l⟩) ⟨Z, K, 0⟩ hV) := by
  have := h.1.1
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hC := isFiniteTensorCategory_of_isFusion (C := C)
  have hu := isDistinguishedInvertible_unit h
  obtain ⟨hΛ, hΛi⟩ := I.isIntegral
  have hdp := regularElement_twist h.1 I.isCounit I.leg_twist
  have hdm := regularElement_inv_twist h.1 I.isCounit I.leg_twist
  have hmulN := h.gaussSum_mul_gaussSum ℂ
  have hd : gaussSum ℂ θ 1 * gaussSum ℂ θ (-1) ≠ 0 := hmulN ▸ h.premodularDim_ne_zero
  have hD' : D ^ 2 = gaussSum ℂ θ 1 * gaussSum ℂ θ (-1) := by rw [hmulN, hD]
  have hresp : RespectsEval θ Th := hT.respectsEval h
  obtain ⟨Zv, hZ, hval⟩ := hT
  obtain ⟨x, -, -, hepi, -⟩ := Lyubashenko.Bichrome.exists_generator hC I.isCoend
  obtain ⟨f, c, δ, law⟩ := hZ.exists_trade_law hC h1 h.1.2 hu I.isMul I.isCounit I.leg_twist hΛ
    hΛi hdp hdm hd hD' I.isTrace hepi (𝟙_ C, true) (allProjective h _)
  refine ⟨x, f, fun {S T a b G X Y B Z j₁ j₂ q} hg hq l K hK hV v => ?_⟩
  obtain ⟨τ, W, σ, ψ, graph, htr, hleft, hfam, hW, hid⟩ :=
    hq.exists_isSurgeryTrade hg l x f K hK
  obtain ⟨r, hr⟩ := htr.exists_value_whiskerRight_eq hZ.mul law hZ.congr hleft hV (hW true)
    (𝟙_ (Cob (cobordismLaws C))) (v ≫ (ρ_ _).inv)
  refine ⟨r, ?_⟩
  set V' : (⟨Y.decorate l⟩ : Cob (cobordismLaws C)) ⟶ ⟨Y.decorate l⟩ := Cob.homMk _ hV
  set W' : (⟨Y.decorate l⟩ : Cob (cobordismLaws C)) ⟶ ⟨Y.decorate l⟩ := Cob.homMk _ (hW true)
  -- the surgered side is the identity
  have hone : ∀ y, Th.functor.map W' y = y := fun y => by
    refine (hresp.map_eq_smul_of_closed (eval_unitStrand C θ) hfam hW y).trans ?_
    rw [one_smul]
    refine (congrArg (fun g => Th.functor.map g y) hid).trans ?_
    rw [Th.functor.map_id]
    rfl
  -- the values
  have hv : ∀ k, Th.value ((v ≫ W') ≫ k) = r * Th.value ((v ≫ V') ≫ k) := fun k => by
    have e := hr ((ρ_ _).hom ≫ k)
    simp only [MonoidalCategory.whiskerRight_id, Category.assoc, Iso.inv_hom_id_assoc,
      ← hval] at e
    simpa only [Category.assoc] using e
  have key : Th.vector (v ≫ W') = r • Th.vector (v ≫ V') := by
    refine sub_eq_zero.1 (Th.separates _ _ fun k => ?_)
    rw [map_sub, map_smul, Th.map_vector, Th.map_vector, Th.vector_closed, Th.vector_closed,
      smul_smul, hv, sub_self]
  rw [← Th.map_vector v W', hone] at key
  rw [← cancel_epi Th.monoidal.εIso.hom]
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  exact key.trans (by simp [GraphTheory.vector]; rfl)

end Theory

end BordismPresentation.ModularFunctor

end
