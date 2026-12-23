import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.PathStages
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.TopThin

/-!
# The stages of straightening at the top index

At the top index the squeeze only trims and narrows the window, so one rate of the window at which
every stage along a natural path is thin combines with those of the squeeze.  With natural moves of
the values which keep the stages in the class of the step and their centres new, the stages are
families of the slot which join the forgetful map of the rates to the last stage.

## Main definitions

* `TangleGeneral.Higher.topPaths`, `topRates`: the paths and the simplices with graphs and rates.
* `TangleGeneral.Higher.TopMoves`: natural moves of the values along the stages.
* `TangleGeneral.Higher.topStage`, `TopMoves.straightMap`: the stages as families of the slot.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_topForget`: choosing changes nothing.
* `TangleGeneral.Higher.TopMoves.mk_straightMap_five`: **the last stage is homotopic to
  forgetting.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary slotAt)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V} {h₀ : IsGoodOffHorizontal π G₀}
  {hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v} {j : ℕ}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J}
  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle j t} {S : SlotSaddles q}
  (hj : n < j) (hjn : j ≤ n + 1)

variable (S) in
/-- **The paths to the model at the top index**, naturally. -/
abbrev topPaths : SlotPaths S where
  path _ y := (S.graph y).topPath hj
  path_map _ _ f y := by
    rw [← SaddleGraph.topPath_spatial]
    exact congr_arg_heq (fun Γ : SaddleGraph k n j _ ↦ Γ.topPath hj) (S.graph_map f y)

variable (S) in
/-- **The rates of the window with every stage thin.** -/
def topThinMargins : SmoothMargins (rowMargins S.toSqueezeTarget hjn).marked ℝ where
  Allows _ v s β := (S.graph v.1.1.1.1).IsTopRate ((topPaths S hj).path v.1.1.1.1)
    (S.radius v.1.1.1.1)
    (morseStepFamily h₀ hle j (q.app _ v.1.1.1.1).1).I s β
  map_iff L L' f v s β := by
    show (S.graph (Y.map f v.1.1.1.1)).IsTopRate ((topPaths S hj).path (Y.map f v.1.1.1.1))
      (S.radius (Y.map f v.1.1.1.1))
      (morseStepFamily h₀ hle j (q.app L' (Y.map f v.1.1.1.1)).1).I s β ↔ _
    rw [S.radius_map, app_map_val q f v.1.1.1.1]
    refine ((topPaths S hj).congr_map f v.1.1.1.1 fun Γ p ↦ Γ.IsTopRate p _ _ s β).trans ?_
    exact SaddleGraph.isTopRate_spatial_iff f.unop.toOrderHom s β
  isOpen L v := SaddleGraph.isOpen_setOf_isTopRate hj (S.isLift v.1.1.1.1).continuous_radius
  convex _ _ _ := SaddleGraph.ordConnected_setOf_isTopRate.convex
  exists_allows _ v s := SaddleGraph.exists_isTopRate hj _ (S.isLift v.1.1.1.1).continuous_radius
    ((S.isLift v.1.1.1.1).radius_pos s) ((S.isCentred hjn v.1.1.1.1).notMem_interval s)

variable (S) in
/-- **The rates of the window** for the squeeze and for thin stages. -/
def topWindowMargins : SmoothMargins (rowMargins S.toSqueezeTarget hjn).marked ℝ :=
  (squeezeMargins S.toSqueezeTarget hjn).andBelow (topThinMargins S hj hjn)
    (fun _ _ _ _ h ↦ h.1.1)
    (fun _ v s _ _ h h₀' hr ↦ ⟨⟨h₀', hr.trans_lt h.1.2⟩,
      h.2.1.mono le_rfl hr fun i ↦
        Ioo_subset_Icc_self (morseCentre_mem_trim hjn v.1.1 s i),
      h.2.2.mono hr (Ioo_subset_Icc_self (morseCentre_mem_trim hjn v.1.1 s _))⟩)
    (fun _ _ _ _ h ↦ h.1.1)
    fun _ _ _ _ _ h h₀' hr ↦ SaddleGraph.IsTopRate.mono h h₀' hr

variable (S) in
/-- **The simplices with graphs and rates** at the top index. -/
abbrev topRates : SSet.{0} :=
  (topWindowMargins S hj hjn).marked

variable (S) in
/-- They have the choices of the squeeze. -/
def topToSqueezed : topRates S hj hjn ⟶ (squeezeMargins S.toSqueezeTarget hjn).marked :=
  SmoothMargins.markedMap _ _ (𝟙 _) fun _ _ _ _ h ↦ h.1

variable (S) in
/-- The rates are forgotten. -/
def topForget : topRates S hj hjn ⟶ Y :=
  (topWindowMargins S hj hjn).proj ≫ (rowMargins S.toSqueezeTarget hjn).proj ≫
    (trimMargins q).proj

variable (S) in
/-- **Choosing them is a weak equivalence.** -/
theorem isWeakEquivalence_topForget : Canon.IsWeakEquivalence (topForget S hj hjn) :=
  (topWindowMargins S hj hjn).isWeakEquivalence_proj.comp
    ((rowMargins S.toSqueezeTarget hjn).isWeakEquivalence_proj.comp
      (trimMargins q).isWeakEquivalence_proj)

variable (S) in
/-- Both lie over the same simplices. -/
theorem topToSqueezed_squeezeForget :
    topToSqueezed S hj hjn ≫ squeezeForget S.toSqueezeTarget hjn = topForget S hj hjn :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

variable {hj hjn} {L L' : SimplexCategoryᵒᵖ} (u : (topRates S hj hjn).obj L)

/-- The simplex under the rates. -/
abbrev topBase : Y.obj L :=
  (topForget S hj hjn).app L u

/-- Its family. -/
abbrev topFamily :
    LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (J.unop i).len) L.unop.len :=
  morseStepFamily h₀ hle j (q.app L (topBase u)).1

/-- The chosen rates. -/
abbrev topRatesOf : SqueezeRates L.unop.len :=
  targetRates ((topToSqueezed S hj hjn).app L u)

/-- The family is centred at the centres of its saddle. -/
theorem isCentred_topFamily :
    IsCentredFamily (d := k + n) (topFamily u).toPBordSimplex (S.graph (topBase u)).centre :=
  S.isCentred hjn _

/-- **Every stage is thin at the chosen rates.** -/
theorem isTopRate_topRatesOf (s : ExtSimplex L.unop.len) :
    (S.graph (topBase u)).IsTopRate ((topPaths S hj).path (topBase u)) (S.radius (topBase u))
      (topFamily u).I s ((topRatesOf u).last s) :=
  (u.2.2 s).2

/-- The squeezed intervals: only the window is narrowed. -/
abbrev topTimes : ∀ i : Fin (k + n + 1), IntSimplex (J.unop i).len L.unop.len :=
  squeezedTimes (d := k + n) (topFamily u).I 0 (S.graph (topBase u)).centre
    (isCentred_topFamily u).smooth (topRatesOf u)

/-- The intervals of a stage. -/
abbrev topStageTimes (ξ : Progress L.unop.len) :
    ∀ i : Fin (k + (n + 1)), IntSimplex (J.unop i).len L.unop.len :=
  movedIntervals ξ (topTimes u) (slotTarget t L.unop.len)

/-- The squeezed intervals are on the sides of the slot. -/
theorem isStandardSide_topTimes (s : ExtSimplex L.unop.len) :
    IsStandardSide (d := k + n) (topTimes u) (slotTarget t L.unop.len)
      ((S.graph (topBase u)).centre s) s := by
  have hside : IsStandardSide (d := k + n) (topFamily u).I (slotTarget t L.unop.len)
      ((S.graph (topBase u)).centre s) s :=
    (congrFun (S.centre_eq (topBase u)) s).symm ▸
      isStandardSide_morseCentre (π := π) h₀ hle t (q.app L (topBase u)) s
  exact IsStandardSide.of_squeeze (d := k + n) 0 (isCentred_topFamily u).smooth (topRatesOf u) hside

/-- The intervals of a stage over a map of vertices. -/
theorem topStageTimes_map (ξ : Progress L.unop.len) (f : L ⟶ L')
    (hσ : topFamily ((topRates S hj hjn).map f u) = (topFamily u).spatial f.unop.toOrderHom)
    (hΓ : S.graph (topBase ((topRates S hj hjn).map f u)) =
      (S.graph (topBase u)).spatial f.unop.toOrderHom)
    (hR : topRatesOf ((topRates S hj hjn).map f u) = (topRatesOf u).comp f.unop.toOrderHom) :
    topStageTimes ((topRates S hj hjn).map f u) (ξ.spatial f.unop.toOrderHom) =
      fun i ↦ (topStageTimes u ξ i).spatial f.unop.toOrderHom := by
  have e : topTimes ((topRates S hj hjn).map f u) =
      fun i ↦ (topTimes u i).spatial f.unop.toOrderHom := by
    have key : ∀ (I : ∀ i : Fin (k + (n + 1)), IntSimplex (J.unop i).len L'.unop.len)
        (c : ExtSimplex L'.unop.len → Fin (k + (n + 1)) → ℝ)
        (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i) (R : SqueezeRates L'.unop.len),
        I = (fun i ↦ ((topFamily u).I i).spatial f.unop.toOrderHom) →
        c = (S.graph (topBase u)).centre ∘ ExtSimplex.map f.unop.toOrderHom →
        R = (topRatesOf u).comp f.unop.toOrderHom →
        squeezedTimes (d := k + n) I 0 c hc R =
          fun i ↦ (topTimes u i).spatial f.unop.toOrderHom := by
      rintro _ _ _ _ rfl rfl rfl
      exact (squeezedTimes_spatial (d := k + n) _ 0 _ _ (topRatesOf u) f.unop.toOrderHom).symm
    exact key _ _ _ _ (congrArg (fun σ ↦ σ.I) hσ) (congrArg SaddleGraph.centre hΓ) hR
  rw [topStageTimes, e]
  funext i
  simp only [topStageTimes, movedIntervals]
  split_ifs <;> rfl

variable (ξ : Progress L.unop.len)

/-- **The stages are thin.** -/
theorem isThin_topStage :
    ((S.graph (topBase u)).staged ((topPaths S hj).path (topBase u)) ξ).IsThin
      (topStageTimes u ξ) :=
  SaddleGraph.isThin_staged_top hj (isCentred_topFamily u) (topRatesOf u) ξ
    (isTopRate_topRatesOf u) (isStandardSide_topTimes u)

/-- At the contracted coordinates a stage is over the ball. -/
theorem norm_contract_topStage (s : ExtSimplex L.unop.len) (v : Fin (n + 1) → ℝ)
    (hv : (((S.graph (topBase u)).staged ((topPaths S hj).path (topBase u)) ξ).point v s, s) ∈
      boxFamily (topStageTimes u ξ)) :
    ‖(1 - ξ.step 1 s) • v‖ < S.radius (topBase u) s := by
  rcases eq_or_ne (ξ.step 4 s) 0 with h | h
  · refine lt_of_le_of_lt ?_ (SaddleGraph.norm_lt_of_mem_box_top hj (isCentred_topFamily u)
      (topRatesOf u) ξ (isTopRate_topRatesOf u s) (isStandardSide_topTimes u s) h hv)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (norm_nonneg v) (abs_le.2 ?_)
    constructor <;> linarith [(ξ.mem_Icc 1 s).1, (ξ.mem_Icc 1 s).2]
  · rw [ξ.eq_one_of_ne_zero (i := 1) (j := 4) (by decide) h, sub_self, zero_smul, norm_zero]
    exact (S.isLift (topBase u)).radius_pos s

/-- **The stages as families of marked tangles**, with given moves of the values. -/
def topStageFamily (act : C(ExtSimplex L.unop.len × V, V)) :
    ((markedTangles π V).obj J).obj L :=
  SaddleGraph.straightenSaddle ((topPaths S hj).path (topBase u)) ξ (S.isLift (topBase u))
    (norm_contract_topStage u ξ) act ((isThin_topStage u ξ).isPlacedIn_top hj)

variable (S hj hjn) in
/-- **Natural moves of the values** at the progresses, which start where they are and keep every
stage in the class of the step with its centres new. -/
structure TopMoves where
  /-- The moves. -/
  act : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (_ : (topRates S hj hjn).obj L) (_ : Progress L.unop.len),
    C(ExtSimplex L.unop.len × V, V)
  /-- They pull back. -/
  act_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (u : (topRates S hj hjn).obj L)
    (ξ : Progress L.unop.len) (s : ExtSimplex L'.unop.len) (x : V),
      act ((topRates S hj hjn).map f u) (ξ.spatial f.unop.toOrderHom) (s, x) =
        act u ξ (ExtSimplex.map f.unop.toOrderHom s, x)
  /-- They start where they are. -/
  act_upTo_zero : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (u : (topRates S hj hjn).obj L)
    (s : ExtSimplex L.unop.len) (x : V), act u (Progress.upTo L.unop.len 0) (s, x) = x
  /-- The stages are in the class of the step. -/
  mem : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (u : (topRates S hj hjn).obj L) (ξ : Progress L.unop.len),
    (morseChartSub π G G₀ j).Mem (topStageFamily u ξ (act u ξ))
  /-- Their centres are new points. -/
  isPoint : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (u : (topRates S hj hjn).obj L) (ξ : Progress L.unop.len)
    (s : ExtSimplex L.unop.len), (newMarking π G₀).IsPoint (topStageFamily u ξ (act u ξ))
      (((S.graph (topBase u)).staged ((topPaths S hj).path (topBase u)) ξ).centre s) s

variable (M : TopMoves S hj hjn)

/-- **The stages as families of the slot.** -/
def topStage : (morseSlot h₀ hle j t).obj L :=
  (isCentredStep_morseChartSub h₀ hle j).slotFamily (topStageFamily u ξ (M.act u ξ))
    (M.mem u ξ) ⟨_, ExtSimplex.vertex 0, M.isPoint u ξ _,
      SaddleGraph.slotAt_movedIntervals (t := t.1) (isStandardSide_topTimes u _)⟩

/-- **The stages pull back.** -/
theorem map_topStage (f : L ⟶ L') :
    (morseSlot h₀ hle j t).map f (topStage u ξ M) =
      topStage ((topRates S hj hjn).map f u) (ξ.spatial f.unop.toOrderHom) M := by
  let g := f.unop.toOrderHom
  have hy : topBase ((topRates S hj hjn).map f u) = Y.map f (topBase u) :=
    NatTrans.naturality_apply (topForget S hj hjn) f u
  have hz : q.app L' (topBase ((topRates S hj hjn).map f u)) =
      (morseSlot h₀ hle j t).map f (q.app L (topBase u)) :=
    (congrArg (fun y ↦ q.app L' y) hy).trans (NatTrans.naturality_apply q f (topBase u))
  have hΓ : S.graph (topBase ((topRates S hj hjn).map f u)) = (S.graph (topBase u)).spatial g :=
    (congrArg (fun y ↦ S.graph y) hy).trans (S.graph_map f _)
  have hσ : topFamily ((topRates S hj hjn).map f u) = (topFamily u).spatial g :=
    congrArg (fun z : (morseSlot h₀ hle j t).obj L' ↦ morseStepFamily h₀ hle j z.1) hz
  have hR : topRatesOf ((topRates S hj hjn).map f u) = (topRatesOf u).comp g := by
    rw [topRatesOf, NatTrans.naturality_apply (topToSqueezed S hj hjn) f u, targetRates_map]
  have hP : HEq ((topPaths S hj).path (topBase ((topRates S hj hjn).map f u)))
      (((topPaths S hj).path (topBase u)).spatial g) :=
    (congr_arg_heq (fun y ↦ (topPaths S hj).path y) hy).trans ((topPaths S hj).path_map f _)
  have hI : topStageTimes ((topRates S hj hjn).map f u) (ξ.spatial g) =
      fun i ↦ (topStageTimes u ξ i).spatial g :=
    topStageTimes_map u ξ f hσ hΓ hR
  refine Subtype.ext (Subtype.ext ?_)
  exact SaddleGraph.spatial_straightenSaddle_of_heq ((topPaths S hj).path (topBase u)) g hΓ hP hσ hI
    ξ
    (S.isLift (topBase u)) (S.isLift (topBase ((topRates S hj hjn).map f u)))
    (norm_contract_topStage u ξ)
    (norm_contract_topStage ((topRates S hj hjn).map f u) (ξ.spatial g))
    (fun s x ↦ M.act_map f u ξ s x) ((isThin_topStage u ξ).isPlacedIn_top hj)
    ((isThin_topStage ((topRates S hj hjn).map f u) (ξ.spatial g)).isPlacedIn_top hj)

/-- **The map at the start of a stage.** -/
def TopMoves.straightMap (i : ℕ) : topRates S hj hjn ⟶ morseSlot h₀ hle j t :=
  Progress.upToMap (fun _ u ξ ↦ topStage u ξ M) (fun _ _ f u ξ ↦ map_topStage u ξ M f) i

/-- **The stages start at the squeezed family.** -/
theorem topStage_upTo_zero :
    topStage u (Progress.upTo L.unop.len 0) M =
      (topToSqueezed S hj hjn ≫ morseSqueezeMap S.toSqueezeTarget hjn).app L u := by
  let w := (topToSqueezed S hj hjn).app L u
  let z := q.app L (topBase u)
  let σ' := morseStepFamily h₀ hle j
    ((morseSqueezeMap S.toSqueezeTarget hjn).app L w).1
  have htimes : topStageTimes u (Progress.upTo L.unop.len 0) = topTimes u := funext fun i ↦ by
    show movedIntervals _ _ _ i = _
    simp only [movedIntervals]
    split_ifs <;>
      exact IntSimplex.ext (funext fun a ↦ funext fun s ↦ by simp [blendIntervals, Progress.upTo])
        (funext fun a ↦ funext fun s ↦ by simp [blendIntervals, Progress.upTo])
  have key : ∀ (i : ℕ) (c : ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ)
      (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i) (R : SqueezeRates L.unop.len),
      i = 0 → c = (S.graph (topBase u)).centre → R = topRatesOf u →
        squeezedTimes (d := k + n) (topFamily u).I i c hc R = topTimes u := by
    rintro _ _ _ _ rfl rfl rfl
    rfl
  have hI : σ'.I = topTimes u :=
    key (CobordismGeneral.Generation.rowCount n j) _
      (isCentredFamily_morseCentre h₀ hle j z.1 hjn).smooth _
      (by unfold CobordismGeneral.Generation.rowCount CobordismGeneral.Generation.morseStart
          rw [if_neg (Nat.not_le.2 hj)]
          omega)
      (S.centre_eq (topBase u)).symm (SqueezeRates.ramp_one (R := targetRates w))
  refine Subtype.ext (Subtype.ext ?_)
  refine SaddleGraph.straightenSaddle_upTo_zero _ (S.isLift (topBase u)) _
    (M.act_upTo_zero u) _ _ σ' (hI.trans htimes.symm) (fun x ↦ ?_)
    (fun x hx ↦ mem_near_morseSqueezeMap (u := w) hx) fun _ _ _ ↦ rfl
  rw [htimes, ← hI]
  exact and_comm

/-- The map at the start is the squeeze. -/
theorem TopMoves.straightMap_zero :
    M.straightMap 0 = topToSqueezed S hj hjn ≫ morseSqueezeMap S.toSqueezeTarget hjn :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun u ↦ topStage_upTo_zero u M

/-- **The last stage is homotopic to forgetting the rates.** -/
theorem TopMoves.mk_straightMap_five :
    HigherCat.HomotopyClass.mk (M.straightMap 5) =
      HigherCat.HomotopyClass.mk (topForget S hj hjn ≫ q) := by
  refine (Progress.mk_upToMap_five _ _).symm.trans ?_
  change HigherCat.HomotopyClass.mk (M.straightMap 0) = _
  rw [TopMoves.straightMap_zero, ← topToSqueezed_squeezeForget]
  exact HigherCat.HomotopyClass.mk_comp_congr_right _
    (mk_morseSqueezeMap S.toSqueezeTarget hjn)

end TangleGeneral.Higher

end
