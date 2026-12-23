import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.ProgressHomotopy
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotJoin
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotSides
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedLabel
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.ThinPlaced

/-!
# The stages of straightening along natural paths

At the chosen rates every stage of straightening the saddle of a family of a slot along a natural
path is thin and on the sides of the slot.  So with natural moves of the values which keep it in
the class of the step and its centres new, it is a family of the slot, naturally.  At the start it
is the squeezed family, so the stages join the forgetful map of the rates to the last stage.

## Main definitions

* `TangleGeneral.Higher.pathStageFamily`: the stages as families of marked tangles.
* `TangleGeneral.Higher.SlotMoves`: natural moves which keep them in the slot.
* `TangleGeneral.Higher.pathStage`: the stages as families of the slot.
* `TangleGeneral.Higher.pathStraightMap M i`: the map at the start of a stage.

## Main results

* `TangleGeneral.Higher.map_pathStage`: naturality.
* `TangleGeneral.Higher.mk_pathStraightMap_five`: **the last stage is homotopic to forgetting.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary slotAt)

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace SaddleGraph

variable {k n j l m : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ} {Γ : SaddleGraph k n j l}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
  {ρ : ExtSimplex l → ℝ} {near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
  {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K m}
  {ρ' : ExtSimplex m → ℝ} {near' : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex m)}
  {I : ∀ i, IntSimplex (K i) l} {I' : ∀ i, IntSimplex (K i) m}

/-- **The stages over a map of vertices** are those along the path over it. -/
theorem spatial_straightenSaddle_of_heq (P : Γ.StraightPath) (f : Fin (m + 1) → Fin (l + 1))
    {Γ' : SaddleGraph k n j m} (eΓ : Γ' = Γ.spatial f) {P' : Γ'.StraightPath}
    (eP : HEq P' (P.spatial f)) (eσ : σ' = σ.spatial f) (eI : I' = fun i ↦ (I i).spatial f)
    (ξ : Progress l) (h : Γ.IsLift σ.toPBordSimplex ρ near)
    (h' : Γ'.IsLift σ'.toPBordSimplex ρ' near')
    (hs : ∀ s u, ((Γ.staged P ξ).point u s, s) ∈ boxFamily I → ‖(1 - ξ.step 1 s) • u‖ < ρ s)
    (hs' : ∀ s u, ((Γ'.staged P' (ξ.spatial f)).point u s, s) ∈ boxFamily I' →
      ‖(1 - (ξ.spatial f).step 1 s) • u‖ < ρ' s)
    {act : C(ExtSimplex l × V, V)} {act' : C(ExtSimplex m × V, V)}
    (eact : ∀ s x, act' (s, x) = act (ExtSimplex.map f s, x))
    (hI : (Γ.staged P ξ).toGraph.IsPlacedIn I)
    (hI' : (Γ'.staged P' (ξ.spatial f)).toGraph.IsPlacedIn I') :
    (straightenSaddle P ξ h hs act hI).spatial f =
      straightenSaddle P' (ξ.spatial f) h' hs' act' hI' := by
  subst eΓ eσ eI
  obtain rfl := eq_of_heq eP
  exact straightenSaddle_spatial P ξ h hs act hI f h' hs' act' eact hI'

end SaddleGraph

variable {k n : ℕ}

/-- The squeeze keeps the sides. -/
theorem IsStandardSide.of_squeeze {d l : ℕ} {K : Fin (d + 1) → ℕ}
    {I J : ∀ i, IntSimplex (K i) l} {c : ExtSimplex l → Fin (d + 1) → ℝ} (j : ℕ)
    (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i) (R : SqueezeRates l) {s : ExtSimplex l}
    (h : IsStandardSide I J (c s) s) :
    IsStandardSide (squeezedTimes I j c hc R) J (c s) s := by
  refine ⟨h.le_three, fun i a ↦ ?_⟩
  rcases h.side i a with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨(squeezedTimes_b_lt_iff j hc R fun h' ↦ h₁.not_ge h'.2).2 h₁, h₂⟩
  · refine Or.inr ⟨?_, h₂⟩
    have hr := (rowRate_mem (j := j) R.last_mem R.rows_mem i s).1
    have ha := (trimTimes_mem_Icc I R.trim R.smooth_trim (fun s ↦ (R.trim_mem s).1)
      (fun s ↦ (R.trim_mem s).2) i a s).1.1
    rw [squeezedTimes, shrinkRows_a]
    exact lt_add_of_pos_right _ (mul_pos hr (sub_pos.2 (h₁.trans_le ha)))

variable {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V} {h₀ : IsGoodOffHorizontal π G₀}
  {hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v} {j : ℕ}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J}
  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle j t} {S : SlotSaddles q} {P : SlotPaths S}
  {hj : j ≤ n} {L L' : SimplexCategoryᵒᵖ} (u : (pathRates P hj).obj L)

/-- The simplex under the rates. -/
abbrev ratesBase : Y.obj L :=
  (pathForget P hj).app L u

/-- Its family. -/
abbrev ratesFamily :
    LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (J.unop i).len) L.unop.len :=
  morseStepFamily h₀ hle j (q.app L (ratesBase u)).1

/-- Its saddle. -/
abbrev ratesGraph : SaddleGraph k n j L.unop.len :=
  S.graph (ratesBase u)

/-- The chosen rates. -/
abbrev ratesOf : SqueezeRates L.unop.len :=
  targetRates ((pathToSqueezed P hj).app L u)

/-- The family is centred at the centres of its saddle. -/
theorem isCentred_ratesFamily :
    IsCentredFamily (d := k + n) (ratesFamily u).toPBordSimplex (ratesGraph u).centre :=
  S.isCentred (hj.trans n.le_succ) _

variable (t) in
/-- The selected standard intervals. -/
abbrev slotTarget (l : ℕ) : ∀ i : Fin (k + (n + 1)), IntSimplex (J.unop i).len l :=
  fun i ↦ (standardIntervals (capLengths k n i) l).reindex (t.1 i).toOrderHom

/-- The squeezed intervals. -/
abbrev ratesTimes : ∀ i : Fin (k + n + 1), IntSimplex (J.unop i).len L.unop.len :=
  squeezedTimes (d := k + n) (ratesFamily u).I j (ratesGraph u).centre
    (isCentred_ratesFamily u).smooth (ratesOf u)

/-- The intervals of a stage. -/
abbrev stageTimes (ξ : Progress L.unop.len) :
    ∀ i : Fin (k + (n + 1)), IntSimplex (J.unop i).len L.unop.len :=
  movedIntervals ξ (ratesTimes u) (slotTarget t L.unop.len)

/-- The intervals of a stage over a map of vertices. -/
theorem stageTimes_map (ξ : Progress L.unop.len) (f : L ⟶ L')
    (hσ : ratesFamily ((pathRates P hj).map f u) = (ratesFamily u).spatial f.unop.toOrderHom)
    (hΓ : ratesGraph ((pathRates P hj).map f u) = (ratesGraph u).spatial f.unop.toOrderHom)
    (hR : ratesOf ((pathRates P hj).map f u) = (ratesOf u).comp f.unop.toOrderHom) :
    stageTimes ((pathRates P hj).map f u) (ξ.spatial f.unop.toOrderHom) =
      fun i ↦ (stageTimes u ξ i).spatial f.unop.toOrderHom := by
  have e : ratesTimes ((pathRates P hj).map f u) =
      fun i ↦ (ratesTimes u i).spatial f.unop.toOrderHom := by
    have key : ∀ (I : ∀ i : Fin (k + (n + 1)), IntSimplex (J.unop i).len L'.unop.len)
        (c : ExtSimplex L'.unop.len → Fin (k + (n + 1)) → ℝ)
        (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i) (R : SqueezeRates L'.unop.len),
        I = (fun i ↦ ((ratesFamily u).I i).spatial f.unop.toOrderHom) →
        c = (ratesGraph u).centre ∘ ExtSimplex.map f.unop.toOrderHom →
        R = (ratesOf u).comp f.unop.toOrderHom →
        squeezedTimes (d := k + n) I j c hc R =
          fun i ↦ (ratesTimes u i).spatial f.unop.toOrderHom := by
      rintro _ _ _ _ rfl rfl rfl
      exact (squeezedTimes_spatial (d := k + n) _ j _ _ (ratesOf u) f.unop.toOrderHom).symm
    exact key _ _ _ _ (congrArg (fun σ ↦ σ.I) hσ) (congrArg SaddleGraph.centre hΓ) hR
  rw [stageTimes, e]
  funext i
  simp only [stageTimes, movedIntervals]
  split_ifs <;> rfl

variable (ξ : Progress L.unop.len)

/-- Every stage is thin at the rates. -/
theorem isThinStage_rates (s : ExtSimplex L.unop.len) :
    ∃ R G X δ, (ratesGraph u).IsThinStage (P.path (ratesBase u)) ξ (ratesTimes u)
      (S.radius (ratesBase u) s) s R G X δ :=
  ⟨_, _, _, _, SaddleGraph.IsThinRate.isThinStage (isCentred_ratesFamily u) (ratesOf u)
    (isThinRate_pathRates P hj u s) ξ⟩

/-- The squeezed intervals are on the sides of the slot. -/
theorem isStandardSide_ratesTimes (s : ExtSimplex L.unop.len) :
    IsStandardSide (d := k + n) (ratesTimes u) (slotTarget t L.unop.len)
      ((ratesGraph u).centre s) s := by
  have hc := isCentred_ratesFamily u
  have hside : IsStandardSide (d := k + n) (ratesFamily u).I (slotTarget t L.unop.len)
      ((ratesGraph u).centre s) s :=
    (congrFun (S.centre_eq (ratesBase u)) s).symm ▸
      isStandardSide_morseCentre (π := π) h₀ hle t (q.app L (ratesBase u)) s
  exact IsStandardSide.of_squeeze (d := k + n) j hc.smooth (ratesOf u) hside

/-- **The stages are thin.** -/
theorem isThin_slotStage :
    ((ratesGraph u).staged (P.path (ratesBase u)) ξ).IsThin (stageTimes u ξ) :=
  SaddleGraph.isThin_staged hj (isThinStage_rates u ξ) (isStandardSide_ratesTimes u)

/-- At the contracted coordinates a stage is over the ball. -/
theorem norm_contract_slotStage (s : ExtSimplex L.unop.len) (v : Fin (n + 1) → ℝ)
    (hv : (((ratesGraph u).staged (P.path (ratesBase u)) ξ).point v s, s) ∈
      boxFamily (stageTimes u ξ)) :
    ‖(1 - ξ.step 1 s) • v‖ < S.radius (ratesBase u) s := by
  rcases eq_or_ne (ξ.step 4 s) 0 with h | h
  · obtain ⟨R, G, X, δ, hs⟩ := isThinStage_rates u ξ s
    refine lt_of_le_of_lt ?_
      (SaddleGraph.norm_lt_of_mem_box hj hs (isStandardSide_ratesTimes u s) h hv)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (norm_nonneg v) (abs_le.2 ?_)
    constructor <;> linarith [(ξ.mem_Icc 1 s).1, (ξ.mem_Icc 1 s).2]
  · rw [ξ.eq_one_of_ne_zero (i := 1) (j := 4) (by decide) h, sub_self, zero_smul, norm_zero]
    exact (S.isLift (ratesBase u)).radius_pos s

/-- **The stages as families of marked tangles**, with given moves of the values. -/
def pathStageFamily (act : C(ExtSimplex L.unop.len × V, V)) :
    ((markedTangles π V).obj J).obj L :=
  SaddleGraph.straightenSaddle (P.path (ratesBase u)) ξ (S.isLift (ratesBase u))
    (norm_contract_slotStage u ξ) act ((isThin_slotStage u ξ).isPlacedIn hj)

variable (P hj) in
/-- **Natural moves of the values** at the progresses, which start where they are and keep every
stage in the class of the step with its centres new. -/
structure SlotMoves where
  /-- The moves. -/
  act : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (_ : (pathRates P hj).obj L) (_ : Progress L.unop.len),
    C(ExtSimplex L.unop.len × V, V)
  /-- They pull back. -/
  act_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (u : (pathRates P hj).obj L)
    (ξ : Progress L.unop.len) (s : ExtSimplex L'.unop.len) (x : V),
      act ((pathRates P hj).map f u) (ξ.spatial f.unop.toOrderHom) (s, x) =
        act u ξ (ExtSimplex.map f.unop.toOrderHom s, x)
  /-- They start where they are. -/
  act_upTo_zero : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (u : (pathRates P hj).obj L)
    (s : ExtSimplex L.unop.len) (x : V), act u (Progress.upTo L.unop.len 0) (s, x) = x
  /-- The stages are in the class of the step. -/
  mem : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (u : (pathRates P hj).obj L) (ξ : Progress L.unop.len),
    (morseChartSub π G G₀ j).Mem (pathStageFamily u ξ (act u ξ))
  /-- Their centres are new points. -/
  isPoint : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (u : (pathRates P hj).obj L) (ξ : Progress L.unop.len)
    (s : ExtSimplex L.unop.len), (newMarking π G₀).IsPoint (pathStageFamily u ξ (act u ξ))
      (((ratesGraph u).staged (P.path (ratesBase u)) ξ).centre s) s

variable (M : SlotMoves P hj)

/-- **The stages as families of the slot.** -/
def pathStage : (morseSlot h₀ hle j t).obj L :=
  (isCentredStep_morseChartSub h₀ hle j).slotFamily (pathStageFamily u ξ (M.act u ξ))
    (M.mem u ξ) ⟨_, ExtSimplex.vertex 0, M.isPoint u ξ _,
      SaddleGraph.slotAt_movedIntervals (t := t.1) (isStandardSide_ratesTimes u _)⟩

/-- **The stages pull back.** -/
theorem map_pathStage (f : L ⟶ L') :
    (morseSlot h₀ hle j t).map f (pathStage u ξ M) =
      pathStage ((pathRates P hj).map f u) (ξ.spatial f.unop.toOrderHom) M := by
  let g := f.unop.toOrderHom
  have hy : ratesBase ((pathRates P hj).map f u) = Y.map f (ratesBase u) :=
    NatTrans.naturality_apply (pathForget P hj) f u
  have hz : q.app L' (ratesBase ((pathRates P hj).map f u)) =
      (morseSlot h₀ hle j t).map f (q.app L (ratesBase u)) :=
    (congrArg (fun y ↦ q.app L' y) hy).trans (NatTrans.naturality_apply q f (ratesBase u))
  have hΓ : ratesGraph ((pathRates P hj).map f u) = (ratesGraph u).spatial g :=
    (congrArg (fun y ↦ S.graph y) hy).trans (S.graph_map f _)
  have hσ : ratesFamily ((pathRates P hj).map f u) = (ratesFamily u).spatial g :=
    congrArg (fun z : (morseSlot h₀ hle j t).obj L' ↦ morseStepFamily h₀ hle j z.1) hz
  have hR : ratesOf ((pathRates P hj).map f u) = (ratesOf u).comp g := by
    rw [ratesOf, NatTrans.naturality_apply (pathToSqueezed P hj) f u, targetRates_map]
  have hP : HEq (P.path (ratesBase ((pathRates P hj).map f u)))
      ((P.path (ratesBase u)).spatial g) :=
    (congr_arg_heq (fun y ↦ P.path y) hy).trans (P.path_map f _)
  have hI : stageTimes ((pathRates P hj).map f u) (ξ.spatial g) =
      fun i ↦ (stageTimes u ξ i).spatial g :=
    stageTimes_map u ξ f hσ hΓ hR
  refine Subtype.ext (Subtype.ext ?_)
  exact SaddleGraph.spatial_straightenSaddle_of_heq (P.path (ratesBase u)) g hΓ hP hσ hI ξ
    (S.isLift (ratesBase u)) (S.isLift (ratesBase ((pathRates P hj).map f u)))
    (norm_contract_slotStage u ξ)
    (norm_contract_slotStage ((pathRates P hj).map f u) (ξ.spatial g))
    (fun s x ↦ M.act_map f u ξ s x) ((isThin_slotStage u ξ).isPlacedIn hj)
    ((isThin_slotStage ((pathRates P hj).map f u) (ξ.spatial g)).isPlacedIn hj)

/-- **The map at the start of a stage.** -/
def pathStraightMap (i : ℕ) : pathRates P hj ⟶ morseSlot h₀ hle j t :=
  Progress.upToMap (fun _ u ξ ↦ pathStage u ξ M) (fun _ _ f u ξ ↦ map_pathStage u ξ M f) i

/-- **The stages start at the squeezed family.** -/
theorem pathStage_upTo_zero :
    pathStage u (Progress.upTo L.unop.len 0) M =
      (pathToSqueezed P hj ≫ morseSqueezeMap S.toSqueezeTarget (hj.trans n.le_succ)).app L u := by
  let w := (pathToSqueezed P hj).app L u
  let z := q.app L (ratesBase u)
  let σ' := morseStepFamily h₀ hle j
    ((morseSqueezeMap S.toSqueezeTarget (hj.trans n.le_succ)).app L w).1
  have htimes : stageTimes u (Progress.upTo L.unop.len 0) = ratesTimes u := funext fun i ↦ by
    show movedIntervals _ _ _ i = _
    simp only [movedIntervals]
    split_ifs <;>
      exact IntSimplex.ext (funext fun a ↦ funext fun s ↦ by simp [blendIntervals, Progress.upTo])
        (funext fun a ↦ funext fun s ↦ by simp [blendIntervals, Progress.upTo])
  have key : ∀ (i : ℕ) (c : ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ)
      (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i) (R : SqueezeRates L.unop.len),
      i = j → c = (ratesGraph u).centre → R = ratesOf u →
        squeezedTimes (d := k + n) (ratesFamily u).I i c hc R = ratesTimes u := by
    rintro _ _ _ _ rfl rfl rfl
    rfl
  have hI : σ'.I = ratesTimes u :=
    key (CobordismGeneral.Generation.rowCount n j) _
      (isCentredFamily_morseCentre h₀ hle j z.1 (hj.trans n.le_succ)).smooth _
      (by unfold CobordismGeneral.Generation.rowCount CobordismGeneral.Generation.morseStart
          rw [if_pos hj]
          omega)
      (S.centre_eq (ratesBase u)).symm (SqueezeRates.ramp_one (R := targetRates w))
  refine Subtype.ext (Subtype.ext ?_)
  refine SaddleGraph.straightenSaddle_upTo_zero _ (S.isLift (ratesBase u)) _
    (M.act_upTo_zero u) _ _ σ' (hI.trans htimes.symm) (fun x ↦ ?_)
    (fun x hx ↦ mem_near_morseSqueezeMap (u := w) hx) fun _ _ _ ↦ rfl
  rw [htimes, ← hI]
  exact and_comm

/-- The map at the start is the squeeze. -/
theorem pathStraightMap_zero :
    pathStraightMap M 0 =
      pathToSqueezed P hj ≫ morseSqueezeMap S.toSqueezeTarget (hj.trans n.le_succ) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun u ↦ pathStage_upTo_zero u M

/-- **The last stage is homotopic to forgetting the rates.** -/
theorem mk_pathStraightMap_five :
    HigherCat.HomotopyClass.mk (pathStraightMap M 5) =
      HigherCat.HomotopyClass.mk (pathForget P hj ≫ q) := by
  refine (Progress.mk_upToMap_five _ _).symm.trans ?_
  change HigherCat.HomotopyClass.mk (pathStraightMap M 0) = _
  rw [pathStraightMap_zero, ← pathToSqueezed_squeezeForget]
  exact HigherCat.HomotopyClass.mk_comp_congr_right _
    (mk_morseSqueezeMap S.toSqueezeTarget (hj.trans n.le_succ))

end TangleGeneral.Higher

end
