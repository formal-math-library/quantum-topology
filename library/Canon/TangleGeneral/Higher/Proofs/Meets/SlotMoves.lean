import Canon.TangleGeneral.Higher.Proofs.Meets.EndJet
import Canon.TangleGeneral.Higher.Proofs.Meets.JetMember
import Canon.TangleGeneral.Higher.Proofs.Meets.ZoomMarks
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.PathStages

/-!
# The moves of straightening the families of a slot in a meet

Over the saddle graphs of a slot in a meet, with chosen ends and scales, straightening in the meet
is a natural path.  The marks at the centres follow it and end at the marks of the jets of the end,
staying matched in the meet.  So these moves keep every stage in the slot.

## Main definitions

* `TangleGeneral.Higher.SlotSaddles.scaledEnds`: the graphs with chosen ends and scales.
* `TangleGeneral.Higher.SlotSaddles.zoomPaths`: their paths.
* `TangleGeneral.Higher.SlotSaddles.zoomJets`: the jets at which these end.
* `TangleGeneral.Higher.SlotSaddles.meetMove`: how the marks move along them.
* `TangleGeneral.Higher.SlotSaddles.meetMoves`: **the moves keep the stages in the slot.**

## Main results

* `TangleGeneral.Higher.SlotSaddles.meetMove_upTo_five`: they end at the marks of the jets.
-/

open CategoryTheory Opposite Matrix Set Function HigherBord HigherTangle
open TangleGeneral.Labels (PathSpace pathStart baseMap)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary)

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace SaddleGraph

variable {k n j l m : ℕ} (Γ : SaddleGraph k n j l) (hj : j ≤ n) {c ε : ExtSimplex l → ℝ}
  (hT : ∀ s z, z ∈ Γ.others s → Γ.restSlope 0 s z = 0) (hc : ExtSimplex.IsSmooth c)
  (hε : ExtSimplex.IsSmooth ε) (hend : ∀ s, Γ.IsMeetEnd s (c s, ε s))
  (f : Fin (m + 1) → Fin (l + 1)) {Γ' : SaddleGraph k n j m} (eΓ : Γ' = Γ.spatial f)
  {c' ε' : ExtSimplex m → ℝ} (ec : c' = c ∘ ExtSimplex.map f) (eε : ε' = ε ∘ ExtSimplex.map f)
  (hT' : ∀ s z, z ∈ Γ'.others s → Γ'.restSlope 0 s z = 0) (hc' : ExtSimplex.IsSmooth c')
  (hε' : ExtSimplex.IsSmooth ε') (hend' : ∀ s, Γ'.IsMeetEnd s (c' s, ε' s))

include eΓ ec eε

/-- The paths in a meet of data over a map of vertices are those over it. -/
theorem zoomPath_heq : HEq (Γ'.zoomPath hj hT' hc' hε' hend')
    ((Γ.zoomPath hj hT hc hε hend).spatial f) := by
  subst eΓ ec eε
  rfl

variable {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {u : ExtSimplex l → Fin (k + (n + 1)) → ℝ} (hu : ∀ s b, 0 < u s b)
  (hus : ExtSimplex.IsSmooth u)
  (hm : ∀ s, ∃ β, ∀ i, IsMatchedForm (scaledMeetRows hj (g i) (fun b ↦ 2 * Real.log (u s b))
    (Γ.planeMatrix s + Γ.tiltMatrix s)) β (Γ.hessianMatrix s))
  {u' : ExtSimplex m → Fin (k + (n + 1)) → ℝ} (eu : u' = u ∘ ExtSimplex.map f)
  (hu' : ∀ s b, 0 < u' s b) (hus' : ExtSimplex.IsSmooth u')
  (hm' : ∀ s, ∃ β, ∀ i, IsMatchedForm (scaledMeetRows hj (g i) (fun b ↦ 2 * Real.log (u' s b))
    (Γ'.planeMatrix s + Γ'.tiltMatrix s)) β (Γ'.hessianMatrix s))

include eu in
/-- The jets of the ends of data over a map of vertices are those over it. -/
theorem endFamily_congr : Γ'.endFamily (hj := hj) (g := g) hT' hc' hε' hend' hu' hus' hm' =
    (Γ.endFamily hT hc hε hend hu hus hm).spatial f := by
  subst eΓ ec eε eu
  rfl

end SaddleGraph

namespace SlotSaddles

variable {k n j : ℕ} {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {a : Finset ℕ}
  {h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) (filtrationCondition k n j)}
  {hle : ∀ {U e v}, (filtrationCondition k n j).Good U e v →
    (middleMeet k n g j a).Good U e v}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J}
  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle j t} (S : SlotSaddles q) (hj : j ≤ n)
  (hone : ∃ i : a, g i = 1)

/-- **The saddle graphs with chosen ends and scales.** -/
abbrev scaledEnds :
    SlotSaddles (((S.withEnds hj).weightMargins hj hone).proj ≫ (S.endMargins hj).proj ≫ q) :=
  (S.withEnds hj).comap ((S.withEnds hj).weightMargins hj hone).proj

variable (hT : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (y : Y.obj L) s z, z ∈ (S.graph y).others s →
  (S.graph y).restSlope 0 s z = 0)

/-- **The paths of straightening them in the meet.** -/
def zoomPaths : SlotPaths (S.scaledEnds hj hone) where
  path _ y := ((S.scaledEnds hj hone).graph y).zoomPath hj (hT y.1.1.1.1)
    (isSmooth_endFactor y.1.1) (isSmooth_endScale y.1.1) (isMeetEnd_endFactor y.1.1)
  path_map L L' f y := SaddleGraph.zoomPath_heq (l := L.unop.len) (m := L'.unop.len) _ hj
    (c := endFactor y.1.1) (ε := endScale y.1.1) (hT y.1.1.1.1) (isSmooth_endFactor y.1.1)
    (isSmooth_endScale y.1.1) (isMeetEnd_endFactor y.1.1) f.unop.toOrderHom
    ((S.scaledEnds hj hone).graph_map f y) (c' := endFactor _) (ε' := endScale _) rfl rfl
    _ _ _ _

variable {L L' : SimplexCategoryᵒᵖ} (y : ((S.withEnds hj).weightMargins hj hone).marked.obj L)

/-- **The jets at which the paths end.** -/
def zoomJets : JetFamily hj (fun i : a ↦ g i) L.unop.len :=
  ((S.scaledEnds hj hone).graph y).endFamily (hT y.1.1.1.1) (isSmooth_endFactor y.1.1)
    (isSmooth_endScale y.1.1) (isMeetEnd_endFactor y.1.1) (slotScale_pos y) y.2.1
    fun s ↦ ⟨_, isMatchedForm_slotScale y s⟩

/-- They pull back. -/
theorem zoomJets_map (f : L ⟶ L') :
    S.zoomJets hj hone hT (((S.withEnds hj).weightMargins hj hone).marked.map f y) =
      (S.zoomJets hj hone hT y).spatial f.unop.toOrderHom :=
  SaddleGraph.endFamily_congr _ hj (c := endFactor y.1.1) (ε := endScale y.1.1) (hT y.1.1.1.1)
    (isSmooth_endFactor y.1.1) (isSmooth_endScale y.1.1) (isMeetEnd_endFactor y.1.1)
    f.unop.toOrderHom ((S.scaledEnds hj hone).graph_map f y) (c' := endFactor _)
    (ε' := endScale _) rfl rfl _ _ _ _ (u := slotScale y) (slotScale_pos y) y.2.1
    (fun s ↦ ⟨_, isMatchedForm_slotScale y s⟩) (u' := slotScale _) rfl _ _ _

/-- The rows of the centres read in the shrunk coordinates are matched with the jets. -/
theorem isMatchedForm_zoomJets (s : ExtSimplex L.unop.len) (i : a) :
    IsMatchedForm (jetRows hj (g i) ((S.zoomJets hj hone hT y).data s).1.1)
      ((S.withEnds hj).slotRows hj y.1.1 s *
        ((S.scaledEnds hj hone).graph y).zoomMatrix s (endScale y.1.1 s))
      (formMatrixOf ((S.zoomJets hj hone hT y).data s).1.2.2) :=
  ((S.scaledEnds hj hone).graph y).isMatchedForm_endJet (hT y.1.1.1.1)
    (isMeetEnd_endFactor y.1.1) (slotScale_pos y s) (isMatchedForm_slotScale y s i)

/-- Their data, continuous in the parameters. -/
def zoomJetData : C(ExtSimplex L.unop.len, matchedData hj fun i : a ↦ g i) :=
  ⟨(S.zoomJets hj hone hT y).data,
    (ExtSimplex.IsSmooth.continuous (S.zoomJets hj hone hT y).smooth).subtype_mk _⟩

/-- **How the marks move** along the paths. -/
def meetMove (ξ : Progress L.unop.len) : C(ExtSimplex L.unop.len × Mark k n, Mark k n) :=
  haveI : Nonempty a := ⟨hone.choose⟩
  ((S.scaledEnds hj hone).graph y).zoomAct
    ((S.withEnds hj).continuous_slotRows hj hone y.1.1) (isSmooth_endScale y.1.1)
    (fun s ↦ (isMeetEnd_endFactor y.1.1 s).pos)
    (S.zoomJetData hj hone hT y) (S.isMatchedForm_zoomJets hj hone hT y) ξ

/-- **The moves pull back.** -/
theorem meetMove_map (f : L ⟶ L') (ξ : Progress L.unop.len) (s : ExtSimplex L'.unop.len)
    (x : Mark k n) :
    S.meetMove hj hone hT (((S.withEnds hj).weightMargins hj hone).marked.map f y)
        (ξ.spatial f.unop.toOrderHom) (s, x) =
      S.meetMove hj hone hT y ξ (ExtSimplex.map f.unop.toOrderHom s, x) := by
  have : Nonempty a := ⟨hone.choose⟩
  refine SaddleGraph.zoomAct_spatial ((S.scaledEnds hj hone).graph y)
    ((S.withEnds hj).continuous_slotRows hj hone y.1.1) (isSmooth_endScale y.1.1)
    (fun s ↦ (isMeetEnd_endFactor y.1.1 s).pos) (S.zoomJetData hj hone hT y)
    (S.isMatchedForm_zoomJets hj hone hT y) f.unop.toOrderHom
    ((S.scaledEnds hj hone).graph_map f y)
    (β' := (S.withEnds hj).slotRows hj ((S.endMargins hj).marked.map f y.1.1))
    ((S.withEnds hj).slotRows_map hj f y.1.1)
    (ε' := endScale ((S.endMargins hj).marked.map f y.1.1)) rfl
    (q' := S.zoomJetData hj hone hT (((S.withEnds hj).weightMargins hj hone).marked.map f y))
    (fun s' ↦ Subtype.ext ?_)
    ((S.withEnds hj).continuous_slotRows hj hone _) (isSmooth_endScale _)
    (fun s ↦ (isMeetEnd_endFactor _ s).pos)
    (S.isMatchedForm_zoomJets hj hone hT _) ξ s x
  exact congrArg (fun z ↦ z.jet s') (S.zoomJets_map hj hone hT y f)

/-- They start where they are. -/
theorem meetMove_upTo_zero (s : ExtSimplex L.unop.len) (x : Mark k n) :
    S.meetMove hj hone hT y (Progress.upTo L.unop.len 0) (s, x) = x :=
  haveI : Nonempty a := ⟨hone.choose⟩
  SaddleGraph.zoomAct_upTo_zero _ _ _ _ _ _ s x

/-- **They end at the marks of the jets.** -/
theorem meetMove_upTo_five (s : ExtSimplex L.unop.len) (x : Mark k n) :
    S.meetMove hj hone hT y (Progress.upTo L.unop.len 5) (s, x) =
      (S.zoomJets hj hone hT y).mark hone s := by
  have : Nonempty a := ⟨hone.choose⟩
  refine (SaddleGraph.zoomAct_upTo_five ((S.scaledEnds hj hone).graph y)
    ((S.withEnds hj).continuous_slotRows hj hone y.1.1) (isSmooth_endScale y.1.1)
    (fun s ↦ (isMeetEnd_endFactor y.1.1 s).pos) (S.zoomJetData hj hone hT y)
    (S.isMatchedForm_zoomJets hj hone hT y) s x).trans ?_
  have e := SaddleGraph.saddle_endFamily ((S.scaledEnds hj hone).graph y) (hT y.1.1.1.1)
    (isSmooth_endFactor y.1.1) (isSmooth_endScale y.1.1) (isMeetEnd_endFactor y.1.1)
    (slotScale_pos y) y.2.1 (fun s ↦ ⟨_, isMatchedForm_slotScale y s⟩) hone
  exact congrArg (jetMark hj (fun i : a ↦ g i) ((S.zoomJetData hj hone hT y) s))
    (congrArg (fun G ↦ SaddleGraph.coordMatrix G s) e).symm

/-- **A mark matched at the centre of a family stays matched.** -/
theorem exists_isMeetMark_meetMove (s : ExtSimplex L.unop.len) (ξ : Progress L.unop.len) :
    let Γ' := ((S.scaledEnds hj hone).graph y).staged ((S.zoomPaths hj hone hT).path y) ξ
    ∃ β, IsMeetMark hj (fun i : a ↦ g i) β (Γ'.hessianMatrix s)
      (Γ'.planeMatrix s + Γ'.tiltMatrix s)
      (S.meetMove hj hone hT y ξ
        (s, centreMark (q := (S.endMargins hj).proj ≫ q) hj y.1.1 s)) := by
  intro Γ'
  have : Nonempty a := ⟨hone.choose⟩
  refine SaddleGraph.exists_isMeetMark_zoomAct ((S.scaledEnds hj hone).graph y)
    ((S.withEnds hj).continuous_slotRows hj hone y.1.1) (isSmooth_endScale y.1.1)
    (fun s ↦ (isMeetEnd_endFactor y.1.1 s).pos) (S.zoomJetData hj hone hT y)
    (S.isMatchedForm_zoomJets hj hone hT y) (hT y.1.1.1.1)
    (isSmooth_endFactor y.1.1) (isMeetEnd_endFactor y.1.1) (fun s' ↦ ?_)
    (fun s' ↦ (SaddleGraph.formMatrixOf_endJet _ s').symm)
    ((S.withEnds hj).isMeetMark_centreRows hj hone y.1.1 s) ξ
  show _ = (jetTangent _).toLinearMap.toMatrix'
  rw [show (S.zoomJetData hj hone hT y s').1 = ((S.scaledEnds hj hone).graph y).endJet
      (endFactor y.1.1) (endScale y.1.1) (slotScale y) s' from rfl,
    SaddleGraph.jetTangent_endJet _ (isMeetEnd_endFactor y.1.1 s').pos (slotScale_pos y s'),
    SaddleGraph.planeMatrix, SaddleGraph.tiltMatrix, ← map_smul, ← map_add]
  rfl

section Stages

variable (u : (pathRates (S.zoomPaths hj hone hT) hj).obj L) (ξ : Progress L.unop.len)

/-- **The marks at the centres of a stage are matched in the meet.** -/
theorem exists_isMeetMark_zoomStage
    (p : ((ratesGraph u).staged ((S.zoomPaths hj hone hT).path (ratesBase u)) ξ).toGraph.Points
      (stageTimes u ξ))
    (hp : (fun i ↦ p.1.1 (Sum.inr i)) =
      ((ratesGraph u).staged ((S.zoomPaths hj hone hT).path (ratesBase u)) ξ).centre p.1.2) :
    let Γ' := (ratesGraph u).staged ((S.zoomPaths hj hone hT).path (ratesBase u)) ξ
    ∃ β, IsMeetMark hj (fun i : a ↦ g i) β (Γ'.hessianMatrix p.1.2)
      (Γ'.planeMatrix p.1.2 + Γ'.tiltMatrix p.1.2)
      (SaddleGraph.stagedLabel ((S.zoomPaths hj hone hT).path (ratesBase u)) ξ
        ((S.scaledEnds hj hone).isLift (ratesBase u)) (norm_contract_slotStage u ξ)
        (S.meetMove hj hone hT (ratesBase u) ξ) p).1.1.2 := by
  intro Γ'
  have e0 : (ratesGraph u).stagedCoord ((S.zoomPaths hj hone hT).path (ratesBase u)) ξ p = 0 := by
    rw [SaddleGraph.stagedCoord, hp]
    exact SaddleGraph.coord_centre _
  have hlab : (SaddleGraph.stagedLabel ((S.zoomPaths hj hone hT).path (ratesBase u)) ξ
      ((S.scaledEnds hj hone).isLift (ratesBase u)) (norm_contract_slotStage u ξ)
      (S.meetMove hj hone hT (ratesBase u) ξ) p).1.1.2 =
      S.meetMove hj hone hT (ratesBase u) ξ
        (p.1.2, centreMark (q := (S.endMargins hj).proj ≫ q) hj (ratesBase u).1.1 p.1.2) := by
    refine (SaddleGraph.mark_stagedLabel _ _ _ _ _ p).trans (congrArg _ (Prod.ext rfl ?_))
    refine congrArg (fun x : PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n)) ↦ x.1.1.2)
      ((ratesFamily u).label_congr (Prod.ext ?_ rfl))
    show euclidVectorL _ ((ratesGraph u).point ((1 - ξ.step 1 p.1.2) •
        (ratesGraph u).stagedCoord ((S.zoomPaths hj hone hT).path (ratesBase u)) ξ p) p.1.2) =
      euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ),
        morseCentre h₀ hle j (q.app L (ratesBase u).1.1.1.1).1 p.1.2)
    rw [e0, smul_zero, SaddleGraph.point_zero,
      ← congrFun (S.centre_eq (ratesBase u).1.1.1.1) p.1.2]
    ext (i | i)
    · exact i.elim0
    · rfl
  rw [hlab]
  exact S.exists_isMeetMark_meetMove hj hone hT (ratesBase u) p.1.2 ξ

/-- **The moves keep the stages in the slot.** -/
def meetMoves : SlotMoves (S.zoomPaths hj hone hT) hj where
  act _ u ξ := S.meetMove hj hone hT (ratesBase u) ξ
  act_map _ _ f u ξ s x :=
    S.meetMove_map hj hone hT (ratesBase u) f ξ s x
  act_upTo_zero _ u := S.meetMove_upTo_zero hj hone hT (ratesBase u)
  mem L u ξ := SaddleGraph.labelled_mem_morseChartSub_meet (hj := hj) hone (K := J) (L := L) _ _ _
    (SaddleGraph.toSubmodule_stagedLabel _ ξ _ _ _) ((isThin_slotStage u ξ).isCentredFamily hj)
    (S.exists_isMeetMark_zoomStage hj hone hT u ξ)
  isPoint L u ξ s :=
    ⟨(IsCentredFamily.isPoint_iff ((isThin_slotStage u ξ).isCentredFamily hj) _ s).2 rfl,
      SaddleGraph.isBadAt_centre_of_isMeetMark (hj := hj) hone (K := J) (L := L) _ _ _
        (SaddleGraph.toSubmodule_stagedLabel _ ξ _ _ _)
        ((isThin_slotStage u ξ).isCentredFamily hj)
        (S.exists_isMeetMark_zoomStage hj hone hT u ξ) s⟩

end Stages

end SlotSaddles

end TangleGeneral.Higher

end
