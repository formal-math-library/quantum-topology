import Canon.TangleGeneral.Higher.Proofs.Meets.TopSlotEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.TopStart
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.TiltedFrames

/-!
# The data of the last stage in a meet at the top index

When the frames of the turns at the centres are paths of frames at the centres of saddle graphs
over the tangent planes, the paths of frames from the frames of the graphs, with the marks at the
centres, are data of the top index of the meet.  The last stage of straightening only depends on
these.

## Main definitions

* `TangleGeneral.Higher.smoothPartLift`: natural families read smoothly map to the smooth part.
* `TangleGeneral.Higher.topEndData`: **the data of the last stage.**

## Main results

* `TangleGeneral.Higher.path_label_topFamily`: the paths of the labels at the centres.
* `TangleGeneral.Higher.SaddleGraph.path_stagedLabel_flat`: their paths at the end.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart baseMap)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary smoothPart)

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- Frames and fitting marks as data of the top index. -/
def topDataLift {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    {Z : Type}
    [TopologicalSpace Z] (F : C(Z, CapFrames k (n + 1))) (M : C(Z, Mark k (n + 1)))
    (h : ∀ z, IsTopMark g (M z) ((F z).1 0)) : C(Z, TopData g) :=
  ⟨fun z ↦ ⟨(F z, M z), h z⟩, (F.continuous.prodMk M.continuous).subtype_mk _⟩

/-- Their starts are those of the frames. -/
theorem topStart_topDataLift {ι : Type*}
    {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {Z : Type}
    [TopologicalSpace Z] (F : C(Z, CapFrames k (n + 1))) (M : C(Z, Mark k (n + 1)))
    (h : ∀ z, IsTopMark g (M z) ((F z).1 0)) (z : Z) :
    topStart g (topDataLift F M h z) = startDir (F z) :=
  rfl

/-- A natural family of families which `q` reads smoothly lands in them. -/
def smoothPartLift {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : C(X, E)) {Y : SSet.{0}}
    (F : ∀ {L : SimplexCategoryᵒᵖ}, Y.obj L → C(ExtSimplex L.unop.len, X))
    (hF : ∀ {L : SimplexCategoryᵒᵖ} (u : Y.obj L), ExtSimplex.IsSmooth fun s ↦ q (F u s))
    (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (u : Y.obj L) s,
      F (Y.map f u) s = F u (ExtSimplex.map f.unop.toOrderHom s)) :
    Y ⟶ (smoothPart q : SSet.{0}) where
  app _ := ↾fun u ↦ ⟨F u, hF u⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun u ↦
    Subtype.ext (ContinuousMap.ext fun s ↦ hnat f u s)

/-- **The path of a label at the end of straightening without tilt**: that of the frames at the
centres, pushed by the shear of the end, when at the centres the paths are the planes of these. -/
theorem SaddleGraph.path_stagedLabel_flat {n j l : ℕ} {V X : Type} [TopologicalSpace V]
    [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
    {ρ : ExtSimplex l → ℝ} {near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
    {Γ : SaddleGraph k n j l} (P : Γ.StraightPath) (h : Γ.IsLift σ.toPBordSimplex ρ near)
    {I : ∀ i, IntSimplex (K i) l}
    (hs : ∀ s w, ((Γ.staged P (Progress.upTo l 5)).point w s, s) ∈ boxFamily I →
      ‖(1 - (Progress.upTo l 5).step 1 s) • w‖ < ρ s)
    (act : C(ExtSimplex l × V, V)) (hflat : ∀ s, Γ.restSlope 0 s = 0)
    {x : C(ExtSimplex l, CapFrames k n)} (hx : Γ.IsCentreFrames x)
    (hc : ∀ s hm τ, (σ.label ⟨(euclidVectorL _ (Γ.centre s), s), hm⟩).1.2 τ =
      (CapFrames.plane (x s)).1 τ)
    (p : (Γ.staged P (Progress.upTo l 5)).toGraph.Points I) (τ : unitInterval) :
    ∃ hh, (stagedLabel P (Progress.upTo l 5) h hs act p).1.2 τ =
      pushPlane (1 + (1 - (τ : ℝ)) • (euclidVectorL (k + (n + 1))).comp
          (((Γ.staged P (Progress.upTo l 5)).restSlope
              ((Γ.staged P (Progress.upTo l 5)).coord (fun i ↦ p.1.1 (Sum.inr i)) p.1.2)
              p.1.2).comp
            ((leftInverse (Γ.frame p.1.2)).comp (boxCoords (k + (n + 1))))))
        ((CapFrames.plane (Γ.endFrames hx p.1.2)).1 τ) hh := by
  let ξ := Progress.upTo l 5
  have h1 : (1 - ξ.step 1 p.1.2) • Γ.stagedCoord P ξ p = 0 := by simp [ξ, Progress.upTo]
  have hstep : Γ.stagePush P ξ (Γ.stagedCoord P ξ p) p.1.2 τ =
      1 + (1 - (τ : ℝ)) • (euclidVectorL (k + (n + 1))).comp
        (((Γ.staged P ξ).restSlope
            ((Γ.staged P ξ).coord (fun i ↦ p.1.1 (Sum.inr i)) p.1.2) p.1.2).comp
          ((leftInverse (Γ.frame p.1.2)).comp (boxCoords (k + (n + 1))))) := by
    show 1 + (1 - (τ : ℝ)) • Γ.stageShear P ξ (Γ.stagedCoord P ξ p) p.1.2 = _
    rw [stageShear, h1, hflat, sub_zero]
    rfl
  refine ⟨fun v _ hv ↦ Γ.stagePush_injective P ξ (Γ.stagedCoord P ξ p) p.1.2 τ v
    ((DFunLike.congr_fun hstep v).trans hv), ?_⟩
  refine (path_stagedLabel P ξ h hs act p τ).trans ?_
  have hlab : (σ.label (contractedPoint P ξ h hs p)).1.2 τ =
      (CapFrames.plane (Γ.endFrames hx p.1.2)).1 τ := by
    have e : euclidShift (Γ.centreTilt p.1.2) = 0 := by simp [euclidShift, centreTilt, hflat]
    rw [Γ.plane_endFrames hx, pushPlane_of_fixed _ _ fun v _ ↦ by simp [e]]
    refine Eq.trans ?_ (hc p.1.2 (euclidVectorL_mem_fibre (IsLift.centre_mem Γ h p.1.2)) τ)
    refine congrArg (fun z : PathSpace (markProj π V) ↦ z.1.2 τ)
      (σ.label_congr (Prod.ext ?_ rfl))
    show euclidVectorL _ (Γ.point ((1 - ξ.step 1 p.1.2) • Γ.stagedCoord P ξ p) p.1.2) = _
    rw [h1, point_zero]
  simp only [hlab, hstep, ξ]

variable {g : ℕ → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {a : Finset ℕ}
  {h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 2)) (filtrationCondition k (n + 1) (n + 2))}
  {hle : ∀ {U e v}, (filtrationCondition k (n + 1) (n + 2)).Good U e v →
    (middleMeet k (n + 1) g (n + 2) a).Good U e v}
  {J : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 2)) (k + (n + 2))) J}
  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle (n + 2) t} (S : SlotSaddles q)
  (hflat : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (y : Y.obj L) s, (S.graph y).restSlope 0 s = 0)
  (hx : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (y : Y.obj L), (S.graph y).IsCentreFrames
    (CapTurn.frames.comp (slotTurn h₀ hle t (q.app L y))))

include hx in
/-- The frames at the end pull back. -/
theorem endFrames_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (y : Y.obj L) (y' : Y.obj L')
    (hy : y' = Y.map f y) (s : ExtSimplex L'.unop.len) :
    (S.graph y').endFrames (hx y') s =
      (S.graph y).endFrames (hx y) (ExtSimplex.map f.unop.toOrderHom s) := by
  subst hy
  have hz : ∀ r, slotTurn h₀ hle t (q.app L' (Y.map f y)) r =
      slotTurn h₀ hle t (q.app L y) (ExtSimplex.map f.unop.toOrderHom r) := fun r ↦ by
    rw [NatTrans.naturality_apply q f y]
    exact slotTurn_map h₀ hle t f (q.app L y) r
  have key : ∀ (Γ : SaddleGraph k (n + 1) (n + 2) L'.unop.len)
      (x : C(ExtSimplex L'.unop.len, CapFrames k (n + 1)))
      (hΓ : Γ.IsCentreFrames x), Γ = (S.graph y).spatial f.unop.toOrderHom →
      (∀ r, x r = CapTurn.frames (slotTurn h₀ hle t (q.app L y)
        (ExtSimplex.map f.unop.toOrderHom r))) →
      Γ.endFrames hΓ s = (S.graph y).endFrames (hx y) (ExtSimplex.map f.unop.toOrderHom s) := by
    rintro _ x hΓ rfl e
    exact (S.graph y).endFrames_spatial (hx y) _ hΓ e s
  exact key _ _ _ (S.graph_map f y) fun r ↦ congrArg CapTurn.frames (hz r)

include hflat in
/-- The frames at the end with the marks at the centres fit over every simplex. -/
theorem isTopMark_centreFrames {L : SimplexCategoryᵒᵖ} (y : Y.obj L)
    (s : ExtSimplex L.unop.len) :
    IsTopMark (fun i : a ↦ g i) (slotMark h₀ hle le_rfl t (q.app L y) s)
      (((S.graph y).endFrames (hx y) s).1 0) := by
  rw [SaddleGraph.endFrames_zero]
  have h := SaddleGraph.isTopMark_slotMark t (q.app L y) (S.graph y) (S.isLift y) (S.centre_eq y) s
  rwa [hflat, add_zero] at h

/-- The data at the end over a simplex, as a family of data of the top index. -/
def topEndFamily {L : SimplexCategoryᵒᵖ} (y : Y.obj L) :
    C(ExtSimplex L.unop.len, TopData fun i : a ↦ g i) :=
  topDataLift ((S.graph y).endFrames (hx y)) (slotMark h₀ hle le_rfl t (q.app L y))
    (isTopMark_centreFrames S hflat hx y)

/-- They pull back. -/
theorem topEndFamily_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (y : Y.obj L)
    (s : ExtSimplex L'.unop.len) :
    topEndFamily S hflat hx (Y.map f y) s =
      topEndFamily S hflat hx y (ExtSimplex.map f.unop.toOrderHom s) := by
  refine Subtype.ext (Prod.ext (endFrames_map S hx f y _ rfl s) ?_)
  show slotMark h₀ hle le_rfl t (q.app L' (Y.map f y)) s = _
  rw [NatTrans.naturality_apply q f y, slotMark_map]
  rfl

/-- **The data of the last stage.** -/
def topEndData : topSlotRates S ⟶ (topDataSet (fun i : a ↦ g i) : SSet.{0}) :=
  topForget S (Nat.lt_succ_self (n + 1)) le_rfl ≫
    smoothPartLift (topStart fun i : a ↦ g i) (fun {_} y ↦ topEndFamily S hflat hx y)
      (fun {_} y ↦ TangleGeneral.Generation.isSmooth_congr
        ((S.graph y).isSmooth_startDir_endFrames (hx y))
        fun s ↦ (topStart_topDataLift _ _ _ s).symm)
      (fun f y s ↦ topEndFamily_map S hflat hx f y s)

/-- At the centres the paths of the labels are the planes of the turns. -/
theorem path_label_topFamily {L : SimplexCategoryᵒᵖ} (u : (topSlotRates S).obj L)
    (s : ExtSimplex L.unop.len)
    (hm : euclidVectorL _ ((S.graph (topBase u)).centre s) ∈ fibre (topFamily u).M s)
    (τ : unitInterval) :
    ((topFamily u).label ⟨(euclidVectorL _ ((S.graph (topBase u)).centre s), s), hm⟩).1.2 τ =
      (CapFrames.plane (CapTurn.frames (slotTurn h₀ hle t (q.app L (topBase u)) s))).1 τ := by
  have e := congrArg (euclidVectorL (k + (n + 2))) (congrFun (S.centre_eq (topBase u)) s)
  have hm' : euclidVectorL _ (morseCentre h₀ hle (n + 2) (q.app L (topBase u)).1 s) ∈
      fibre (morseStepFamily h₀ hle (n + 2) (q.app L (topBase u)).1).M s := e ▸ hm
  refine Eq.trans ?_ (path_label_slotTurn h₀ hle t (q.app L (topBase u)) s hm' τ)
  exact congrArg (fun z : PathSpace (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1))) ↦ z.1.2 τ)
    ((topFamily u).label_congr (q := ⟨_, hm⟩) (q' := ⟨(_, s), hm'⟩) (Prod.ext e rfl))

end TangleGeneral.Higher

end
