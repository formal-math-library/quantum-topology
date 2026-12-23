import Canon.TangleGeneral.Higher.Proofs.Cap.SlotMarks
import Canon.TangleGeneral.Higher.Proofs.Cap.Squeeze
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.CentreFrame
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Frame
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Homotopy
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.SizeMargins
import Canon.TangleGeneral.Higher.Proofs.Cap.Window.Margins
import Canon.TangleGeneral.Higher.Proofs.Slots.SlotHomotopy
import Canon.TangleGeneral.Smoothing.Proofs.JoinedMargins

/-!
# The small bowls of a slot, ready to be straightened

Choosing fractions, squeezing by them, choosing frames along the turns at the centres and choosing
sizes turns the new families of a slot of caps, by weak equivalences, into natural small bowls of
the slot with the data of a straightening.

## Main definitions

* `TangleGeneral.Higher.slotSqueeze t`: the squeezed families of a slot.
* `TangleGeneral.Higher.slotBowls t`: the natural small bowls.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_bowlsToSlot`: they model the slot.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous (markedTangles forgetMarks)
open TangleGeneral.Generation (OffBoundary newPart slotPart slotAt)
open TangleGeneral.Labels (baseMap)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}

section Frames

/- Frames, sizes and bowls over natural families of small bowls.  The families are variables: over
them the paths of frames do not unfold, which keeps the checks of the terms small. -/

variable {X : SSet.{0}}
  {σ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄,
    X.obj L → TangSimplex 0 k (n + 1) (fun i ↦ (K.unop i).len) L.unop.len}
  {c : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ}
  (F : X ⟶ (smoothFrameSet k n : SSet.{0}))
  (hsmall : ∀ ⦃L⦄ (x : X.obj L), IsSmallBowl (d := k + n) (σ x).toPBordSimplex (c x))
  (hplane : ∀ ⦃L⦄ (x : X.obj L) s,
    CapFrames.plane ((show C(ExtSimplex L.unop.len, CapFrames k n) from (F.app L x).1) s) =
      capTurnAt (σ x)
        (horizontalPointOf (σ x) (c x s) s ((hsmall x).toIsBowlFamily.mem_and_horizontal s)))
  (hσ : ∀ ⦃L L'⦄ (f : L ⟶ L') (x : X.obj L), σ (X.map f x) = (σ x).spatial f.unop.toOrderHom)
  (hc : ∀ ⦃L L'⦄ (f : L ⟶ L') (x : X.obj L),
    c (X.map f x) = fun s ↦ c x (ExtSimplex.map f.unop.toOrderHom s))

include hplane in
/-- Small bowls with frames along their turns are framed. -/
theorem isFramedBowl_app {L : SimplexCategoryᵒᵖ} (x : X.obj L) :
    IsFramedBowl (d := k + n) (σ x).toPBordSimplex (c x) fun s ↦ frameTurn (F.app L x).1 (s, 0) :=
  (hsmall x).isFramedBowl_frameTurn (F.app L x) (hplane x)

/-- The frames of faces. -/
theorem frameTurn_app_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : X.obj L)
    (s : ExtSimplex L'.unop.len) (τ : unitInterval) :
    frameTurn (F.app L' (X.map f x)).1 (s, τ) =
      frameTurn (F.app L x).1 (ExtSimplex.map f.unop.toOrderHom s, τ) := by
  rw [NatTrans.naturality_apply F f x]
  rfl

/-- The sizes over small bowls with frames. -/
def frameSizes : SmoothMargins X ℝ :=
  sizeMargins (d := k + n) (σ := fun _ x ↦ (σ x).toPBordSimplex) (c := fun _ x ↦ c x)
    (e := fun L x s ↦ frameTurn (F.app L x).1 (s, 0))
    (fun _ x ↦ isFramedBowl_app F hsmall hplane x)
    (fun _ _ f x ↦ congrArg TangSimplex.toPBordSimplex (hσ f x)) (fun _ _ f x ↦ hc f x)
    fun _ _ f x ↦ funext fun s ↦ frameTurn_app_map F f x s 0

variable {t : K.unop ⟶ cellIndex (k + n + 1) (k + n + 1)}
  (hside : ∀ ⦃L⦄ (x : X.obj L) i j s,
    ((slotSelection t i j : ℕ) = 0 → ((σ x).I i).b j s < c x s i) ∧
      ((slotSelection t i j : ℕ) = 1 → c x s i < ((σ x).I i).a j s))

/-- **Small bowls with frames and sizes**, ready to be straightened. -/
def frameBowls : StraightFamily t (frameSizes F hsmall hplane hσ hc).marked where
  bowl {L} z :=
    { tangle := σ z.1.1
      centre := c z.1.1
      frames := F.app L z.1.1
      size := z.1.2
      smooth_size := z.2.1
      isFramedBowl := isFramedBowl_app F hsmall hplane z.1.1
      framing_centre := (hsmall z.1.1).toIsBowlFamily.framing_centre (hplane z.1.1)
      side := hside z.1.1
      isBowlSize := z.2.2 }
  isPullback f z :=
    { tangle_eq := hσ f z.1.1
      centre_eq := fun s ↦ congrFun (hc f z.1.1) s
      frames_eq := frameTurn_app_map F f z.1.1
      size_eq := fun _ ↦ rfl }

/-- Their frames are the given ones. -/
theorem framesMap_frameBowls :
    (frameBowls F hsmall hplane hσ hc hside).framesMap =
      (frameSizes F hsmall hplane hσ hc).proj ≫ F :=
  rfl

end Frames

variable (t : OffBoundary (cellIndex (k + (n + 1)) (k + (n + 1))) K)

/-- The new families of a slot of caps. -/
abbrev capSlot : SSet.{0} :=
  (slotPart (isCentredStep_oneMinimumSub (k := k) (n := n) (baseMap 0 k (n + 1))).mem_of_simplicial
    (isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).slotMap t : SSet.{0})

/-- A new family of a slot among all new families. -/
abbrev capSlotι : capSlot t ⟶
    (newPart (isCentredStep_oneMinimumSub (k := k) (n := n)
      (baseMap 0 k (n + 1))).mem_of_simplicial K : SSet.{0}) :=
  (slotPart (isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).mem_of_simplicial
    (isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).slotMap t).ι

/-- The fractions giving small bowls, on a slot. -/
def slotWindows : SmoothMargins (capSlot t) ℝ :=
  (windowMargins (baseMap 0 k (n + 1)) K).comap (capSlotι t)

/-- The chosen fractions as those of all new families. -/
def slotWindowsι : (slotWindows t).marked ⟶ (windowMargins (baseMap 0 k (n + 1)) K).marked :=
  SmoothMargins.markedMap (slotWindows t) (windowMargins (baseMap 0 k (n + 1)) K) (capSlotι t)
    fun _ _ _ _ h ↦ h

/-- Squeezed families stay in their slot. -/
theorem squeezedNew_mem_slot {L : SimplexCategoryᵒᵖ} (u : (capSlot t).obj L)
    (R : ExtSimplex L.unop.len → ℝ) (hR : ExtSimplex.IsSmooth R)
    (hR' : ∀ s, R s ∈ Set.Ioc (0 : ℝ) 1) :
    squeezedNew u.1 R hR hR' ∈ (slotPart (isCentredStep_oneMinimumSub (k := k) (n := n)
      (baseMap 0 k (n + 1))).mem_of_simplicial
        (isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).slotMap t).obj L :=
  (slot_squeezedNew u.1 R hR hR').trans u.2

/-- **The squeeze of a slot.** -/
def slotSqueeze : (slotWindows t).marked ⟶ capSlot t :=
  SSet.Subcomplex.lift (slotWindowsι t ≫ squeezeMap (baseMap 0 k (n + 1)) K) (by
    rintro L _ ⟨z, rfl⟩
    exact squeezedNew_mem_slot t z.1.1 z.1.2 z.2.1 (windowMargins_mem ((slotWindowsι t).app L z)))

/-- **The squeeze of a slot is homotopic to forgetting the fractions.** -/
theorem mk_slotSqueeze :
    HomotopyClass.mk (slotWindows t).proj = HomotopyClass.mk (slotSqueeze t) :=
  mk_eq_of_vertexValues
    (fun L c z ↦ ⟨squeezeStep c ((slotWindowsι t).app L z),
      squeezedNew_mem_slot t z.1.1 _ _ _⟩)
    (fun {L _} f c z ↦ Subtype.ext (map_squeezeStep f c ((slotWindowsι t).app L z)))
    (fun L z ↦ Subtype.ext (squeezeStep_zero ((slotWindowsι t).app L z)))
    (fun L z ↦ Subtype.ext (squeezeStep_one ((slotWindowsι t).app L z)))

/-- The squeeze of a slot is a weak equivalence. -/
theorem isWeakEquivalence_slotSqueeze : Canon.IsWeakEquivalence (slotSqueeze t) := by
  rw [HigherCat.Bridge.isWeakEquivalence_iff]
  intro W _
  rw [← HomotopyClass.precomp_eq_of_mk_eq (mk_slotSqueeze t)]
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1 (slotWindows t).isWeakEquivalence_proj W

/-- The turns of the squeezed families. -/
def slotTurns : (slotWindows t).marked ⟶ capTurnSet k n :=
  slotSqueeze t ≫ capSlotι t ≫
    (isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).reading (capTurnValue k n) K

variable {L L' : SimplexCategoryᵒᵖ}

/-- The framed tangles of a family of a slot. -/
abbrev slotTangle (u : (capSlot t).obj L) :
    TangSimplex 0 k (n + 1) (fun i ↦ (K.unop i).len) L.unop.len :=
  framedOf k n u.1.1

/-- Its centres. -/
abbrev slotCentre (u : (capSlot t).obj L) : ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ :=
  capCentre (π := baseMap 0 k (n + 1)) (J := K) u.1

/-- The squeezed family of a family with fractions. -/
abbrev squeezedAt (z : (slotWindows t).marked.obj L) : (capSlot t).obj L :=
  (slotSqueeze t).app L z

/-- It is a small bowl. -/
theorem isSmallBowl_squeezedAt (z : (slotWindows t).marked.obj L) :
    IsSmallBowl (d := k + n) (slotTangle t (squeezedAt t z)).toPBordSimplex
      (slotCentre t (squeezedAt t z)) :=
  isSmallBowl_squeezeMap (π := baseMap 0 k (n + 1)) (J := K) ((slotWindowsι t).app L z)

/-- The starts of the turns move smoothly. -/
theorem isSmooth_slotTurns (L : SimplexCategoryᵒᵖ) (z : (slotWindows t).marked.obj L) :
    ExtSimplex.IsSmooth fun s ↦ ((turnsOf (slotTurns t) z s).1 0).1 :=
  (isSmallBowl_squeezedAt t z).toIsBowlFamily.isSmooth_capTurnAt_centre

/-- The squeezed families with chosen maps near their frames. -/
abbrev slotFramed : SSet.{0} :=
  (frameMargins (slotTurns t)).marked

/-- The frames along the turns of the squeezed families. -/
def slotFrames : slotFramed t ⟶ (smoothFrameSet k n : SSet.{0}) :=
  chosenFrames (slotTurns t) (isSmooth_slotTurns t)

/-- The frames have the turns at the centres. -/
theorem plane_slotFrames (z : (slotFramed t).obj L)
    (s : ExtSimplex L.unop.len) :
    CapFrames.plane ((show C(ExtSimplex L.unop.len, CapFrames k n) from
      ((slotFrames t).app L z).1) s) =
      capTurnAt (slotTangle t (squeezedAt t z.1.1))
        (horizontalPointOf (slotTangle t (squeezedAt t z.1.1))
          (slotCentre t (squeezedAt t z.1.1) s) s
          ((isSmallBowl_squeezedAt t z.1.1).toIsBowlFamily.mem_and_horizontal s)) :=
  CapFrames.plane_adjusted (nearFrames (slotTurns t) z s)

/-- The tangles pull back. -/
theorem slotTangle_map (f : L ⟶ L') (u : (capSlot t).obj L) :
    slotTangle t ((capSlot t).map f u) = (slotTangle t u).spatial f.unop.toOrderHom :=
  NatTrans.naturality_apply ((forgetMarks k (n + 1) (Mark k n)).app K) f u.1.1

/-- The squeezed families of faces. -/
theorem squeezedAt_map (f : L ⟶ L') (z : (slotWindows t).marked.obj L) :
    squeezedAt t ((slotWindows t).marked.map f z) = (capSlot t).map f (squeezedAt t z) := by
  rw [squeezedAt, NatTrans.naturality_apply]

/-- The tangles of faces of families with frames. -/
theorem framedTangle_map (f : L ⟶ L') (y : (slotFramed t).obj L) :
    slotTangle t (squeezedAt t ((slotFramed t).map f y).1.1) =
      (slotTangle t (squeezedAt t y.1.1)).spatial f.unop.toOrderHom :=
  (congrArg (slotTangle t) (squeezedAt_map t f y.1.1)).trans (slotTangle_map t f _)

/-- Their centres. -/
theorem framedCentre_map (f : L ⟶ L') (y : (slotFramed t).obj L) :
    slotCentre t (squeezedAt t ((slotFramed t).map f y).1.1) =
      fun s ↦ slotCentre t (squeezedAt t y.1.1) (ExtSimplex.map f.unop.toOrderHom s) :=
  (congrArg (slotCentre t) (squeezedAt_map t f y.1.1)).trans
    (capCentre_map (π := baseMap 0 k (n + 1)) (J := K) (squeezedAt t y.1.1).1 f)

/-- The sizes over the squeezed families with frames. -/
def slotSizes : SmoothMargins (slotFramed t) ℝ :=
  frameSizes (σ := fun _ y ↦ slotTangle t (squeezedAt t y.1.1))
    (c := fun _ y ↦ slotCentre t (squeezedAt t y.1.1)) (slotFrames t)
    (fun _ y ↦ isSmallBowl_squeezedAt t y.1.1) (fun _ y ↦ plane_slotFrames t y)
    (fun _ _ f y ↦ framedTangle_map t f y) fun _ _ f y ↦ framedCentre_map t f y

/-- The sides of the centres are those of the slot. -/
theorem side_slotCentre (u : (capSlot t).obj L) (i : Fin (k + (n + 1)))
    (j : Fin ((K.unop i).len + 1)) (s : ExtSimplex L.unop.len) :
    ((((t.1 i).toOrderHom j : Fin _) : ℕ) = 0 →
        ((slotTangle t u).I i).b j s < slotCentre t u s i) ∧
      ((((t.1 i).toOrderHom j : Fin _) : ℕ) = 1 →
        slotCentre t u s i < ((slotTangle t u).I i).a j s) := by
  let h := isCentredStep_oneMinimumSub (k := k) (n := n) (baseMap 0 k (n + 1))
  let M := horizontalMarking (k := k) (n := n)
    (Labels.pathStart (Continuous.markProj (baseMap 0 k (n + 1)) (Mark k n)))
  have hp := h.isPoint_centre u.1 s
  have hside : (((t.1 i).toOrderHom j : Fin _) : ℕ) =
      ((if ((slotTangle t u).I i).b j s < slotCentre t u s i then (0 : Fin 2)
        else 1 : Fin 2) : ℕ) := by
    rw [← h.slotAt_of_mem_slotPart u hp]
    rfl
  rw [hside]
  split_ifs with hb
  · exact ⟨fun _ ↦ hb, fun e ↦ absurd e (by decide)⟩
  · refine ⟨fun e ↦ absurd e (by decide), fun _ ↦ not_le.1 fun ha ↦ ?_⟩
    exact M.isBetween hp i j ⟨ha, not_lt.1 hb⟩

/-- **The natural small bowls of a slot.** -/
def slotBowls : StraightFamily (k := k) (n := n) t.1 (slotSizes t).marked :=
  frameBowls (slotFrames t) (fun _ y ↦ isSmallBowl_squeezedAt t y.1.1)
    (fun _ y ↦ plane_slotFrames t y) (fun _ _ f y ↦ framedTangle_map t f y)
    (fun _ _ f y ↦ framedCentre_map t f y)
    fun _ y ↦ side_slotCentre t (squeezedAt t y.1.1)

/-- Their frames are the chosen ones. -/
theorem framesMap_slotBowls :
    (slotBowls t).framesMap = (slotSizes t).proj ≫ slotFrames t :=
  framesMap_frameBowls _ _ _ _ _ _

/-- The families of the bowls in the slot. -/
def bowlsToSlot : (slotSizes t).marked ⟶ capSlot t :=
  (slotSizes t).proj ≫ (frameMargins (slotTurns t)).proj ≫ slotSqueeze t

/-- **The bowls model the slot.** -/
theorem isWeakEquivalence_bowlsToSlot : Canon.IsWeakEquivalence (bowlsToSlot t) :=
  (slotSizes t).isWeakEquivalence_proj.comp
    ((frameMargins (slotTurns t)).isWeakEquivalence_proj.comp (isWeakEquivalence_slotSqueeze t))

end TangleGeneral.Higher
