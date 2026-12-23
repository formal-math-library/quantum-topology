import Canon.TangleGeneral.Higher.Proofs.Meets.EndJet
import Canon.TangleGeneral.Higher.Proofs.Meets.EndTilt
import Canon.TangleGeneral.Higher.Proofs.Meets.JetSlot
import Canon.TangleGeneral.Higher.Proofs.Meets.SlotMoves

/-!
# The jets at the ends of straightening a slot of a meet

At the end of straightening a saddle in a meet the paths of frames of the plane with the kept tilt,
scaled by the weights of the factors of the end, start at the frame of the jet of the end.  So with
its factors and form they are a family of jets over paths of frames with smooth starting jets,
naturally in the saddle, and with the factors undone they are the kept paths again.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph.endPaths`: the paths of frames.
* `TangleGeneral.Higher.SaddleGraph.endMeetJets`: **the families of jets at the end.**
* `TangleGeneral.Higher.SlotSaddles.slotJetMap`: **the jets at the ends over a slot.**

## Main results

* `TangleGeneral.Higher.SaddleGraph.undoneFrames_endPaths`: undone they are the kept paths.
* `TangleGeneral.Higher.SaddleGraph.endPaths_spatial`: naturality.
* `TangleGeneral.Higher.SlotSaddles.jetFamilyOf_slotJetMap`, `jetUndone_slotJetMap`: their
  families of jets and their undone paths.
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle
open HigherCat (extSimplexTop)
open TangleGeneral.Generation (smoothPart)
open scoped ContDiff

noncomputable section

-- The forms of jets are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.SaddleGraph

variable {k n j l m : ℕ} (Γ : SaddleGraph k n j l) {x : C(ExtSimplex l, CapFrames k n)}
  (hx : Γ.IsCentreFrames x) (ε : C(ExtSimplex l, ℝ))
  {u : ExtSimplex l → Fin (k + (n + 1)) → ℝ} (hε : ∀ s, 0 < ε s) (hu : ∀ s b, 0 < u s b)
  (hfac : Continuous (endFactors j (⇑ε) u))

/-- **The paths of frames of the jets at the end**: the kept paths, scaled by the weights of the
factors. -/
def endPaths : C(ExtSimplex l, CapFrames k n) :=
  ⟨fun s ↦ scaledFrames (jetWeights (endFactors j (⇑ε) u s), Γ.keptFrames ε hx s),
    scaledFrames.continuous.comp
      ((continuous_jetWeights hfac fun s ↦ endFactors_pos j (hε s) (hu s)).prodMk
        (Γ.keptFrames ε hx).continuous)⟩

/-- **They start at the frames of the jets of the end.** -/
theorem startDir_endPaths (c : ExtSimplex l → ℝ) (s : ExtSimplex l) :
    startDir (Γ.endPaths hx ε hε hu hfac s) = (Γ.endJet c (⇑ε) u s).1 :=
  (startDir_scaledFrames_jetWeights _ (endFactors_pos j (hε s) (hu s))).trans
    (congrArg _ (Γ.startDir_keptFrames ε hx s))

/-- **With the factors undone they are the kept paths.** -/
theorem undoneFrames_endPaths (s : ExtSimplex l) :
    undoneFrames (Γ.endPaths hx ε hε hu hfac s, endFactors j (⇑ε) u s) =
      Γ.keptFrames ε hx s := by
  show scaledFrames (_, scaledFrames (_, _)) = _
  rw [scaledFrames_scaledFrames, neg_add_cancel, scaledFrames_zero_weights]

/-- **They pull back.** -/
theorem endPaths_spatial (f : Fin (m + 1) → Fin (l + 1)) {x' : C(ExtSimplex m, CapFrames k n)}
    (hx' : (Γ.spatial f).IsCentreFrames x') (h : ∀ s, x' s = x (ExtSimplex.map f s))
    {ε' : C(ExtSimplex m, ℝ)} {u' : ExtSimplex m → Fin (k + (n + 1)) → ℝ}
    (eε : ∀ s, ε' s = ε (ExtSimplex.map f s)) (eu : ∀ s, u' s = u (ExtSimplex.map f s))
    (hε' : ∀ s, 0 < ε' s) (hu' : ∀ s b, 0 < u' s b)
    (hfac' : Continuous (endFactors j (⇑ε') u')) (s : ExtSimplex m) :
    (Γ.spatial f).endPaths hx' ε' hε' hu' hfac' s =
      Γ.endPaths hx ε hε hu hfac (ExtSimplex.map f s) := by
  refine congrArg scaledFrames (Prod.ext (congrArg jetWeights (funext fun r ↦ ?_))
    (Γ.keptFrames_spatial ε hx f hx' h ε' eε s))
  simp [endFactors, eε, eu]

end TangleGeneral.Higher.SaddleGraph

namespace TangleGeneral.Higher.SaddleGraph

variable {k n l : ℕ} {ι : Type*} {p : Fin (n + 2)}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hp : (p : ℕ) ≤ n)
  (Γ : SaddleGraph k (n + 1) ((p : ℕ) + 1) l) {x : C(ExtSimplex l, CapFrames k (n + 1))}
  (hx : Γ.IsCentreFrames x) (c : ExtSimplex l → ℝ) (ε : C(ExtSimplex l, ℝ))
  {u : ExtSimplex l → Fin (k + (n + 1 + 1)) → ℝ} (hε : ∀ s, 0 < ε s) (hu : ∀ s b, 0 < u s b)
  (hsmooth : ExtSimplex.IsSmooth (Γ.endJet c (⇑ε) u))
  (hjet : ∀ s, IsMeetJet (Nat.succ_le_succ hp) g (Γ.endJet c (⇑ε) u s))

/-- **The family of jets over paths of frames at the end.** -/
def endMeetJets : C(ExtSimplex l, MeetJets p g hp) :=
  ⟨fun s ↦ ⟨(Γ.endPaths hx ε hε hu (hsmooth.continuous.snd.fst) s,
      (Γ.endJet c (⇑ε) u s).2),
        (Γ.startDir_endPaths hx ε hε hu hsmooth.continuous.snd.fst c s).symm ▸ hjet s⟩,
    ((Γ.endPaths hx ε hε hu hsmooth.continuous.snd.fst).continuous.prodMk
      hsmooth.continuous.snd).subtype_mk _⟩

/-- **They pull back** with their data. -/
theorem endMeetJets_congr {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    {Γ' : SaddleGraph k (n + 1) ((p : ℕ) + 1) m} (eΓ : Γ' = Γ.spatial f)
    {x' : C(ExtSimplex m, CapFrames k (n + 1))} (hx' : Γ'.IsCentreFrames x')
    (ex : ∀ s, x' s = x (ExtSimplex.map f s)) {c' : ExtSimplex m → ℝ}
    (ec : c' = c ∘ ExtSimplex.map f) {ε' : C(ExtSimplex m, ℝ)}
    (eε : ⇑ε' = ⇑ε ∘ ExtSimplex.map f) {u' : ExtSimplex m → Fin (k + (n + 1 + 1)) → ℝ}
    (eu : u' = u ∘ ExtSimplex.map f) (hε' : ∀ s, 0 < ε' s) (hu' : ∀ s b, 0 < u' s b)
    (hsmooth' : ExtSimplex.IsSmooth (Γ'.endJet c' (⇑ε') u'))
    (hjet' : ∀ s, IsMeetJet (Nat.succ_le_succ hp) g (Γ'.endJet c' (⇑ε') u' s))
    (r : ExtSimplex m) :
    Γ'.endMeetJets hp hx' c' ε' hε' hu' hsmooth' hjet' r =
      Γ.endMeetJets hp hx c ε hε hu hsmooth hjet (ExtSimplex.map f r) := by
  subst eΓ ec eu
  refine Subtype.ext (Prod.ext (Γ.endPaths_spatial hx ε hε hu _ f hx' ex (congrFun eε)
    (fun _ ↦ rfl) hε' hu' _ r) ?_)
  show ((Γ.spatial f).endJet _ (⇑ε') _ r).2 = _
  rw [eε]
  rfl

/-- **With the factors undone they are the kept paths.** -/
theorem undoneFrames_endMeetJets (s : ExtSimplex l) :
    undoneFrames ((Γ.endMeetJets hp hx c ε hε hu hsmooth hjet s).1.1,
      (Γ.endMeetJets hp hx c ε hε hu hsmooth hjet s).1.2.1) = Γ.keptFrames ε hx s :=
  Γ.undoneFrames_endPaths hx ε hε hu hsmooth.continuous.snd.fst s

end TangleGeneral.Higher.SaddleGraph

namespace TangleGeneral.Higher.SlotSaddles

open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary)
open TangleGeneral.Labels (baseMap)

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {a : Finset ℕ} (hp : (p : ℕ) ≤ m)
  {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K}
  {h₀ : IsGoodOffHorizontal (baseMap 0 k (m + 2))
    (filtrationCondition k (m + 1) ((p : ℕ) + 1))}
  {hle : ∀ {U e v}, (filtrationCondition k (m + 1) ((p : ℕ) + 1)).Good U e v →
    (middleMeet k (m + 1) g ((p : ℕ) + 1) a).Good U e v}
  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle ((p : ℕ) + 1) t} (S : SlotSaddles q)
  (hone : ∃ i : a, g i = 1)
  (hT : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (y : Y.obj L) r z, z ∈ (S.graph y).others r →
    (S.graph y).restSlope 0 r z = 0)
  (hx : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (y : Y.obj L), (S.graph y).IsCentreFrames
    (CapTurn.frames.comp (slotTurn h₀ hle t (q.app L y))))
  {L L' : SimplexCategoryᵒᵖ}
  (y : ((S.withEnds (Nat.succ_le_succ hp)).weightMargins (Nat.succ_le_succ hp) hone).marked.obj L)

/-- **The kept paths of frames** at a simplex with chosen ends and scales. -/
def keptPaths : C(ExtSimplex L.unop.len, CapFrames k (m + 1)) :=
  ((S.scaledEnds (Nat.succ_le_succ hp) hone).graph y).keptFrames
    ⟨endScale y.1.1, (isSmooth_endScale y.1.1).continuous⟩ (hx y.1.1.1.1)

/-- **The jets over paths of frames at the end** of a simplex with chosen ends and scales. -/
def endsJets : C(ExtSimplex L.unop.len, MeetJets p (fun i : a ↦ g i) hp) :=
  ((S.scaledEnds (Nat.succ_le_succ hp) hone).graph y).endMeetJets hp (hx y.1.1.1.1)
    (endFactor y.1.1) ⟨endScale y.1.1, (isSmooth_endScale y.1.1).continuous⟩
    (fun r ↦ (isMeetEnd_endFactor y.1.1 r).pos) (slotScale_pos y)
    (S.zoomJets (Nat.succ_le_succ hp) hone hT y).smooth
    (S.zoomJets (Nat.succ_le_succ hp) hone hT y).isMeetJet

/-- **Their starting jets are those at which the paths end.** -/
theorem meetJetRead_endsJets (r : ExtSimplex L.unop.len) :
    meetJetRead p (fun i : a ↦ g i) hp (S.endsJets hp hone hT hx y r) =
      (S.zoomJets (Nat.succ_le_succ hp) hone hT y).jet r :=
  Prod.ext (((S.scaledEnds (Nat.succ_le_succ hp) hone).graph y).startDir_endPaths (hx y.1.1.1.1)
    ⟨endScale y.1.1, (isSmooth_endScale y.1.1).continuous⟩
    (fun r ↦ (isMeetEnd_endFactor y.1.1 r).pos) (slotScale_pos y)
    (S.zoomJets (Nat.succ_le_succ hp) hone hT y).smooth.continuous.snd.fst (endFactor y.1.1) r) rfl

/-- They pull back. -/
theorem endsJets_map (f : L ⟶ L') (r : ExtSimplex L'.unop.len) :
    S.endsJets hp hone hT hx
        (((S.withEnds (Nat.succ_le_succ hp)).weightMargins (Nat.succ_le_succ hp) hone).marked.map
          f y) r =
      S.endsJets hp hone hT hx y (ExtSimplex.map f.unop.toOrderHom r) :=
  ((S.scaledEnds (Nat.succ_le_succ hp) hone).graph y).endMeetJets_congr hp (hx y.1.1.1.1)
    (endFactor y.1.1) ⟨endScale y.1.1, (isSmooth_endScale y.1.1).continuous⟩
    (u := slotScale y) (fun r ↦ (isMeetEnd_endFactor y.1.1 r).pos) (slotScale_pos y)
    (S.zoomJets (Nat.succ_le_succ hp) hone hT y).smooth
    (S.zoomJets (Nat.succ_le_succ hp) hone hT y).isMeetJet
    f.unop.toOrderHom ((S.scaledEnds (Nat.succ_le_succ hp) hone).graph_map f y) _
    (fun s ↦ congrArg CapTurn.frames
      ((congrArg (fun z ↦ slotTurn h₀ hle t z s) (NatTrans.naturality_apply q f y.1.1.1.1)).trans
        (slotTurn_map _ _ t f (q.app L y.1.1.1.1) s)))
    rfl rfl rfl _ _ _ _ r

/-- **The jets at the ends of straightening the families of a slot.** -/
def slotJetMap :
    pathRates (S.zoomPaths (Nat.succ_le_succ hp) hone hT) (Nat.succ_le_succ hp) ⟶
      jetSet p g a hp :=
  pathForget (S.zoomPaths (Nat.succ_le_succ hp) hone hT) (Nat.succ_le_succ hp) ≫
    { app := fun L ↦ TypeCat.ofHom fun y ↦ ⟨S.endsJets hp hone hT hx y,
        TangleGeneral.Generation.isSmooth_congr (S.zoomJets _ hone hT y).smooth fun r ↦
          (S.meetJetRead_endsJets hp hone hT hx y r).symm⟩
      naturality := fun L L' f ↦ by
        ext y
        exact Subtype.ext (ContinuousMap.ext fun r ↦ S.endsJets_map hp hone hT hx y f r) }

variable (u : (pathRates (S.zoomPaths (Nat.succ_le_succ hp) hone hT) (Nat.succ_le_succ hp)).obj L)

/-- Their jets are those at the ends. -/
theorem jetsOf_slotJetMap :
    jetsOf ((S.slotJetMap hp hone hT hx).app L u) = S.endsJets hp hone hT hx (ratesBase u) :=
  rfl

/-- **Their families of jets are those at which the paths end.** -/
theorem jetFamilyOf_slotJetMap :
    jetFamilyOf ((S.slotJetMap hp hone hT hx).app L u) =
      S.zoomJets (Nat.succ_le_succ hp) hone hT (ratesBase u) := by
  have e : (jetFamilyOf ((S.slotJetMap hp hone hT hx).app L u)).jet =
      (S.zoomJets (Nat.succ_le_succ hp) hone hT (ratesBase u)).jet :=
    funext (S.meetJetRead_endsJets hp hone hT hx (ratesBase u))
  revert e
  generalize jetFamilyOf ((S.slotJetMap hp hone hT hx).app L u) = z
  generalize S.zoomJets (Nat.succ_le_succ hp) hone hT (ratesBase u) = z'
  intro e
  obtain ⟨_, _, _, _⟩ := z
  obtain ⟨_, _, _, _⟩ := z'
  cases e
  rfl

/-- **With the factors undone their paths of frames are the kept paths.** -/
theorem jetUndone_slotJetMap :
    jetUndone ((S.slotJetMap hp hone hT hx).app L u) = S.keptPaths hp hone hx (ratesBase u) :=
  ContinuousMap.ext fun r ↦
    (congrArg (fun z : C(ExtSimplex L.unop.len, MeetJets p (fun i : a ↦ g i) hp) ↦
      undoneFrames ((z r).1.1, (z r).1.2.1)) (S.jetsOf_slotJetMap hp hone hT hx u)).trans
    (((S.scaledEnds (Nat.succ_le_succ hp) hone).graph (ratesBase u)).undoneFrames_endMeetJets hp
      (hx (ratesBase u).1.1.1.1) _ _ _ _ _ _ r)

end TangleGeneral.Higher.SlotSaddles

end
