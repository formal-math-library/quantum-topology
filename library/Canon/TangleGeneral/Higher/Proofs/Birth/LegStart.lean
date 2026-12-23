import Canon.TangleGeneral.Higher.Proofs.Birth.StartChain
import Canon.TangleGeneral.Higher.Proofs.Birth.StartHeights

/-!
# From a zoomed straight move to the move of framings of its start fields

A reached straight move of chosen frames, zoomed, reaches a move of framings which starts at the
fields of the zoomed end: the scales are those of the frames and the weights theirs divided by the
last sizes, so the models over these fields have the heights at the end of the zoom.

## Main definitions

* `TangleGeneral.Higher.GraphZoom.zoomedWeight`: the weights over the last sizes.

## Main results

* `TangleGeneral.Higher.GraphZoom.weightedFrameAt_end`: **the models end the zoom.**
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.zoomedStart`: **the move is reached.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : FrameChoice S ax R} (G : GraphZoom F.toGraphChoice)

namespace GraphZoom

/-- The weights of the frames divided by the last sizes at the end of the zoom. -/
def zoomedWeight {L : SimplexCategoryᵒᵖ} (D : S.Data L) (u : Fin (L.unop.len + 1) → ℝ) : ℝ :=
  (F.frame D).weight u / G.size (fun _ ↦ 1) D u (Fin.last (k + n))

/-- They are smooth and positive. -/
theorem zoomedWeight_spec {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    ContDiff ℝ ∞ (G.zoomedWeight D) ∧ ∀ u, 0 < G.zoomedWeight D u :=
  ⟨(F.isStraightFrame D).contDiff_weight.div (contDiff_pi.1 (G.contDiff_size _ D) _)
    fun u ↦ (G.size_pos _ D u _).ne', fun u ↦
      div_pos ((F.isStraightFrame D).weight_pos u) (G.size_pos _ D u _)⟩

/-- They depend on the simplices alone. -/
theorem zoomedWeight_congr {L : SimplexCategoryᵒᵖ} {D D' : S.Data L}
    (h : S.toSimplex D = S.toSimplex D') (s : ExtSimplex L.unop.len) :
    G.zoomedWeight D s.1 = G.zoomedWeight D' s.1 :=
  congrArg₂ (· / ·) (congrArg (fun E ↦ E.weight 0) ((F.congr h).2.2 s).2)
    (congrFun ((G.congr _ h).2 s).2 _)

/-- They commute with maps of vertices. -/
theorem zoomedWeight_natural {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (D : S.Data L)
    (s : ExtSimplex L'.unop.len) :
    G.zoomedWeight (S.comap f D) s.1 =
      G.zoomedWeight D (ExtSimplex.map f.unop.toOrderHom s).1 :=
  congrArg₂ (· / ·) (congrArg (fun E ↦ E.weight 0) ((F.natural f D).2.2 s).2)
    (congrFun ((G.natural f (fun _ ↦ 1) D).2 s).2 _)

end GraphZoom

variable {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
  (C : DualChoice S ax R₀ a₀)
  (e : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (i + 1) → ℝ)
  (P : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
  (he : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (e D) ∧ ∀ u b, 0 < e D u b)
  (hec : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len, e D s.1 = e D' s.1)
  (hen : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    e (S.comap f D) s.1 = e D (ExtSimplex.map f.unop.toOrderHom s).1)
  (hP : ∀ {L} (D : S.Data L) u, P D u * P D u = P D u ∧
    (P D u)ᵀ * (C.ends D).startProduct u = (C.ends D).startProduct u * P D u ∧
    (C.ends D).startRows u * P D u = (C.ends D).startRows u)
  (hsmall : ∀ {L} (D : S.Data L) u, (F.frame D).scale u ≤ slopeScale
    (fun a ↦ diagonal (e D u)⁻¹ * (R₀ a * P D u * orthoBasis ((C.ends D).startProduct u)))
    (diagonal (e D u) * ((C.ends D).startRows u * orthoBasis ((C.ends D).startProduct u))))
  (hstart : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    let a := G.size (fun _ ↦ 1) D
    let b := G.shift (fun _ ↦ 1) D
    (C.ends D).centre s.1 = zoomedCentre b a (F.frame D).centre s.1 ∧
      (C.ends D).plane s.1 = zoomedPlane a (F.frame D).plane s.1 ∧
      (C.ends D).startRows s.1 = (F.frame D).startRows a (e D) s.1 ∧
      (C.ends D).startProduct s.1 = (F.frame D).startProduct a s.1 ∧
      ∀ Y, (C.ends D).startProfile (Y, s.1) =
        ((F.frame D).model (b s.1 ax.castSucc + a s.1 ax.castSucc * Y, s.1) -
          b s.1 (Fin.last (k + n))) / a s.1 (Fin.last (k + n)))
  (hGmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), G.labelled w D ∈ Z.obj L)

include he hstart in
/-- **At the end of the zoom are the models with factors over the start fields**, at the scales of
the frames, with the weights over the last sizes. -/
theorem GraphZoom.weightedFrameAt_end {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (s : ExtSimplex L.unop.len) :
    (G.toGraphChoice hGmem).centre (fun _ ↦ 1) D s.1 = (C.ends D).centre s.1 ∧
      (G.toGraphChoice hGmem).plane (fun _ ↦ 1) D s.1 = (C.ends D).plane s.1 ∧
      ∀ y, (C.weightedFrameAt (fun D ↦ (F.frame D).scale) e G.zoomedWeight D).timedHeight ax
          (fun _ ↦ 0) (y, s.1) = (G.toGraphChoice hGmem).height (fun _ ↦ 1) D (y, s.1) :=
  have ⟨hcentre, hplane, hrows, hproduct, hprof⟩ := hstart D s
  ⟨hcentre.symm, hplane.symm, fun y ↦ by
    have h := (F.isStraightFrame D).timedHeight_weightedFrame_eq_zoomed (ax := ax)
      (G.size_pos (fun _ ↦ 1) D) (he D).2 (C.isDualEnds D) hrows hproduct hcentre hprof
      (fun _ ↦ 0) y
    simp only [DualChoice.weightedFrameAt]
    exact h⟩

include hec in
/-- The scales and factors depend on the simplices alone. -/
theorem FrameChoice.scale_factors_congr {L : SimplexCategoryᵒᵖ} {D D' : S.Data L}
    (h : S.toSimplex D = S.toSimplex D') (s : ExtSimplex L.unop.len) :
    (F.frame D).scale s.1 = (F.frame D').scale s.1 ∧ e D s.1 = e D' s.1 :=
  ⟨congrArg (fun E ↦ E.scale 0) ((F.congr h).2.2 s).2, hec h s⟩

include hen in
/-- They commute with maps of vertices. -/
theorem FrameChoice.scale_factors_natural {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (D : S.Data L) (s : ExtSimplex L'.unop.len) :
    (F.frame (S.comap f D)).scale s.1 =
        (F.frame D).scale (ExtSimplex.map f.unop.toOrderHom s).1 ∧
      e (S.comap f D) s.1 = e D (ExtSimplex.map f.unop.toOrderHom s).1 :=
  ⟨congrArg (fun E ↦ E.scale 0) ((F.natural f D).2.2 s).2, hen f D s⟩

/-- **The move of framings from the fields at the end of a zoomed straight move is reached**,
through the raise of the weight, the covectors and the restarted frame. -/
theorem SimplexData.Stage.IsReached.zoomedStart {f₀ : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ F.straightStage)
    (h₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L) (s : ExtSimplex L.unop.len),
      G.shift (fun _ ↦ 0) D s.1 = 0 ∧ G.size (fun _ ↦ 0) D s.1 = 1)
    (hfollow : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L) q, G.follow (fun _ ↦ 0) D q = q.2)
    (hplaced₁ hmem₁)
    {ℓ : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, Fin (n + 1) → Fin (k + (n + 1)) → ℝ)}
    (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ℓ D = ℓ D')
    (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      ℓ (S.comap f D) s = ℓ D (ExtSimplex.map f.unop.toOrderHom s))
    (hmem₂ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      (C.raisedChoice (G.toGraphChoice hGmem) (fun D ↦ (F.frame D).scale) e G.zoomedWeight P
          (fun D ↦ ⟨(F.isStraightFrame D).contDiff_scale, (F.isStraightFrame D).scale_pos⟩) he
          (fun D ↦ G.zoomedWeight_spec D) hP hsmall
          (fun h s ↦ FrameChoice.scale_factors_congr e hec h s)
          (fun f D s ↦ FrameChoice.scale_factors_natural e hen f D s)
          (fun h s ↦ G.zoomedWeight_congr h s) (fun f D s ↦ G.zoomedWeight_natural f D s)
          (fun D s ↦ G.weightedFrameAt_end C e he hstart hGmem D s) (fun _ ↦ rfl) hplaced₁
          hmem₁).toGraphChoice.covectorGraph i ℓ w D ∈ Z.obj L)
    (hplaced : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      let B := C.restartFrameAt (fun D ↦ (F.frame D).scale) e D
      IsPlanePlaced B.centre B.plane (B.timedHeight ax w) (C.intervals D))
    (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      frameGraph ((C.isDualEnds D).isStraightFrame_restart (F.isStraightFrame D).contDiff_scale
          (F.isStraightFrame D).scale_pos (he D).1 (he D).2 (hP D) (hsmall D)) (hplaced w D)
        C.action (C.source (fun _ ↦ 0) D) (C.point D) (C.point_mem (fun _ ↦ 0) D)
        (C.isSource (fun _ ↦ 0) D) ∈ Z.obj L)
    (hI : ∀ {L} (D : S.Data L),
      C.intervals D = (G.toGraphChoice hGmem).intervals (fun _ ↦ 1) D)
    (hpoint : ∀ {L} (D : S.Data L) s, C.point D s = F.point D s) (hα : C.action = F.action)
    (hsource : ∀ {L} (D : S.Data L), ∃ f : C(ExtSimplex L.unop.len × Mark k n, Mark k n),
      C.source (fun _ ↦ 0) D =
          changeValues f (changeValues (covectorMap i (ℓ D) fun _ ↦ 1) (G.source (fun _ ↦ 1) D)) ∧
        ∀ s, let v := ((changeValues (covectorMap i (ℓ D) fun _ ↦ 1)
            (G.source (fun _ ↦ 1) D)).label ⟨(F.point D s, s), G.point_mem _ D s⟩).1.1.2
          f (s, v) = v) :
    SimplexData.Stage.IsReached f₀ C.dualStage :=
  (hreach.graphZoom G hGmem (fun _ D ↦ F.toGraphChoice.toSimplex_stage _ D) h₀ hfollow).startChain
    C (G.toGraphChoice hGmem) _ e _ P _ he _ hP hsmall _ _ _ _ _ _ hplaced₁ hmem₁ hcongr hnat
    hmem₂ hplaced hmem hI hpoint hα hsource

end TangleGeneral.Higher

end
