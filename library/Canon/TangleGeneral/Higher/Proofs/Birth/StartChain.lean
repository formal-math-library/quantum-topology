import Canon.TangleGeneral.Higher.Proofs.Birth.DualStartMarks
import Canon.TangleGeneral.Higher.Proofs.Birth.EndFrames
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphValues
import Canon.TangleGeneral.Higher.Proofs.Birth.RestartChoice

/-!
# From zoomed straight graphs to a move of framings

Where the height at the end of chosen graphs is a model with factors on the rows of the fields at
the start of a move of framings, the model stays as a straight frame, its weight rises to the
factor of the move, the covectors of the source move straight to the rows and the frame restarted
at the fields takes the rows without factors.  So the move of framings is reached.

## Main definitions

* `TangleGeneral.Higher.DualChoice.weightedFrameAt`: the frames at the end of the graphs.
* `TangleGeneral.Higher.DualChoice.weightedChoice`: **their choice.**
* `TangleGeneral.Higher.DualChoice.raisedChoice`: the choice raised to the factors.

## Main results

* `TangleGeneral.Higher.GraphChoice.graph_eq_graph_of_fixed`: values moved away from the source
  points do not show in graphs.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.startChain`: **the move is reached.**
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
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}

/-- Graphs with the ingredients of chosen ones, with values moved by a map which fixes those at
the source points, are these graphs. -/
theorem GraphChoice.graph_eq_graph_of_fixed {C C' : GraphChoice S ax} {L : SimplexCategoryᵒᵖ}
    {w w' : Fin (L.unop.len + 1) → ℝ} {D D' : S.Data L}
    (hI : C.intervals w D = C'.intervals w' D')
    (f : C(ExtSimplex L.unop.len × Mark k n, Mark k n))
    (hρ : C'.source w' D' = changeValues f (C.source w D))
    (hf : ∀ s, f (s, ((C.source w D).label ⟨(C.point D s, s), C.point_mem w D s⟩).1.1.2) =
      ((C.source w D).label ⟨(C.point D s, s), C.point_mem w D s⟩).1.1.2)
    (hα : C.action = C'.action) (hshare : C.share w D = C'.share w' D')
    (h : ∀ s : ExtSimplex L.unop.len, C.point D s = C'.point D' s ∧
      C.centre w D s.1 = C'.centre w' D' s.1 ∧ C.plane w D s.1 = C'.plane w' D' s.1 ∧
      ∀ y, C.height w D (y, s.1) = C'.height w' D' (y, s.1)) :
    C.graph w D = C'.graph w' D' :=
  Subtype.ext <| (planeGraphLabelled_changeValues_of_fixed
    (hU := fun q ↦ C.isSource w D q.1.2) f hf).symm.trans
    ((planeGraphLabelled_congr (hU' := fun q ↦ C'.isSource w' D' q.1.2)
      (planeGraphBordism_congr _ _ _ _ _ _ _ _ (fun s ↦ (h s).2.1) (fun s ↦ (h s).2.2.1)
        (fun y s ↦ (h s).2.2.2 y) hI) hρ.symm (ContinuousMap.ext fun s ↦ (h s).1) hshare).trans
      (congrArg (fun α ↦ planeGraphLabelled (C'.isPlaneField w' D') (C'.contDiff_centre w' D')
        (C'.contDiff_height w' D') (C'.placed w' D') α (C'.share w' D') (C'.source w' D')
        (sectionPoints _ (C'.point D') (C'.point_mem w' D')) fun q ↦ C'.isSource w' D' q.1.2) hα))

namespace DualChoice

variable (C : DualChoice S ax R₀ a₀) (Φ : GraphChoice S ax)
  (σ : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (e : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (i + 1) → ℝ)
  (m : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (P : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)

/-- **The frames at the end of the graphs**: the models with factors over the fields at the
start. -/
def weightedFrameAt {L : SimplexCategoryᵒᵖ} (D : S.Data L) : StraightFrame k n i L.unop.len :=
  ((C.ends D).fieldsAt (fun _ ↦ 0) R₀ a₀).weightedFrame (σ D) (e D) (m D)

/-- Their slopes: the restricted ones over the factors. -/
def weightedSlopes {L : SimplexCategoryᵒᵖ} (D : S.Data L) (u : Fin (L.unop.len + 1) → ℝ) (a : ι) :
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  diagonal (e D u)⁻¹ * ((C.ends D).fieldsAt (fun _ ↦ 0) R₀ a₀).restrictedSlopes R₀ (P D) u a

variable
  (hσ : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (σ D) ∧ ∀ u, 0 < σ D u)
  (he : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (e D) ∧ ∀ u b, 0 < e D u b)
  (hm : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (m D) ∧ ∀ u, 0 < m D u)
  (hP : ∀ {L} (D : S.Data L) u, P D u * P D u = P D u ∧
    (P D u)ᵀ * (C.ends D).startProduct u = (C.ends D).startProduct u * P D u ∧
    (C.ends D).startRows u * P D u = (C.ends D).startRows u)
  (hsmall : ∀ {L} (D : S.Data L) u, σ D u ≤ slopeScale
    (fun a ↦ diagonal (e D u)⁻¹ * (R₀ a * P D u * orthoBasis ((C.ends D).startProduct u)))
    (diagonal (e D u) * ((C.ends D).startRows u * orthoBasis ((C.ends D).startProduct u))))
  (hσe : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len, σ D s.1 = σ D' s.1 ∧ e D s.1 = e D' s.1)
  (hσe' : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    σ (S.comap f D) s.1 = σ D (ExtSimplex.map f.unop.toOrderHom s).1 ∧
      e (S.comap f D) s.1 = e D (ExtSimplex.map f.unop.toOrderHom s).1)
  (hmc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len, m D s.1 = m D' s.1)
  (hmn : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    m (S.comap f D) s.1 = m D (ExtSimplex.map f.unop.toOrderHom s).1)
  (hend : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    Φ.centre (fun _ ↦ 1) D s.1 = (C.ends D).centre s.1 ∧
      Φ.plane (fun _ ↦ 1) D s.1 = (C.ends D).plane s.1 ∧
      ∀ y, (C.weightedFrameAt σ e m D).timedHeight ax (fun _ ↦ 0) (y, s.1) =
        Φ.height (fun _ ↦ 1) D (y, s.1))
  (hshare : ∀ {L} (D : S.Data L), Φ.share (fun _ ↦ 1) D = 0)

omit hσ he hm hP hsmall hσe hσe' hmc hmn hend hshare in
/-- Starts, scales, factors and weights equal at two parameters give one frame there. -/
theorem weightedFrameAt_fixed {L L' : SimplexCategoryᵒᵖ} {D : S.Data L} {D' : S.Data L'}
    {u : Fin (L.unop.len + 1) → ℝ} {u' : Fin (L'.unop.len + 1) → ℝ}
    (h : (C.ends D).fixed u = (C.ends D').fixed u') (h₁ : σ D u = σ D' u' ∧ e D u = e D' u')
    (h₂ : m D u = m D' u') :
    (C.weightedFrameAt σ e m D).fixed u = (C.weightedFrameAt σ e m D').fixed u' := by
  have he' : ∀ {o : ℕ} (E : DualEnds k n i o) ρ t c v,
      ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).weightedFrame ρ t c).fixed v =
        (((E.fixed v).fieldsAt (fun _ ↦ 0) R₀ a₀).weightedFrame (fun _ ↦ ρ v)
          (fun _ ↦ t v) fun _ ↦ c v).fixed 0 := fun _ _ _ _ _ ↦ rfl
  rw [weightedFrameAt, weightedFrameAt, he', he', h, h₁.1, h₁.2, h₂]
  rfl

include hσ he hm hP hsmall in
/-- **They are straight frames** for the restricted slopes over the factors. -/
theorem isStraightFrame_weightedFrameAt {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    IsStraightFrame (C.weightedSlopes e P D) (C.weightedFrameAt σ e m D) :=
  have h₀ := DualEnds.fieldsAt_zero_eq (C.isDualEnds D)
  ((C.isDualEnds D).isDualFields_fieldsAt _ contDiff_const).isStraightFrame_weightedFrame
    (fun u ↦ (hP D u).1) (fun u ↦ by rw [(h₀ u).2]; exact (hP D u).2.1)
    (fun u ↦ by rw [(h₀ u).1]; exact (hP D u).2.2) (hσ D).1 (hσ D).2 (he D).1 (he D).2 (hm D).1
    (hm D).2 fun u ↦ by
      simpa only [DualFields.restrictedSlopes, DualFields.readRows, (h₀ u).1, (h₀ u).2] using
        hsmall D u

include hend in
/-- At all times they have the fields at the end of the graphs. -/
theorem weightedFrameAt_eq_end {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (s : ExtSimplex L.unop.len) :
    (C.weightedFrameAt σ e m D).centre s.1 = Φ.centre (fun _ ↦ 1) D s.1 ∧
      (C.weightedFrameAt σ e m D).plane s.1 = Φ.plane (fun _ ↦ 1) D s.1 ∧
      ∀ y, (C.weightedFrameAt σ e m D).timedHeight ax w (y, s.1) =
        Φ.height (fun _ ↦ 1) D (y, s.1) :=
  ⟨(hend D s).1.symm, (hend D s).2.1.symm, fun y ↦ by
    rw [← (hend D s).2.2 y, weightedFrameAt, DualFields.timedHeight_weightedFrame,
      DualFields.timedHeight_weightedFrame]⟩

include hσe hmc in
/-- They depend on the simplices alone. -/
theorem weightedFrameAt_congr {L : SimplexCategoryᵒᵖ} {D D' : S.Data L}
    (h : S.toSimplex D = S.toSimplex D') (s : ExtSimplex L.unop.len) :
    (C.weightedFrameAt σ e m D).fixed s.1 = (C.weightedFrameAt σ e m D').fixed s.1 :=
  C.weightedFrameAt_fixed σ e m ((C.congr h).2.2 s).2 (hσe h s) (hmc h s)

include hσe' hmn in
/-- They commute with maps of vertices. -/
theorem weightedFrameAt_natural {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (D : S.Data L)
    (s : ExtSimplex L'.unop.len) :
    (C.weightedFrameAt σ e m (S.comap f D)).fixed s.1 =
      (C.weightedFrameAt σ e m D).fixed (ExtSimplex.map f.unop.toOrderHom s).1 :=
  C.weightedFrameAt_fixed σ e m ((C.natural f D).2.2 s).2 (hσe' f D s) (hmn f D s)

/-- **The choice of these frames**, over the intervals and sources at the end of the graphs. -/
def weightedChoice : FrameChoice S ax (C.weightedSlopes e P) :=
  GraphChoice.endStraight Φ (R := fun {_} D ↦ C.weightedSlopes e P D)
    (fun {_} D ↦ C.weightedFrameAt σ e m D)
    (fun {_} D ↦ C.isStraightFrame_weightedFrameAt σ e m P hσ he hm hP hsmall D)
    (fun {_} w D s ↦ C.weightedFrameAt_eq_end Φ σ e m hend w D s) hshare
    (fun {_ _ _} h s ↦ C.weightedFrameAt_congr σ e m hσe hmc h s)
    (fun {_ _} f D s ↦ C.weightedFrameAt_natural σ e m hσe' hmn f D s)

variable
  (hplaced₁ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    IsPlanePlaced (C.weightedFrameAt σ e m D).centre (C.weightedFrameAt σ e m D).plane
      (((C.weightedFrameAt σ e m D).raised (C.ends D).startFactor).timedHeight ax w)
      (Φ.intervals (fun _ ↦ 1) D))
  (hmem₁ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    let W := C.weightedChoice Φ σ e m P hσ he hm hP hsmall hσe hσe' hmc hmn hend hshare
    frameGraph ((W.isStraightFrame D).raised (C.isDualEnds D).contDiff_startFactor
        (C.isDualEnds D).startFactor_pos) (hplaced₁ w D) W.action (W.source D) (W.point D)
      (W.point_mem D) (W.isSource D) ∈ Z.obj L)

/-- **The choice raised to the factors of the move.** -/
def raisedChoice : FrameChoice S ax (C.weightedSlopes e P) :=
  (C.weightedChoice Φ σ e m P hσ he hm hP hsmall hσe hσe' hmc hmn hend hshare).raised
    (fun D ↦ (C.ends D).startFactor) (fun D ↦ (C.isDualEnds D).contDiff_startFactor)
    (fun D ↦ (C.isDualEnds D).startFactor_pos)
    (fun h s ↦ congrArg (fun E ↦ E.startFactor 0) ((C.congr h).2.2 s).2)
    (fun f D s ↦ congrArg (fun E ↦ E.startFactor 0) ((C.natural f D).2.2 s).2) hplaced₁ hmem₁

/-- **The move of framings is reached** from graphs whose end is the model with factors at its
start, through the raise of the weight, the covectors and the restarted frame, as the values of
the source of the move may differ where they are not read. -/
theorem _root_.TangleGeneral.Higher.SimplexData.Stage.IsReached.startChain {f₀ : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ Φ.stage)
    {ℓ : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, Fin (n + 1) → Fin (k + (n + 1)) → ℝ)}
    (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ℓ D = ℓ D')
    (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      ℓ (S.comap f D) s = ℓ D (ExtSimplex.map f.unop.toOrderHom s))
    (hmem₂ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      (C.raisedChoice Φ σ e m P hσ he hm hP hsmall hσe hσe' hmc hmn hend hshare hplaced₁
        hmem₁).toGraphChoice.covectorGraph i ℓ w D ∈ Z.obj L)
    (hplaced : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      IsPlanePlaced (C.restartFrameAt σ e D).centre (C.restartFrameAt σ e D).plane
        ((C.restartFrameAt σ e D).timedHeight ax w) (C.intervals D))
    (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      frameGraph ((C.isDualEnds D).isStraightFrame_restart (hσ D).1 (hσ D).2 (he D).1 (he D).2
        (hP D) (hsmall D)) (hplaced w D) C.action (C.source (fun _ ↦ 0) D) (C.point D)
        (C.point_mem (fun _ ↦ 0) D) (C.isSource (fun _ ↦ 0) D) ∈ Z.obj L)
    (hI : ∀ {L} (D : S.Data L), C.intervals D = Φ.intervals (fun _ ↦ 1) D)
    (hpoint : ∀ {L} (D : S.Data L) s, C.point D s = Φ.point D s) (hα : C.action = Φ.action)
    (hsource : ∀ {L} (D : S.Data L), ∃ f : C(ExtSimplex L.unop.len × Mark k n, Mark k n),
      C.source (fun _ ↦ 0) D =
          changeValues f (changeValues (covectorMap i (ℓ D) fun _ ↦ 1) (Φ.source (fun _ ↦ 1) D)) ∧
        ∀ s, let v := ((changeValues (covectorMap i (ℓ D) fun _ ↦ 1)
            (Φ.source (fun _ ↦ 1) D)).label ⟨(Φ.point D s, s), Φ.point_mem _ D s⟩).1.1.2
          f (s, v) = v) :
    SimplexData.Stage.IsReached f₀ C.dualStage := by
  let W := C.weightedChoice Φ σ e m P hσ he hm hP hsmall hσe hσe' hmc hmn hend hshare
  let R := C.raisedChoice Φ σ e m P hσ he hm hP hsmall hσe hσe' hmc hmn hend hshare hplaced₁ hmem₁
  have h₁ : SimplexData.Stage.IsReached f₀ W.straightStage := hreach.step fun L D ↦ by
    refine (Φ.toSimplex_stage _ D).trans (Eq.trans ?_ (W.toGraphChoice.toSimplex_stage _ D).symm)
    exact (GraphChoice.graph_eq_graph (C := Φ) (C' := W.toGraphChoice) rfl rfl rfl (hshare D)
      fun s ↦ ⟨rfl, (hend D s).1, (hend D s).2.1, fun y ↦ ((hend D s).2.2 y).symm⟩)
  have h₂ : SimplexData.Stage.IsReached f₀ R.toGraphChoice.stage :=
    h₁.raised W (fun D ↦ (C.ends D).startFactor)
      (fun D ↦ (C.isDualEnds D).contDiff_startFactor) (fun D ↦ (C.isDualEnds D).startFactor_pos)
      (fun h s ↦ congrArg (fun E ↦ E.startFactor 0) ((C.congr h).2.2 s).2)
      (fun f D s ↦ congrArg (fun E ↦ E.startFactor 0) ((C.natural f D).2.2 s).2) hplaced₁ hmem₁
  refine (h₂.moveCovectors (hcongr := hcongr) (hnat := hnat) hmem₂).restartDual C σ e P hσ he hP
    hsmall hσe hσe' hplaced hmem fun L D ↦ ?_
  refine ((R.toGraphChoice.covectorChoice i ℓ hcongr hnat hmem₂).toSimplex_stage _ D).trans ?_
  obtain ⟨f, hf, hfix⟩ := hsource D
  refine GraphChoice.graph_eq_graph_of_fixed (hI D).symm f hf hfix hα.symm rfl fun s ↦
    ⟨(hpoint D s).symm, rfl, rfl, fun y ↦ ?_⟩
  exact DualFields.timedHeight_raised_weightedFrame_one _ ((he D).2 s.1) y

end DualChoice

end TangleGeneral.Higher

end
