import Canon.TangleGeneral.Higher.Proofs.Birth.DualStage
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphZoom
import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach
import Canon.TangleGeneral.Generation.Proofs.Pair.DataDeform

/-!
# Moving the factor at the end of moves of framings

At the time one a move of framings is the model of its end times the factor there, and nothing
else reads this factor.  So over given intervals the factor moves straight to another one through
the ends of the moves with the factors between, the source and the point staying.  In this way a
move can end with a factor as large as at its start and the factor come down once the intervals
have moved in.

## Main definitions

* `TangleGeneral.Higher.DualEnds.withEndFactor D f`: the ends with another factor at the end.
* `TangleGeneral.Higher.DualChoice.factorMove`: **the graphs with moved factor.**

## Main results

* `TangleGeneral.Higher.DualChoice.height_factorMove_one`: **their height at the time one.**
* `TangleGeneral.Higher.DualChoice.graph_factorMove_zero`: where they start.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.joinGraphs`: they are reached.
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation (vertexRamp contDiff_vertexRamp vertexRamp_mem vertexRamp_comp
  vertexRamp_zero vertexRamp_one)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {ι : Type} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {a₀ : ι}

/-- The ends with another factor at the end. -/
def DualEnds.withEndFactor (D : DualEnds k n i l) (f : (Fin (l + 1) → ℝ) → ℝ) :
    DualEnds k n i l :=
  { D with endFactor := f }

/-- They keep the hypotheses. -/
theorem IsDualEnds.withEndFactor {D : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D)
    {f : (Fin (l + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ u, 0 < f u) :
    IsDualEnds R₀ a₀ (D.withEndFactor f) :=
  { h with
    contDiff_endFactor := hf
    endFactor_pos := hpos }

/-- Equal data and factors at two parameters give equal data. -/
theorem DualEnds.fixed_withEndFactor_congr {m : ℕ} {D : DualEnds k n i l} {D' : DualEnds k n i m}
    {f : (Fin (l + 1) → ℝ) → ℝ} {f' : (Fin (m + 1) → ℝ) → ℝ} {u : Fin (l + 1) → ℝ}
    {u' : Fin (m + 1) → ℝ} (h : D.fixed u = D'.fixed u') (hf : f u = f' u') :
    (D.withEndFactor f).fixed u = (D'.withEndFactor f').fixed u' := by
  rw [show (D.withEndFactor f).fixed u = (D.fixed u).withEndFactor fun _ ↦ f u from rfl,
    show (D'.withEndFactor f').fixed u' = (D'.fixed u').withEndFactor fun _ ↦ f' u' from rfl, h, hf]

/-- The factors on the way from the factor at the end to `f`. -/
def DualEnds.movedFactor (D : DualEnds k n i l) (f : (Fin (l + 1) → ℝ) → ℝ)
    (w u : Fin (l + 1) → ℝ) : ℝ :=
  D.endFactor u + vertexRamp w u * (f u - D.endFactor u)

/-- They are between the factor at the end and `f`. -/
theorem DualEnds.movedFactor_mem_uIcc (D : DualEnds k n i l) (f : (Fin (l + 1) → ℝ) → ℝ)
    (w u : Fin (l + 1) → ℝ) : D.movedFactor f w u ∈ Set.uIcc (D.endFactor u) (f u) :=
  segment_eq_uIcc (D.endFactor u) (f u) ▸
    ⟨1 - vertexRamp w u, vertexRamp w u, sub_nonneg.2 (vertexRamp_mem w u).2,
      (vertexRamp_mem w u).1, sub_add_cancel 1 _, by
        simp only [DualEnds.movedFactor, smul_eq_mul]
        ring⟩

/-- The ends with the factors on the way keep the hypotheses. -/
theorem IsDualEnds.withMovedFactor {D : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D)
    {f : (Fin (l + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ u, 0 < f u)
    (w : Fin (l + 1) → ℝ) : IsDualEnds R₀ a₀ (D.withEndFactor (D.movedFactor f w)) :=
  h.withEndFactor (h.contDiff_endFactor.add ((contDiff_vertexRamp w).mul
    (hf.sub h.contDiff_endFactor))) fun u ↦
      (lt_min (h.endFactor_pos u) (hpos u)).trans_le (D.movedFactor_mem_uIcc f w u).1

namespace DualChoice

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ax : Fin (k + n)} (C : DualChoice S ax R₀ a₀)
  (J : ∀ {L}, S.Data L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (f : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hf : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (f D))
  (hpos : ∀ {L} (D : S.Data L) u, 0 < f D u)
  (congr₁ : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    J D = J D' ∧ ∀ s : ExtSimplex L.unop.len, f D s.1 = f D' s.1)
  (natural₁ : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L),
    (J (S.comap φ D) = fun a ↦ (J D a).spatial φ.unop.toOrderHom) ∧
      ∀ s : ExtSimplex L'.unop.len,
        f (S.comap φ D) s.1 = f D (ExtSimplex.map φ.unop.toOrderHom s).1)
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    let E := (C.ends D).withEndFactor ((C.ends D).movedFactor (f D) w)
    IsPlanePlaced (E.timedFrame R₀ a₀ fun _ ↦ 1).centre (E.timedFrame R₀ a₀ fun _ ↦ 1).plane
      ((E.timedFrame R₀ a₀ fun _ ↦ 1).timedHeight ax fun _ ↦ 0) (J D))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    dualGraph ((C.isDualEnds D).withMovedFactor (hf D) (hpos D) w) C.action (hplaced w D)
      (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem _ D) (C.isSource _ D) ∈ Z.obj L)

/-- **The graphs at the time one with moved factor** over the given intervals. -/
def factorMove : GraphChoice S ax where
  intervals _ D := J D
  centre _ D := (C.ends D).centre
  plane _ D := (C.ends D).plane
  height w D := (((C.ends D).withEndFactor ((C.ends D).movedFactor (f D) w)).timedFrame R₀ a₀
    fun _ ↦ 1).timedHeight ax fun _ ↦ 0
  source _ D := C.source (fun _ ↦ 1) D
  point := C.point
  point_mem _ D := C.point_mem (fun _ ↦ 1) D
  isPlaneField _ D := (C.isDualEnds D).isPlaneField
  contDiff_centre _ D := (C.isDualEnds D).contDiff_centre
  contDiff_height w D := (((C.isDualEnds D).withMovedFactor (hf D) (hpos D) w
    ).isStraightFrame_timedFrame _).contDiff_timedHeight ax _
  placed w D := hplaced w D
  action := C.action
  share _ _ := 0
  isSource _ D := C.isSource _ D
  mem := hmem
  share_congr _ _ _ _ := rfl
  share_natural _ _ _ _ := rfl
  congr w D D' h := by
    obtain ⟨-, hs, hp⟩ := C.congr h
    obtain ⟨hJ, hf'⟩ := congr₁ h
    refine ⟨hJ, hs _, fun s ↦ ⟨(hp s).1, congrArg (fun G ↦ G.centre 0) (hp s).2,
      congrArg (fun G ↦ G.plane 0) (hp s).2, StraightFrame.timedHeight_congr
        (DualEnds.fieldsAt_congr _ _ _ _ (DualEnds.fixed_withEndFactor_congr (hp s).2 ?_) rfl)
        rfl ax⟩⟩
    have := congrArg (fun G ↦ G.endFactor 0) (hp s).2
    simp only [DualEnds.fixed] at this
    simp only [DualEnds.movedFactor, hf' s, this]
  natural φ w D := by
    obtain ⟨-, hs, hp⟩ := C.natural φ D
    obtain ⟨hJ, hf'⟩ := natural₁ φ D
    refine ⟨hJ, hs (fun _ ↦ 1), fun s ↦ ⟨(hp s).1, congrArg (fun G ↦ G.centre 0) (hp s).2,
      congrArg (fun G ↦ G.plane 0) (hp s).2, StraightFrame.timedHeight_congr
        (DualEnds.fieldsAt_congr _ _ _ _ (DualEnds.fixed_withEndFactor_congr (hp s).2 ?_) ?_)
        ?_ ax⟩⟩
    · have := congrArg (fun G ↦ G.endFactor 0) (hp s).2
      simp only [DualEnds.fixed] at this
      simp only [DualEnds.movedFactor, hf' s, this, vertexRamp_comp]
      rfl
    · simp [StraightFrame.moveTime, acrossScale_one]
    · simp [StraightFrame.moveTime, acrossScale_zero]

variable {L : SimplexCategoryᵒᵖ}

/-- **At the time one its height is the model at the end with the new factor.** -/
theorem height_factorMove_one (D : S.Data L) (s : ExtSimplex L.unop.len)
    (y : Fin (k + n) → ℝ) :
    let E := C.ends D
    let z := y - E.centre s.1
    let B := dualRows (R₀ a₀) (E.endFraming s.1)
    let r := z - (E.endFraming s.1 * B) *ᵥ z
    (C.factorMove J f hf hpos congr₁ natural₁ hplaced hmem).height (fun _ ↦ 1) D (y, s.1) =
      E.endProfile (y ax, s.1) + f D s.1 / 2 * (r ⬝ᵥ E.endProduct s.1 *ᵥ r -
        E.endScale s.1 * (B *ᵥ z ⬝ᵥ B *ᵥ z - (B *ᵥ z) (Fin.last i) * (B *ᵥ z) (Fin.last i))) := by
  have e : (C.ends D).movedFactor (f D) (fun _ ↦ 1) s.1 = f D s.1 := by
    simp [DualEnds.movedFactor, vertexRamp_one]
  refine (((C.isDualEnds D).withMovedFactor (hf D) (hpos D) _).timedHeight_one _
    (DualEnds.contDiff_moveTime _) (by simp [StraightFrame.moveTime, acrossScale_one]) ax y).trans ?_
  simp only [DualEnds.withEndFactor, e]

/-- **It starts at graphs with the move at the time one over the intervals.** -/
theorem graph_factorMove_zero (Φ : GraphChoice S ax) (D : S.Data L)
    (hI : Φ.intervals (fun _ ↦ 1) D = J D)
    (hsource : Φ.source (fun _ ↦ 1) D = C.source (fun _ ↦ 1) D) (hα : Φ.action = C.action)
    (hshare : Φ.share (fun _ ↦ 1) D = 0)
    (h : ∀ s : ExtSimplex L.unop.len, Φ.point D s = C.point D s ∧
      Φ.centre (fun _ ↦ 1) D s.1 = (C.ends D).centre s.1 ∧
      Φ.plane (fun _ ↦ 1) D s.1 = (C.ends D).plane s.1 ∧
      ∀ y, Φ.height (fun _ ↦ 1) D (y, s.1) =
        C.toGraphChoice.height (fun _ ↦ 1) D (y, s.1)) :
    Φ.graph (fun _ ↦ 1) D =
      (C.factorMove J f hf hpos congr₁ natural₁ hplaced hmem).graph (fun _ ↦ 0) D :=
  GraphChoice.graph_eq_graph hI hsource hα hshare fun s ↦
    ⟨(h s).1, (h s).2.1, (h s).2.2.1, fun y ↦ ((h s).2.2.2 y).trans
      (StraightFrame.timedHeight_congr (DualEnds.fieldsAt_congr _ _ _ _
        (by
          show _ = ((C.ends D).withEndFactor _).fixed s.1
          simp [DualEnds.fixed, DualEnds.withEndFactor, DualEnds.movedFactor, vertexRamp_zero])
        rfl) rfl ax y)⟩

end DualChoice

/-- **Chosen graphs which start at the ends of others keep reached deformations.** -/
theorem SimplexData.Stage.IsReached.joinGraphs {V X : Type} [TopologicalSpace V]
    [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
    {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
    {S : SimplexData (Z : SSet)} {ax : Fin (k + n)} {f₀ : S.Stage} {Φ Ψ : GraphChoice S ax}
    (hreach : SimplexData.Stage.IsReached f₀ Φ.stage)
    (h : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L),
      Φ.graph (fun _ ↦ 1) D = Ψ.graph (fun _ ↦ 0) D) :
    SimplexData.Stage.IsReached f₀ Ψ.stage :=
  hreach.step fun _ D ↦
    (Φ.toSimplex_stage _ D).trans ((h D).trans (Ψ.toSimplex_stage _ D).symm)

end TangleGeneral.Higher

end
