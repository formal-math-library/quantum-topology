import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomProducerEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndInstance
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkMove
import Canon.TangleGeneral.Higher.Proofs.Meets.TopTail

/-!
# The chain of deformations at the top axis

At the top axis graphs which a deformation reaches are led on by moving their marks to those at
the end, by the straight move of frames with these fields, by walls coming in and by moving the
values to those of the starts.  Each of these starts where the one before ends, so all stay
reached.  A front normalised by its zoom with scaled weights ends at fields at the end.

## Main results

* `TangleGeneral.Higher.SimplexData.Stage.IsReached.topChain`: **the chain is reached.**
* `TangleGeneral.Higher.FrameChoice.weightedZoom_end_meetEndFields`: **the end of a zoomed front.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open CobordismLow.Sites (pairProfile)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ι : Type} [Fintype ι] {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {R₀ : ι → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ}
  {ax : Fin (k + (n + 1))} {G : GraphChoice S ax} {T : TopMove S k n}

/-- **The chain at the top axis is reached**: from reached graphs through the move of their marks,
the straight move of the fields at the end, walls in and moving values. -/
theorem SimplexData.Stage.IsReached.topChain {f₀ : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ G.stage) (hone : ∃ i, g i = 1)
    (h : IsTopMove G g T)
    (hmove : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      G.valuedGraph (h.values hone) w D ∈ Z.obj L)
    (C : FrameChoice S ax fun D ↦ (T.endFields D).readSlopes R₀)
    (hF : ∀ {L} (D : S.Data L), IsTopFields R₀ (T.endFields D))
    (hframe : ∀ {L} (D : S.Data L), C.frame D = (T.endFields D).frame R₀)
    (hI : ∀ {L} (D : S.Data L), C.intervals D = G.intervals (fun _ ↦ 1) D)
    (hsource : ∀ {L} (D : S.Data L),
      C.source D = changeValues (h.values hone (fun _ ↦ 1) D) (G.source (fun _ ↦ 1) D))
    (hpoint : ∀ {L} (D : S.Data L) s, C.point D s = G.point D s) (haction : C.action = G.action)
    (hshare : ∀ {L} (D : S.Data L), G.share (fun _ ↦ 1) D = 0)
    (hcentre : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      G.centre (fun _ ↦ 1) D s.1 = (T.fields D).centre s.1)
    (hplane : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) y,
      G.plane (fun _ ↦ 1) D s.1 y = y ↔ (T.fields D).plane s.1 y = y)
    (hheight : ∀ {L} (D : S.Data L) y (s : ExtSimplex L.unop.len) z,
      y - (T.fields D).centre s.1 = (T.endFields D).framing s.1 *ᵥ z →
        G.height (fun _ ↦ 1) D (y, s.1) = (T.fields D).profile (y ax, s.1) + 1 / 2 *
          (((T.endFields D).framing s.1 *ᵥ z) ⬝ᵥ
            (T.fields D).hessian s.1 *ᵥ ((T.endFields D).framing s.1 *ᵥ z)))
    (M : IntervalMove C.toGraphChoice.heldEnd)
    (hfrom : ∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 0) D = C.intervals D)
    (f : ∀ {L : SimplexCategoryᵒᵖ}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
      C(ExtSimplex L.unop.len × Mark k (n + 1), Mark k (n + 1)))
    (hcongr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
      S.toSimplex D = S.toSimplex D' → f w D = f w D')
    (hnat : ∀ {L L'} (φ : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
      (s : ExtSimplex L'.unop.len) v, f (w ∘ φ.unop.toOrderHom) (S.comap φ D) (s, v) =
        f w D (ExtSimplex.map φ.unop.toOrderHom s, v))
    (hvalues : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      M.toGraphChoice.valuedGraph f w D ∈ Z.obj L)
    (hzero : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L) (s : ExtSimplex L.unop.len),
      f (fun _ ↦ 0) D (s, M.toGraphChoice.sourceMark D s) = M.toGraphChoice.sourceMark D s) :
    SimplexData.Stage.IsReached f₀ (M.toGraphChoice.valuedChoice f hcongr hnat hvalues).stage := by
  let G' := G.valuedChoice (h.values hone) (h.values_congr hone) (h.values_natural hone) hmove
  have hG' : SimplexData.Stage.IsReached f₀ G'.stage :=
    h.isReached hone hreach (fun _ D ↦ G.toSimplex_stage _ D) hmove
  refine (hG'.straightWallsIn C (fun D ↦ (G'.toSimplex_stage _ D).trans ?_) M hfrom).valued
    M.toGraphChoice f hcongr hnat hvalues hzero fun _ D ↦ M.toGraphChoice.toSimplex_stage _ D
  exact GraphChoice.graph_eq_topFrameGraph C hF hframe G' _ D (hI D).symm (hsource D).symm
    (fun s ↦ (hpoint D s).symm) haction.symm (hshare D) (hcentre D) (hplane D) (hheight D)

section Front

variable {ι₁ : Type} [Fintype ι₁] (K : CoordinateFactors k (n + 1) S)
  (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ)
  (hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D))
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι₁ →
    Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ} (C₁ : FrameChoice S ax R)
  (hne : ∀ {L} (D : S.Data L) u,
    (C₁.frame D).lift u (dualRow ((C₁.frame D).rows u) (Fin.last (n + 1))) ax ≠ 0)
  (hneg : ∀ {L} (D : S.Data L) u, (C₁.frame D).endSlope u < 0)
  (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    C₁.point D s = euclidVectorL (k + (n + 1 + 1)) (base D s.1))

/-- **A front normalised by its zoom ends at fields at the end**: at one the centre, the plane and
the height are those of the fields over parameters of a meet spanning the zoomed plane. -/
theorem FrameChoice.weightedZoom_end_meetEndFields (hax : ax = Fin.last (k + n))
    (hcubic : ∀ {L} (D : S.Data L) u X, (C₁.frame D).model (X, u) = inflectionCubic
      ((C₁.frame D).endInflection u) ((C₁.frame D).endValue u) ((C₁.frame D).endSlope u) X)
    (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint).labelled w D ∈
        Z.obj L)
    {κ : Type} [Fintype κ] {g₀ : κ → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    (hone : ∃ a, g₀ a = 1) {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (z : (meetFrameSet (Fin.last (n + 1)) g₀ : SSet.{0}).obj L)
    (P : (Fin (L.unop.len + 1) → ℝ) → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (q : (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (hcentre : ∀ s : ExtSimplex L.unop.len,
      (C₁.frame D).centre s.1 ax = (C₁.frame D).endInflection s.1)
    (hP : ∀ (s : ExtSimplex L.unop.len) y,
      P s.1 y = y ↔ ∃ x, startDir (smoothPoint z s).1 x = y)
    (hrange : ∀ (s : ExtSimplex L.unop.len) y,
      zoomedPlane (fun w ↦ (horizontalFactor (K.factor D w))⁻¹) (C₁.frame D).plane s.1 y = y ↔
        ∃ x, startDir (smoothPoint z s).1 x = y) :
    let G := ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint)
      |>.toGraphChoice hzoom
    let E := meetEndFields hone z (C₁.frame D).normalised
      (fun w ↦ horizontalFactor (K.factor D w)) P q
    ∀ s : ExtSimplex L.unop.len, G.centre (fun _ ↦ 1) D s.1 = E.centre s.1 ∧
      (∀ y, G.plane (fun _ ↦ 1) D s.1 y = y ↔ E.plane s.1 y = y) ∧
      ∀ y, G.height (fun _ ↦ 1) D (y, s.1) =
        E.profile (y ax, s.1) + 1 / 2 * (y ⬝ᵥ E.hessian s.1 *ᵥ y) := by
  subst hax
  intro G E s
  obtain ⟨h₀, h₁, h₂⟩ :=
    C₁.weightedZoom_end K base hbase hne hneg hcubic hpoint D s (hcentre s)
  refine ⟨h₀, fun y ↦ ?_, fun y ↦ (h₂ y).2.trans ?_⟩
  · refine Iff.trans ?_ (hP s y).symm
    rw [← hrange s y]
    exact Iff.of_eq (congrArg (fun A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] _ ↦ A y = y) h₁)
  · simp only [E, meetEndFields, StraightFrame.zoomedFields, toSimplex_val,
      StraightFrame.dotProduct_zoomedHessian]
    simp [horizontalFactor, StraightFrame.zoomRead, scaleCoords_apply, div_eq_inv_mul, Pi.mul_def]

end Front

end TangleGeneral.Higher

end
