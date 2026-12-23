import Canon.TangleGeneral.Higher.Proofs.Birth.CovectorMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.RestartKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StartChain

/-!
# The stages before a move of framings keep the part at the births

Raising the weight of the model with factors at the end of chosen graphs, moving the covectors and
restarting at the start of a move of framings all pass through frames restarted at the start with
some factor, whose axes and profiles agree.  So these stages stay in the new middle of the part at
the births where the marks at the end of the graphs read the coordinates of the start and the second
derivatives along the axis are allowed: over the weight at the end with the old covectors, over the
factor of the move with covectors on the way and at the restarted frame with the new ones.

## Main results

* `TangleGeneral.Higher.DualChoice.raisedGraph_mem`: **the raise keeps the part.**
* `TangleGeneral.Higher.DualChoice.covectorGraph_mem_of_end`, `covectorGraph_mem`: **so do the
  covectors.**
* `TangleGeneral.Higher.DualChoice.restartGraph_mem`: **so does the restart.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Heights

variable {k n i l : ℕ} {ax : Fin (k + n)}

/-- **The raised model has at each time the height of the model with the weight there.** -/
theorem DualFields.timedHeight_raised_weightedFrame (F : DualFields k n i l)
    (σ : (Fin (l + 1) → ℝ) → ℝ) (e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ)
    (m M : (Fin (l + 1) → ℝ) → ℝ) (w : Fin (l + 1) → ℝ) (y : Fin (k + n) → ℝ)
    (u : Fin (l + 1) → ℝ) :
    ((F.weightedFrame σ e m).raised M).timedHeight ax w (y, u) =
      (F.weightedFrame σ e fun v ↦ (1 - pieceClock 0 (StraightFrame.moveTime w v)) * m v +
        pieceClock 0 (StraightFrame.moveTime w v) * M v).timedHeight ax w (y, u) := by
  have haxis : ∀ (B : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (c : ℝ),
      straightPathAxis B (dualRow B (Fin.last i)) c = dualRow B (Fin.last i) := fun B c ↦ by
    rw [straightPathAxis]
    module
  simp only [DualFields.timedHeight_weightedFrame]
  simp only [StraightFrame.timedHeight, StraightFrame.profileAt, StraightFrame.formAt,
    StraightFrame.raised, DualFields.weightedFrame, DualFields.frame, straightPathForm, haxis,
    smul_smul, ← add_smul]
  ring

/-- **The restarted frame with a factor starts at the model with factors and that weight.** -/
theorem DualEnds.timedHeight_zero_restartFrame {ι : Type} [Fintype ι] (E : DualEnds k n i l)
    (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι) (σ : (Fin (l + 1) → ℝ) → ℝ)
    {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ} (μ : (Fin (l + 1) → ℝ) → ℝ) (s : ExtSimplex l)
    (he : ∀ b, 0 < e s.1 b) (w : Fin (l + 1) → ℝ) (y : Fin (k + n) → ℝ) :
    (((E.withStartFactor μ).fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).timedHeight ax
        (fun _ ↦ 0) (y, s.1) =
      ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).weightedFrame σ e μ).timedHeight ax w (y, s.1) := by
  rw [StraightFrame.timedHeight_zero, DualFields.timedHeight_weightedFrame,
    dualRow_diagonal_mul he, birthModelForm_smul_axis _ _ _ (inv_ne_zero (he _).ne')]
  rfl

/-- **Its form there is the factor times the model with factors and the weight one.** -/
theorem DualEnds.formAt_zero_restartFrame {ι : Type} [Fintype ι] (E : DualEnds k n i l)
    (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι) (σ : (Fin (l + 1) → ℝ) → ℝ)
    {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ} {u : Fin (l + 1) → ℝ} (he : ∀ b, 0 < e u b)
    (τ : ℝ) :
    ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).formAt 0 u = E.startFactor u •
      ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).weightedFrame σ e fun _ ↦ 1).formAt τ u := by
  simp only [StraightFrame.formAt, DualFields.weightedFrame, DualFields.restartFrame,
    DualFields.frame, straightPathForm, straightPathAxis, pieceClock_zero, ← add_smul,
    sub_add_cancel, sub_zero, one_smul, zero_smul, add_zero, dualRow_diagonal_mul he,
    birthModelForm_smul_axis _ _ _ (inv_ne_zero (he _).ne')]
  rfl

end Heights

variable {k n i : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  {hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP)}
  {S : SimplexData ((birthPart π p (IsPairClass g i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d :
      ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet)}
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}

namespace DualChoice

variable (C : DualChoice S ax R₀ a₀) (Φ : GraphChoice S ax)
  (σ : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (e : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (i + 1) → ℝ)
  (m : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (Q : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
  (hσ : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (σ D) ∧ ∀ u, 0 < σ D u)
  (he : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (e D) ∧ ∀ u b, 0 < e D u b)
  (hm : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (m D) ∧ ∀ u, 0 < m D u)
  (hQ : ∀ {L} (D : S.Data L) u, Q D u * Q D u = Q D u ∧
    (Q D u)ᵀ * (C.ends D).startProduct u = (C.ends D).startProduct u * Q D u ∧
    (C.ends D).startRows u * Q D u = (C.ends D).startRows u)
  (hsmall : ∀ {L} (D : S.Data L) u, σ D u ≤ slopeScale
    (fun a ↦ diagonal (e D u)⁻¹ * (R₀ a * Q D u * orthoBasis ((C.ends D).startProduct u)))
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
  (hα : Φ.action = markTwistAction k n)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 0 < n) (hp : (p : ℕ) = i)
  (hax : (ax : ℕ) + 1 = k + n)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hle : memberwiseSub (HasBirthFormNear p (IsPairClass g i)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
    ∀ y, (R₀ a₀ *ᵥ y) a = y r)
  (hkeep : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len), R₀ a₀ * Q D s.1 = R₀ a₀)
  {a : ∀ {L}, S.Data L → ExtSimplex L.unop.len → ℝ}
  {ℓ₀ ℓ₁ : ∀ {L}, S.Data L → ExtSimplex L.unop.len → Fin (n + 1) → Fin (k + n) → ℝ}
  {t : ∀ {L}, S.Data L → ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ}
  (hsrc : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) v,
    (pathStart (markProj π (Mark k n))
      ((Φ.source (fun _ ↦ 1) D).label ⟨(Φ.point D s, s), Φ.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, (C.ends D).plane s.1 x = x ∧
        euclidVectorL (k + (n + 1)) (slopeLift ax (a D s) *ᵥ x) = v)
  (hprod : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) x x',
    (C.ends D).plane s.1 x = x → (C.ends D).plane s.1 x' = x' →
      weightedDot ((Φ.source (fun _ ↦ 1) D).label
          ⟨(Φ.point D s, s), Φ.point_mem _ D s⟩).1.1.2.2.1
        (slopeLift ax (a D s) *ᵥ x) (slopeLift ax (a D s) *ᵥ x') =
        orthoRead ((C.ends D).startProduct s.1) x ⬝ᵥ orthoRead ((C.ends D).startProduct s.1) x')
  (hcov : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) b x, (C.ends D).plane s.1 x = x →
    ((Φ.source (fun _ ↦ 1) D).label ⟨(Φ.point D s, s), Φ.point_mem _ D s⟩).1.1.2.1 b ⬝ᵥ
      (slopeLift ax (a D s) *ᵥ x) = ℓ₀ D s b ⬝ᵥ orthoRead ((C.ends D).startProduct s.1) x)
  (hwt : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    ((Φ.source (fun _ ↦ 1) D).label ⟨(Φ.point D s, s), Φ.point_mem _ D s⟩).1.1.2.2.2 = t D s)

include hα hπ hn hp hax hBP hle hall hR₀ hkeep hsrc hprod hcov hwt

/-- **The raise keeps the part**, to weights at least those at the end, when over those the second
derivatives along the axis are allowed for the model with factors. -/
theorem raisedGraph_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (hplaced₁ : IsPlanePlaced (C.weightedFrameAt σ e m D).centre
      (C.weightedFrameAt σ e m D).plane
      (((C.weightedFrameAt σ e m D).raised (C.ends D).startFactor).timedHeight ax w)
      (Φ.intervals (fun _ ↦ 1) D))
    (hweight : ∀ s : ExtSimplex L.unop.len, m D s.1 ≤ (C.ends D).startFactor s.1)
    (hbd : ∀ (s : ExtSimplex L.unop.len) Y,
      ((C.restartFrameAt σ e D).axisPoint ax 1 Y s.1, s) ∈ boxFamily (Φ.intervals (fun _ ↦ 1) D) →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ (C.ends D).startProfile (X, s.1)) Y),
        (s, c / m D s.1) ∈
          (C.weightedFrameAt σ e (fun _ _ ↦ 1) D).boundSet ax g (ℓ₀ D) (t D)) :
    let W := C.weightedChoice Φ σ e m Q hσ he hm hQ hsmall hσe hσe' hmc hmn hend hshare
    frameGraph ((W.isStraightFrame D).raised (C.isDualEnds D).contDiff_startFactor
        (C.isDualEnds D).startFactor_pos) hplaced₁ W.action (W.source D) (W.point D)
        (W.point_mem D) (W.isSource D) ∈
      (birthPart π p (IsPairClass g i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  intro W
  let c : (Fin (L.unop.len + 1) → ℝ) → ℝ := fun u ↦ pieceClock 0 (StraightFrame.moveTime w u)
  let μ : (Fin (L.unop.len + 1) → ℝ) → ℝ := fun u ↦
    (1 - c u) * m D u + c u * (C.ends D).startFactor u
  have hcd : ContDiff ℝ ∞ c := (contDiff_pieceClock 0).comp (DualEnds.contDiff_moveTime w)
  have hμ : ContDiff ℝ ∞ μ := ((contDiff_const.sub hcd).mul (hm D).1).add
    (hcd.mul (C.isDualEnds D).contDiff_startFactor)
  have hμ₀ : ∀ u, 0 < μ u := fun u ↦ (convex_Ioi (0 : ℝ)) ((hm D).2 u)
    ((C.isDualEnds D).startFactor_pos u) (sub_nonneg.2 (pieceClock_mem 0 _).2)
    (pieceClock_mem 0 _).1 (sub_add_cancel 1 _)
  have hE := (C.isDualEnds D).withStartFactor hμ hμ₀
  have hF := hE.isStraightFrame_restart (hσ D).1 (hσ D).2 (he D).1 (he D).2 (hQ D) (hsmall D)
  have hheight : ∀ y (s : ExtSimplex L.unop.len),
      ((((C.ends D).withStartFactor μ).fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame (σ D)
          (e D)).timedHeight ax (fun _ ↦ 0) (y, s.1) =
        ((C.weightedFrameAt σ e m D).raised (C.ends D).startFactor).timedHeight ax w (y, s.1) :=
    fun y s ↦ ((C.ends D).timedHeight_zero_restartFrame R₀ a₀ (σ D) μ s ((he D).2 s.1) w y).trans
      (DualFields.timedHeight_raised_weightedFrame _ _ _ _ _ w y s.1).symm
  have hJ := hplaced₁.congr
    (((W.isStraightFrame D).raised (C.isDualEnds D).contDiff_startFactor
      (C.isDualEnds D).startFactor_pos).contDiff_timedHeight ax w)
    (hF.contDiff_timedHeight ax _) (fun _ ↦ rfl) (fun _ ↦ rfl) hheight
  have hrd : ∀ s : ExtSimplex L.unop.len, (C.weightedFrameAt σ e (fun _ _ ↦ 1) D).read s.1 =
      orthoRead ((C.ends D).startProduct s.1) := fun s ↦
    congrArg orthoRead (DualEnds.fieldsAt_zero_eq (C.isDualEnds D) s.1).2
  have key := hE.restartGraph_mem (hs := hs) hπ hn hp hax hBP hle hall hR₀ (hσ D) (he D) (hQ D)
    (hsmall D) (hkeep D) hJ (Φ.point D) (Φ.point_mem (fun _ ↦ 1) D)
    (fun s ↦ W.isSource D s) (ρ₀ := (Φ.graph (fun _ ↦ 1) D).1) (hm D)
    (Φ.graph (fun _ ↦ 1) D).2 rfl ?_
    (C.isStraightFrame_weightedFrameAt σ e (fun _ _ ↦ 1) Q hσ he
      (fun _ ↦ ⟨contDiff_const, fun _ ↦ one_pos⟩) hQ hsmall D)
    (fun _ ↦ ⟨rfl, rfl, rfl⟩) (m := fun s ↦ μ s.1) (fun s ↦ hμ₀ s.1) (fun s ↦ ?_) (hsrc D)
    (fun s x x' hx hx' ↦ by rw [hrd]; exact hprod D s x x' hx hx')
    (fun s b x hx ↦ by rw [hrd]; exact hcov D s b x hx) (hwt D) (fun s Y hY c' hc' ↦ ?_)
  · refine (congrArg (fun ν ↦ ν ∈ _) ?_).mp key
    rw [show W.action = markTwistAction k n from hα]
    exact planeGraphLabelled_congr (hU' := fun q ↦ W.isSource D q.1.2)
      (planeGraphBordism_congr _ _ _ _ _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) hheight rfl) rfl rfl rfl
  · refine Set.ext fun x ↦ ?_
    show x ∈ planeGraphSet _ _ _ _ ↔ x ∈ planeGraphSet _ _ _ _
    simp only [planeGraphSet, mem_ofPred_eq, (hend D x.2.2).1, (hend D x.2.2).2.1,
      ← (hend D x.2.2).2.2, DualEnds.withStartFactor]
    exact Iff.of_eq (by
      simp only [← (C.ends D).timedHeight_zero_restartFrame R₀ a₀ (σ D) (m D) x.2.2
        ((he D).2 _) (fun _ ↦ 0), weightedFrameAt]
      rfl)
  · have h₀ : StraightFrame.moveTime (fun _ ↦ (0 : ℝ)) s.1 = 0 := by
      simp [StraightFrame.moveTime, acrossScale_zero]
    rw [h₀]
    exact ((C.ends D).withStartFactor μ).formAt_zero_restartFrame R₀ a₀ (σ D) ((he D).2 s.1) 0
  · have hle' : m D s.1 ≤ μ s.1 := by
      have := mul_le_mul_of_nonneg_left (hweight s)
        (pieceClock_mem 0 (StraightFrame.moveTime w s.1)).1
      simp only [μ, c]
      linarith
    have hq : 1 ≤ μ s.1 / m D s.1 := (one_le_div ((hm D).2 _)).2 hle'
    have e₁ : c' / μ s.1 = c' / (μ s.1 / m D s.1) / m D s.1 := by
      field_simp [((hm D).2 s.1).ne']
    rw [e₁]
    refine hbd s Y hY _ ?_
    rcases mem_uIcc.1 hc' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mem_uIcc.2 (.inl ⟨div_nonneg h₁ (zero_le_one.trans hq), (div_le_self h₁ hq).trans h₂⟩)
    · refine mem_uIcc.2 (.inr ⟨h₁.trans ?_,
        div_nonpos_of_nonpos_of_nonneg h₂ (zero_le_one.trans hq)⟩)
      rw [le_div_iff₀ (zero_lt_one.trans_le hq)]
      exact mul_le_of_one_le_right h₂ hq

variable
  (hplaced₁ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    IsPlanePlaced (C.weightedFrameAt σ e m D).centre (C.weightedFrameAt σ e m D).plane
      (((C.weightedFrameAt σ e m D).raised (C.ends D).startFactor).timedHeight ax w)
      (Φ.intervals (fun _ ↦ 1) D))
  (hmem₁ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    let W := C.weightedChoice Φ σ e m Q hσ he hm hQ hsmall hσe hσe' hmc hmn hend hshare
    frameGraph ((W.isStraightFrame D).raised (C.isDualEnds D).contDiff_startFactor
        (C.isDualEnds D).startFactor_pos) (hplaced₁ w D) W.action (W.source D) (W.point D)
      (W.point_mem D) (W.isSource D) ∈
      (birthPart π p (IsPairClass g i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L)
  (ℓ : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, Fin (n + 1) → Fin (k + (n + 1)) → ℝ))
  (hnew : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) (b : Fin (n + 1)) x, (b : ℕ) ≤ i →
    (C.ends D).plane s.1 x = x → ℓ D s b ⬝ᵥ (slopeLift ax (a D s) *ᵥ x) =
      ℓ₁ D s b ⬝ᵥ orthoRead ((C.ends D).startProduct s.1) x)
  (hsame : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) (b : Fin (n + 1)),
    i < (b : ℕ) → ℓ₁ D s b = ℓ₀ D s b)

include hnew hsame

omit hprod hwt hsrc hα hπ hn hp hax hBP hle hall hR₀ hkeep in
/-- The covectors on the way read the coordinates of the start. -/
theorem covectorSource_read {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (s : ExtSimplex L.unop.len) (b : Fin (n + 1)) (x : Fin (k + n) → ℝ)
    (hx : (C.ends D).plane s.1 x = x) :
    ((changeValues (covectorMap i (ℓ D) w) (Φ.source (fun _ ↦ 1) D)).label
        ⟨(Φ.point D s, s), Φ.point_mem (fun _ ↦ 1) D s⟩).1.1.2.1 b ⬝ᵥ
          (slopeLift ax (a D s) *ᵥ x) =
      covectorLine (ℓ₀ D) (ℓ₁ D) (ExtSimplex.stepTime w s) s b ⬝ᵥ
        orthoRead ((C.ends D).startProduct s.1) x := by
  simp only [covectorLine, Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct,
    smul_eq_mul]
  rcases le_or_gt (b : ℕ) i with hb | hb
  · refine (Φ.dotProduct_covectorSource i ℓ w D s hb _).trans ?_
    rw [hnew D s b x hb hx]
    exact congrArg (fun c ↦ (1 - ExtSimplex.stepTime w s) * c + _) (hcov D s b x hx)
  · refine (congrArg (· ⬝ᵥ _) (if_neg (not_le.2 hb))).trans ((hcov D s b x hx).trans ?_)
    rw [hsame D s b hb]
    ring

/-- **Moving the covectors keeps the part**, at the end of graphs which is the start of the
restarted frame, when on the way the second derivatives over the factor are allowed for the model with
factors. -/
theorem covectorGraph_mem_of_end {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (hshare : Φ.share (fun _ ↦ 1) D = 0)
    (hend₁ : ∀ s : ExtSimplex L.unop.len,
      (C.restartFrameAt σ e D).centre s.1 = Φ.centre (fun _ ↦ 1) D s.1 ∧
        (C.restartFrameAt σ e D).plane s.1 = Φ.plane (fun _ ↦ 1) D s.1 ∧
        ∀ y, (C.restartFrameAt σ e D).timedHeight ax (fun _ ↦ 0) (y, s.1) =
          Φ.height (fun _ ↦ 1) D (y, s.1))
    (hσ : ContDiff ℝ ∞ (σ D) ∧ ∀ u, 0 < σ D u)
    (he : ContDiff ℝ ∞ (e D) ∧ ∀ u b, 0 < e D u b)
    (hQ : ∀ u, Q D u * Q D u = Q D u ∧
      (Q D u)ᵀ * (C.ends D).startProduct u = (C.ends D).startProduct u * Q D u ∧
      (C.ends D).startRows u * Q D u = (C.ends D).startRows u)
    (hsmall : ∀ u, σ D u ≤ slopeScale
      (fun a ↦ diagonal (e D u)⁻¹ * (R₀ a * Q D u * orthoBasis ((C.ends D).startProduct u)))
      (diagonal (e D u) * ((C.ends D).startRows u * orthoBasis ((C.ends D).startProduct u))))
    {H : StraightFrame k n i L.unop.len}
    {R' : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    (hH : IsStraightFrame R' H)
    (hHeq : H = ((C.ends D).fieldsAt (fun _ ↦ 0) R₀ a₀).weightedFrame (σ D) (e D) fun _ ↦ 1)
    (hbd : ∀ (s : ExtSimplex L.unop.len), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ Y,
      ((C.restartFrameAt σ e D).axisPoint ax 1 Y s.1, s) ∈ boxFamily (Φ.intervals (fun _ ↦ 1) D) →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ (C.ends D).startProfile (X, s.1)) Y),
        (s, c / (C.ends D).startFactor s.1) ∈
          H.boundSet ax g (covectorLine (ℓ₀ D) (ℓ₁ D) τ) (t D)) :
    Φ.covectorGraph i ℓ w D ∈
      (birthPart π p (IsPairClass g i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  subst hHeq
  have hE := C.isDualEnds D
  have hF := hE.isStraightFrame_restart hσ.1 hσ.2 he.1 he.2 hQ hsmall
  have hJ := (Φ.placed (fun _ ↦ 1) D).congr (Φ.contDiff_height (fun _ ↦ 1) D)
    (hF.contDiff_timedHeight ax _) (c' := (C.restartFrameAt σ e D).centre)
    (P' := (C.restartFrameAt σ e D).plane) (fun s ↦ (hend₁ s).1) (fun s ↦ (hend₁ s).2.1)
    fun y s ↦ (hend₁ s).2.2 y
  have hrd : ∀ s : ExtSimplex L.unop.len,
      (((C.ends D).fieldsAt (fun _ ↦ 0) R₀ a₀).weightedFrame (σ D) (e D) fun _ ↦ 1).read s.1 =
        orthoRead ((C.ends D).startProduct s.1) := fun s ↦
    congrArg orthoRead (DualEnds.fieldsAt_zero_eq (C.isDualEnds D) s.1).2
  have hU : ∀ s : ExtSimplex L.unop.len, IsSourcePlane ((C.restartFrameAt σ e D).plane s.1) ax
      (pathStart (markProj π (Mark k n)) ((Φ.covectorSource i ℓ w D).label
        ⟨(Φ.point D s, s), Φ.point_mem_covectorSource i ℓ w D s⟩)) := fun s ↦
    (hend₁ s).2.1.symm ▸ Φ.isSource_covectorSource i ℓ w D s
  have key := hE.restartGraph_mem (hs := hs) hπ hn hp hax hBP hle hall hR₀ hσ he hQ hsmall
    (hkeep D) hJ (Φ.point D) (Φ.point_mem_covectorSource i ℓ w D) hU
    (ρ₀ := (Φ.graph (fun _ ↦ 1) D).1)
    (m₀ := (C.ends D).startFactor) ⟨hE.contDiff_startFactor, hE.startFactor_pos⟩
    (Φ.graph (fun _ ↦ 1) D).2 rfl ?_ hH
    (fun _ ↦ ⟨rfl, rfl, rfl⟩) (m := fun s ↦ (C.ends D).startFactor s.1)
    (fun s ↦ hE.startFactor_pos s.1) (fun s ↦ ?_) (hsrc D)
    (fun s x x' hx hx' ↦ by rw [hrd]; exact hprod D s x x' hx hx')
    (ℓ := fun s ↦ covectorLine (ℓ₀ D) (ℓ₁ D) (ExtSimplex.stepTime w s) s)
    (fun s b x hx ↦ by
      rw [hrd]
      exact C.covectorSource_read (hs := hs) Φ hcov ℓ hnew hsame w D s b x hx)
    (hwt D) (fun s Y hY c hc ↦ hbd s _ (stepTime_mem w s) Y hY c hc)
  · refine (congrArg (fun ν ↦ ν ∈ _) ?_).mp key
    rw [GraphChoice.covectorGraph, hα]
    exact planeGraphLabelled_congr
      (hU' := fun q ↦ Φ.isSource_covectorSource i ℓ w D q.1.2)
      (planeGraphBordism_congr _ _ _ _ _ _ _ _ (fun s ↦ (hend₁ s).1) (fun s ↦ (hend₁ s).2.1)
        (fun y s ↦ (hend₁ s).2.2 y) rfl) rfl rfl hshare.symm
  · refine Set.ext fun x ↦ ?_
    show x ∈ planeGraphSet _ _ _ _ ↔ x ∈ planeGraphSet _ _ _ _
    simp only [planeGraphSet, mem_ofPred_eq]
    rw [← (hend₁ x.2.2).1, ← (hend₁ x.2.2).2.1, ← (hend₁ x.2.2).2.2]
    rfl
  · have h₀ : StraightFrame.moveTime (fun _ ↦ (0 : ℝ)) s.1 = 0 := by
      simp [StraightFrame.moveTime, acrossScale_zero]
    rw [h₀]
    exact (C.ends D).formAt_zero_restartFrame R₀ a₀ (σ D) (he.2 s.1) 0

/-- **So moving the covectors of the raised graphs keeps the part.** -/
theorem covectorGraph_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (hbd : ∀ (s : ExtSimplex L.unop.len), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ Y,
      ((C.restartFrameAt σ e D).axisPoint ax 1 Y s.1, s) ∈ boxFamily (Φ.intervals (fun _ ↦ 1) D) →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ (C.ends D).startProfile (X, s.1)) Y),
        (s, c / (C.ends D).startFactor s.1) ∈ (C.weightedFrameAt σ e (fun _ _ ↦ 1) D).boundSet ax g
          (covectorLine (ℓ₀ D) (ℓ₁ D) τ) (t D)) :
    (C.raisedChoice Φ σ e m Q hσ he hm hQ hsmall hσe hσe' hmc hmn hend hshare hplaced₁
        hmem₁).toGraphChoice.covectorGraph i ℓ w D ∈
      (birthPart π p (IsPairClass g i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L :=
  C.covectorGraph_mem_of_end (hs := hs)
    (C.raisedChoice Φ σ e m Q hσ he hm hQ hsmall hσe hσe' hmc hmn hend hshare hplaced₁
      hmem₁).toGraphChoice σ e Q hα hπ hn hp hax hBP hle hall hR₀ hkeep hsrc hprod hcov hwt ℓ hnew
    hsame w D rfl
    (fun s ↦ ⟨rfl, rfl, fun y ↦
      (DualFields.timedHeight_raised_weightedFrame_one _ ((he D).2 s.1) y).symm⟩)
    (hσ D) (he D) (hQ D) (hsmall D)
    (C.isStraightFrame_weightedFrameAt σ e (fun _ _ ↦ 1) Q hσ he
      (fun _ ↦ ⟨contDiff_const, fun _ ↦ one_pos⟩) hQ hsmall D) rfl hbd

omit hα in
include m hm hσe hσe' hmc hmn hend hshare hplaced₁ hmem₁ in
/-- **The restarted move keeps the part**, from the values of the moved covectors changed where
they are not read, when second derivatives over the factor are allowed at the restarted frame. -/
theorem restartGraph_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (hplaced : IsPlanePlaced (C.restartFrameAt σ e D).centre (C.restartFrameAt σ e D).plane
      ((C.restartFrameAt σ e D).timedHeight ax w) (C.intervals D))
    (hI : C.intervals D = Φ.intervals (fun _ ↦ 1) D) (hpoint : ∀ s, C.point D s = Φ.point D s)
    (hαC : C.action = markTwistAction k n)
    (hsource : ∃ f : C(ExtSimplex L.unop.len × Mark k n, Mark k n),
      C.source (fun _ ↦ 0) D =
          changeValues f (changeValues (covectorMap i (ℓ D) fun _ ↦ 1) (Φ.source (fun _ ↦ 1) D)) ∧
        ∀ s, let v := ((changeValues (covectorMap i (ℓ D) fun _ ↦ 1)
            (Φ.source (fun _ ↦ 1) D)).label ⟨(Φ.point D s, s), Φ.point_mem _ D s⟩).1.1.2
          f (s, v) = v)
    (hbd : ∀ (s : ExtSimplex L.unop.len) Y,
      ((C.restartFrameAt σ e D).axisPoint ax 1 Y s.1, s) ∈ boxFamily (C.intervals D) →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ (C.ends D).startProfile (X, s.1)) Y),
        (s, c / (C.ends D).startFactor s.1) ∈
          (((C.ends D).unitFactor.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame (σ D) (e D)).boundSet
            ax g (ℓ₁ D) (t D)) :
    frameGraph ((C.isDualEnds D).isStraightFrame_restart (hσ D).1 (hσ D).2 (he D).1 (he D).2
        (hQ D) (hsmall D)) hplaced C.action (C.source (fun _ ↦ 0) D) (C.point D)
        (C.point_mem (fun _ ↦ 0) D) (C.isSource (fun _ ↦ 0) D) ∈
      (birthPart π p (IsPairClass g i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  let R := (C.raisedChoice Φ σ e m Q hσ he hm hQ hsmall hσe hσe' hmc hmn hend hshare hplaced₁
    hmem₁).toGraphChoice
  have hE := C.isDualEnds D
  obtain ⟨f, hf, hfix⟩ := hsource
  -- the marks of the source are those with the covectors moved to the end
  have hlabel : ∀ s, pathStart (markProj π (Mark k n))
        ((C.source (fun _ ↦ 0) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩) =
      pathStart (markProj π (Mark k n))
        ((Φ.source (fun _ ↦ 1) D).label ⟨(Φ.point D s, s), Φ.point_mem _ D s⟩) ∧
    ((C.source (fun _ ↦ 0) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩).1.1.2 =
      ((changeValues (covectorMap i (ℓ D) fun _ ↦ 1) (Φ.source (fun _ ↦ 1) D)).label
        ⟨(Φ.point D s, s), Φ.point_mem _ D s⟩).1.1.2 := fun s ↦ by
    have hq : ∀ (σ σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π (Mark k n))) (fun a ↦ (d.unop a).len) L.unop.len), σ = σ' →
        ∀ o o' h h', o = o' → σ.label ⟨(o, s), h⟩ = σ'.label ⟨(o', s), h'⟩ := by
      rintro σ _ rfl o _ h h' rfl
      rfl
    rw [hq _ _ hf _ _ _ (Φ.point_mem (fun _ ↦ 1) D s) (hpoint s)]
    exact ⟨rfl, hfix s⟩
  have hrd : ∀ s : ExtSimplex L.unop.len,
      (((C.ends D).unitFactor.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame (σ D) (e D)).read s.1 =
        orthoRead ((C.ends D).startProduct s.1) := fun s ↦
    congrArg orthoRead (DualEnds.fieldsAt_zero_eq hE.unitFactor s.1).2
  simp only [hαC]
  refine hE.restartGraph_mem (hs := hs) hπ hn hp hax hBP hle hall hR₀ (hσ D) (he D) (hQ D)
    (hsmall D) (hkeep D) hplaced (C.point D) (C.point_mem (fun _ ↦ 0) D)
    (C.isSource (fun _ ↦ 0) D) (ρ₀ := (R.graph (fun _ ↦ 1) D).1)
    (m₀ := (C.ends D).startFactor) ⟨hE.contDiff_startFactor, hE.startFactor_pos⟩
    (R.graph (fun _ ↦ 1) D).2 hI.symm ?_
    (hE.unitFactor.isStraightFrame_restart (hσ D).1 (hσ D).2 (he D).1 (he D).2 (hQ D) (hsmall D))
    (fun _ ↦ ⟨rfl, rfl, rfl⟩) (m := fun s ↦ (C.ends D).startFactor s.1)
    (fun s ↦ hE.startFactor_pos s.1) (fun s ↦ (C.ends D).formAt_restartFrame R₀ a₀ _ _ _ s.1)
    (fun s v ↦ by rw [(hlabel s).1]; exact hsrc D s v)
    (fun s x x' hx hx' ↦ by
      rw [hrd, (hlabel s).2]
      exact hprod D s x x' hx hx')
    (fun s b x hx ↦ by
      rw [hrd, (hlabel s).2]
      refine (C.covectorSource_read (hs := hs) Φ hcov ℓ hnew hsame (fun _ ↦ 1) D s b x hx).trans ?_
      simp [covectorLine, ExtSimplex.stepTime, ExtSimplex.affine, s.2])
    (fun s ↦ by rw [(hlabel s).2]; exact hwt D s) hbd
  refine Set.ext fun x ↦ ?_
  show x ∈ planeGraphSet _ _ _ _ ↔ x ∈ planeGraphSet _ _ _ _
  simp only [hI, planeGraphSet, mem_ofPred_eq]
  rw [show R.height (fun _ ↦ 1) D (horizontal k n x.2.1, x.2.2.1) =
    (C.restartFrameAt σ e D).timedHeight ax (fun _ ↦ 0) (horizontal k n x.2.1, x.2.2.1) from
      DualFields.timedHeight_raised_weightedFrame_one _ ((he D).2 _) _]
  rfl

end DualChoice

end TangleGeneral.Higher

end
