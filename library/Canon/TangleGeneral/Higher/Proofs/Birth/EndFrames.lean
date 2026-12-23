import Canon.TangleGeneral.Higher.Proofs.Birth.DualStart
import Canon.TangleGeneral.Higher.Proofs.Birth.RaisedFrame

/-!
# Straight frames at the end of chosen graphs

Straight frames whose heights at all times are the height at the end of chosen graphs are a choice
of frames over the intervals and sources there: being placed and in the part depend only on the
graphs over the simplex.  A model with factors on the rows of the fields of a move of framings,
which stays, gives such frames at zoomed straight ends, and raising its weight to the factor of
the fields ends at the start of the frame restarted at them.

## Main definitions

* `TangleGeneral.Higher.DualFields.weightedFrame`: **the model with factors, as a frame.**
* `TangleGeneral.Higher.GraphChoice.endStraight`: **the choice of frames.**

## Main results

* `TangleGeneral.Higher.IsPlanePlaced.congr`: being placed reads the fields over the simplex alone.
* `TangleGeneral.Higher.IsDualFields.isStraightFrame_weightedFrame`: the frame is straight.
* `TangleGeneral.Higher.DualFields.timedHeight_weightedFrame`: **its height stays.**
* `TangleGeneral.Higher.DualFields.timedHeight_raised_weightedFrame_one`: **the raise ends at the
  restarted frame.**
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

variable {k n i l : ℕ}

section Placed

variable {kk : Fin (k + (n + 1)) → ℕ} {c c' : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {P P' : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {h h' : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {J : ∀ i, IntSimplex (kk i) l}

/-- **Being placed depends on the fields over the simplex alone.** -/
theorem IsPlanePlaced.congr (hJ : IsPlanePlaced c P h J) (hh : ContDiff ℝ ∞ h)
    (hh' : ContDiff ℝ ∞ h') (hcc : ∀ s : ExtSimplex l, c' s.1 = c s.1)
    (hPP : ∀ s : ExtSimplex l, P' s.1 = P s.1)
    (hhh : ∀ y (s : ExtSimplex l), h' (y, s.1) = h (y, s.1)) : IsPlanePlaced c' P' h' J := by
  rintro x ⟨hx₁, hx₂, hx₃⟩ a j h₁ h₂ w
  rw [hcc, hPP] at hx₂
  rw [hhh] at hx₃
  obtain ⟨u, hu, hw⟩ := hJ x ⟨hx₁, hx₂, hx₃⟩ a j h₁ h₂ w
  refine ⟨u, by rw [hPP]; exact hu, fun r ↦ ?_⟩
  have hslice : ∀ {g : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}, ContDiff ℝ ∞ g → ∀ y,
      (fderiv ℝ g (y, x.2.2.1)).comp (ContinuousLinearMap.inl ℝ _ _) =
        fderiv ℝ (fun z ↦ g (z, x.2.2.1)) y := fun {g} hg y ↦
    ((HasFDerivAt.comp (g := g) y ((hg.differentiable (by simp) _).hasFDerivAt)
      (hasFDerivAt_prodMk_left y x.2.2.1)).fderiv).symm
  rw [← hw r, graphVector, graphVector, hslice hh, hslice hh',
    show (fun z ↦ h' (z, x.2.2.1)) = fun z ↦ h (z, x.2.2.1) from funext fun z ↦ hhh z x.2.2]

end Placed

/-- A model does not see multiples of its axis. -/
theorem birthModelForm_smul_axis {d j : ℕ} (ε : ℝ) (B : Matrix (Fin j) (Fin d) ℝ)
    (v : Fin d → ℝ) {c : ℝ} (hc : c ≠ 0) : birthModelForm ε B (c • v) = birthModelForm ε B v := by
  simp only [birthModelForm, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    vecMulVec_smul, smul_vecMulVec, smul_smul]
  congr 2
  field_simp

namespace DualFields

variable (F : DualFields k n i l)

/-- **The model with factors on the rows**, at the scale `σ` and with the weight `m`. -/
def weightedFrame (σ : (Fin (l + 1) → ℝ) → ℝ) (e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ)
    (m : (Fin (l + 1) → ℝ) → ℝ) : StraightFrame k n i l :=
  { F.frame with
    rows := fun u ↦ diagonal (e u) * F.readRows u
    axis := fun u ↦ dualRow (diagonal (e u) * F.readRows u) (Fin.last i)
    form := fun u ↦ m u • birthModelForm (σ u) (diagonal (e u) * F.readRows u)
      (dualRow (diagonal (e u) * F.readRows u) (Fin.last i))
    scale := σ
    weight := m }

variable {σ : (Fin (l + 1) → ℝ) → ℝ} {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ}
  {m : (Fin (l + 1) → ℝ) → ℝ} {ax : Fin (k + n)}

/-- **Its height stays.** -/
theorem timedHeight_weightedFrame (w : Fin (l + 1) → ℝ) (y : Fin (k + n) → ℝ)
    (u : Fin (l + 1) → ℝ) : (F.weightedFrame σ e m).timedHeight ax w (y, u) =
      F.profile (y ax, u) + 1 / 2 * (orthoRead (F.splitForm u) (y - F.centre u) ⬝ᵥ
        (m u • birthModelForm (σ u) (diagonal (e u) * F.readRows u)
          (dualRow (diagonal (e u) * F.readRows u) (Fin.last i))) *ᵥ
            orthoRead (F.splitForm u) (y - F.centre u)) := by
  simp only [StraightFrame.timedHeight, StraightFrame.profileAt, StraightFrame.formAt,
    weightedFrame, frame, straightPathForm, straightPathAxis, ← add_smul, sub_add_cancel,
    one_smul]
  ring

/-- **Raised to the factor of the fields it ends at the start of the restarted frame.** -/
theorem timedHeight_raised_weightedFrame_one {s : ExtSimplex l} (he : ∀ b, 0 < e s.1 b)
    (y : Fin (k + n) → ℝ) :
    ((F.weightedFrame σ e m).raised F.factor).timedHeight ax (fun _ ↦ 1) (y, s.1) =
      (F.restartFrame σ e).timedHeight ax (fun _ ↦ 0) (y, s.1) := by
  rw [StraightFrame.timedHeight_one, StraightFrame.timedHeight_zero]
  simp only [StraightFrame.raised, weightedFrame, restartFrame, frame]
  rw [dualRow_diagonal_mul he, birthModelForm_smul_axis _ _ _ (inv_ne_zero (he _).ne')]

end DualFields

/-- **The model with factors is a straight frame**, for the restricted slopes over the factors. -/
theorem IsDualFields.isStraightFrame_weightedFrame {ι : Type*} [Fintype ι]
    {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {F : DualFields k n i l}
    (h : IsDualFields R₀ F) {σ m : (Fin (l + 1) → ℝ) → ℝ}
    {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ}
    {P : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hP : ∀ u, P u * P u = P u) (horth : ∀ u, (P u)ᵀ * F.splitForm u = F.splitForm u * P u)
    (hrows : ∀ u, F.rows u * P u = F.rows u) (hσ : ContDiff ℝ ∞ σ) (hσ₀ : ∀ u, 0 < σ u)
    (he : ContDiff ℝ ∞ e) (he₀ : ∀ u b, 0 < e u b) (hm : ContDiff ℝ ∞ m) (hm₀ : ∀ u, 0 < m u)
    (hsmall : ∀ u, σ u ≤ slopeScale (fun a ↦ diagonal (e u)⁻¹ * F.restrictedSlopes R₀ P u a)
      (diagonal (e u) * F.readRows u)) :
    IsStraightFrame (fun u a ↦ diagonal (e u)⁻¹ * F.restrictedSlopes R₀ P u a)
      (F.weightedFrame σ e m) :=
  let H := h.isStraightFrame_frame
  have hB : ∀ a b, ContDiff ℝ ∞ fun u ↦ (diagonal (e u) * F.readRows u) a b := fun a b ↦ by
    simp only [diagonal_mul]
    exact (contDiff_pi.1 he a).mul (h.contDiff_readRows a b)
  have hdet := fun u ↦ isUnit_det_factors (he₀ u) (h.isUnit_det u)
  have hv : ∀ u, rowProjection (diagonal (e u) * F.readRows u) *ᵥ
      dualRow (diagonal (e u) * F.readRows u) (Fin.last i) =
        dualRow (diagonal (e u) * F.readRows u) (Fin.last i) :=
    fun u ↦ rowProjection_mulVec_dualRow (hdet u) _
  have hv0 : ∀ u, dualRow (diagonal (e u) * F.readRows u) (Fin.last i) ≠ 0 := fun u e0 ↦ by
    simpa [e0] using congrFun (mulVec_dualRow (hdet u) (Fin.last i)) (Fin.last i)
  have hpair := fun u a ↦
    ((h.restrictedSlopes_spec hP horth hrows u).1 a).with_factors (he₀ u)
  have hal := fun u ↦
    (isAlignedBirthForm_birthModelForm (hσ₀ u) (hdet u) (hv u) (hv0 u)).smul (hm₀ u)
  { H with
    contDiff_rows := hB
    contDiff_axis := fun a ↦ contDiff_iff_contDiffAt.2 fun u ↦
      contDiffAt_dualRow (fun a b ↦ (hB a b).contDiffAt) (hdet u) _ a
    contDiff_form := fun a b ↦ contDiff_iff_contDiffAt.2 fun u ↦ hm.contDiffAt.mul
      (contDiffAt_birthModelForm (ε := σ) (B := fun u ↦ diagonal (e u) * F.readRows u)
        (v := fun u ↦ dualRow (diagonal (e u) * F.readRows u) (Fin.last i)) hσ.contDiffAt
        (fun a b ↦ (hB a b).contDiffAt) (fun a ↦ contDiffAt_dualRow
          (fun a b ↦ (hB a b).contDiffAt) (hdet u) _ a) (hdet u) (hv u) (hv0 u) a b)
    contDiff_scale := hσ
    contDiff_weight := hm
    span_mem := fun s c ↦ by
      show F.plane s.1 (orthoLift _ ((diagonal (e s.1) * F.readRows s.1)ᵀ *ᵥ c)) =
        orthoLift _ ((diagonal (e s.1) * F.readRows s.1)ᵀ *ᵥ c)
      rw [transpose_mul, ← mulVec_mulVec]
      exact H.span_mem s _
    isUnit_det := hdet
    axis_span := hv
    axis_dual := fun u ↦ dualRow_self_pos (hdet u) _
    axis_rise := fun u a ↦ ((hpair u a).dualRow_mem_slopeCone).2.1
    isAligned := hal
    isSlopeForm := fun u a ↦ (isSlopeForm_birthModelForm (hpair u) a (hσ₀ u) (hsmall u) _).smul
      (hm₀ u)
    scale_pos := hσ₀
    scale_le := hsmall
    weight_pos := hm₀ }

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ι : Type} [Fintype ι] {ax : Fin (k + n)} (C : GraphChoice S ax)
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (H : ∀ {L}, S.Data L → StraightFrame k n i L.unop.len)
  (hH : ∀ {L} (D : S.Data L), IsStraightFrame (R D) (H D))
  (heq : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (s : ExtSimplex L.unop.len),
    (H D).centre s.1 = C.centre (fun _ ↦ 1) D s.1 ∧
      (H D).plane s.1 = C.plane (fun _ ↦ 1) D s.1 ∧
      ∀ y, (H D).timedHeight ax w (y, s.1) = C.height (fun _ ↦ 1) D (y, s.1))
  (hshare : ∀ {L} (D : S.Data L), C.share (fun _ ↦ 1) D = 0)
  (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len, (H D).fixed s.1 = (H D').fixed s.1)
  (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    (H (S.comap f D)).fixed s.1 = (H D).fixed (ExtSimplex.map f.unop.toOrderHom s).1)

include hH heq in
/-- Such frames are placed over the intervals at the end. -/
theorem GraphChoice.isPlanePlaced_endStraight {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    IsPlanePlaced (H D).centre (H D).plane ((H D).timedHeight ax w)
      (C.intervals (fun _ ↦ 1) D) :=
  (C.placed (fun _ ↦ 1) D).congr (C.contDiff_height (fun _ ↦ 1) D)
    ((hH D).contDiff_timedHeight ax w) (fun s ↦ (heq w D s).1) (fun s ↦ (heq w D s).2.1)
    fun y s ↦ (heq w D s).2.2 y

include heq in
/-- The source planes lie over their planes. -/
theorem GraphChoice.isSource_endStraight {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (s : ExtSimplex L.unop.len) : IsSourcePlane ((H D).plane s.1) ax
      (pathStart (markProj π V) ((C.source (fun _ ↦ 1) D).label
        ⟨(C.point D s, s), C.point_mem (fun _ ↦ 1) D s⟩)) :=
  (heq (fun _ ↦ 0) D s).2.1.symm ▸ C.isSource (fun _ ↦ 1) D s

include hshare in
/-- **The frames at the end of chosen graphs**, over their intervals and sources. -/
def GraphChoice.endStraight : FrameChoice S ax R where
  frame := H
  intervals := C.intervals (fun _ ↦ 1)
  source := C.source (fun _ ↦ 1)
  point := C.point
  point_mem := C.point_mem (fun _ ↦ 1)
  isStraightFrame := hH
  action := C.action
  isSource := C.isSource_endStraight H heq
  placed := C.isPlanePlaced_endStraight H hH heq
  mem w D := Set.mem_of_eq_of_mem
    (planeGraphLabelled_congr
      (hU := fun q ↦ C.isSource_endStraight H heq D q.1.2)
      (hU' := fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2)
      (planeGraphBordism_congr _ _ _ (C.isPlanePlaced_endStraight H hH heq w D)
        (C.isPlaneField (fun _ ↦ 1) D)
        (C.contDiff_centre (fun _ ↦ 1) D) (C.contDiff_height (fun _ ↦ 1) D)
        (C.placed (fun _ ↦ 1) D) (fun s ↦ (heq w D s).1) (fun s ↦ (heq w D s).2.1)
        (fun y s ↦ (heq w D s).2.2 y) rfl) rfl rfl (hshare D).symm)
    (C.mem (fun _ ↦ 1) D)
  congr h := by
    obtain ⟨hI, hs, hp⟩ := C.congr (fun _ ↦ 1) h
    exact ⟨hI, hs, fun s ↦ ⟨(hp s).1, hcongr h s⟩⟩
  natural f D := by
    obtain ⟨hI, hs, hp⟩ := C.natural f (fun _ ↦ 1) D
    exact ⟨hI, hs, fun s ↦ ⟨(hp s).1, hnat f D s⟩⟩

end TangleGeneral.Higher

end
