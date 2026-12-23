import Canon.TangleGeneral.Higher.Proofs.Birth.InflectionZoomReadings
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaledBoundSet
import Canon.TangleGeneral.Higher.Proofs.Birth.StartChainKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.LegRestartPath

/-!
# The stages before the move of framings of a leg keep the part

The axis of a frame restarted at the normalised end of the straight move of data is carried by the
zoom onto the axis of that move, so the second derivatives along it are those of the data times
the square of the size along the axis over the last size.  Where these are allowed for the data
over the magnifications, the raise at the end of the zoom at inflections stays in the part at the
births.  So do the covectors and the restart, where the second derivatives over the factor at the
start are allowed.

## Main definitions

* `TangleGeneral.Higher.FrameChoice.inflectionZoomSlope`: the slope of the source planes after the
  zoom.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.axisPoint_restartFrame_zoomed`: **the axis.**
* `TangleGeneral.Higher.IsFrameData.timedSelection_mul_legStartProjection`: the rows are kept.
* `TangleGeneral.Higher.FrameChoice.mem_boundSet_inflectionStart`: **the allowed numbers.**
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.inflectionStart_birth`: **the move is
  reached.**
* `TangleGeneral.Higher.FrameChoice.raisedGraph_inflectionZoom_mem`,
  `covectorGraph_inflectionZoom_mem`, `restartGraph_inflectionZoom_mem`: **the stages stay.**
-/

open CategoryTheory Opposite Set Matrix HigherBord HigherTangle
open CobordismGeneral (IsOpenCondition)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The second derivative of a profile after a zoom. -/
theorem deriv_deriv_zoomedProfile (f : ℝ → ℝ) (q a c b Y : ℝ) :
    deriv (deriv fun W ↦ (f (q + a * W) - c) / b) Y = a ^ 2 / b * deriv (deriv f) (q + a * Y) := by
  have h : ∀ g : ℝ → ℝ, deriv (fun W ↦ g (q + a * W)) = fun W ↦ a * deriv g (q + a * W) :=
    fun g ↦ funext fun W ↦ by
      have e := deriv_comp_mul_left a (fun x ↦ g (q + x)) W
      simpa [deriv_comp_const_add] using e
  have e : deriv (fun W ↦ (f (q + a * W) - c) / b) = fun W ↦ a / b * deriv f (q + a * W) :=
    funext fun W ↦ by
      rw [deriv_div_const, deriv_sub_const, h f]
      ring
  rw [e, deriv_const_mul_field, h (deriv f)]
  ring

/-- **The zoom carries the axis of the frame restarted at its end onto the axis at the end of the
straight move.** -/
theorem IsStraightFrame.axisPoint_restartFrame_zoomed {k n i l : ℕ} {ι : Type} [Fintype ι]
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {E : DualEnds k n i l}
    {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)}
    {q a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hpos : ∀ u r, 0 < a u r)
    (hE : IsDualEnds R₀ a₀ E) {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ} {s : ExtSimplex l}
    (he : ∀ b, 0 < e s.1 b) (hcentre : E.centre s.1 = zoomedCentre q a F.centre s.1)
    (hrows : E.startRows s.1 = F.startRows a e s.1)
    (hproduct : E.startProduct s.1 = F.startProduct a s.1)
    (hprof : ∀ W, E.startProfile (W, s.1) =
      (F.model (q s.1 ax.castSucc + a s.1 ax.castSucc * W, s.1) - q s.1 (Fin.last (k + n))) /
        a s.1 (Fin.last (k + n)))
    (σ : (Fin (l + 1) → ℝ) → ℝ) (Y : ℝ) :
    (fun r ↦ q s.1 r + a s.1 r *
        (((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).axisPoint ax 1 Y s.1) r) =
      F.axisPoint ax 1 (q s.1 ax.castSucc + a s.1 ax.castSucc * Y) s.1 := by
  obtain ⟨hGrows, hGsplit⟩ := DualEnds.fieldsAt_zero_eq hE s.1
  set G := E.fieldsAt (fun _ ↦ 0) R₀ a₀ with hG
  have hsplit : G.splitForm s.1 = F.startProduct a s.1 := hGsplit.trans hproduct
  set T := F.scaledRead a s.1 * orthoBasis (F.startProduct a s.1) with hT
  have hTT : Tᵀ * T = 1 := by
    rw [hT, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F.scaledRead a s.1)ᵀ,
      ← Matrix.mul_assoc]
    exact transpose_orthoBasis_mul_mul (h.posDef_startProduct hpos s.1)
  have hTT' : T * Tᵀ = 1 := mul_eq_one_comm.1 hTT
  set d := dualRow (F.rows s.1) (Fin.last i)
  have hrow : dualRow (G.readRows s.1) (Fin.last i) = e s.1 (Fin.last i) • (Tᵀ *ᵥ d) := by
    rw [DualFields.readRows, hGrows, hsplit, hrows, StraightFrame.startRows,
      StraightFrame.dividedRows, Matrix.mul_assoc, Matrix.mul_assoc,
      dualRow_diagonal_mul (e := (e s.1)⁻¹) (fun b ↦ inv_pos.2 (he b)), Pi.inv_apply, inv_inv, ← hT]
    refine congrArg (_ • ·) ?_
    have := dualRow_mul_transpose (B := F.rows s.1) (E := Tᵀ)
      (by rw [transpose_transpose]; exact hTT') (Fin.last i)
    rwa [transpose_transpose] at this
  set z := F.lift s.1 d
  set z' := orthoLift (G.splitForm s.1) (dualRow (G.readRows s.1) (Fin.last i))
  have hz : ∀ r, z' r = e s.1 (Fin.last i) * z r / a s.1 r.castSucc := fun r ↦ by
    have hTd : F.scaledRead a s.1 *ᵥ z' = e s.1 (Fin.last i) • d := by
      show F.scaledRead a s.1 *ᵥ orthoLift (G.splitForm s.1) _ = _
      rw [hsplit, hrow]
      show F.scaledRead a s.1 *ᵥ (orthoBasis _ *ᵥ (_ • (Tᵀ *ᵥ d))) = _
      rw [mulVec_mulVec, mulVec_smul, ← hT, mulVec_mulVec, hTT', one_mulVec]
    rw [F.scaledRead_mulVec] at hTd
    have e₁ := congrFun (congrArg (F.lift s.1) hTd) r
    rw [h.lift_read, map_smul] at e₁
    exact eq_div_of_mul_eq (hpos _ _).ne' ((mul_comm _ _).trans e₁)
  funext r
  induction r using Fin.lastCases with
  | last =>
    simp only [StraightFrame.axisPoint, Fin.snoc_last, StraightFrame.profileAt,
      pieceClock_one (show (2 : ℕ) ≤ 2 from le_rfl), sub_self, zero_mul, one_mul, zero_add]
    show _ + _ * G.profile (Y, s.1) = _
    simp only [hG, DualEnds.fieldsAt, DualEnds.baseFields, DualEnds.formClock, pieceClock_zero,
      sub_zero, one_mul, zero_mul, add_zero, hprof]
    exact (congrArg (q _ _ + ·) (mul_div_cancel₀ _ (hpos _ _).ne')).trans (add_sub_cancel _ _)
  | cast r =>
    simp only [StraightFrame.axisPoint, Fin.snoc_castSucc, straightPathAxis,
      pieceClock_one (show (1 : ℕ) ≤ 2 by omega), sub_self, zero_smul, zero_add, one_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    show _ + _ * (G.centre s.1 r + (Y - G.centre s.1 ax) / z' ax * z' r) =
      F.centre s.1 r + (_ - F.centre s.1 ax) / z ax * z r
    simp only [show G.centre = E.centre from rfl, hcentre, zoomedCentre, hz]
    have he' := (he (Fin.last i)).ne'
    have ha := fun r ↦ (hpos s.1 r).ne'
    rcases eq_or_ne (z ax) 0 with h0 | h0
    · simp [h0, mul_div_cancel₀ _ (ha _)]
    · field_simp [he', h0, ha]
      ring

/-- **The projections at the start of the leg keep the timed rows of the unit matrix.** -/
theorem IsFrameData.timedSelection_mul_legStartProjection {k n i l : ℕ} {ι : Type} [Fintype ι]
    {ax : Fin (k + n)} {hi : i + 1 ≤ n} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))}
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
    {b : C(ExtSimplex l, Mark k n)} {D : ExtSimplex l → BirthPoint k n}
    {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
    (h : IsFrameData ax hi A p σ b D g μ) (hn : 1 ≤ n) {a₀ : ι} (hA : A a₀ = 1)
    (s : ExtSimplex l) :
    (timedSelection hi : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) * A a₀ *
        legStartProjection ax hi A σ.toPBordSimplex D g μ s.1 =
      timedSelection hi * A a₀ := by
  refine Matrix.ext_iff_mulVec.2 fun y ↦ funext fun a ↦ ?_
  rw [h.legStartProjection_reads hn hA s a ⟨k + n - (i + 1) + a, by omega⟩ (by simp; omega) y, hA,
    Matrix.mul_one, timedSelection_mulVec]


namespace FrameChoice

variable {k n i : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {p : Fin (n + 1)} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  (hn : 1 ≤ n)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    I ((Z : SSet).map f z) = fun a ↦ (I z a).spatial f.unop.toOrderHom)
  {ax : Fin (k + n)} {hi : i + 1 ≤ n} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → BirthPoint k n}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsFrameData ax hi A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : (ax : ℕ) + 1 = k + n)
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    frameGraph ((h z).isStraightFrame hn) (hplaced w z) (markTwistAction k n) (markedFamily r b z)
      (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
      (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
      ((h z).isSource hn hax) ∈ Z.obj L)
  {a₀ : ι} (hA : A a₀ = 1)

/-- The slope of the source planes at the end of the zoom at inflections. -/
def inflectionZoomSlope {L : SimplexCategoryᵒᵖ} (E : S.Data L) (s : ExtSimplex L.unop.len) : ℝ :=
  let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
  deriv (fun Y ↦ foldValue (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (Y, s))
      (foldInflection (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) s) *
    G.size (fun _ ↦ 1) E s.1 ax.castSucc / G.size (fun _ ↦ 1) E s.1 (Fin.last (k + n))

/-- The horizontal sizes at the time one are one number over the factors of the weights. -/
theorem exists_size_inflectionZoom {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    (s : ExtSimplex L.unop.len) :
    ∃ r₀ > 0, ∀ j : Fin (k + n), r₀ *
      (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).size (fun _ ↦ 1) E s.1
        j.castSucc * Real.exp ((D (S.toSimplex E) s).mark.2.2 j.castSucc / 2) = 1 := by
  let F := ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced hmem
  have hsize := (F.weightedZoom_shift_size
    (fun E u ↦ (h (S.toSimplex E)).endAxis_ne_zero hn hax hA u)
    (fun E u ↦ ((h (S.toSimplex E)).endNumbers_spec hn u).1)
    (CoordinateFactors.ofFrameData S r h hnat)
    (fun E ↦ inflectionBase (r.app _ (S.toSimplex E)))
    (fun E ↦ contDiff_inflectionBase hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection)
    (fun E x ↦ inflectionSource_eq_euclidVectorL hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection x) E s (t := dataWeights (D (S.toSimplex E))) (by
    show halfWeightFactor (D (S.toSimplex E) (toSimplex s.1)).mark.2.2 = _
    rw [toSimplex_val, dataWeights, TangleGeneral.Generation.OpenCurve.simplexPoint_val])).2
  have hρ : 0 < inflectionRadius ((F.frame E).endSlope s.1) :=
    inflectionRadius_pos ((h (S.toSimplex E)).endNumbers_spec hn s.1).1
  refine ⟨_, inv_pos.2 hρ, fun j ↦ ?_⟩
  rw [show inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA = _ from rfl]
  erw [congrFun hsize j.castSucc]
  simp only [StraightFrame.weightedNormalSize, normalSize, Fin.snoc_castSucc,
    horizontalFactor_castSucc, halfWeightFactor, dataWeights,
    TangleGeneral.Generation.OpenCurve.simplexPoint_val]
  field_simp [hρ.ne', (Real.exp_pos _).ne']

variable {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {c₀ : ι}
  (C : DualChoice S ax R₀ c₀)
  (e : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (i + 1) → ℝ)
  (Q : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
  (he : ∀ {L} (E : S.Data L), ContDiff ℝ ∞ (e E) ∧ ∀ u c, 0 < e E u c)
  (hec : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' →
    ∀ s : ExtSimplex L.unop.len, e E s.1 = e E' s.1)
  (hen : ∀ {L L'} (f : L ⟶ L') (E : S.Data L) (s : ExtSimplex L'.unop.len),
    e (S.comap f E) s.1 = e E (ExtSimplex.map f.unop.toOrderHom s).1)
  (hQ : ∀ {L} (E : S.Data L) u, Q E u * Q E u = Q E u ∧
    (Q E u)ᵀ * (C.ends E).startProduct u = (C.ends E).startProduct u * Q E u ∧
    (C.ends E).startRows u * Q E u = (C.ends E).startRows u)
  (hsmall : ∀ {L} (E : S.Data L) u,
    let F := (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
      hmem).frame E
    F.scale u ≤ slopeScale
      (fun a ↦ diagonal (e E u)⁻¹ * (R₀ a * Q E u * orthoBasis ((C.ends E).startProduct u)))
      (diagonal (e E u) * ((C.ends E).startRows u * orthoBasis ((C.ends E).startProduct u))))
  (hstart : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
    let F := (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
      hmem).frame E
    let G := FrameChoice.inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    let a := G.size (fun _ ↦ 1) E
    let q := G.shift (fun _ ↦ 1) E
    (C.ends E).centre s.1 = zoomedCentre q a F.centre s.1 ∧
      (C.ends E).plane s.1 = zoomedPlane a F.plane s.1 ∧
      (C.ends E).startRows s.1 = F.startRows a (e E) s.1 ∧
      (C.ends E).startProduct s.1 = F.startProduct a s.1 ∧
      ∀ Y, (C.ends E).startProfile (Y, s.1) =
        (F.model (q s.1 ax.castSucc + a s.1 ax.castSucc * Y, s.1) -
          q s.1 (Fin.last (k + n))) / a s.1 (Fin.last (k + n)))

include hstart in
/-- **The marks at the end of the zoom read the coordinates of the start.** -/
theorem readings_inflectionStart {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    (s : ExtSimplex L.unop.len) :
    let F := (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
      hmem).frame E
    let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    let q := (G.source (fun _ ↦ 1) E).label
      ⟨(inflectionSource hn (h (S.toSimplex E)).hasMemberCharts
          (h (S.toSimplex E)).exists_inflection s, s), G.point_mem (fun _ ↦ 1) E s⟩
    let c := inflectionZoomSlope S r hn b hb I hI h hnat hax hplaced hmem hA E s
    (∀ v, (pathStart (markProj π (Mark k n)) q).1 v = 0 ↔
        ∃ x, (C.ends E).plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax c *ᵥ x) = v) ∧
      (∀ x x', (C.ends E).plane s.1 x = x → (C.ends E).plane s.1 x' = x' →
        weightedDot q.1.1.2.2.1 (slopeLift ax c *ᵥ x) (slopeLift ax c *ᵥ x') =
          orthoRead ((C.ends E).startProduct s.1) x ⬝ᵥ
            orthoRead ((C.ends E).startProduct s.1) x') ∧
      ∀ j x, (C.ends E).plane s.1 x = x → q.1.1.2.1 j ⬝ᵥ (slopeLift ax c *ᵥ x) =
        F.zoomedCovectors (G.size (fun _ ↦ 1) E)
            (fun t ↦ (D (S.toSimplex E) t).covectorRead ax hi) s j ⬝ᵥ
          orthoRead ((C.ends E).startProduct s.1) x := by
  intro F G q c
  obtain ⟨_, hplane, _, hproduct, _⟩ := hstart E s
  rw [hplane, hproduct]
  exact readings_inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA E s

include he hstart in
/-- **At the end of the zoom at inflections second derivatives over the zoomed weight are allowed
where those along the axis at the end of the straight move over the magnification are allowed for
the data.** -/
theorem mem_boundSet_inflectionStart {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    (s : ExtSimplex L.unop.len)
    (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).labelled w E ∈ Z.obj L)
    (hbd : let z := S.toSimplex E
      let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z)
        (μ z)
      ∀ W, (F.axisPoint ax (StraightFrame.moveTime (fun _ ↦ 1) s.1) W s.1, s) ∈ boxFamily (I z) →
        ∀ c ∈ uIcc 0 (deriv (deriv fun W ↦
            F.profileAt (StraightFrame.moveTime (fun _ ↦ 1) s.1) W s.1) W),
          (s, c / μ z s) ∈ (birthFrame ax hi (D z) (birthSlopeAt ax hi (D z) A) F.centre
            (g z)).boundSet ax A (fun t ↦ (D z t).covectorRead ax hi) fun t ↦ (D z t).mark.2.2)
    (Y : ℝ) :
    let F := fun {L} (E : S.Data L) ↦
      (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
        hmem).frame E
    let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    ((C.restartFrameAt (fun E ↦ (F E).scale) e E).axisPoint ax 1 Y s.1, s) ∈
        boxFamily ((G.toGraphChoice hzoom).intervals (fun _ ↦ 1) E) →
      ∀ c ∈ uIcc 0 (deriv (deriv fun W ↦ (C.ends E).startProfile (W, s.1)) Y),
        (s, c / G.zoomedWeight E s.1) ∈
          (C.weightedFrameAt (fun E ↦ (F E).scale) e (fun _ _ ↦ 1) E).boundSet ax A
            ((F E).zoomedCovectors (G.size (fun _ ↦ 1) E)
              fun t ↦ (D (S.toSimplex E) t).covectorRead ax hi) fun _ ↦ 0 := by
  intro F₀ G hY c hc
  let z := S.toSimplex E
  let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
  obtain ⟨hcentre, hplane, hrows, hproduct, hprof⟩ := hstart E s
  let a := G.size (fun _ ↦ 1) E
  let q := G.shift (fun _ ↦ 1) E
  have hpos : ∀ u r, 0 < a u r := G.size_pos (fun _ ↦ 1) E
  have hτ : StraightFrame.moveTime (fun _ ↦ (1 : ℝ)) s.1 = 1 := by
    simp [StraightFrame.moveTime, acrossScale_one]
  have hmodel : ∀ W, F.profileAt 1 W s.1 = F.model (W, s.1) := fun W ↦ by
    simp [StraightFrame.profileAt, pieceClock_one]
  have hX : (F.axisPoint ax 1 (q s.1 ax.castSucc + a s.1 ax.castSucc * Y) s.1, s) ∈
      boxFamily (I z) := by
    have := (mem_boxFamily_zoomIntervals (G.contDiff_shift (fun _ ↦ 1) E)
      (G.contDiff_size (fun _ ↦ 1) E) hpos (I z) ((0 : Fin 0 → ℝ), _, s)).1 hY
    rw [TangleGeneral.Generation.AmbientMove.pullback_eq_timesAt, timesAt_zoomMove] at this
    rwa [← ((h z).isStraightFrame hn).axisPoint_restartFrame_zoomed hpos (C.isDualEnds E)
      ((he E).2 s.1) hcentre hrows hproduct hprof]
  have hw : F.weight s.1 = μ z s := by
    show μ z (TangleGeneral.Generation.OpenCurve.simplexPoint s.1) * _ = _
    rw [TangleGeneral.Generation.OpenCurve.simplexPoint_val]
    exact mul_one _
  have hb0 := hbd (q s.1 ax.castSucc + a s.1 ax.castSucc * Y) (by rw [hτ]; exact hX)
    (c * a s.1 (Fin.last (k + n)) / a s.1 ax.castSucc ^ 2) (by
      show _ ∈ uIcc 0 (deriv (deriv fun W ↦
        F.profileAt (StraightFrame.moveTime (fun _ ↦ 1) s.1) W s.1) _)
      simp only [hτ, hmodel]
      rw [show (fun W ↦ (C.ends E).startProfile (W, s.1)) = fun W ↦
        (F.model (q s.1 ax.castSucc + a s.1 ax.castSucc * W, s.1) - q s.1 (Fin.last (k + n))) /
          a s.1 (Fin.last (k + n)) from funext hprof,
        deriv_deriv_zoomedProfile (fun X ↦ F.model (X, s.1))] at hc
      have ha := hpos s.1 ax.castSucc
      have hl := hpos s.1 (Fin.last (k + n))
      rcases mem_uIcc.1 hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · refine mem_uIcc.2 (.inl ⟨by positivity, ?_⟩)
        rw [div_le_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_right h₂ hl.le).trans_eq (by field_simp)
      · refine mem_uIcc.2 (.inr ⟨?_, ?_⟩)
        · rw [le_div_iff₀ (by positivity)]
          exact (Eq.trans_le (by field_simp) (mul_le_mul_of_nonneg_right h₁ hl.le))
        · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h₂ hl.le)
            (by positivity))
  obtain ⟨r₀, hr₀, hwt⟩ := exists_size_inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    E s
  refine (((h z).isStraightFrame_birth ((h z).toIsInflectionData.contDiff_centre hn)
    ).mem_boundSet_weightedFrame (a := a) (t := fun t ↦ (D z t).mark.2.2)
      (ℓ := fun t ↦ (D z t).covectorRead ax hi) hpos (C.isDualEnds E) (he E).2 hrows hproduct
      hplane hr₀ hwt ?_)
  have e₁ : c / G.zoomedWeight E s.1 * 1 / a s.1 ax.castSucc ^ 2 =
      c * a s.1 (Fin.last (k + n)) / a s.1 ax.castSucc ^ 2 / μ z s := by
    show c / (F.weight s.1 / a s.1 (Fin.last (k + n))) * 1 / _ = _
    rw [hw]
    field_simp
  rw [← e₁] at hb0
  exact hb0

end FrameChoice

section Mem

variable {k n i : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type} [Fintype ι] {ax : Fin (k + n)} {hi : i + 1 ≤ n}
  {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hle : memberwiseSub (HasBirthFormNear p (IsPairClass A i)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (S : SimplexData (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (r : (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet ⟶
    (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))).obj d)
  (hn : 1 ≤ n)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      C(ExtSimplex L.unop.len, Mark k n))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (birthPart π p (IsPairClass A i) B
      IsStarMember d ⊓ newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len), b ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      b z (ExtSimplex.map f.unop.toOrderHom s))
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (birthPart π p (IsPairClass A i) B
      IsStarMember d ⊓ newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    I ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) =
      fun a ↦ (I z a).spatial f.unop.toOrderHom)
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → BirthPoint k n}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
      IsFrameData ax hi A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (birthPart π p (IsPairClass A i) B
      IsStarMember d ⊓ newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len),
    D ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      D z (ExtSimplex.map f.unop.toOrderHom s) ∧
    (∀ Y, g ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) (Y, s.1) =
      g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
    μ ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : (ax : ℕ) + 1 = k + n)
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    frameGraph ((h z).isStraightFrame hn) (hplaced w z) (markTwistAction k n) (markedFamily r b z)
      (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
      (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
      ((h z).isSource hn hax) ∈ (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d).obj L)
  {a₀ : ι} (hA : A a₀ = 1)

namespace FrameChoice

variable {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {c₀ : ι}
  (C : DualChoice S ax R₀ c₀)
  (e : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (i + 1) → ℝ)
  (Q : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
  (he : ∀ {L} (E : S.Data L), ContDiff ℝ ∞ (e E) ∧ ∀ u c, 0 < e E u c)
  (hec : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' →
    ∀ s : ExtSimplex L.unop.len, e E s.1 = e E' s.1)
  (hen : ∀ {L L'} (f : L ⟶ L') (E : S.Data L) (s : ExtSimplex L'.unop.len),
    e (S.comap f E) s.1 = e E (ExtSimplex.map f.unop.toOrderHom s).1)
  (hQ : ∀ {L} (E : S.Data L) u, Q E u * Q E u = Q E u ∧
    (Q E u)ᵀ * (C.ends E).startProduct u = (C.ends E).startProduct u * Q E u ∧
    (C.ends E).startRows u * Q E u = (C.ends E).startRows u)
  (hsmall : ∀ {L} (E : S.Data L) u,
    let F := (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
      hmem).frame E
    F.scale u ≤ slopeScale
      (fun a ↦ diagonal (e E u)⁻¹ * (R₀ a * Q E u * orthoBasis ((C.ends E).startProduct u)))
      (diagonal (e E u) * ((C.ends E).startRows u * orthoBasis ((C.ends E).startProduct u))))
  (hstart : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
    let F := (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
      hmem).frame E
    let G := FrameChoice.inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    let a := G.size (fun _ ↦ 1) E
    let q := G.shift (fun _ ↦ 1) E
    (C.ends E).centre s.1 = zoomedCentre q a F.centre s.1 ∧
      (C.ends E).plane s.1 = zoomedPlane a F.plane s.1 ∧
      (C.ends E).startRows s.1 = F.startRows a (e E) s.1 ∧
      (C.ends E).startProduct s.1 = F.startProduct a s.1 ∧
      ∀ Y, (C.ends E).startProfile (Y, s.1) =
        (F.model (q s.1 ax.castSucc + a s.1 ax.castSucc * Y, s.1) -
          q s.1 (Fin.last (k + n))) / a s.1 (Fin.last (k + n)))
  (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
    (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).labelled w E ∈
      (birthPart π p (IsPairClass A i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L)
  (hp : (p : ℕ) = i)
  (hR₀ : ∀ (a : Fin (i + 1)) (j : Fin (k + n)), i + 1 ≤ n + a → (j : ℕ) = k + n + a - (i + 1) →
    ∀ y, (R₀ c₀ *ᵥ y) a = y j)
  (hkeep : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len), R₀ c₀ * Q E s.1 = R₀ c₀)

include hBP hle hall hπ hR₀ hkeep hp in
/-- **The raise at the end of the zoom keeps the part**, to weights at least those at the end,
where the second derivatives over the magnifications are allowed for the data. -/
theorem raisedGraph_inflectionZoom_mem
    (hbd : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
      let z := S.toSimplex E
      let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z)
        (μ z)
      ∀ W, (F.axisPoint ax (StraightFrame.moveTime (fun _ ↦ 1) s.1) W s.1, s) ∈ boxFamily (I z) →
        ∀ c ∈ uIcc 0 (deriv (deriv fun W ↦
            F.profileAt (StraightFrame.moveTime (fun _ ↦ 1) s.1) W s.1) W),
          (s, c / μ z s) ∈ (birthFrame ax hi (D z) (birthSlopeAt ax hi (D z) A) F.centre
            (g z)).boundSet ax A (fun t ↦ (D z t).covectorRead ax hi) fun t ↦ (D z t).mark.2.2)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L) :
    let F := ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced hmem
    let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    ∀ (hplaced₁ : IsPlanePlaced (C.weightedFrameAt (fun E ↦ (F.frame E).scale) e G.zoomedWeight
          E).centre
        (C.weightedFrameAt (fun E ↦ (F.frame E).scale) e G.zoomedWeight E).plane
        (((C.weightedFrameAt (fun E ↦ (F.frame E).scale) e G.zoomedWeight E).raised
          (C.ends E).startFactor).timedHeight ax w)
        ((G.toGraphChoice hzoom).intervals (fun _ ↦ 1) E))
      (_ : ∀ s : ExtSimplex L.unop.len, G.zoomedWeight E s.1 ≤ (C.ends E).startFactor s.1),
      let W := C.weightedChoice (G.toGraphChoice hzoom) (fun E ↦ (F.frame E).scale) e
        G.zoomedWeight Q
        (fun E ↦ ⟨(F.isStraightFrame E).contDiff_scale, (F.isStraightFrame E).scale_pos⟩) he
        (fun E ↦ G.zoomedWeight_spec E) hQ hsmall
        (fun q s ↦ FrameChoice.scale_factors_congr e hec q s)
        (fun f E s ↦ FrameChoice.scale_factors_natural e hen f E s)
        (fun q s ↦ G.zoomedWeight_congr q s) (fun f E s ↦ G.zoomedWeight_natural f E s)
        (fun E s ↦ G.weightedFrameAt_end C e he hstart hzoom E s) (fun _ ↦ rfl)
      frameGraph ((W.isStraightFrame E).raised (C.isDualEnds E).contDiff_startFactor
          (C.isDualEnds E).startFactor_pos) hplaced₁ W.action (W.source E) (W.point E)
          (W.point_mem E) (W.isSource E) ∈
        (birthPart π p (IsPairClass A i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
          ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  intro F G hplaced₁ hweight
  exact C.raisedGraph_mem (hs := hs) (G.toGraphChoice hzoom) _ e _ Q _ he _ hQ hsmall _ _ _ _ _ _
    rfl hπ hn hp hax hBP hle hall hR₀ hkeep
    (a := fun E s ↦ inflectionZoomSlope S r hn b hb I hI h hnat hax hplaced hmem hA E s)
    (ℓ₀ := fun E ↦ (F.frame E).zoomedCovectors (G.size (fun _ ↦ 1) E)
      fun t ↦ (D (S.toSimplex E) t).covectorRead ax hi) (t := fun _ _ ↦ 0)
    (fun E s v ↦ (readings_inflectionStart S r hn b hb I hI h hnat hax hplaced hmem hA C e
      hstart E s).1 v)
    (fun E s x x' hx hx' ↦ (readings_inflectionStart S r hn b hb I hI h hnat hax hplaced hmem
      hA C e hstart E s).2.1 x x' hx hx')
    (fun E s j x hx ↦ (readings_inflectionStart S r hn b hb I hI h hnat hax hplaced hmem hA C e
      hstart E s).2.2 j x hx)
    (fun E s ↦ weights_inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA E s)
    w E hplaced₁ hweight fun s Y hY c hc ↦
      mem_boundSet_inflectionStart S r hn b hb I hI h hnat hax hplaced hmem hA C e he hstart E s
        hzoom (hbd E s) Y hY c hc

variable
  (ℓ : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, Fin (n + 1) → Fin (k + (n + 1)) → ℝ))
  {ℓ₁ : ∀ {L}, S.Data L → ExtSimplex L.unop.len → Fin (n + 1) → Fin (k + n) → ℝ}
  (hnew : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len) (j : Fin (n + 1)) x, (j : ℕ) ≤ i →
    (C.ends E).plane s.1 x = x →
      ℓ E s j ⬝ᵥ
          (slopeLift ax (inflectionZoomSlope S r hn b hb I hI h hnat hax hplaced hmem hA E s) *ᵥ
            x) =
        ℓ₁ E s j ⬝ᵥ orthoRead ((C.ends E).startProduct s.1) x)
  (hsame : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len) (j : Fin (n + 1)), i < (j : ℕ) →
    let F := (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
      hmem).frame E
    ℓ₁ E s j = F.zoomedCovectors
      ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).size (fun _ ↦ 1) E)
      (fun t ↦ (D (S.toSimplex E) t).covectorRead ax hi) s j)

include hBP hle hall hπ hR₀ hkeep hp hnew hsame in
/-- **The covectors keep the part**, where on the way the second derivatives over the factor at the
start are allowed for the model with factors. -/
theorem covectorGraph_inflectionZoom_mem (hplaced₁ hmem₁)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L) :
    let F := ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced hmem
    let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    (∀ (s : ExtSimplex L.unop.len), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ Y,
      ((C.restartFrameAt (fun E ↦ (F.frame E).scale) e E).axisPoint ax 1 Y s.1, s) ∈
          boxFamily ((G.toGraphChoice hzoom).intervals (fun _ ↦ 1) E) →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ (C.ends E).startProfile (X, s.1)) Y),
        (s, c / (C.ends E).startFactor s.1) ∈
          (C.weightedFrameAt (fun E ↦ (F.frame E).scale) e (fun _ _ ↦ 1) E).boundSet ax A
            (covectorLine ((F.frame E).zoomedCovectors (G.size (fun _ ↦ 1) E)
              fun t ↦ (D (S.toSimplex E) t).covectorRead ax hi) (ℓ₁ E) τ) fun _ ↦ 0) →
    (C.raisedChoice (G.toGraphChoice hzoom) (fun E ↦ (F.frame E).scale) e G.zoomedWeight Q
        (fun E ↦ ⟨(F.isStraightFrame E).contDiff_scale, (F.isStraightFrame E).scale_pos⟩) he
        (fun E ↦ G.zoomedWeight_spec E) hQ hsmall
        (fun q s ↦ FrameChoice.scale_factors_congr e hec q s)
        (fun f E s ↦ FrameChoice.scale_factors_natural e hen f E s)
        (fun q s ↦ G.zoomedWeight_congr q s) (fun f E s ↦ G.zoomedWeight_natural f E s)
        (fun E s ↦ G.weightedFrameAt_end C e he hstart hzoom E s) (fun _ ↦ rfl) hplaced₁
        hmem₁).toGraphChoice.covectorGraph i ℓ w E ∈
      (birthPart π p (IsPairClass A i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  intro F G hbd
  exact C.covectorGraph_mem (hs := hs) (G.toGraphChoice hzoom) _ e _ Q _ he _ hQ hsmall _ _ _ _ _ _
    rfl hπ hn hp hax hBP hle hall hR₀ hkeep
    (a := fun E s ↦ inflectionZoomSlope S r hn b hb I hI h hnat hax hplaced hmem hA E s)
    (ℓ₀ := fun E ↦ (F.frame E).zoomedCovectors (G.size (fun _ ↦ 1) E)
      fun t ↦ (D (S.toSimplex E) t).covectorRead ax hi) (t := fun _ _ ↦ 0)
    (fun E s v ↦ (readings_inflectionStart S r hn b hb I hI h hnat hax hplaced hmem hA C e
      hstart E s).1 v)
    (fun E s x x' hx hx' ↦ (readings_inflectionStart S r hn b hb I hI h hnat hax hplaced hmem
      hA C e hstart E s).2.1 x x' hx hx')
    (fun E s j x hx ↦ (readings_inflectionStart S r hn b hb I hI h hnat hax hplaced hmem hA C e
      hstart E s).2.2 j x hx)
    (fun E s ↦ weights_inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA E s)
    hplaced₁ hmem₁ ℓ hnew hsame w E hbd

include hBP hle hall hπ hR₀ hkeep hp hnew hsame hec hen hstart in
/-- **The restart keeps the part**, from the values with the covectors moved, where the second
derivatives over the factor at the start are allowed at the restarted frame. -/
theorem restartGraph_inflectionZoom_mem
    (hplaced₁ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      let F := FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
        hmem
      let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
      let B₁ := C.weightedFrameAt (fun E ↦ (F.frame E).scale) e G.zoomedWeight E
      IsPlanePlaced B₁.centre B₁.plane ((B₁.raised (C.ends E).startFactor).timedHeight ax w)
        ((G.toGraphChoice hzoom).intervals (fun _ ↦ 1) E))
    (hweight : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
      (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).zoomedWeight E s.1 ≤
        (C.ends E).startFactor s.1)
    (hbd : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
      let z := S.toSimplex E
      let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z)
        (μ z)
      ∀ W, (F.axisPoint ax (StraightFrame.moveTime (fun _ ↦ 1) s.1) W s.1, s) ∈ boxFamily (I z) →
        ∀ c ∈ uIcc 0 (deriv (deriv fun W ↦
            F.profileAt (StraightFrame.moveTime (fun _ ↦ 1) s.1) W s.1) W),
          (s, c / μ z s) ∈ (birthFrame ax hi (D z) (birthSlopeAt ax hi (D z) A) F.centre
            (g z)).boundSet ax A (fun t ↦ (D z t).covectorRead ax hi) fun t ↦ (D z t).mark.2.2)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L) :
    let F := ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced hmem
    let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    let B₀ := C.restartFrameAt (fun E ↦ (F.frame E).scale) e E
    ∀ (hplaced₃ : IsPlanePlaced B₀.centre B₀.plane (B₀.timedHeight ax w) (C.intervals E))
      (_ : C.intervals E = (G.toGraphChoice hzoom).intervals (fun _ ↦ 1) E)
      (_ : ∀ s, C.point E s = inflectionSource hn (h (S.toSimplex E)).hasMemberCharts
        (h (S.toSimplex E)).exists_inflection s)
      (_ : C.action = markTwistAction k n)
      (_ : ∃ f : C(ExtSimplex L.unop.len × Mark k n, Mark k n),
        C.source (fun _ ↦ 0) E =
            changeValues f (changeValues (covectorMap i (ℓ E) fun _ ↦ 1)
              (G.source (fun _ ↦ 1) E)) ∧
          ∀ s, let v := ((changeValues (covectorMap i (ℓ E) fun _ ↦ 1)
              (G.source (fun _ ↦ 1) E)).label
                ⟨(inflectionSource hn (h (S.toSimplex E)).hasMemberCharts
                (h (S.toSimplex E)).exists_inflection s, s), G.point_mem _ E s⟩).1.1.2
            f (s, v) = v)
      (_ : ∀ (s : ExtSimplex L.unop.len) Y,
        (B₀.axisPoint ax 1 Y s.1, s) ∈ boxFamily (C.intervals E) →
        ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ (C.ends E).startProfile (X, s.1)) Y),
          (s, c / (C.ends E).startFactor s.1) ∈
            (((C.ends E).unitFactor.fieldsAt (fun _ ↦ 0) R₀ c₀).restartFrame (F.frame E).scale
              (e E)).boundSet ax A (ℓ₁ E) fun _ ↦ 0),
      frameGraph ((C.isDualEnds E).isStraightFrame_restart (F.isStraightFrame E).contDiff_scale
          (F.isStraightFrame E).scale_pos (he E).1 (he E).2 (hQ E) (hsmall E)) hplaced₃
        C.action (C.source (fun _ ↦ 0) E) (C.point E) (C.point_mem (fun _ ↦ 0) E)
        (C.isSource (fun _ ↦ 0) E) ∈
      (birthPart π p (IsPairClass A i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  intro F G B₀ hplaced₃ hwalls hpoint hαC hsource hbd'
  exact C.restartGraph_mem (hs := hs) (G.toGraphChoice hzoom) _ e _ Q _ he _ hQ hsmall _ _ _ _ _ _
    hπ hn hp hax hBP hle hall hR₀ hkeep
    (a := fun E s ↦ inflectionZoomSlope S r hn b hb I hI h hnat hax hplaced hmem hA E s)
    (ℓ₀ := fun E ↦ (F.frame E).zoomedCovectors (G.size (fun _ ↦ 1) E)
      fun t ↦ (D (S.toSimplex E) t).covectorRead ax hi) (t := fun _ _ ↦ 0)
    (fun E s v ↦ (readings_inflectionStart S r hn b hb I hI h hnat hax hplaced hmem hA C e
      hstart E s).1 v)
    (fun E s x x' hx hx' ↦ (readings_inflectionStart S r hn b hb I hI h hnat hax hplaced hmem
      hA C e hstart E s).2.1 x x' hx hx')
    (fun E s j x hx ↦ (readings_inflectionStart S r hn b hb I hI h hnat hax hplaced hmem hA C e
      hstart E s).2.2 j x hx)
    (fun E s ↦ weights_inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA E s)
    hplaced₁ (fun w E ↦ raisedGraph_inflectionZoom_mem hs hBP hle hall hπ S r hn b hb I hI h hnat
      hax hplaced hmem hA C e Q he hec hen hQ hsmall hstart hzoom hp hR₀ hkeep hbd w E
      (hplaced₁ w E) (hweight E)) ℓ hnew hsame w E hplaced₃ hwalls hpoint hαC hsource hbd'

include hBP hle hall hπ hR₀ hkeep hp hnew hsame hec hen hstart he hQ hsmall in
/-- **The move of framings of a leg at the births is reached**, where the second derivatives over
the factor at the start are allowed on the way of the covectors and at the restarted frame. -/
theorem _root_.TangleGeneral.Higher.SimplexData.Stage.IsReached.inflectionStart_birth
    {f₀ : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ (FrameChoice.ofFrameData S r hn b hb I hI
      (markTwistAction k n) h hnat hax hplaced hmem).straightStage)
    (hplaced₁ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      let F := FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
        hmem
      let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
      let B₁ := C.weightedFrameAt (fun E ↦ (F.frame E).scale) e G.zoomedWeight E
      IsPlanePlaced B₁.centre B₁.plane ((B₁.raised (C.ends E).startFactor).timedHeight ax w)
        ((G.toGraphChoice hzoom).intervals (fun _ ↦ 1) E))
    (hweight : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
      (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).zoomedWeight E s.1 ≤
        (C.ends E).startFactor s.1)
    (hbd : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
      let z := S.toSimplex E
      let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z)
        (μ z)
      ∀ W, (F.axisPoint ax (StraightFrame.moveTime (fun _ ↦ 1) s.1) W s.1, s) ∈ boxFamily (I z) →
        ∀ c ∈ uIcc 0 (deriv (deriv fun W ↦
            F.profileAt (StraightFrame.moveTime (fun _ ↦ 1) s.1) W s.1) W),
          (s, c / μ z s) ∈ (birthFrame ax hi (D z) (birthSlopeAt ax hi (D z) A) F.centre
            (g z)).boundSet ax A (fun t ↦ (D z t).covectorRead ax hi) fun t ↦ (D z t).mark.2.2)
    (hcongr : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' → ℓ E = ℓ E')
    (hℓ : ∀ {L L'} (f : L ⟶ L') (E : S.Data L) (s : ExtSimplex L'.unop.len),
      ℓ (S.comap f E) s = ℓ E (ExtSimplex.map f.unop.toOrderHom s))
    (hwalls : ∀ {L} (E : S.Data L), C.intervals E =
      ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).toGraphChoice
        hzoom).intervals (fun _ ↦ 1) E)
    (hpoint : ∀ {L} (E : S.Data L) s, C.point E s =
      inflectionSource hn (h (S.toSimplex E)).hasMemberCharts (h (S.toSimplex E)).exists_inflection
        s)
    (hα : C.action = markTwistAction k n)
    (hsource : ∀ {L} (E : S.Data L), ∃ f : C(ExtSimplex L.unop.len × Mark k n, Mark k n),
      let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
      C.source (fun _ ↦ 0) E =
          changeValues f (changeValues (covectorMap i (ℓ E) fun _ ↦ 1) (G.source (fun _ ↦ 1) E)) ∧
        ∀ s, let v := ((changeValues (covectorMap i (ℓ E) fun _ ↦ 1)
            (G.source (fun _ ↦ 1) E)).label
              ⟨(inflectionSource hn (h (S.toSimplex E)).hasMemberCharts
              (h (S.toSimplex E)).exists_inflection s, s), G.point_mem _ E s⟩).1.1.2
          f (s, v) = v)
    (hplaced₃ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      let B₀ := C.restartFrameAt (fun E ↦ ((FrameChoice.ofFrameData S r hn b hb I hI
        (markTwistAction k n) h hnat hax hplaced hmem).frame E).scale) e E
      IsPlanePlaced B₀.centre B₀.plane (B₀.timedHeight ax w) (C.intervals E))
    (hbd₂ : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
      let F := FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
        hmem
      let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
      ∀ Y, ((C.restartFrameAt (fun E ↦ (F.frame E).scale) e E).axisPoint ax 1 Y s.1, s) ∈
          boxFamily ((G.toGraphChoice hzoom).intervals (fun _ ↦ 1) E) →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ (C.ends E).startProfile (X, s.1)) Y),
        (∀ τ ∈ Icc (0 : ℝ) 1, (s, c / (C.ends E).startFactor s.1) ∈
          (C.weightedFrameAt (fun E ↦ (F.frame E).scale) e (fun _ _ ↦ 1) E).boundSet ax A
            (covectorLine ((F.frame E).zoomedCovectors (G.size (fun _ ↦ 1) E)
              fun t ↦ (D (S.toSimplex E) t).covectorRead ax hi) (ℓ₁ E) τ) fun _ ↦ 0) ∧
        (s, c / (C.ends E).startFactor s.1) ∈
          (((C.ends E).unitFactor.fieldsAt (fun _ ↦ 0) R₀ c₀).restartFrame (F.frame E).scale
            (e E)).boundSet ax A (ℓ₁ E) fun _ ↦ 0) :
    SimplexData.Stage.IsReached f₀ C.dualStage :=
  hreach.inflectionStart S r hn b hb I hI h hnat hax hplaced hmem hA C e Q he hec hen hQ hsmall
    hstart hzoom hplaced₁
    (fun w E ↦ raisedGraph_inflectionZoom_mem hs hBP hle hall hπ S r hn b hb I hI h hnat hax
      hplaced hmem hA C e Q he hec hen hQ hsmall hstart hzoom hp hR₀ hkeep hbd w E (hplaced₁ w E)
      (hweight E))
    hcongr hℓ
    (fun w E ↦ covectorGraph_inflectionZoom_mem hs hBP hle hall hπ S r hn b hb I hI h hnat hax
      hplaced hmem hA C e Q he hec hen hQ hsmall hstart hzoom hp hR₀ hkeep ℓ hnew hsame _ _ w E
      fun s τ hτ Y hY c hc ↦ (hbd₂ E s Y hY c hc).1 τ hτ)
    hplaced₃
    (fun w E ↦ restartGraph_inflectionZoom_mem hs hBP hle hall hπ S r hn b hb I hI h hnat hax
      hplaced hmem hA C e Q he hec hen hQ hsmall hstart hzoom hp hR₀ hkeep ℓ hnew hsame hplaced₁
      hweight hbd w E (hplaced₃ w E) (hwalls E) (hpoint E) hα (hsource E)
      fun s Y hY c hc ↦ (hbd₂ E s Y (hwalls E ▸ hY) c hc).2)
    hwalls hpoint hα hsource

end FrameChoice

end Mem

end TangleGeneral.Higher

end
