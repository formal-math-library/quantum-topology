import Canon.TangleGeneral.Higher.Proofs.Birth.DualMove
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FramePath

/-!
# The saddles of a move of framings

The fields of a move of framings depend at a parameter on the data there and on the time, so with
the time as one more coordinate they are the fields of one frame on a simplex of one dimension
more.  Its members are a path of saddles over the parameters and the times.  So walls far enough
hold all members of the move, and between walls it is placed at all times.

## Main definitions

* `TangleGeneral.Higher.DualEnds.stretch`: the data with the time as a coordinate.
* `TangleGeneral.Higher.IsDualEnds.saddlePath`: **the path of the members of the move.**

## Main results

* `TangleGeneral.Higher.IsDualEnds.isSaddle_saddlePath`: **they are saddles.**
* `TangleGeneral.Higher.IsDualEnds.saddlePath_member`: the members at fixed times.
* `TangleGeneral.Higher.IsDualEnds.isPlanePlaced_of_walled`: **placed between walls.**
-/

open Matrix Set HigherBord
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

/-- The path at parameters and times given by a map. -/
def SaddlePath.reparam {S T S' T' : Type} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace S'] [TopologicalSpace T'] (Q : SaddlePath k n S T) (ψ : C(S' × T', S × T)) :
    SaddlePath k n S' T' where
  centre := Q.centre.comp ψ
  speed := Q.speed.comp ψ
  acrossProj := Q.acrossProj.comp ψ
  restProj := Q.restProj.comp ψ
  form := Q.form.comp ψ
  profile := Q.profile.comp ((ContinuousMap.id ℝ).prodMap ψ)

/-- **It is one of saddles.** -/
theorem SaddlePath.IsSaddle.reparam {S T S' T' : Type} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace S'] [TopologicalSpace T'] {Q : SaddlePath k n S T} {p : Fin (n + 1)} {sgn : ℝ}
    (h : Q.IsSaddle p sgn) (ψ : C(S' × T', S × T)) : (Q.reparam ψ).IsSaddle p sgn where
  pos := h.pos
  abs_sign := h.abs_sign
  centre_axis q := h.centre_axis (ψ q)
  speed_axis q := h.speed_axis (ψ q)
  across_axis q := h.across_axis (ψ q)
  onto q := h.onto (ψ q)
  symm q := h.symm (ψ q)
  rest_mem q := h.rest_mem (ψ q)
  rest_fix q := h.rest_fix (ψ q)
  rest_pos q := h.rest_pos (ψ q)
  neg q := h.neg (ψ q)

/-- The vertices of the longer simplex onto those of the shorter, the last onto the first. -/
def stretchVertex (l : ℕ) : Fin (l + 1 + 1) → Fin (l + 1) :=
  Fin.lastCases 0 id

/-- The point of the longer simplex over a point, at a time. -/
def stretchPoint (s : Fin (l + 1) → ℝ) (t : ℝ) : Fin (l + 1 + 1) → ℝ :=
  Fin.snoc (Function.update s 0 (s 0 - t)) t

/-- It lies over the point. -/
theorem pushforward_stretchPoint (s : Fin (l + 1) → ℝ) (t : ℝ) :
    ExtSimplex.pushforward (stretchVertex l) (stretchPoint s t) = s := by
  funext j
  simp only [ExtSimplex.pushforward, ContinuousLinearMap.coe_pi', FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [stretchVertex, stretchPoint, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.snoc_castSucc, Fin.snoc_last, id, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj, hj.symm]

/-- The points with the times, in the longer simplex. -/
def stretchMap (l : ℕ) : C(ExtSimplex l × I, ExtSimplex (l + 1)) where
  toFun q := ⟨stretchPoint q.1.1 q.2, by
    show ∑ a, stretchPoint q.1.1 (q.2 : ℝ) a = 1
    rw [Fin.sum_univ_castSucc]
    simp only [stretchPoint, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Finset.sum_update_of_mem (Finset.mem_univ _), ← Finset.erase_eq]
    have := Finset.add_sum_erase Finset.univ q.1.1 (Finset.mem_univ 0)
    have h₁ : ∑ a, q.1.1 a = 1 := q.1.2
    linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun a ↦ ?_) _
    induction a using Fin.lastCases with
    | last =>
      simpa [stretchPoint, Function.comp_def] using
        continuous_subtype_val.comp (continuous_snd (X := ExtSimplex l) (Y := I))
    | cast a =>
      simp only [stretchPoint, Fin.snoc_castSucc]
      have hs : ∀ b, Continuous fun q : ExtSimplex l × I ↦ q.1.1 b := fun b ↦
        (continuous_apply b).comp (continuous_subtype_val.comp continuous_fst)
      rcases eq_or_ne a 0 with rfl | ha
      · simpa [Pi.sub_def] using
          (hs 0).sub (continuous_subtype_val.comp (continuous_snd (X := ExtSimplex l) (Y := I)))
      · simpa [ha] using hs a

/-- **The data with the time as a coordinate.** -/
def DualEnds.stretch (D : DualEnds k n i l) : DualEnds k n i (l + 1) :=
  let π := ExtSimplex.pushforward (stretchVertex l)
  { centre := D.centre ∘ π
    plane := D.plane ∘ π
    startProfile := fun z ↦ D.startProfile (z.1, π z.2)
    endProfile := fun z ↦ D.endProfile (z.1, π z.2)
    startFraming := D.startFraming ∘ π
    startRows := D.startRows ∘ π
    startProduct := D.startProduct ∘ π
    startShare := D.startShare ∘ π
    startFactor := D.startFactor ∘ π
    endFraming := D.endFraming ∘ π
    endProduct := D.endProduct ∘ π
    endScale := D.endScale ∘ π
    endFactor := D.endFactor ∘ π }

namespace IsDualEnds

variable {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
  {D : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D)
include h

/-- **The hypotheses stay.** -/
theorem stretch : IsDualEnds R₀ a₀ D.stretch := by
  have hπ : ContDiff ℝ ∞ (ExtSimplex.pushforward (stretchVertex l)) :=
    (ExtSimplex.pushforward (stretchVertex l)).contDiff
  have hz : ContDiff ℝ ∞ fun z : ℝ × (Fin (l + 1 + 1) → ℝ) ↦
      (z.1, ExtSimplex.pushforward (stretchVertex l) z.2) :=
    contDiff_fst.prodMk (hπ.comp contDiff_snd)
  exact
  { contDiff_centre := h.contDiff_centre.comp hπ
    isPlaneField :=
      { contDiff := h.isPlaneField.contDiff.comp hπ
        idem := fun s ↦ h.isPlaneField.idem (ExtSimplex.map _ s)
        finrank_range := fun s ↦ h.isPlaneField.finrank_range (ExtSimplex.map _ s) }
    contDiff_startProfile := h.contDiff_startProfile.comp hz
    contDiff_endProfile := h.contDiff_endProfile.comp hz
    contDiff_startFraming := fun a b ↦ (h.contDiff_startFraming a b).comp hπ
    contDiff_startRows := fun a b ↦ (h.contDiff_startRows a b).comp hπ
    contDiff_startProduct := fun a b ↦ (h.contDiff_startProduct a b).comp hπ
    contDiff_startShare := h.contDiff_startShare.comp hπ
    contDiff_startFactor := h.contDiff_startFactor.comp hπ
    contDiff_endFraming := fun a b ↦ (h.contDiff_endFraming a b).comp hπ
    contDiff_endProduct := fun a b ↦ (h.contDiff_endProduct a b).comp hπ
    contDiff_endScale := h.contDiff_endScale.comp hπ
    contDiff_endFactor := h.contDiff_endFactor.comp hπ
    posDef_start := fun u ↦ h.posDef_start _
    posDef_end := fun u ↦ h.posDef_end _
    rows_framing := fun u ↦ h.rows_framing _
    start_orth := fun u ↦ h.start_orth _
    plane_start := fun s ↦ h.plane_start (ExtSimplex.map _ s)
    plane_end := fun s ↦ h.plane_end (ExtSimplex.map _ s)
    pairing_start := fun u ↦ h.pairing_start _
    pairing_end := fun u ↦ h.pairing_end _
    startShare_pos := fun u ↦ h.startShare_pos _
    startShare_le := fun u ↦ h.startShare_le _
    startFactor_pos := fun u ↦ h.startFactor_pos _
    endScale_pos := fun u ↦ h.endScale_pos _
    endFactor_pos := fun u ↦ h.endFactor_pos _
    end_allowed := fun u ↦ h.end_allowed _
    inflected := fun u ↦ h.inflected (ExtSimplex.pushforward (stretchVertex l) u) }

/-- The frame on the longer simplex. -/
theorem isStraightFrame_stretch :
    IsStraightFrame ((D.stretch.fieldsAt (fun v ↦ v (Fin.last _)) R₀ a₀).readSlopes R₀)
      (D.stretch.fieldsAt (fun v ↦ v (Fin.last _)) R₀ a₀).frame :=
  (h.stretch.isDualFields_fieldsAt _ (contDiff_apply ℝ ℝ _)).isStraightFrame_frame

omit [Fintype ι] h in
/-- The rows of a slope which reads coordinates read them in the coordinates of the fields. -/
theorem readSlopes_apply {m : ℕ} (G : DualFields k n i m) {a : Fin (i + 1)} {r : Fin (k + n)}
    (hR₀ : ∀ y, (R₀ a₀ *ᵥ y) a = y r) (u : Fin (m + 1) → ℝ) (x : Fin (k + n) → ℝ) :
    (G.readSlopes R₀ u a₀ *ᵥ x) a = G.frame.lift u x r := by
  show ((R₀ a₀ * orthoBasis (G.splitForm u)) *ᵥ x) a = _
  rw [← mulVec_mulVec]
  exact hR₀ _

omit h in
/-- The slopes in the coordinates vary continuously. -/
theorem continuous_readSlopes {m : ℕ} {G : DualFields k n i m} (hG : IsDualFields R₀ G)
    (a : Fin (i + 1)) (b : Fin (k + n)) :
    Continuous fun s : ExtSimplex m ↦ G.readSlopes R₀ s.1 a₀ a b := by
  simp only [DualFields.readSlopes, Matrix.mul_apply]
  exact continuous_finsetSum _ fun c _ ↦ continuous_const.mul
    ((contDiff_orthoBasis hG.contDiff_splitForm hG.posDef_splitForm c b).continuous.comp
      continuous_subtype_val)

variable {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)

/-- **The path of the members of a move of framings.** -/
def saddlePath : SaddlePath k n (ExtSimplex l) I :=
  (h.isStraightFrame_stretch.saddlePath hax hn
    (fun s a r ha hr ↦ readSlopes_apply _ (hR₀ a r ha hr) s.1)
    (continuous_readSlopes (h.stretch.isDualFields_fieldsAt _ (contDiff_apply ℝ ℝ _)))).reparam
    ((stretchMap l).prodMk (ContinuousMap.const _ (0 : I)))

/-- **They are saddles.** -/
theorem isSaddle_saddlePath {p : Fin (n + 1)} (hp : (p : ℕ) = i) :
    (h.saddlePath hax hn hR₀).IsSaddle p (straightRestSign n i) :=
  (h.isStraightFrame_stretch.isSaddle_saddlePath hax hn _ hp _).reparam _

/-- **The members are those of the frames at fixed times.** -/
theorem saddlePath_member {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ) (s : ExtSimplex l)
    {t : I} (ht : (t : ℝ) = τ s.1) {K : Fin (k + (n + 1)) → ℕ}
    (lo hi : ∀ a, Fin (K a + 1) → ℝ) :
    (h.saddlePath hax hn hR₀).member (s, t) lo hi =
      ((h.isDualFields_fieldsAt τ hτ).isStraightFrame_frame.saddlePath hax hn
        (fun s a r ha hr ↦ readSlopes_apply _ (hR₀ a r ha hr) s.1)
        (continuous_readSlopes (h.isDualFields_fieldsAt τ hτ))).member (s, 0) lo hi := by
  -- the fields there are those on the longer simplex
  have e : (D.fieldsAt τ R₀ a₀).frame.fixed s.1 =
      (D.stretch.fieldsAt (fun v ↦ v (Fin.last _)) R₀ a₀).frame.fixed
        (stretchMap l (s, t)).1 := by
    refine DualEnds.fieldsAt_congr D τ R₀ a₀ ?_ (by simp [stretchMap, stretchPoint, ht])
    simp only [DualEnds.fixed, DualEnds.stretch, Function.comp_apply, stretchMap,
      ContinuousMap.coe_mk, pushforward_stretchPoint]
  have e₁ := congrArg (fun G : StraightFrame k n i 0 ↦ G.centre 0) e
  have e₂ := congrArg (fun G : StraightFrame k n i 0 ↦ G.plane 0) e
  have e₃ := congrArg (fun G : StraightFrame k n i 0 ↦ G.read 0) e
  have e₄ := congrArg (fun G : StraightFrame k n i 0 ↦ G.lift 0) e
  have e₅ := congrArg (fun G : StraightFrame k n i 0 ↦ G.rows 0) e
  have e₆ := congrArg (fun G : StraightFrame k n i 0 ↦ G.axis 0) e
  have e₇ := congrArg (fun G : StraightFrame k n i 0 ↦ G.form 0) e
  have e₈ := congrArg (fun G : StraightFrame k n i 0 ↦ G.scale 0) e
  have e₉ := congrArg (fun G : StraightFrame k n i 0 ↦ G.weight 0) e
  have e₁₀ := fun X : ℝ ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.profile (X, 0)) e
  have e₁₁ := fun X : ℝ ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.model (X, 0)) e
  simp only [StraightFrame.fixed] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁
  simp only [saddlePath, SaddlePath.reparam, SaddlePath.member, IsStraightFrame.saddlePath,
    ContinuousMap.comp_apply, ContinuousMap.prod_eval, ContinuousMap.const_apply,
    ContinuousMap.coe_mk, ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map,
    StraightFrame.unitSpeed, StraightFrame.acrossMap, StraightFrame.rawForm,
    StraightFrame.formAt, StraightFrame.profileAt, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀,
    e₁₁]

/-- **Between walls the move is placed** at all times of the parameters in the interval. -/
theorem isPlanePlaced_of_walled {p : Fin (n + 1)} {τ : (Fin (l + 1) → ℝ) → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hτI : ∀ s : ExtSimplex l, τ s.1 ∈ Icc (0 : ℝ) 1)
    {K : Fin (k + (n + 1)) → ℕ} (J : ∀ a, IntSimplex (K a) l)
    (hw : ∀ (s : ExtSimplex l), ∃ (side : ∀ a, Fin (K a + 1) → Bool) (B : WallBudget),
      IsWalled p side B ((h.saddlePath hax hn hR₀).member (s, ⟨τ s.1, hτI s⟩)
          (fun a b ↦ (J a).a b s) fun a b ↦ (J a).b b s) ∧
        IsWalledFold side ((h.saddlePath hax hn hR₀).member (s, ⟨τ s.1, hτI s⟩)
          (fun a b ↦ (J a).a b s) fun a b ↦ (J a).b b s)) :
    IsPlanePlaced (D.fieldsAt τ R₀ a₀).frame.centre (D.fieldsAt τ R₀ a₀).frame.plane
      ((D.fieldsAt τ R₀ a₀).frame.timedHeight ax fun _ ↦ 0) J := by
  have hG := h.isDualFields_fieldsAt τ hτ
  refine hG.isStraightFrame_frame.isPlanePlaced_of_walled (p := p) hax hn
    (fun s a r ha hr ↦ readSlopes_apply _ (hR₀ a r ha hr) s.1) (continuous_readSlopes hG) _ J
    fun s t ht ↦ ?_
  obtain rfl : t = 0 :=
    Subtype.ext (ht.trans (by simp [StraightFrame.moveTime, acrossScale_zero]))
  obtain ⟨side, B, hB, hF⟩ := hw s
  exact ⟨side, B, (h.saddlePath_member hax hn hR₀ hτ s (t := ⟨τ s.1, hτI s⟩) rfl _ _) ▸ hB,
    (h.saddlePath_member hax hn hR₀ hτ s (t := ⟨τ s.1, hτI s⟩) rfl _ _) ▸ hF⟩

end IsDualEnds

end TangleGeneral.Higher
