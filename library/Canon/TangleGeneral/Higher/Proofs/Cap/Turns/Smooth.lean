import Canon.Lemmas.TangleGeneral.SmoothFaces
import Canon.TangleGeneral.Generation.Proofs.SmoothPart
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Frames

/-!
# Paths of frames with smooth starting frames

The members over horizontal planes need starting frames which are smooth in the parameter. A
continuous family of paths of frames deforms to one with smooth starting frames by adding a small
horizontal change which fades along the paths, smaller at each parameter than the margin within
which all frames of the path stay injective. So the families with smooth starting frames include
in all paths of frames, and are read in the cap turns, by weak equivalences.

## Main definitions

* `TangleGeneral.Higher.startDir`: the starting frame, in horizontal coordinates.
* `TangleGeneral.Higher.smoothFrameSet`: the families with smooth starting frames.
* `TangleGeneral.Higher.frameTurn`, `TangleGeneral.Higher.frameDir`: a family as the turn and the
  plane of a member.

## Main results

* `TangleGeneral.Higher.exists_startDir_push`: small changes of starting frames along paths.
* `TangleGeneral.Higher.hasSmoothing_startDirOn`, `hasSmoothing_startDir`: the deformation, also
  within an open set of starting frames.
* `TangleGeneral.Higher.isWeakEquivalence_smoothFrameSet_read`: the parameters of caps.
* `TangleGeneral.Higher.contDiff_frameDir`, `TangleGeneral.Higher.frameTurn_zero`: the data of
  members.
-/

open CategoryTheory HigherBord HigherCat
open TangleGeneral.Generation (smoothPart HasSmoothing)
open scoped unitInterval ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **The starting frame of a path of frames**, in horizontal coordinates. -/
def startDir : C(CapFrames k n, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) :=
  ⟨fun f => (horizontal k n).comp (f.1 0),
    continuous_const.clm_comp ((continuous_eval_const 0).comp continuous_subtype_val)⟩

/-- A vector without last coordinate is given by its horizontal coordinates. -/
theorem horizontalIncl_horizontal {w : Fin (k + (n + 1)) → ℝ} (h : w (Fin.last (k + n)) = 0) :
    horizontalIncl k n (horizontal k n w) = w := by
  funext i
  induction i using Fin.lastCases with
  | last => simpa [horizontalIncl] using h.symm
  | cast i => simp [horizontalIncl, horizontal]

/-- The horizontal vectors have no last coordinate. -/
theorem horizontalIncl_last (v : Fin (k + n) → ℝ) :
    horizontalIncl k n v (Fin.last (k + n)) = 0 := by
  simp [horizontalIncl]

/-- A path of frames starts at its starting frame. -/
theorem horizontalIncl_comp_startDir (f : CapFrames k n) :
    (horizontalIncl k n).comp (startDir f) = f.1 0 :=
  ContinuousLinearMap.ext fun v => horizontalIncl_horizontal (f.2.2.1 v)

/-- **The families of paths of frames with smooth starting frames.** -/
abbrev smoothFrameSet (k n : ℕ) :
    SSet.Subcomplex (ContinuousMap.yonedaPresheaf extSimplexTop (CapFrames k n) : SSet.{0}) :=
  smoothPart (startDir (k := k) (n := n))

/-- The left inverses along a family of paths of frames. -/
def inversesAlong {X : Type} [TopologicalSpace X] (x : C(X, CapFrames k n)) :
    C(X, C(I, (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))) :=
  (⟨fun p => leftInverse ((x p.1).1 p.2), continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp (g := leftInverse) (f := fun p : X × I => (x p.1).1 p.2)
      (continuousAt_leftInverse ((x p.1).2.1 p.2))
      ((continuous_subtype_val.comp (x.continuous.comp continuous_fst)).eval
        continuous_snd).continuousAt⟩ :
    C(X × I, (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))).curry

/-- **Frames stay injective within the margin of their left inverses.** -/
theorem injective_add_of_norm_lt {f w : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hf : Function.Injective f) {c b : ℝ} (hc : |c| ≤ 1) (hb : ‖leftInverse f‖ ≤ b)
    (h : b * ‖w‖ < 1) : Function.Injective (f + c • w) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => norm_le_zero_iff.1 ?_
  have e : f v = -(c • w v) := eq_neg_of_add_eq_zero_left hv
  have hb' : 0 ≤ b := (norm_nonneg _).trans hb
  have h₁ : ‖v‖ ≤ b * ‖w‖ * ‖v‖ := calc
    ‖v‖ = ‖leftInverse f (f v)‖ := by rw [leftInverse_apply hf]
    _ ≤ b * ‖f v‖ := ((leftInverse f).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    _ ≤ b * (‖w‖ * ‖v‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hb'
      rw [e, norm_neg, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (w.le_opNorm v)
    _ = _ := (mul_assoc _ _ _).symm
  nlinarith [norm_nonneg v]

/-- A point has a positive margin in an open set, continuous in the point. -/
theorem exists_margin {E : Type*} [NormedAddCommGroup E] {V : Set E} (hV : IsOpen V) :
    ∃ δ : E → ℝ, Continuous δ ∧ (∀ y ∈ V, 0 < δ y) ∧
      ∀ y ∈ V, ∀ z, ‖z - y‖ < δ y → z ∈ V := by
  rcases Vᶜ.eq_empty_or_nonempty with h | h
  · exact ⟨fun _ => 1, continuous_const, fun _ _ => one_pos,
      fun y _ z _ => Set.compl_empty_iff.1 h ▸ Set.mem_univ z⟩
  · refine ⟨fun y => Metric.infDist y Vᶜ, Metric.continuous_infDist_pt _, fun y hy =>
      (hV.isClosed_compl.notMem_iff_infDist_pos h).1 (not_not_intro hy), fun y _ z hz => ?_⟩
    exact not_not.1 (Metric.notMem_of_dist_lt_infDist
      (show dist y z < Metric.infDist y Vᶜ by rwa [dist_eq_norm_sub']))

/-- The starting frame of a path of frames with starting frame in a set. -/
def startDirOn (V : Set ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))) :
    C({f : CapFrames k n // startDir f ∈ V}, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) :=
  startDir.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- A correction so small stays small against a bound of the inverses. -/
theorem mul_norm_comp_lt_one {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : F →L[ℝ] G) {d : E →L[ℝ] F} {b : ℝ} (hb : 0 ≤ b)
    (hd : ‖d‖ < ((1 + ‖i‖) * (1 + b))⁻¹) : b * ‖i.comp d‖ < 1 := by
  have h₁ : ‖i.comp d‖ ≤ (1 + ‖i‖) * ‖d‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  calc b * ‖i.comp d‖ ≤ (1 + b) * ((1 + ‖i‖) * ‖d‖) :=
        mul_le_mul (le_add_of_nonneg_left zero_le_one) h₁ (norm_nonneg _) (by positivity)
    _ = ((1 + ‖i‖) * (1 + b)) * ‖d‖ := by ring
    _ < 1 := by rwa [← one_div, lt_div_iff₀ (by positivity), mul_comm] at hd

/-- **Small changes of the starting frames** of a family of paths of frames extend along the
paths: with a margin, continuous in the parameter, each smaller change is made by a deformation of
the family which moves the starting frames linearly and only where they change. -/
theorem exists_startDir_push {l : ℕ} (x : C(ExtSimplex l, CapFrames k n)) :
    ∃ b : ExtSimplex l → ℝ, Continuous b ∧ (∀ s, 0 < b s) ∧
      ∀ d : C(ExtSimplex l, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)), (∀ s, ‖d s‖ < b s) →
        ∃ H : C(I × ExtSimplex l, CapFrames k n),
          (∀ t s, startDir (H (t, s)) = startDir (x s) + (t : ℝ) • d s) ∧
            ∀ t s, (t = 0 ∨ d s = 0) → H (t, s) = x s := by
  let B := inversesAlong x
  let a : ℝ := 1 + ‖horizontalIncl k n‖
  have ha : 0 < a := by positivity
  have hBc : Continuous fun s : ExtSimplex l => (a * (1 + ‖B s‖))⁻¹ :=
    Continuous.inv₀ (f := fun s => a * (1 + ‖B s‖))
      (continuous_const.mul (continuous_const.add ((continuous_norm
        (E := C(I, (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)))).comp B.continuous)))
      fun s => (mul_pos ha (by positivity)).ne'
  refine ⟨fun s => (a * (1 + ‖B s‖))⁻¹, hBc, fun s => by positivity, fun d hd => ?_⟩
  let w : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    fun s => (horizontalIncl k n).comp (d s)
  have hw : Continuous w := continuous_const.clm_comp d.continuous
  have hw₁ : ∀ s, ‖B s‖ * ‖w s‖ < 1 := fun s =>
    mul_norm_comp_lt_one (horizontalIncl k n) ((norm_nonneg (B s)) :) (hd s)
  let vec : (I × ExtSimplex l) × I → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    fun p => (x p.1.2).1 p.2 + ((p.1.1 : ℝ) * (1 - (p.2 : ℝ))) • w p.1.2
  have hc : Continuous vec :=
    ((continuous_subtype_val.comp (x.continuous.comp (continuous_snd.comp continuous_fst))).eval
      continuous_snd).add
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).smul
        (hw.comp (continuous_snd.comp continuous_fst)))
  let L : C(I × ExtSimplex l, C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) :=
    (⟨vec, hc⟩ :
      C((I × ExtSimplex l) × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))).curry
  have hinj : ∀ p t, Function.Injective (L p t) := fun p t => by
    refine injective_add_of_norm_lt ((x p.2).2.1 t) ?_ ((B p.2).norm_coe_le_norm t) (hw₁ p.2)
    rw [abs_of_nonneg (mul_nonneg p.1.2.1 (sub_nonneg.2 t.2.2))]
    exact mul_le_one₀ p.1.2.2 (sub_nonneg.2 t.2.2) (by linarith [t.2.1])
  have h₀ : ∀ p v, L p 0 v (Fin.last (k + n)) = 0 := fun p v => by
    have h : (x p.2).1 0 v (Fin.last (k + n)) = 0 := (x p.2).2.2.1 v
    show vec (p, 0) v (Fin.last (k + n)) = 0
    simp [vec, w, h, horizontalIncl_last]
  have h₁ : ∀ p, L p 1 = lastFrame k n := fun p => by
    show vec (p, 1) = _
    simpa [vec] using (x p.2).2.2.2
  refine ⟨⟨fun p => ⟨L p, hinj p, h₀ p, h₁ p⟩, L.continuous.subtype_mk _⟩, fun t s => ?_,
    fun t s hts => Subtype.ext (ContinuousMap.ext fun τ => ?_)⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    show horizontal k n (vec ((t, s), 0) v) = horizontal k n ((x s).1 0 v) + (t : ℝ) • d s v
    simp [vec, w]
  · show vec ((t, s), τ) = (x s).1 τ
    rcases hts with rfl | h
    · simp [vec]
    · simp [vec, w, h]

/-- **Families of paths of frames with starting frames in an open set deform to smooth starting
frames** there, relative to hyperplanes. -/
theorem hasSmoothing_startDirOn {V : Set ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))}
    (hV : IsOpen V) : HasSmoothing (startDirOn (k := k) V) := by
  intro l F x' hx
  obtain ⟨δ, hδc, hδpos, hδ⟩ := exists_margin hV
  let x : C(ExtSimplex l, CapFrames k n) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C({f : CapFrames k n // startDir f ∈ V}, _)).comp x'
  obtain ⟨b, hbc, hb, hpush⟩ := exists_startDir_push x
  obtain ⟨G, hG, hnear, hGF⟩ := exists_isSmooth_near_of_pos (g := fun s => startDir (x s))
    (startDir.comp x).continuous hx (hbc.min (hδc.comp (startDir.comp x).continuous))
    fun s => lt_min (hb s) (hδpos _ (x' s).2)
  have hGc : Continuous G := by
    obtain ⟨G', hG', hG''⟩ := hG
    exact (hG'.continuous.comp continuous_subtype_val).congr hG''
  obtain ⟨H, hstart, hfix⟩ := hpush
    ⟨fun s => G s - startDir (x s), hGc.sub (startDir.comp x).continuous⟩
    fun s => (hnear s).trans_le (min_le_left _ _)
  have hmem : ∀ p : I × ExtSimplex l, startDir (H p) ∈ V := fun ⟨t, s⟩ => by
    refine hδ _ (x' s).2 _ (lt_of_le_of_lt ?_ ((hnear s).trans_le (min_le_right _ _)))
    show ‖startDir (H (t, s)) - startDir (x s)‖ ≤ _
    rw [hstart, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
  refine ⟨⟨fun p => ⟨H p, hmem p⟩, H.continuous.subtype_mk _⟩,
    fun s => Subtype.ext (hfix 0 s (Or.inl rfl)), Generation.isSmooth_congr hG fun s => ?_,
    fun i hi t s hs => Subtype.ext (hfix t s (Or.inr ?_))⟩
  · show G s = startDir (H (1, s))
    simp [hstart]
  · show G s - startDir (x s) = 0
    rw [hGF i hi s hs, sub_self]

/-- **Families of paths of frames deform to smooth starting frames** relative to hyperplanes. -/
theorem hasSmoothing_startDir : HasSmoothing (startDir (k := k) (n := n)) := fun l F x hx =>
  let ⟨H, h₀, h₁, hF⟩ := hasSmoothing_startDirOn (isOpen_univ (X := _)) l F
    ⟨fun s => ⟨x s, Set.mem_univ _⟩, x.continuous.subtype_mk _⟩ hx
  ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C({_f : CapFrames k n // _}, _)).comp H,
    fun s => congrArg Subtype.val (h₀ s), h₁,
    fun i hi t s hs => congrArg Subtype.val (hF i hi t s hs)⟩

/-- The families with smooth starting frames form a Kan complex. -/
instance kanComplex_smoothFrameSet : SSet.KanComplex (smoothFrameSet k n : SSet.{0}) :=
  hasSmoothing_startDir.kanComplex_smoothPart

/-- **Smooth starting frames suffice.** -/
theorem isWeakEquivalence_smoothFrameSet_ι :
    Canon.IsWeakEquivalence (smoothFrameSet k n).ι :=
  hasSmoothing_startDir.isWeakEquivalence_smoothPart_ι

/-- **Families of paths of frames with smooth starting frames model families of cap turns.** -/
theorem isWeakEquivalence_smoothFrameSet_read :
    Canon.IsWeakEquivalence ((smoothFrameSet k n).ι ≫ extSing.map CapFrames.plane) :=
  isWeakEquivalence_smoothFrameSet_ι.comp isWeakEquivalence_map_plane

/-- A family of paths of frames, as a map of parameters and times. -/
def frameTurn {l : ℕ} (x : C(ExtSimplex l, CapFrames k n)) :
    C(ExtSimplex l × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :=
  ⟨fun q => (x q.1).1 q.2,
    (continuous_subtype_val.comp (x.continuous.comp continuous_fst)).eval continuous_snd⟩

/-- The frames of a family are injective. -/
theorem injective_frameTurn {l : ℕ} (x : C(ExtSimplex l, CapFrames k n)) (q : ExtSimplex l × I) :
    Function.Injective (frameTurn x q) :=
  (x q.1).2.1 q.2

/-- They end at the frame of the last coordinates. -/
theorem frameTurn_one {l : ℕ} (x : C(ExtSimplex l, CapFrames k n)) (s : ExtSimplex l) :
    frameTurn x (s, 1) = lastFrame k n :=
  (x s).2.2.2

/-- The plane of a member over a family: the starting frames at the projected parameters. -/
def frameDir {l : ℕ} (x : C(ExtSimplex l, CapFrames k n)) (y : Fin (l + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  startDir (x (toSimplex y))

/-- At the start the frames of a family are those of its plane. -/
theorem frameTurn_zero {l : ℕ} (x : C(ExtSimplex l, CapFrames k n)) (s : ExtSimplex l) :
    frameTurn x (s, 0) = (horizontalIncl k n).comp (frameDir x s.1) := by
  rw [frameDir, toSimplex_val]
  exact (horizontalIncl_comp_startDir (x s)).symm

/-- On the extended simplex the plane of a pullback is the pulled back plane. -/
theorem frameDir_map {l m : ℕ} (x : C(ExtSimplex l, CapFrames k n))
    (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) :
    frameDir (x.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) s.1 =
      frameDir x (ExtSimplex.pushforward f s.1) :=
  congrArg (fun t => startDir (x t)) ((congrArg (ExtSimplex.map f) (toSimplex_val s)).trans
    (toSimplex_val (ExtSimplex.map f s)).symm)

/-- **A family with smooth starting frames has a smooth plane for a member to stand over.** -/
theorem contDiff_frameDir {L : SimplexCategoryᵒᵖ} (x : (smoothFrameSet k n : SSet.{0}).obj L) :
    ContDiff ℝ ∞ (frameDir (show C(ExtSimplex L.unop.len, CapFrames k n) from x.1)) := by
  obtain ⟨G, hG, hG'⟩ := x.2
  have hc : ContDiff ℝ ∞ fun y : Fin (L.unop.len + 1) → ℝ => (toSimplex y).1 := by
    show ContDiff ℝ ∞ fun y : Fin (L.unop.len + 1) → ℝ => y + Pi.single 0 (1 - ∑ i, y i)
    exact contDiff_id.add
      ((ContinuousLinearMap.single ℝ (fun _ : Fin (L.unop.len + 1) => ℝ) 0).contDiff.comp
        (contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)))
  convert hG.comp hc using 1
  exact funext fun y => (hG' (toSimplex y)).symm

end TangleGeneral.Higher
