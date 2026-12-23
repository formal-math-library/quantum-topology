import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Plateau
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SameShadow
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Reframe
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.StepInvariant
import Canon.Other.Proofs.Lemmas.Skein.Splitting.BandSides
import Canon.Other.Proofs.Lemmas.Skein.Splitting.ColumnTurn
import Canon.Other.Proofs.Lemmas.Skein.StatedTurn.Twisted

/-!
# The twist slice

A strand that crosses a cut with a full turn of its framing and back has the same state sum of
classes as a straight one: after one more turn on one side of the cut in each, the framings are
homotopic through tangles admissible at the cut, and one turn off the cuts multiplies both sums by
the same unit.

## Main results

* `Canon.SurfaceGluing.classValue_eq_of_twistSlice`
-/

noncomputable section

open Real Set Filter Function
open scoped Manifold ContDiff

namespace Canon.Skein

open LineKink

/-- The bump of the levels vanishes at distances from half of the width on. -/
lemma levelBump_eq_zero_of_le_abs {w x : ℝ} (hw : 0 < w) (h : w / 2 ≤ |x|) : levelBump w x = 0 :=
  levelBump_eq_zero hw fun hx => absurd h (not_le.2 (abs_lt.2 hx))

/-- The bump of the levels scales with the width. -/
lemma levelBump_mul {w : ℝ} (hw : w ≠ 0) (σ : ℝ) : levelBump w (w * σ) = levelBump 1 σ := by
  simp [levelBump, mul_div_cancel_left₀ σ hw]

/-- A turn about the place `σ₀`. -/
def shortTurn (σ₀ σ : ℝ) : ℝ := oneTurn (128 * (σ - σ₀))

/-- Turns after a short turn. -/
lemma shortTurn_of_le {σ₀ σ : ℝ} (h : σ ≤ σ₀ - 1 / 128) : shortTurn σ₀ σ = 0 :=
  oneTurn_of_le (by linarith)

/-- Turns before a short turn. -/
lemma shortTurn_of_ge {σ₀ σ : ℝ} (h : σ₀ + 1 / 128 ≤ σ) : shortTurn σ₀ σ = 2 * π :=
  oneTurn_of_ge (by linarith)

/-- A multiple of a bump is an angle of turning. -/
lemma isTurnAngle_bump {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (n : ℤ) :
    IsTurnAngle fun σ => n * (2 * π) * levelBump w σ :=
  ⟨contDiff_const.mul (contDiff_levelBump w), fun σ h =>
    ⟨0, by rw [levelBump_eq_zero_of_le_abs hw (by linarith)]; simp⟩⟩

/-- An angle with a short turn added is an angle of turning. -/
lemma IsTurnAngle.add_shortTurn {θ : ℝ → ℝ} (h : IsTurnAngle θ) {σ₀ : ℝ} (hσ : |σ₀| ≤ 3 / 8) :
    IsTurnAngle fun σ => θ σ + shortTurn σ₀ σ := by
  refine ⟨h.smooth.add (contDiff_oneTurn.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))), fun σ hs => ?_⟩
  obtain ⟨k, hk⟩ := h.turns σ hs
  obtain ⟨a, b⟩ := abs_le.1 hσ
  rcases le_abs'.1 hs with h' | h'
  · exact ⟨k, by rw [shortTurn_of_le (by linarith), hk, add_zero]⟩
  · exact ⟨k + 1, by rw [shortTurn_of_ge (by linarith), hk]; push_cast; ring⟩

/-- No turn is an angle of turning. -/
lemma isTurnAngle_zero : IsTurnAngle fun _ => 0 := ⟨contDiff_const, fun _ _ => ⟨0, by simp⟩⟩

end Canon.Skein

namespace Canon.SurfaceGluing

open Skein LineKink

variable {S : MarkedSurface} {G : SurfaceGluing S} {R : Type*} [CommRing R] {u : Rˣ} {ι : Type*}
  {b : ι → LevelBand S.punctured} (hb : Pairwise (Disjoint on fun e => (b e).range))
  (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
  (hline : ∀ e, ∀ x ∈ (b e).strip 0 0, x ∉ G.offCut)
  (hedge : ∀ (k : Fin G.numPieces) (x y : (G.piece k).punctured), SameBoundaryEdge x y →
    G.proj k x = G.proj k y → G.proj k x ∉ G.offCut → x = y)

include hb hcuts in
/-- Points of a band off its zero line are off the cuts. -/
lemma toFun_mem_offCut {e : ι} {q : ℝ × ℝ} (hq : q.1 ≠ 0) : (b e).toFun q ∈ G.offCut := by
  refine hcuts _ fun e' h => ?_
  obtain rfl : e' = e := by_contra fun hne =>
    (hb hne).notMem_of_mem_left ((b e').strip_subset_range _ _ h) ⟨q, rfl⟩
  obtain ⟨-, h1, h2⟩ := (b e').mem_strip.1 h
  rw [(b e').level_toFun] at h1 h2
  exact hq (le_antisymm h2 h1)

include hb hcuts hline hedge in
/-- Scaling the vectors of an admissible tangle keeps its value. -/
lemma classValue_scale {α : StatedTangle S.punctured}
    (hα : IsAdmissible b (fun _ => 0) α.strands) {k : ℝ} (hk : 0 < k) :
    G.classValue u (α.scale hk) = G.classValue u α := by
  set M : ℝ → ℝ := fun s => 1 + smoothTransition s * (k - 1)
  have hM : ContDiff ℝ ∞ M :=
    contDiff_const.add (smoothTransition.contDiff.mul contDiff_const)
  have hM0 : ∀ s, 0 < M s := fun s => by
    show 0 < 1 + smoothTransition s * (k - 1)
    rcases eq_or_lt_of_le (smoothTransition.le_one s) with e | e
    · rw [e]; linarith
    · nlinarith [mul_nonneg (smoothTransition.nonneg s) hk.le]
  have hT : ∀ x, IsTangle fun c t => scalePoint (M x) (α.strands c t) := fun x =>
    α.isTangleBand.scale (hM0 x)
  have h := classValue_member_eq (u := u) hb hcuts hline hedge
    (Γ := fun c p => scalePoint (M p.1) (α.strands c p.2)) (fun c => ?_) hT (fun x e => ?_)
    α.state 1 0
  · have h1 : ∀ q : FramedPoint S.punctured, scalePoint (M 1) q = scalePoint k q := fun q => by
      simp [M, smoothTransition.one]
    have h0 : ∀ q : FramedPoint S.punctured, scalePoint (M 0) q = q := fun q => by
      show (⟨q.proj, (1 + smoothTransition 0 * (k - 1)) • q.2⟩ : FramedPoint S.punctured) = q
      simp [smoothTransition.zero]
    refine (classValue_eq_of_support_eq ?_ ?_).trans (h.trans (classValue_eq_of_support_eq ?_ ?_))
    · ext q
      simp only [Tangle.mem_support_iff_strands]
      constructor <;> rintro ⟨c, t, ht, rfl⟩ <;> refine ⟨c, t, ht, ?_⟩ <;>
        cases c <;> simp [h1, StatedTangle.scale, StatedTangle.ofStrands, Tangle.strands]
    · refine congrArg Set.range (funext fun p => ?_)
      rfl
    · ext q
      simp only [Tangle.mem_support_iff_strands]
      constructor <;> rintro ⟨c, t, ht, rfl⟩ <;> refine ⟨c, t, ht, ?_⟩ <;>
        cases c <;> simp [h0, StatedTangle.ofStrands, Tangle.strands]
    · refine congrArg Set.range (funext fun p => ?_)
      rfl
  · intro p hp
    refine contMDiffWithinAt_smul_framedPoint (f := fun p : ℝ × ℝ => M p.1)
      ((hM.comp contDiff_fst).contMDiff p).contMDiffWithinAt ?_
    have hs : ContMDiffWithinAt 𝓘(ℝ) thickeningModel.tangent ∞ (α.strands c) (times c) p.2 := by
      rcases c with i | i
      exacts [(α.isBandWithinAt_loop i p.2).1, (α.isBandWithinAt_arc i hp.2).1]
    exact hs.comp p (contDiff_snd.contMDiff p).contMDiffWithinAt fun q hq => hq.2
  · refine (hα e).of_proj_eq α.isTangle_strands (fun c t _ => rfl) fun c t ht hm => ?_
    obtain ⟨l, hl, e'⟩ := (hα e).upright c t ht hm
    exact ⟨M x * l, mul_pos (hM0 x) hl, by
      rw [vector_scalePoint, e', Prod.smul_mk, smul_zero, smul_eq_mul]⟩

variable {χ : EuclideanSpace ℝ (Fin 2) → S.punctured} {c r : ℝ} {T : StatedTangle S.punctured}
  (W : IsColumnTrack χ c r modelBox axisCurve T.toTangle) {θ θ' : ℝ → ℝ}

include W in
/-- Between angles that agree at full turns where the segment meets the lines, all stages are
admissible. -/
lemma isAdmissible_retwist (hT : IsAdmissible b (fun _ => 0) T.strands)
    (h0 : ∀ e σ, |σ| < 1 → (windowMap χ (fun _ => c) r (axis σ)).1 ∈ (b e).strip 0 0 →
      θ σ = θ' σ ∧ ∃ k : ℤ, θ σ = k * (2 * π)) (x : ℝ) :
    IsAdmissible b (fun _ => 0) fun j t =>
      trackMove (windowMap χ (fun _ => c) r '' modelBox) (IsColumnTrack.coordinate χ)
        (fun p => columnFramed χ c r (retwist θ θ' p)) x (T.strands j t) := by
  intro e
  refine (hT e).of_proj_eq T.isTangle_strands (fun j t ht => ?_) fun j t ht hm => ?_
  · exact W.isTrack.proj_trackMove (fun σ _ => rfl)
      (T.mem_support_iff_strands.2 ⟨j, t, ht, rfl⟩)
  · have hs : T.strands j t ∈ T.support :=
      T.mem_support_iff_strands.2 ⟨j, t, ht, rfl⟩
    by_cases hU : (T.strands j t).proj ∈ windowMap χ (fun _ => c) r '' modelBox
    · obtain ⟨hD, he⟩ := W.isTrack.cases _ hs hU
      set σ := IsColumnTrack.coordinate χ (T.strands j t).proj
      obtain ⟨heq, k, hk⟩ := h0 e σ (abs_lt.2 hD)
        (by rw [he] at hm; exact hm)
      rw [trackMove, if_pos hU]
      refine ⟨r, W.pos, ?_⟩
      show (columnFramed χ c r (retwist θ θ' (x, σ))).vector = _
      rw [show retwist θ θ' (x, σ) = (axis σ, vertical) by
        refine Prod.ext rfl ?_
        show twistFrame _ = _
        rw [← heq, show (1 - smoothTransition x) * θ σ + smoothTransition x * θ σ = θ σ by ring,
          hk, twistFrame_int], columnFramed_vertical W.chart]
      rfl
    · rw [trackMove, if_neg hU]
      exact (hT e).upright j t ht hm

include hb hcuts hline hedge in
/-- Angles that agree near the faces and at full turns at the lines give the same value. -/
lemma classValue_twisted_congr (hT : IsAdmissible b (fun _ => 0) T.strands) (hθ : IsTurnAngle θ)
    (hθ' : IsTurnAngle θ') (hfar : ∀ σ, 1 / 2 ≤ |σ| → θ σ = θ' σ)
    (h0 : ∀ e σ, |σ| < 1 → (windowMap χ (fun _ => c) r (axis σ)).1 ∈ (b e).strip 0 0 →
      θ σ = θ' σ ∧ ∃ k : ℤ, θ σ = k * (2 * π)) :
    G.classValue u (W.twisted hθ) = G.classValue u (W.twisted hθ') := by
  have hloc : IsLocalFamily (retwist θ θ') :=
    isLocalFamily_retwist hθ.smooth hθ'.smooth fun σ h => ⟨hfar σ h, hθ.turns σ h⟩
  have hfam := W.isTrackFamily hloc fun s σ => (hloc.mem_box_iff s σ).2
  have h := classValue_member_eq (u := u) hb hcuts hline hedge
    (Γ := fun j p => trackMove (windowMap χ (fun _ => c) r '' modelBox)
      (IsColumnTrack.coordinate χ) (fun p => columnFramed χ c r (retwist θ θ' p)) p.1
      (T.strands j p.2))
    (W.isTrack.contMDiffOn_trackMove hfam) (W.isTrack.isTangle_trackMove hfam)
    (isAdmissible_retwist W hT h0) T.state 0 1
  refine (classValue_eq_of_support_eq ?_ ?_).trans (h.trans (classValue_eq_of_support_eq ?_ ?_))
  · rw [W.support_twisted hθ]
    show _ = (W.isTrack.moved hfam 0).support
    rw [IsTrack.support_moved]
    congr 1
    exact image_congr fun σ _ => by simp [retwist, smoothTransition.zero]
  · exact (W.statedEnds_twisted hθ).trans (W.isTrack.statedEnds_moved hfam 0).symm
  · show (W.isTrack.moved hfam 1).support = _
    rw [W.support_twisted hθ', IsTrack.support_moved]
    congr 1
    exact image_congr fun σ _ => by simp [retwist, smoothTransition.one]
  · exact (W.isTrack.statedEnds_moved hfam 1).trans (W.statedEnds_twisted hθ').symm

include W in
/-- With full turns at the lines a turning segment keeps a tangle admissible. -/
lemma isAdmissible_twisted (hT : IsAdmissible b (fun _ => 0) T.strands) (hθ : IsTurnAngle θ)
    (h0 : ∀ e σ, |σ| < 1 → (windowMap χ (fun _ => c) r (axis σ)).1 ∈ (b e).strip 0 0 →
      ∃ k : ℤ, θ σ = k * (2 * π)) :
    IsAdmissible b (fun _ => 0) (W.twisted hθ).strands := by
  have h := isAdmissible_retwist W (θ := θ) (θ' := θ) hT (fun e σ h1 h2 => ⟨rfl, h0 e σ h1 h2⟩) 0
  rw [IsColumnTrack.twisted, IsColumnTrack.replaced, IsColumnTrack.moved, IsTrack.moved,
    StatedTangle.strands_ofStrands]
  exact h

include hb hcuts hedge in
/-- A turn in a short column off the cuts multiplies the value by `-A³`. -/
lemma classValue_twisted_turn (hT : IsAdmissible b (fun _ => 0) T.strands)
    (hχ : IsPositivePlaneChart S.puncturedOrientation χ) {σ₀ : ℝ} (hσ : |σ₀| ≤ 3 / 8)
    (hoff : ∀ v, χ (segmentPlane σ₀ v) ∈ G.offCut) (hθ : IsTurnAngle θ) (hθ' : IsTurnAngle θ')
    (h0 : ∀ e σ, |σ| < 1 → (windowMap χ (fun _ => c) r (axis σ)).1 ∈ (b e).strip 0 0 →
      ∃ k : ℤ, θ σ = k * (2 * π))
    (hrest : ∀ σ, |σ - σ₀| < 1 / 128 → ∃ k : ℤ, θ σ = k * (2 * π))
    (he : ∀ σ, θ' σ = θ σ + shortTurn σ₀ σ) :
    G.classValue u (W.twisted hθ') =
      ((-((u ^ 2) ^ 3) : Rˣ) : R) • G.classValue u (W.twisted hθ) := by
  have hψ := hχ.comp_segmentPlane σ₀
  have W' := W.subTrack hθ (by linarith) rfl hψ.isPlaneChartMap hrest
  obtain ⟨β, hβ⟩ := exists_isPreimage_of_isAdmissible hb hcuts hedge
    (isAdmissible_twisted W hT hθ h0)
  rw [← classValue_turned hψ hoff W' ⟨β, hβ⟩]
  refine (classValue_eq_of_support_eq ?_ ?_).symm
  · exact W.support_turned_subTrack hθ (by linarith) rfl W' hrest hθ' he
  · rw [IsColumnTrack.replaced, IsColumnTrack.moved, IsTrack.statedEnds_moved,
      W.statedEnds_twisted, W.statedEnds_twisted]

include hb hcuts hline hedge in
/-- A turn of the framing by full turns and back over a cut does not change the value. -/
theorem classValue_twisted_bump (hT : IsAdmissible b (fun _ => 0) T.strands)
    (hχ : IsPositivePlaneChart S.puncturedOrientation χ)
    (hoff : ∀ v, v 1 ≠ 0 → χ v ∈ G.offCut)
    (hzero : ∀ e σ, |σ| < 1 → (windowMap χ (fun _ => c) r (axis σ)).1 ∈ (b e).strip 0 0 → σ = 0)
    {n : ℤˣ} (hθ : IsTurnAngle fun σ => ((n : ℤ) : ℝ) * (2 * π) * levelBump 1 σ) :
    G.classValue u (W.twisted hθ) = G.classValue u T := by
  have hseg : ∀ σ₀ : ℝ, |σ₀| = 3 / 8 → ∀ v, χ (segmentPlane σ₀ v) ∈ G.offCut := fun σ₀ h v => by
    refine hoff _ fun h0 => ?_
    simp [segmentPlane] at h0
    have hw := abs_lt.1 (Bigon.abs_wideRamp_lt (v 1))
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 8) |>.1 h with e | e <;> linarith [hw.1, hw.2]
  set θ₂ : ℝ → ℝ := fun σ => ((n : ℤ) : ℝ) * (2 * π) * levelBump (1 / 2) σ
  have h₂ : IsTurnAngle θ₂ := isTurnAngle_bump (by norm_num) (by norm_num) _
  have hat0 : levelBump 1 0 = 1 ∧ levelBump (1 / 2) 0 = 1 := ⟨levelBump_zero _, levelBump_zero _⟩
  -- where the turns go
  obtain ⟨p, q, hp, hq, hval⟩ : ∃ p q : ℝ, |p| = 3 / 8 ∧ q = -p ∧
      θ₂ 0 + shortTurn p 0 = shortTurn q 0 := by
    rcases Int.units_eq_one_or n with rfl | rfl
    · refine ⟨3 / 8, -(3 / 8), by norm_num, rfl, ?_⟩
      rw [shortTurn_of_le (by norm_num), shortTurn_of_ge (by norm_num)]
      simp [θ₂, levelBump_zero]
    · refine ⟨-(3 / 8), 3 / 8, by norm_num, by norm_num, ?_⟩
      rw [shortTurn_of_ge (σ₀ := -(3 / 8)) (by norm_num), shortTurn_of_le (by norm_num)]
      simp [θ₂, levelBump_zero]
  have hq' : |q| = 3 / 8 := by rw [hq, abs_neg, hp]
  have h₃ := h₂.add_shortTurn hp.le
  have h₄ := isTurnAngle_zero.add_shortTurn hq'.le
  have hfarTurn : ∀ σ, 1 / 2 ≤ |σ| → shortTurn p σ = shortTurn q σ := fun σ h => by
    obtain ⟨a, a'⟩ := abs_le.1 hp.le
    obtain ⟨d, d'⟩ := abs_le.1 hq'.le
    rcases le_abs'.1 h with h' | h'
    · rw [shortTurn_of_le (by linarith), shortTurn_of_le (by linarith)]
    · rw [shortTurn_of_ge (by linarith), shortTurn_of_ge (by linarith)]
  have hb2 : ∀ σ, 1 / 4 ≤ |σ| → θ₂ σ = 0 := fun σ h =>
    mul_eq_zero_of_right _ (levelBump_eq_zero_of_le_abs (by norm_num) (by linarith))
  have e1 : G.classValue u (W.twisted hθ) = G.classValue u (W.twisted h₂) :=
    classValue_twisted_congr hb hcuts hline hedge W hT hθ h₂
      (fun σ h => (mul_eq_zero_of_right _ (levelBump_eq_zero_of_le_abs one_pos h)).trans
        (hb2 σ (by linarith)).symm)
      fun e σ hs hm => by
        obtain rfl := hzero e σ hs hm
        exact ⟨by simp only [θ₂, hat0], n, by simp only [hat0, mul_one]⟩
  have t3 := classValue_twisted_turn (u := u) hb hcuts hedge W hT hχ hp.le (hseg p hp) h₂ h₃
    (fun e σ hs hm => by obtain rfl := hzero e σ hs hm; exact ⟨n, by simp only [θ₂, hat0, mul_one]⟩)
    (fun σ h => ⟨0, by
      rw [hb2 σ (by
        have := abs_sub_abs_le_abs_sub p σ
        rw [abs_sub_comm p σ, hp] at this
        linarith)]
      simp⟩)
    fun σ => rfl
  have t4 := classValue_twisted_turn (u := u) hb hcuts hedge W hT hχ hq'.le (hseg q hq')
    isTurnAngle_zero h₄ (fun _ _ _ _ => ⟨0, by simp⟩) (fun _ _ => ⟨0, by simp⟩) fun σ => rfl
  have e34 : G.classValue u (W.twisted h₃) = G.classValue u (W.twisted h₄) :=
    classValue_twisted_congr hb hcuts hline hedge W hT h₃ h₄
      (fun σ h => by simp [hb2 σ (by linarith), hfarTurn σ h])
      fun e σ hs hm => by
        obtain rfl := hzero e σ hs hm
        refine ⟨by rw [hval, zero_add], ?_⟩
        show ∃ k : ℤ, θ₂ 0 + shortTurn p 0 = _
        rw [hval]
        rcases le_total q 0 with hq0 | hq0
        · exact ⟨1, by rw [shortTurn_of_ge (by rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 8)).1 hq'
            with h | h <;> linarith)]; simp⟩
        · exact ⟨0, by rw [shortTurn_of_le (by rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 8)).1 hq'
            with h | h <;> linarith)]; simp⟩
  have hzeroT : G.classValue u (W.twisted isTurnAngle_zero) = G.classValue u T :=
    classValue_eq_of_support_eq (W.support_twisted_of_forall _ fun _ _ => ⟨0, by simp⟩)
      (W.statedEnds_twisted _)
  rw [e1, ← hzeroT]
  have key := t3.symm.trans (e34.trans t4)
  have h := congrArg (fun z => (((-((u ^ 2) ^ 3) : Rˣ)⁻¹ : Rˣ) : R) • z) key
  simpa only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] using h

include hb hcuts hline hedge in
/-- **The twist slice**: a strand turning its framing fully and back over a cut has the value of a
straight one. -/
theorem classValue_eq_of_twistSlice (e : ι) (α β : StatedTangle S.punctured) (w ρ : ℝ) (p : ℂ)
    (ε : ℤˣ) (N : ℕ) (τ : Fin N → ℂ) (hwin : IsWindow ρ p τ)
    (hα : IsAdmissible b (fun _ => 0) α.strands) (hβ : IsAdmissible b (fun _ => 0) β.strands)
    (hpair : IsSlicePair (b e) w (straightPart w τ ∪ twistPart w p ε)
      (straightPart w τ ∪ straightPart w ![p]) α β) :
    G.classValue u α = G.classValue u β := by
  obtain ⟨hρ, hwm, hout, -⟩ := hwin
  have hw := hpair.width_pos
  have hlo := (hwm ⟨le_rfl, by linarith⟩).1
  have hhi := (hwm ⟨by linarith, le_rfl⟩).2
  rw [← classValue_scale hb hcuts hline hedge hα hρ, ← classValue_scale hb hcuts hline hedge hβ hρ]
  -- a positive chart of the band, its second coordinate along the levels
  obtain ⟨τb, hτb, hor⟩ := exists_sign_preservesOrientationAt (b e)
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 !![0, w; -ρ, 0])
  have hL : ∀ v, L v = !₂[w * v 1, -ρ * v 0] := fun v => by
    ext i; fin_cases i <;>
      simp [L, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hdet : 0 < LinearMap.det L.toLinearMap := by
    simp [L]
    positivity
  have hplane : IsPositivePlaneChart S.puncturedOrientation (bandPlane (b e) τb) :=
    StatedClosed.isPositivePlaneChart_of_isOrientationPreserving (contMDiff_bandPlane _ _)
      ((b e).isOpenEmbedding.injective.comp fun x y h => PiLp.ext fun i => by
        obtain ⟨h0, h1⟩ := Prod.mk.inj h
        fin_cases i
        exacts [h0, mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hτb) h1]) hor
  set χ : EuclideanSpace ℝ (Fin 2) → S.punctured := fun v =>
    bandPlane (b e) τb (!₂[0, τb * p.re] + L v)
  have hχ : IsPositivePlaneChart S.puncturedOrientation χ := hplane.comp_affine L hdet _
  have hχv : ∀ v, χ v = (b e).toFun (w * v 1, p.re - τb * ρ * v 0) := fun v => by
    simp only [χ, bandPlane, hL]
    refine congrArg _ (Prod.ext (by simp) ?_)
    simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination p.re * hτb
  -- the coordinates of the column in the band
  let A : Space → ℝ × ℂ := fun q => (w * q 1, ⟨p.re - τb * ρ * q 0, p.im + ρ * q 2⟩)
  let DA : Space →L[ℝ] ℝ × ℂ :=
    (w • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod
      ((-(τb * ρ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) +
        ρ • (Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))))
  have hA : A = fun q => ((0 : ℝ), p) + DA q := funext fun q => by
    refine Prod.ext (by simp [A, DA]) (Complex.ext ?_ ?_) <;> simp [A, DA]
    ring
  have hwin' : ∀ q, windowMap χ (fun _ => p.im) ρ q = (b e).thick (A q) := fun q =>
    Prod.ext ((hχv _).trans (by simp [A, Skein.planePoint, LevelBand.thick])) rfl
  have hfr : ∀ q v : Space,
      columnFramed χ p.im ρ (q, v) = (b e).point (A q, DA v) := fun q v => by
    have hd : ∀ x, HasFDerivAt A DA x := fun x => hA ▸ (DA.hasFDerivAt.const_add _)
    have h := tangentMap_comp_at (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ × ℂ)) (I'' := thickeningModel)
      (f := A) (g := (b e).thick) (⟨q, v⟩ : TangentBundle (𝓡 3) Space)
      (((b e).contMDiff_thick _).mdifferentiableAt (by simp))
      (hd q).differentiableAt.mdifferentiableAt
    rw [show (b e).thick ∘ A = windowMap χ (fun _ => p.im) ρ from
      funext fun x => (hwin' x).symm] at h
    refine h.trans (congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) thickeningModel (b e).thick)
      (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)))
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) A q v = DA v
    rw [mfderiv_eq_fderiv, (hd q).fderiv]
    rfl
  have hscale : ∀ q v, scalePoint ρ ((b e).point (q, v)) = (b e).point (q, ρ • v) := fun q v =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (map_smul (mfderiv 𝓘(ℝ, ℝ × ℂ) thickeningModel
      (b e).thick q) ρ v).symm)
  have hax : ∀ σ : ℝ, A (axis σ) = (w * σ, p) := fun σ =>
    Prod.ext (by simp [A, axis]) (Complex.ext (by simp [A, axis]) (by simp [A, axis]))
  -- the twisting strand and the straight one in the column
  set n : ℤˣ := if τb = 1 then ε else -ε
  have hn : ((n : ℤ) : ℝ) = τb * (ε : ℤ) := by
    rcases mul_self_eq_one_iff.1 hτb with h | h
    · simp [n, h]
    · simp [n, h, show (-1 : ℝ) ≠ 1 by norm_num]
  set θ : ℝ → ℝ := fun σ => ((n : ℤ) : ℝ) * (2 * π) * levelBump 1 σ
  have htw : ∀ σ, columnFramed χ p.im ρ (axis σ, twistFrame (θ σ)) =
      scalePoint ρ ((b e).point ((w * σ, p), (0, Complex.exp ((2 * π * (ε : ℤ) *
        levelBump w (w * σ) : ℝ) * Complex.I) * Complex.I))) := fun σ => by
    rw [hfr, hscale, hax, levelBump_mul hw.ne']
    refine congrArg (fun v => (b e).point ((w * σ, p), v)) ?_
    have hθ : θ σ = τb * (2 * π * (ε : ℤ) * levelBump 1 σ) := by
      show ((n : ℤ) : ℝ) * _ * _ = _
      rw [hn]; ring
    rw [hθ]
    set φ := 2 * π * (ε : ℤ) * levelBump 1 σ
    rcases mul_self_eq_one_iff.1 hτb with h | h <;>
      refine Prod.ext (by simp [DA, twistFrame]) (Complex.ext ?_ ?_) <;>
      simp [DA, twistFrame, h, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  have hst : ∀ σ, columnFramed χ p.im ρ (axisCurve σ) =
      scalePoint ρ ((b e).point ((w * σ, p), (0, Complex.I))) := fun σ => by
    rw [axisCurve, hfr, hscale, hax]
    refine congrArg (fun v => (b e).point ((w * σ, p), v)) ?_
    refine Prod.ext (by simp [DA, vertical]) (Complex.ext ?_ ?_) <;> simp [DA, vertical]
  set U := windowMap χ (fun _ => p.im) ρ '' modelBox
  have hUstrip : ∀ z ∈ U, z.1 ∈ (b e).strip (-w) w := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hwin', LevelBand.strip]
    refine ⟨_, ⟨abs_le.1 ?_, trivial⟩, rfl⟩
    show |w * q 1| ≤ w
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (hq 1).le
  -- in the column only the strand at the place `p` is seen
  have hU : ∀ x (z : ℂ), (∃ j, z = τ j) ∨ z = p → (b e).thick (x, z) ∈ U →
      z = p ∧ |x / w| < 1 := by
    rintro x z hz ⟨q, hq, he⟩
    rw [hwin'] at he
    have he' := congrArg (b e).thickInv he
    rw [(b e).thickInv_thick, (b e).thickInv_thick] at he'
    obtain ⟨h1, h2⟩ := Prod.mk.inj he'
    have hzp : z = p := by
      rcases hz with ⟨j, rfl⟩ | rfl
      · refine absurd ?_ (hout j)
        rw [← h2]
        obtain ⟨a, a'⟩ := abs_lt.1 (hq 2)
        constructor <;> nlinarith
      · rfl
    exact ⟨hzp, by rw [← h1, mul_div_cancel_left₀ _ hw.ne']; exact hq 1⟩
  have hUaxis : ∀ σ : ℝ, |σ| < 1 → (b e).thick (w * σ, p) ∈ U := fun σ hσ =>
    ⟨axis σ, axis_mem_modelBox.2 hσ, by rw [hwin', hax]⟩
  have hW : IsColumnTrack χ p.im ρ modelBox axisCurve (β.scale hρ).toTangle :=
    { chart := hχ.isPlaneChartMap
      pos := hρ
      bottom := by linarith
      top := by linarith
      isOpen := by
        simp only [modelBox, ofPred_forall]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs continuous_const
      subset := subset_rfl
      smooth := (contDiff_euclidean.2 fun j => by
        fin_cases j <;> simp [axis] <;> fun_prop).prodMk contDiff_const
      coord := fun σ => by simp [axisCurve, axis]
      standard := fun σ _ => rfl
      mem_box := fun σ hσ => axis_mem_modelBox.2 hσ
      mem := fun σ hσ => by
        rw [hst, StatedTangle.support_scale]
        have hm : (b e).point ((w * σ, p), ((0 : ℝ), Complex.I)) ∈
            {q ∈ β.support | q.proj.1 ∈ (b e).strip (-w) w} :=
          hpair.right.ge ⟨_, .inr ⟨0, w * σ, abs_le.1 (by
            rw [abs_mul, abs_of_pos hw]; exact mul_le_of_le_one_right hw.le hσ.le), rfl⟩, rfl⟩
        exact mem_image_of_mem _ hm.1
      only := fun q hq hqU => by
        rw [StatedTangle.support_scale] at hq
        obtain ⟨q₀, hq₀, rfl⟩ := hq
        obtain ⟨s, hs, rfl⟩ := hpair.right.subset ⟨hq₀, hUstrip _ hqU⟩
        rcases hs with ⟨j, x, hx, rfl⟩ | ⟨j, x, hx, rfl⟩
        · obtain ⟨hj, -⟩ := hU x (τ j) (.inl ⟨j, rfl⟩) hqU
          refine absurd (show (τ j).im ∈ _ from ?_) (hout j)
          rw [hj]
          constructor <;> linarith
        · obtain rfl : j = 0 := Subsingleton.elim _ _
          obtain ⟨-, hx'⟩ := hU x p (.inr rfl) hqU
          exact ⟨x / w, hx', by rw [hst, mul_div_cancel₀ _ hw.ne']; rfl⟩ }
  have hθ : IsTurnAngle θ := isTurnAngle_bump one_pos le_rfl _
  have hsupp : (α.scale hρ).support = (hW.twisted hθ).support := by
    rw [hW.support_twisted, StatedTangle.support_scale, StatedTangle.support_scale]
    ext q
    constructor
    · rintro ⟨q₀, hq₀, rfl⟩
      by_cases hs : q₀.proj.1 ∈ (b e).strip (-w) w
      · obtain ⟨s, hs', rfl⟩ := hpair.left.subset ⟨hq₀, hs⟩
        rcases hs' with ⟨j, x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · have hm := (hpair.right.ge ⟨_, .inl ⟨j, x, hx, rfl⟩, rfl⟩).1
          refine .inl ⟨mem_image_of_mem _ hm, fun hu => ?_⟩
          obtain ⟨hj, -⟩ := hU x (τ j) (.inl ⟨j, rfl⟩) hu
          refine hout j ?_
          rw [hj]
          constructor <;> linarith
        · rcases lt_or_ge |x / w| 1 with hx1 | hx1
          · refine .inr ⟨x / w, abs_lt.1 hx1, ?_⟩
            simp only [htw, mul_div_cancel₀ _ hw.ne']
          · have h0 : levelBump w x = 0 := levelBump_eq_zero_of_le_abs hw (by
              rw [abs_div, abs_of_pos hw, le_div_iff₀ hw] at hx1
              linarith)
            have hm := (hpair.right.ge
              ⟨((x, p), ((0 : ℝ), Complex.I)), .inr ⟨0, x, hx, rfl⟩, rfl⟩).1
            refine .inl ⟨⟨_, hm, ?_⟩, fun hu => ?_⟩
            · simp [h0]
            · exact absurd (hU x p (.inr rfl) hu).2 (not_lt.2 hx1)
      · exact .inl ⟨mem_image_of_mem _ (hpair.outside.subset ⟨hq₀, hs⟩).1,
          fun hu => hs (hUstrip _ hu)⟩
    · rintro (⟨⟨q₀, hq₀, rfl⟩, hu⟩ | ⟨σ, hσ, rfl⟩)
      · by_cases hs : q₀.proj.1 ∈ (b e).strip (-w) w
        · obtain ⟨s, hs', rfl⟩ := hpair.right.subset ⟨hq₀, hs⟩
          rcases hs' with ⟨j, x, hx, rfl⟩ | ⟨j, x, hx, rfl⟩
          · exact mem_image_of_mem _ (hpair.left.ge ⟨_, .inl ⟨j, x, hx, rfl⟩, rfl⟩).1
          · obtain rfl : j = 0 := Subsingleton.elim _ _
            have hx1 : 1 ≤ |x / w| := not_lt.1 fun h => hu (by
              have := hUaxis (x / w) h
              rwa [mul_div_cancel₀ _ hw.ne'] at this)
            have h0 : levelBump w x = 0 := levelBump_eq_zero_of_le_abs hw (by
              rw [abs_div, abs_of_pos hw, le_div_iff₀ hw] at hx1
              linarith)
            refine ⟨_, (hpair.left.ge ⟨_, .inr ⟨x, hx, rfl⟩, rfl⟩).1, ?_⟩
            simp [h0]
        · exact mem_image_of_mem _ (hpair.outside.ge ⟨hq₀, hs⟩).1
      · refine ⟨_, (hpair.left.ge ⟨_, .inr ⟨w * σ, abs_le.1 ?_, rfl⟩, rfl⟩).1, (htw σ).symm⟩
        rw [abs_mul, abs_of_pos hw]
        exact mul_le_of_le_one_right hw.le (abs_lt.2 hσ).le
  rw [classValue_eq_of_support_eq hsupp
    ((α.statedEnds_scale hρ).trans (hpair.ends.trans
      ((β.statedEnds_scale hρ).symm.trans (hW.statedEnds_twisted hθ).symm)))]
  refine classValue_twisted_bump hb hcuts hline hedge hW
    (fun e' => (hβ e').of_proj_eq β.isTangle_strands (fun j t _ => ?_) fun j t ht hm => ?_)
    hχ (fun v hv => ?_) (fun e' σ _ hm => ?_) hθ
  · cases j <;> rfl
  · obtain ⟨l, hl, e''⟩ := (hβ e').upright j t ht hm
    refine ⟨ρ * l, mul_pos hρ hl, ?_⟩
    have he : (β.scale hρ).strands j t = scalePoint ρ (β.strands j t) := by cases j <;> rfl
    rw [he, vector_scalePoint, e'', Prod.smul_mk, smul_zero, smul_eq_mul]
  · rw [hχv]
    exact toFun_mem_offCut hb hcuts (mul_ne_zero hw.ne' hv)
  · rw [hwin', hax] at hm
    change (b e).toFun (w * σ, p.re) ∈ _ at hm
    obtain rfl : e' = e := by_contra fun hne =>
      (hb hne).notMem_of_mem_left ((b e').strip_subset_range _ _ hm) ⟨_, rfl⟩
    obtain ⟨-, h1, h2⟩ := (b e').mem_strip.1 hm
    rw [(b e').level_toFun] at h1 h2
    exact (mul_eq_zero.1 (le_antisymm h2 h1)).resolve_left hw.ne'

end Canon.SurfaceGluing

end
