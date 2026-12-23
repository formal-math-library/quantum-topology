import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InFar
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.RestartWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightProfile

/-!
# The moves between walls out and walls in

Between walls out and walls in the intervals are the zoomed walls out of natural numbers.  Saddles
for which the number of the other walls is far enough through the zoom have all their members
between these walls.  Where the profiles are on straight lines of two profiles with one inflection,
critical values in a gap and beyond the zoomed intervals of the last time at the zoomed walls, they
avoid the intervals.  So moves with such profiles have walls at all times over these intervals.

## Main definitions

* `TangleGeneral.Higher.InTargets.FitsZoomedWalls`: **profiles which fit the zoomed walls out.**

## Main results

* `TangleGeneral.Higher.IsDualEnds.saddlePath_profile`: the profiles of a move of framings.
* `TangleGeneral.Higher.InTargets.isWalled_zoomedOut`: the members of saddles far enough.
* `TangleGeneral.Higher.InTargets.walls_zoomedOut`: **walls at all times.**
* `TangleGeneral.Higher.InTargets.walls_zoomedOut_dual`: **walls of a move of framings.**
* `TangleGeneral.Higher.InTargets.isPlanePlaced_zoomedOut_restart`,
  `isPlanePlaced_zoomedOut_raised`: **the stages before a move of framings are placed.**
* `TangleGeneral.Higher.InTargets.fitsZoomedWalls_of_zoomed`: zoomed profiles fit.
-/

open CategoryTheory Opposite Matrix Set HigherBord
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **The profiles of the members of a move of framings**: on the straight line between both
ends. -/
theorem IsDualEnds.saddlePath_profile {k n i l : ℕ} {ι : Type*} [Fintype ι]
    {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {E : DualEnds k n i l}
    (h : IsDualEnds R₀ a₀ E) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
    (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (t : ExtSimplex l) (τ : I) (Y : ℝ) :
    (h.saddlePath hax hn hR₀).profile (Y, (t, τ)) =
      (1 - pieceClock 1 (τ : ℝ)) * E.startProfile (Y, t.1) +
        pieceClock 1 (τ : ℝ) * E.endProfile (Y, t.1) := by
  have e : stretchPoint t.1 (τ : ℝ) (Fin.last (l + 1)) = τ := by simp [stretchPoint]
  simp [IsDualEnds.saddlePath, SaddlePath.reparam, IsStraightFrame.saddlePath,
    StraightFrame.profileAt, DualFields.frame, DualEnds.fieldsAt, DualEnds.baseFields,
    DualEnds.formClock, DualEnds.stretch, stretchMap, pushforward_stretchPoint, e,
    pieceClock_zero]

namespace InTargets

variable {k n i : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
  {ι : Type} [Fintype ι] {S : SimplexData X} (G : InTargets S d) {a₀ : ι}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts S d a₀ R) (g : NaturalFunction X) (ax : Fin (k + n))
  {p : Fin (n + 1)} {sgn : ℝ} {T' : Type} [TopologicalSpace T'] [CompactSpace T']
  (Q : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T')
  (hQ : ∀ {L} (D : S.Data L), (Q D).IsSaddle p sgn)
  (hQc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q D = Q D')
  (hQn : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    Q (S.comap f D) = (Q D).comap (simplexParameter f))
  (f : NaturalFunction X) (hn : 0 < n) (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n)

/-- **A profile fits the zoomed walls out at a parameter**, with a gap of the zoomed intervals of
the last time: the gap is in their span and avoided on the sides, it holds the critical values, and
at the zoomed walls of the axis the profile is beyond the intervals. -/
structure FitsZoomedWalls {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (c : Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ) (t : ExtSimplex L.unop.len) (g₁ g₂ : ℝ)
    (μ : ℝ → ℝ) : Prop where
  /-- The gap is in the span. -/
  window : (zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
        (Fin.last (k + n))).a 0 t ≤ g₁ ∧
    g₂ ≤ (zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
        (Fin.last (k + n))).b (Fin.last _) t
  /-- The intervals avoid it on their sides. -/
  gap : ∀ j,
    (sideOf (c (Fin.last (k + n))) (T.intervals D (Fin.last (k + n))) j = true →
      g₂ ≤ (zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
        (Fin.last (k + n))).a j t) ∧
    (sideOf (c (Fin.last (k + n))) (T.intervals D (Fin.last (k + n))) j = false →
      (zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
        (Fin.last (k + n))).b j t ≤ g₁)
  /-- The critical values are in it. -/
  critical : ∀ Y, deriv μ Y = 0 → μ Y ∈ Ioo g₁ g₂
  /-- At the lower wall the profile is below. -/
  below : μ ((-(T.radius (G.radiusBound g)).value (S.toSimplex D) t - G.shift D t.1 ax.castSucc) /
      G.size D t.1 ax.castSucc) ≤
    (zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
      (Fin.last (k + n))).a 0 t
  /-- At the upper wall it is above. -/
  above : (zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
      (Fin.last (k + n))).b (Fin.last _) t ≤
    μ (((T.radius (G.radiusBound g)).value (S.toSimplex D) t - G.shift D t.1 ax.castSucc) /
      G.size D t.1 ax.castSucc)

section Saddles

variable {sgn₂ : ℝ} {T₂ : Type} [TopologicalSpace T₂]
  {L : SimplexCategoryᵒᵖ} (D : S.Data L) (c : Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ)
  (Q₂ : SaddlePath k n (ExtSimplex L.unop.len) T₂) {t : ExtSimplex L.unop.len}

/-- **The members of saddles are between the zoomed walls out**, when the number of the other
walls is far enough for them through the zoom. -/
theorem isWalled_zoomedOut (hQ₂ : Q₂.IsSaddle p sgn₂)
    (hfar : ∃ N₁, IsFar p sgn₂ Q₂ (G.window T g ax D) t N₁ ∧
      zoomFarBound (zoomBound (G.shift D t.1) (G.size D t.1)) N₁ ≤
        (T.number (G.radiusBound g) hax hn hp (G.numberBound T g ax Q hQ hQc hQn f)).value
          (S.toSimplex D) t) (τ : T₂) :
    ∃ W, IsWalled p (fun r ↦ sideOf (c r) (T.intervals D r)) W (Q₂.member (t, τ)
      (fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).a j t)
      fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).b j t) := by
  obtain ⟨hM, hN, hM₀, hN₀⟩ := G.numbers_nonneg T g ax Q hQ hQc hQn f hn hp hax D
  obtain ⟨N₁, hfar₁, hbound⟩ := hfar
  obtain ⟨hW₁, hW₂, hW₃, -⟩ := G.window_holds T g ax hax D t
  obtain ⟨B, hB, -, -⟩ := hfar₁.isWalled_zoom_outPlaces hN hM hN₀ hM₀ (G.smooth_shift D)
    (G.smooth_size D) (G.pos D) (c := c) (J := T.intervals D) hQ₂ hbound hW₁
    ⟨hW₂.1.trans_eq (zoomIntervals_eq _ _ _ _ _ _ _).1,
      (zoomIntervals_eq _ _ _ _ _ _ _).2.symm.trans_le hW₃.1⟩ τ
  exact ⟨B, hB⟩

/-- **Walls at all times** over the zoomed walls out, for saddles far enough with profiles on
straight lines of two profiles with one inflection which fit the zoomed walls. -/
theorem walls_zoomedOut (hQ₂ : Q₂.IsSaddle p sgn₂)
    (hfar : ∃ N₁, IsFar p sgn₂ Q₂ (G.window T g ax D) t N₁ ∧
      zoomFarBound (zoomBound (G.shift D t.1) (G.size D t.1)) N₁ ≤
        (T.number (G.radiusBound g) hax hn hp (G.numberBound T g ax Q hQ hQc hQn f)).value
          (S.toSimplex D) t) (τ : T₂) {μ ν : ℝ → ℝ} {x₀ θ g₁ g₂ : ℝ}
    (hprofile : ∀ Y, Q₂.profile (Y, (t, τ)) = (1 - θ) * μ Y + θ * ν Y)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hμ : IsInflectedProfile μ x₀) (hν : IsInflectedProfile ν x₀)
    (hsign : deriv μ x₀ ≤ 0 ↔ deriv ν x₀ ≤ 0)
    (hμfit : G.FitsZoomedWalls T g ax D c t g₁ g₂ μ)
    (hνfit : G.FitsZoomedWalls T g ax D c t g₁ g₂ ν) :
    ∃ W, IsWalled p (fun r ↦ sideOf (c r) (T.intervals D r)) W (Q₂.member (t, τ)
        (fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).a j t)
        fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).b j t) ∧
      IsWalledFold (fun r ↦ sideOf (c r) (T.intervals D r)) (Q₂.member (t, τ)
        (fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).a j t)
        fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).b j t) := by
  obtain ⟨W, hW⟩ := G.isWalled_zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c Q₂ hQ₂ hfar τ
  obtain ⟨hM, hN, hM₀, hN₀⟩ := G.numbers_nonneg T g ax Q hQ hQc hQn f hn hp hax D
  have e : (fun Y ↦ Q₂.profile (Y, (t, τ))) = fun Y ↦ (1 - θ) * μ Y + θ * ν Y := funext hprofile
  have comb : ∀ {A : Set ℝ} {a b : ℝ}, Convex ℝ A → a ∈ A → b ∈ A →
      (1 - θ) * a + θ * b ∈ A :=
    fun hA ha hb ↦ hA ha hb (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine ⟨W, hW, isWalledFold_zoom_out hN hM hN₀ hM₀ (G.smooth_shift D) (G.smooth_size D) (G.pos D)
    (Q := Q₂) (t, τ) (by rw [e]; exact hμ.blend hν hθ) (fun Y hY ↦ ?_) hμfit.window hμfit.gap hax
    hn ?_ ?_⟩
  · rw [e] at hY
    rw [hprofile]
    by_cases hc : deriv μ x₀ ≤ 0
    · exact hμ.blend_critical_mem hν hc (hsign.1 hc) hμfit.critical hνfit.critical hθ hY
    · refine absurd hY ((hμ.blend hν hθ).deriv_ne_zero ?_ Y)
      rw [hμ.deriv_blend hν]
      exact comb (convex_Ioi 0) (not_le.1 hc) (not_le.1 (mt hsign.2 hc))
  · rw [hprofile]
    exact comb (convex_Iic _) hμfit.below hνfit.below
  · rw [hprofile]
    exact comb (convex_Ici _) hμfit.above hνfit.above

/-- **A zoomed profile fits the zoomed walls** when the profile has its critical values in a gap of
the intervals of the last time on the sides and is beyond them at the walls. -/
theorem fitsZoomedWalls_of_zoomed {μ ν : ℝ → ℝ} (hμ : Differentiable ℝ μ)
    (hν : ∀ Y, ν Y = (μ (G.shift D t.1 ax.castSucc + G.size D t.1 ax.castSucc * Y) -
      G.shift D t.1 (Fin.last (k + n))) / G.size D t.1 (Fin.last (k + n))) {g₁ g₂ : ℝ}
    (hwin : (T.intervals D (Fin.last (k + n))).a 0 t ≤ g₁ ∧
      g₂ ≤ (T.intervals D (Fin.last (k + n))).b (Fin.last _) t)
    (hgap : ∀ j, (sideOf (c (Fin.last (k + n))) (T.intervals D (Fin.last (k + n))) j = true →
        g₂ ≤ (T.intervals D (Fin.last (k + n))).a j t) ∧
      (sideOf (c (Fin.last (k + n))) (T.intervals D (Fin.last (k + n))) j = false →
        (T.intervals D (Fin.last (k + n))).b j t ≤ g₁))
    (hcrit : ∀ Y, deriv μ Y = 0 → μ Y ∈ Ioo g₁ g₂)
    (hbelow : μ (-(T.radius (G.radiusBound g)).value (S.toSimplex D) t) ≤
      (T.intervals D (Fin.last (k + n))).a 0 t)
    (habove : (T.intervals D (Fin.last (k + n))).b (Fin.last _) t ≤
      μ ((T.radius (G.radiusBound g)).value (S.toSimplex D) t)) :
    G.FitsZoomedWalls T g ax D c t
      ((g₁ - G.shift D t.1 (Fin.last (k + n))) / G.size D t.1 (Fin.last (k + n)))
      ((g₂ - G.shift D t.1 (Fin.last (k + n))) / G.size D t.1 (Fin.last (k + n))) ν := by
  have ha := (G.pos D t.1 ax.castSucc).ne'
  have hl := G.pos D t.1 (Fin.last (k + n))
  have mono : ∀ {x y : ℝ}, x ≤ y →
      (x - G.shift D t.1 (Fin.last (k + n))) / G.size D t.1 (Fin.last (k + n)) ≤
        (y - G.shift D t.1 (Fin.last (k + n))) / G.size D t.1 (Fin.last (k + n)) :=
    fun h ↦ div_le_div_of_nonneg_right (sub_le_sub_right h _) hl.le
  refine ⟨?_, fun j ↦ ?_, fun Y hY ↦ ?_, ?_, ?_⟩
  all_goals simp only [hν, (zoomIntervals_eq _ _ _ _ _ _ _).1, (zoomIntervals_eq _ _ _ _ _ _ _).2,
    mul_div_cancel₀ _ ha, add_sub_cancel]
  · exact ⟨mono hwin.1, mono hwin.2⟩
  · exact ⟨fun e ↦ mono ((hgap j).1 e), fun e ↦ mono ((hgap j).2 e)⟩
  · have hd : HasDerivAt ν (deriv μ (G.shift D t.1 ax.castSucc + G.size D t.1 ax.castSucc * Y) *
        G.size D t.1 ax.castSucc / G.size D t.1 (Fin.last (k + n))) Y := by
      rw [show ν = _ from funext hν]
      exact (((hμ _).hasDerivAt.comp Y (((hasDerivAt_id Y).const_mul _).const_add _)).sub_const
        _).div_const _ |>.congr_deriv (by simp)
    rw [hd.deriv, div_eq_zero_iff, mul_eq_zero] at hY
    obtain ⟨h₁, h₂⟩ := hcrit _ ((hY.resolve_right hl.ne').resolve_right ha)
    exact ⟨(div_lt_div_iff_of_pos_right hl).2 (sub_lt_sub_right h₁ _),
      (div_lt_div_iff_of_pos_right hl).2 (sub_lt_sub_right h₂ _)⟩
  · exact mono hbelow
  · exact mono habove

end Saddles

section Restart

variable {L : SimplexCategoryᵒᵖ} (D : S.Data L)
  (c : Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ)
  {κ : Type} [Fintype κ] {R₀ : κ → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {b₀ : κ}
  {E : DualEnds k n i L.unop.len} (h : IsDualEnds R₀ b₀ E)
  {sc : (Fin (L.unop.len + 1) → ℝ) → ℝ} {e : (Fin (L.unop.len + 1) → ℝ) → Fin (i + 1) → ℝ}
  {P : (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  (hsc : ContDiff ℝ ∞ sc) (hsc₀ : ∀ u, 0 < sc u) (he : ContDiff ℝ ∞ e) (he₀ : ∀ u b, 0 < e u b)
  (hP : ∀ u, P u * P u = P u ∧ (P u)ᵀ * E.startProduct u = E.startProduct u * P u ∧
    E.startRows u * P u = E.startRows u)
  (hsmall : ∀ u, sc u ≤ slopeScale
    (fun a ↦ diagonal (e u)⁻¹ * (R₀ a * P u * orthoBasis (E.startProduct u)))
    (diagonal (e u) * (E.startRows u * orthoBasis (E.startProduct u))))
  (hPc : ∀ a b, Continuous fun s : ExtSimplex L.unop.len ↦ P s.1 a b)
  (hPreads : ∀ (s : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ y, ((R₀ b₀ * P s.1) *ᵥ y) a = y r)
  (hfit : ∀ s : ExtSimplex L.unop.len, ∃ g₁ g₂,
    G.FitsZoomedWalls T g ax D c s g₁ g₂ fun Y ↦ E.startProfile (Y, s.1))

include hfit in
/-- **The restarted move over the zoomed walls out is placed** at all times, when the number of
the other walls is far enough for its saddles and the profile at the start fits. -/
theorem isPlanePlaced_zoomedOut_restart
    (hfar : ∀ s, ∃ N₁, IsFar p (straightRestSign n i)
        (h.restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads) (G.window T g ax D) s N₁ ∧
      zoomFarBound (zoomBound (G.shift D s.1) (G.size D s.1)) N₁ ≤
        (T.number (G.radiusBound g) hax hn hp (G.numberBound T g ax Q hQ hQc hQn f)).value
          (S.toSimplex D) s) (w : Fin (L.unop.len + 1) → ℝ) :
    let F := (E.fieldsAt (fun _ ↦ 0) R₀ b₀).restartFrame sc e
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w)
      (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c) :=
  h.isPlanePlaced_restart_of_walled (p := p) hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads w _
    fun s τ ↦
      let ⟨_, _, hg⟩ := hfit s
      let ⟨_, hi, _⟩ := h.inflected s.1
      let ⟨W, h₁, h₂⟩ := G.walls_zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c _
        (h.isSaddle_restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads hp) (hfar s) τ
        (θ := 0) (fun Y ↦ (h.restartPath_profile hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads s τ
          Y).trans (by simp)) (by simp) hi hi Iff.rfl hg hg
      ⟨_, W, h₁, h₂⟩

include hfit in
/-- **So is the raise before it**, when the number is far enough for the saddles of the restart
with the weight at the end of the zoom. -/
theorem isPlanePlaced_zoomedOut_raised {μ₀ μ₁ : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hμ₀ : ContDiff ℝ ∞ μ₀) (hμ₀' : ∀ u, 0 < μ₀ u) (hμ₁ : ContDiff ℝ ∞ μ₁)
    (hμ₁' : ∀ u, 0 < μ₁ u) (hle : ∀ s : ExtSimplex L.unop.len, μ₀ s.1 ≤ μ₁ s.1)
    (hfar : ∀ s, ∃ N₁, IsFar p (straightRestSign n i)
        ((h.withStartFactor hμ₀ hμ₀').restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads)
        (G.window T g ax D) s N₁ ∧
      zoomFarBound (zoomBound (G.shift D s.1) (G.size D s.1)) N₁ ≤
        (T.number (G.radiusBound g) hax hn hp (G.numberBound T g ax Q hQ hQc hQn f)).value
          (S.toSimplex D) s) (w : Fin (L.unop.len + 1) → ℝ) :
    let F := (E.fieldsAt (fun _ ↦ 0) R₀ b₀).weightedFrame sc e μ₀
    IsPlanePlaced F.centre F.plane ((F.raised μ₁).timedHeight ax w)
      (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c) :=
  h.isPlanePlaced_raised_of_walled (p := p) hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads hμ₀
    hμ₀' hμ₁ hμ₁' hle w _ fun s ↦
      let ⟨_, _, hg⟩ := hfit s
      let ⟨_, hi, _⟩ := h.inflected s.1
      let h' := h.withStartFactor hμ₀ hμ₀'
      let ⟨W, h₁, h₂⟩ := G.walls_zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c _
        (h'.isSaddle_restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads hp) (hfar s) 0
        (θ := 0) (fun Y ↦ (h'.restartPath_profile hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads s 0
          Y).trans (by simp [DualEnds.withStartFactor]))
        (by simp) hi hi Iff.rfl hg hg
      ⟨_, W, h₁, h₂⟩

omit hfit in
/-- **A move of framings has walls at all times over the zoomed walls out**, when the number of the
other walls is far enough for it and the profiles of both ends descend and fit in one gap. -/
theorem walls_zoomedOut_dual
    (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ y, (R₀ b₀ *ᵥ y) a = y r)
    {t : ExtSimplex L.unop.len}
    (hfar : ∃ N₁, IsFar p (straightRestSign n i) (h.saddlePath hax hn hR₀) (G.window T g ax D) t
        N₁ ∧
      zoomFarBound (zoomBound (G.shift D t.1) (G.size D t.1)) N₁ ≤
        (T.number (G.radiusBound g) hax hn hp (G.numberBound T g ax Q hQ hQc hQn f)).value
          (S.toSimplex D) t)
    (hdesc : (∃ Y, deriv (fun Y ↦ E.startProfile (Y, t.1)) Y < 0) ∧
      ∃ Y, deriv (fun Y ↦ E.endProfile (Y, t.1)) Y < 0)
    {g₁ g₂ : ℝ} (hstart : G.FitsZoomedWalls T g ax D c t g₁ g₂ fun Y ↦ E.startProfile (Y, t.1))
    (hend : G.FitsZoomedWalls T g ax D c t g₁ g₂ fun Y ↦ E.endProfile (Y, t.1)) (τ : I) :
    ∃ W, IsWalled p (fun r ↦ sideOf (c r) (T.intervals D r)) W
        ((h.saddlePath hax hn hR₀).member (t, τ)
          (fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).a j t)
          fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).b j t) ∧
      IsWalledFold (fun r ↦ sideOf (c r) (T.intervals D r))
        ((h.saddlePath hax hn hR₀).member (t, τ)
          (fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).a j t)
          fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).b j t) :=
  let ⟨_, hi, hi'⟩ := h.inflected t.1
  let ⟨⟨Y, hY⟩, Y', hY'⟩ := hdesc
  G.walls_zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c _
    (h.isSaddle_saddlePath hax hn hR₀ hp) hfar τ (h.saddlePath_profile hax hn hR₀ t τ)
    (pieceClock_mem 1 _) hi hi'
    ⟨fun _ ↦ ((hi'.deriv_le Y').trans hY'.le), fun _ ↦ ((hi.deriv_le Y).trans hY.le)⟩ hstart hend

end Restart

end InTargets

end TangleGeneral.Higher
