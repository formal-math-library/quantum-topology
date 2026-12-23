import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InFar

/-!
# The cubic over zoomed walls out

The cubic of the start, at a scale within a quarter of the width to be seen, grows at least as fast
as its argument outside three times the scale.  So there is a natural function of the data such
that over zoomed walls out with a radius above it the cubic is beyond the zoomed intervals of the
last time, and has the condition of walls when these leave a gap around its critical values.

## Main definitions

* `TangleGeneral.Higher.InTargets.foldReach`: what the radius exceeds for the cubic.

## Main results

* `TangleGeneral.Higher.InTargets.cubic_beyond_zoomedWalls`: **beyond the windows at the walls.**
* `TangleGeneral.Higher.InTargets.isWalledFold_zoomedOut`: **the cubic over zoomed walls out.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open CobordismLow.Sites (pairProfile pairProfile_zero_critical)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- Outside three times the scale the cubic is beyond its argument. -/
theorem pairProfile_div_beyond {c x R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hx : c * (3 + R) ≤ x) :
    R ≤ pairProfile 0 (x / c) ∧ pairProfile 0 (-x / c) ≤ -R := by
  have h3 : 3 + R ≤ x / c := by rw [le_div_iff₀ hc]; linarith
  rw [neg_div]
  simp only [pairProfile]
  constructor <;>
    nlinarith [mul_le_mul (show (3 : ℝ) ≤ x / c by linarith) (show (3 : ℝ) ≤ x / c by linarith)
      (by norm_num) (show (0 : ℝ) ≤ x / c by linarith)]

namespace InTargets

variable {k n i : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
  {ι : Type} [Fintype ι] {S : SimplexData X} (G : InTargets S d) {a₀ : ι}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts S d a₀ R)

/-- A bound of the ends of the zoomed start intervals. -/
def zoomedReach : NaturalFunction X :=
  NaturalFunction.ofData S
    (fun D ↦ boxReach (zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D)
      (T.intervals D)))
    (fun h ↦ ContinuousMap.ext fun s ↦ by
      simp only [boxReach, ContinuousMap.coe_mk]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [(zoomIntervals_eq _ _ _ _ r 0 s).1, (zoomIntervals_eq _ _ _ _ r _ s).2,
        (zoomIntervals_eq _ _ _ _ r 0 s).1, (zoomIntervals_eq _ _ _ _ r _ s).2, (T.congr h).1,
        ((G.congr h).2 s).1, ((G.congr h).2 s).2])
    fun f D ↦ ContinuousMap.ext fun s ↦ by
      simp only [boxReach, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [(zoomIntervals_eq _ _ _ _ r 0 s).1, (zoomIntervals_eq _ _ _ _ r _ s).2,
        (zoomIntervals_eq _ _ _ _ r 0 _).1, (zoomIntervals_eq _ _ _ _ r _ _).2, (T.natural f D).1,
        ((G.natural f D).2 s).1, ((G.natural f D).2 s).2]
      rfl

/-- **What the radius exceeds for the cubic.** -/
def foldReach : NaturalFunction X :=
  NaturalFunction.map₂ (fun x y ↦ x * (y + 1)) (by unfold Function.uncurry; fun_prop) G.bound
    (NaturalFunction.map₂ (fun w r ↦ w * (3 + r)) (by unfold Function.uncurry; fun_prop) G.width
      (G.zoomedReach T))

variable (g : NaturalFunction X) (ax : Fin (k + n))
  {p : Fin (n + 1)} {sgn : ℝ} {T' : Type} [TopologicalSpace T'] [CompactSpace T']
  (Q : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T')
  (hQ : ∀ {L} (D : S.Data L), (Q D).IsSaddle p sgn)
  (hQc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q D = Q D')
  (hQn : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    Q (S.comap f D) = (Q D).comap (simplexParameter f))
  (f : NaturalFunction X) (hn : 0 < n) (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n)

/-- **A cubic of the start is beyond the zoomed intervals of the last time at the zoomed walls of
the axis**, with a radius above the bound, at a scale within a quarter of the width and of the
width times the amplitude. -/
theorem cubic_beyond_zoomedWalls {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    {t : ExtSimplex L.unop.len} {scale amp : ℝ} (hscale : 0 < scale) (hamp : 0 < amp)
    (hwidth : 4 * scale ≤ G.width.value (S.toSimplex D) t)
    (hwidth' : 4 * scale ≤ G.width.value (S.toSimplex D) t * amp)
    (hg : (G.foldReach T).value (S.toSimplex D) t ≤ g.value (S.toSimplex D) t) :
    let M := (T.radius (G.radiusBound g)).value (S.toSimplex D) t
    let Z := zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
      (Fin.last (k + n))
    amp * pairProfile 0 ((-M - G.shift D t.1 ax.castSucc) / G.size D t.1 ax.castSucc / scale) ≤
        Z.a 0 t ∧
      Z.b (Fin.last _) t ≤
        amp * pairProfile 0
          ((M - G.shift D t.1 ax.castSucc) / G.size D t.1 ax.castSucc / scale) := by
  intro M Z'
  have hgM : g.value (S.toSimplex D) t < M :=
    lt_of_le_of_lt (le_max_right _ _) ((T.radius_spec (G.radiusBound g) D).2 t).2
  set Z := zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
  obtain ⟨hR₁, hlo, hhi⟩ := boxReach_spec Z (Fin.last (k + n)) t
  have hval : (G.foldReach T).value (S.toSimplex D) t =
      zoomBound (G.shift D t.1) (G.size D t.1) *
        (G.width.value (S.toSimplex D) t * (3 + boxReach Z t) + 1) := by
    have h := G.congr (S.toSimplex_choose (S.toSimplex D))
    show zoomBound _ _ * (_ * (3 + boxReach (zoomIntervals _ _ _ (T.intervals _)) t) + 1) = _
    rw [(h.2 t).1, (h.2 t).2]
    congr 4
    simp only [Z, boxReach, ContinuousMap.coe_mk]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [(zoomIntervals_eq _ _ _ _ r 0 t).1, (zoomIntervals_eq _ _ _ _ r _ t).2,
      (zoomIntervals_eq _ _ _ _ r 0 t).1, (zoomIntervals_eq _ _ _ _ r _ t).2,
      (T.congr (S.toSimplex_choose (S.toSimplex D))).1, (h.2 t).1, (h.2 t).2]
  set Λ := zoomBound (G.shift D t.1) (G.size D t.1)
  set P := scale * (3 + boxReach Z t / amp) with hP
  obtain ⟨hΛ, hb, ha, -⟩ := zoomBound_spec (G.shift D t.1) (G.size D t.1) ax.castSucc
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  have hapos := G.pos D t.1 ax.castSucc
  -- the zoomed walls of the axis are outside the bound
  have hPM : G.size D t.1 ax.castSucc * P + Λ ≤ M := by
    have h₁ : P ≤ G.width.value (S.toSimplex D) t * (3 + boxReach Z t) := by
      have e : scale * (boxReach Z t / amp) ≤ G.width.value (S.toSimplex D) t * boxReach Z t := by
        rw [mul_div_assoc', div_le_iff₀ hamp]
        nlinarith
      rw [hP]
      linarith
    have hP₀ : 0 ≤ P := by rw [hP]; positivity
    have h₂ : G.size D t.1 ax.castSucc * P ≤
        Λ * (G.width.value (S.toSimplex D) t * (3 + boxReach Z t)) :=
      mul_le_mul ha h₁ hP₀ (by linarith)
    have hM' : (G.foldReach T).value (S.toSimplex D) t < M := hg.trans_lt hgM
    linarith
  have hx : ∀ x, P ≤ x → boxReach Z t ≤ amp * pairProfile 0 (x / scale) ∧
      amp * pairProfile 0 (-x / scale) ≤ -boxReach Z t := fun x hx ↦ by
    obtain ⟨h₁, h₂⟩ := pairProfile_div_beyond hscale (R := boxReach Z t / amp) (by positivity) hx
    constructor
    · linarith [(div_le_iff₀' hamp).1 h₁]
    · rw [← neg_div, le_div_iff₀' hamp] at h₂
      exact h₂
  refine ⟨le_trans ?_ hlo, hhi.trans ?_⟩
  · have e : P ≤ -((-M - G.shift D t.1 ax.castSucc) / G.size D t.1 ax.castSucc) := by
      rw [le_neg, div_le_iff₀ hapos]
      linarith
    simpa using (hx _ e).2
  · exact (hx _ (by rw [le_div_iff₀ hapos]; linarith)).1

/-- **The cubic over zoomed walls out has the condition of walls**, with a radius above the bound
and a gap of the zoomed intervals of the last time around its critical values. -/
theorem isWalledFold_zoomedOut {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (c : Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ) (τ : T') {t : ExtSimplex L.unop.len}
    {scale x₀ g₁ g₂ : ℝ} (hscale : 0 < scale)
    (hwidth : 4 * scale ≤ G.width.value (S.toSimplex D) t)
    (hprofile : ∀ Y, (Q D).profile (Y, (t, τ)) = pairProfile 0 (Y / scale))
    (hi : IsInflectedProfile (fun Y ↦ (Q D).profile (Y, (t, τ))) x₀)
    (hg : (G.foldReach T).value (S.toSimplex D) t ≤ g.value (S.toSimplex D) t)
    (hgap : g₁ < -1 ∧ 1 < g₂)
    (hwin : (zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
        (Fin.last (k + n))).a 0 t ≤ g₁ ∧
      g₂ ≤ (zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
        (Fin.last (k + n))).b (Fin.last _) t)
    (hlast : ∀ j, (sideOf (c (Fin.last (k + n))) (T.intervals D (Fin.last (k + n))) j = true →
        g₂ ≤ (zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
          (Fin.last (k + n))).a j t) ∧
      (sideOf (c (Fin.last (k + n))) (T.intervals D (Fin.last (k + n))) j = false →
        (zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
          (Fin.last (k + n))).b j t ≤ g₁)) :
    IsWalledFold (fun r ↦ sideOf (c r) (T.intervals D r)) ((Q D).member (t, τ)
      (fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).a j t)
      fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).b j t) := by
  obtain ⟨hM, hN, hM₀, hN₀⟩ := G.numbers_nonneg T g ax Q hQ hQc hQn f hn hp hax D
  obtain ⟨h₂, h₁⟩ := G.cubic_beyond_zoomedWalls T g ax D hscale one_pos hwidth
    (by linarith) hg
  refine isWalledFold_zoom_out hN hM hN₀ hM₀ (G.smooth_shift D) (G.smooth_size D) (G.pos D)
    (Q := Q D) (t, τ) hi (fun Y hY ↦ ?_) hwin hlast hax hn ?_ ?_
  · have e : (fun X ↦ (Q D).profile (X, (t, τ))) = fun X ↦ pairProfile 0 (scale⁻¹ * X) :=
      funext fun X ↦ by rw [hprofile, div_eq_inv_mul]
    rw [e, deriv_comp_mul_left, smul_eq_mul, mul_eq_zero, inv_eq_zero] at hY
    rw [hprofile, div_eq_inv_mul]
    rcases pairProfile_zero_critical (hY.resolve_left hscale.ne') with ⟨-, e'⟩ | ⟨-, e'⟩ <;>
      rw [e'] <;> constructor <;> linarith
  · rw [hprofile, ← one_mul (pairProfile _ _)]
    exact h₂
  · rw [hprofile, ← one_mul (pairProfile _ _)]
    exact h₁

end InTargets

end TangleGeneral.Higher
