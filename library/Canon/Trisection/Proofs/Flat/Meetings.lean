/-
Meetings of curves seen from above with the meridians and the rims.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Trisection.Proofs.Flat.Avoid
import Canon.Trisection.Proofs.Flat.Crossings
import Canon.Trisection.Proofs.Flat.Parallel

/-!
# Meetings with the meridians and the rims

A point seen from above is on the first arc of a chart exactly when it is on the meridian of the
handle, and on the second arc exactly when it is on the rim.  So a curve seen from above and
transverse to these meets the arcs in finitely many points, across their axes.

## Main definitions

* `HandleCalculus.Flat.curvesLink`: disjoint curves of a surface as a link in space.

## Main results

* `HandleCalculus.Flat.mem_alphaArc_iff`, `HandleCalculus.Flat.mem_betaArc_iff`.
* `HandleCalculus.Flat.deriv_coord_snd_ne_zero`, `HandleCalculus.Flat.deriv_coord_fst_ne_zero`.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl unitLoop)
open Canon.Link (planeCross)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section
variable {f : RegularFunction} {g : ℕ} (γ : Fin g → SimpleClosedCurve (𝓡 2) f.ZeroSet)
  (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range)

/-- Disjoint curves of a surface as a link in space. -/
def curvesLink : Canon.Link where
  numComponents := g
  curve i t := incl (γ i t)
  smooth i := (RegularFunction.contMDiff_incl.comp (γ i).contMDiff_toFun).contDiff
  periodic i t := congrArg incl ((γ i).periodic t)
  deriv_ne_zero i t h := (γ i).immersion t
    (RegularFunction.injective_differential_incl (γ i t)
      ((RegularFunction.differential_incl_velocity (γ i) t).trans (h.trans (map_zero _).symm)))
  eq_imp i j s t h := by
    have e := RegularFunction.isEmbedding_incl.injective h
    obtain rfl : i = j := by_contra fun hne =>
      disjoint_left.1 (hγ hne) ⟨s, rfl⟩ ⟨t, e.symm⟩
    exact ⟨rfl, (γ i).injective_mod s t e⟩

end

variable {n : ℕ} {w : BraidWord (n + 1)} {N : ℕ} {σ : Fin N → Fin (codeWord w).length}
  {hσ : Injective σ} {i : Fin N} {z : (surfaceFunction w).ZeroSet}

/-- The coordinates of a point of a handle. -/
theorem coord_eq_of_eq {x : E3} {a b h : ℝ} (he : x = handlePoint w (σ i) (a, b, h))
    (ha : |a| < 15 / 8) (hb : |b| < 3 / 4) :
    (charts w σ hσ).coord i x = (-4 * b, 8 / 5 * a) := by
  rw [abs_lt] at ha hb
  show shadowInv w (σ i) (x 0, x 1) = _
  rw [show (x 0, x 1) = shadowMap w (σ i) (-4 * b, 8 / 5 * a) by
      simp only [shadowMap, show (5 : ℝ) / 8 * (8 / 5 * a) = a by ring,
        show -(-4 * b) / 4 = b by ring, he]
      exact Prod.ext (handlePoint_apply_of_ne_two w (σ i) a b h 0 (i := 0) (by decide))
        (handlePoint_apply_of_ne_two w (σ i) a b h 0 (i := 1) (by decide))]
  exact shadowInv_shadowMap w (σ i)
    ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- The coordinates along the meridian. -/
theorem coord_meridian (t : ℝ) :
    (charts w σ hσ).coord i (incl ((handledSphere w).meridian (σ i) t)) =
      (-4 * (meridianDisc (unitLoop t)).2.1, 0) := by
  have hW := sq_meridianDisc_le (RegularFunction.norm_unitLoop t).le
  refine (coord_eq_of_eq rfl (by norm_num [meridianDisc]) (abs_lt_of_sq_lt_sq
    (hW.trans_lt (by norm_num)) (by norm_num))).trans ?_
  simp [meridianDisc]

/-- The coordinates along the rim. -/
theorem coord_rim (t : ℝ) :
    (charts w σ hσ).coord i (incl ((handledSphere w).rim (σ i) t)) =
      (0, 4 / 5 * Real.cos (2 * π * t)) := by
  refine (coord_eq_of_eq (a := (unitLoop t).re / 2) (b := 0)
    (h := 1 + (unitLoop t).im / 2) rfl ?_ (by norm_num)).trans ?_
  · rw [abs_div]
    linarith [(Complex.abs_re_le_norm (unitLoop t)).trans_eq (RegularFunction.norm_unitLoop t),
      show |(2 : ℝ)| = 2 by norm_num, abs_nonneg (unitLoop t).re]
  · rw [unitLoop_re]
    exact Prod.ext (by simp) (by simp; ring)

/-- Of what is seen, the first arc is what is on the meridian. -/
theorem mem_alphaArc_iff (hv : IsVisible w (incl z)) :
    incl z ∈ (charts w σ hσ).alphaArc i ↔ z ∈ ((handledSphere w).meridian (σ i)).range := by
  have hs := handleScale_pos
  constructor
  · rintro ⟨hov, hc, hlt⟩
    obtain ⟨h1, -, he⟩ := exists_of_mem_over (by norm_num) hov
    rw [hc, mul_zero] at he
    set u := ((charts w σ hσ).coord i (incl z)).1
    rw [abs_le] at h1
    have hu : |(-u / 4)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hsh := hv.isShown he (by simp only [abs_zero, zero_add]; linarith)
    have h0 : incl z 2 / handleScale = 0 := (hsh.eq_zero_or_high hu).resolve_right fun h => by
      have h' := h.1
      simp only [lt_div_iff₀ hs] at h'
      change incl z 2 < handleScale / 2 at hlt
      linarith
    have hq := hsh.abs_lt_quarter hu h0 (by norm_num)
    obtain ⟨t, -, ht⟩ := exists_parallelPoint_eq (δ := 0) (by norm_num) hsh.1 (by
      have := half_le_rimLevel 0
      have h' := abs_lt.1 hq
      simp only [h0, zero_add]
      nlinarith [h'.1, h'.2])
    refine ⟨t, RegularFunction.isEmbedding_incl.injective ?_⟩
    show handlePoint w (σ i) (meridianDisc (unitLoop t)) = incl z
    rw [← parallelPoint_zero, ht]
    exact he.symm
  · rintro ⟨t, rfl⟩
    have hz : ‖unitLoop t‖ ≤ 1 := (RegularFunction.norm_unitLoop t).le
    set q := meridianDisc (unitLoop t) with hqdef
    have he : incl ((handledSphere w).meridian (σ i) t) = handlePoint w (σ i) (0, q.2.1, q.2.2) :=
      rfl
    have hW := sq_meridianDisc_le hz
    rw [← hqdef] at hW
    have hW1 : |q.2.1| < 1 := abs_lt_of_sq_lt_sq (hW.trans_lt (by norm_num)) (by norm_num)
    have hsh := hv.isShown he (by simp only [abs_zero, zero_add]; linarith)
    have hy : q.2.2 + q.2.1 ^ 2 ≤ 1 / 2 := by
      have h := Complex.abs_re_le_norm (unitLoop t)
      simp only [hqdef, meridianDisc]
      linarith [(abs_le.1 (h.trans hz)).2]
    rcases hsh.ground_or_arch (by norm_num) with ⟨h0, hy'⟩ | hy'
    swap
    · exact absurd hy' (by linarith)
    change q.2.2 = 0 at h0
    simp only [h0, zero_add] at hy'
    have hq : |q.2.1| ≤ 1 / 4 := (abs_lt_of_sq_lt_sq (lt_of_lt_of_eq hy' (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).le
    refine ⟨mem_over_of_eq he (by norm_num) hq, ?_, ?_⟩
    · show ((charts w σ hσ).coord i (incl ((handledSphere w).meridian (σ i) t))).2 = 0
      rw [coord_meridian]
    · show incl ((handledSphere w).meridian (σ i) t) 2 < handleScale / 2
      rw [he, apply_two_handlePoint, h0]
      linarith

/-- Of what is seen, the second arc is what is on the rim. -/
theorem mem_betaArc_iff (hv : IsVisible w (incl z)) :
    incl z ∈ (charts w σ hσ).betaArc i ↔ z ∈ ((handledSphere w).rim (σ i)).range := by
  have hs := handleScale_pos
  constructor
  · rintro ⟨hov, hc, hlt⟩
    obtain ⟨-, h2, he⟩ := exists_of_mem_over (by norm_num) hov
    rw [hc, neg_zero, zero_div] at he
    set X := 5 / 8 * ((charts w σ hσ).coord i (incl z)).2
    set h := incl z 2 / handleScale
    change handleScale / 2 < incl z 2 at hlt
    have hh : 1 / 2 < h := by rw [lt_div_iff₀ hs]; linarith
    have hX : |X| ≤ 5 / 8 := by
      rw [abs_mul]
      norm_num
      linarith
    have hsh := hv.isShown he (by simp only [abs_zero, add_zero]; linarith)
    obtain ⟨-, hy⟩ := hsh.arch_of_ne_zero (show h ≠ 0 by linarith)
    have hd : holeDist X h = 1 / 4 := by
      have e := bump_eq_iff.1 hsh.1
      simp only [zero_pow two_ne_zero, add_zero, potential] at e hy
      exact weight_eq_zero_iff.1 ((mul_eq_zero.1 e.symm).resolve_left (by linarith))
    refine (handledSphere w).mem_range_rim_iff.2
      ⟨(2 * X : ℝ) + (2 * (h - 1) : ℝ) * Complex.I, ?_, ?_⟩
    · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
      simp only [holeDist] at hd
      linarith
    · show handlePoint w (σ i) _ = _
      rw [he]
      congr 1
      simp [rimDisc]
  · intro hm
    obtain ⟨u, hu, he⟩ := (handledSphere w).mem_range_rim_iff.1 hm
    have hre := abs_le.1 ((Complex.abs_re_le_norm u).trans_eq hu)
    have him := abs_le.1 ((Complex.abs_im_le_norm u).trans_eq hu)
    have he' : incl z = handlePoint w (σ i) (u.re / 2, 0, 1 + u.im / 2) := he.symm
    have hX : |u.re / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hsh := hv.isShown he' (by simp only [abs_zero, add_zero]; linarith)
    rcases hsh.ground_or_arch (hX.trans (by norm_num)) with ⟨h0, -⟩ | hy
    · exact absurd h0 (by dsimp only; linarith)
    refine ⟨mem_over_of_eq he' (hX.trans (by norm_num)) (by norm_num), ?_, ?_⟩
    · show ((charts w σ hσ).coord i (incl z)).1 = 0
      rw [coord_eq_of_eq he' (hX.trans_lt (by norm_num)) (by norm_num)]
      simp
    · show handleScale / 2 < incl z 2
      rw [he', apply_two_handlePoint]
      simp only [zero_pow two_ne_zero, add_zero] at hy
      nlinarith

/-- A curve of the plane keeping its second coordinate moves along the first axis. -/
theorem deriv_snd_eq_zero {c : ℝ → ℝ × ℝ} {a : ℝ} (h : ∀ t, (c t).2 = a) (t : ℝ) :
    (deriv c t).2 = 0 := by
  by_cases hd : DifferentiableAt ℝ c t
  · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).unique
      ((hasDerivAt_const t a).congr_of_eventuallyEq (.of_forall h))
  · rw [deriv_zero_of_not_differentiableAt hd]
    rfl

/-- A curve of the plane keeping its first coordinate moves along the second axis. -/
theorem deriv_fst_eq_zero {c : ℝ → ℝ × ℝ} {a : ℝ} (h : ∀ t, (c t).1 = a) (t : ℝ) :
    (deriv c t).1 = 0 := by
  by_cases hd : DifferentiableAt ℝ c t
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).unique
      ((hasDerivAt_const t a).congr_of_eventuallyEq (.of_forall h))
  · rw [deriv_zero_of_not_differentiableAt hd]
    rfl

variable {γ : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet}

/-- A curve seen from above and transverse to the meridian crosses the first axis. -/
theorem deriv_coord_snd_ne_zero (ht : ((handledSphere w).meridian (σ i)).IsTransverse γ) {t : ℝ}
    (hv : IsVisible w (incl (γ t))) (hm : incl (γ t) ∈ (charts w σ hσ).alphaArc i) :
    (deriv (fun u => (charts w σ hσ).coord i (incl (γ u))) t).2 ≠ 0 := by
  obtain ⟨s, hs⟩ := (mem_alphaArc_iff hv).1 hm
  have hov : incl ((handledSphere w).meridian (σ i) s) ∈ (charts w σ hσ).over i 2 := by
    rw [show (handledSphere w).meridian (σ i) s = γ t from hs]
    obtain ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, hq⟩ := hm.1
    exact ⟨q, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hq⟩
  have h := coord_cross_ne_zero ht hs (hs ▸ hv) hov
  intro h0
  refine h ?_
  rw [planeCross, h0, deriv_snd_eq_zero (fun u => by rw [coord_meridian]) s]
  ring

/-- A curve seen from above and transverse to the rim crosses the second axis. -/
theorem deriv_coord_fst_ne_zero (ht : ((handledSphere w).rim (σ i)).IsTransverse γ) {t : ℝ}
    (hv : IsVisible w (incl (γ t))) (hm : incl (γ t) ∈ (charts w σ hσ).betaArc i) :
    (deriv (fun u => (charts w σ hσ).coord i (incl (γ u))) t).1 ≠ 0 := by
  obtain ⟨s, hs⟩ := (mem_betaArc_iff hv).1 hm
  have hov : incl ((handledSphere w).rim (σ i) s) ∈ (charts w σ hσ).over i 2 := by
    rw [show (handledSphere w).rim (σ i) s = γ t from hs]
    obtain ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, hq⟩ := hm.1
    exact ⟨q, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hq⟩
  have h := coord_cross_ne_zero ht hs (hs ▸ hv) hov
  intro h0
  refine h ?_
  rw [planeCross, h0, deriv_fst_eq_zero (fun u => by rw [coord_rim]) s]
  ring

/-- A transverse curve has finitely many points on another one within a period. -/
theorem finite_setOf_mem_range (o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet)
    {c : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet} (ht : c.IsTransverse γ) :
    {t | t ∈ Ico (0 : ℝ) 1 ∧ γ t ∈ c.range}.Finite := by
  refine Set.Finite.of_injOn (f := fun t => γ t) (t := c.range ∩ γ.range)
    (fun t h => ⟨h.2, t, rfl⟩) (fun s hs t ht' e => ?_) (Canon.finite_inter_range o ht)
  obtain ⟨z, hz⟩ := γ.injective_mod s t e
  have : z = 0 := by
    have h1 : (z : ℝ) < 1 := by linarith [hs.1.1, ht'.1.2]
    have h2 : (-1 : ℝ) < z := by linarith [hs.1.2, ht'.1.1]
    have h1' : z < 1 := by exact_mod_cast h1
    have h2' : -1 < z := by exact_mod_cast h2
    omega
  simpa [this] using hz.symm

end HandleCalculus.Flat

end
