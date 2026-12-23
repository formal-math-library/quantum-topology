import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlaneLoops
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Family
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Windows

/-!
# Changing a tangle in its straight windows

In each window of a system the straight segment of the tangle may be replaced by one framed curve
of the cube that is straight near the two faces. The result is a tangle with the same ends, and a
family of such curves gives an isotopy.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink (Space axis framed windowCoord IsLocalFamily)

/-- In a window of half length `δ` around `t₀` moved by `k` periods the coordinate is linear. -/
lemma windowCoord_eq_of_abs_lt {t₀ δ t : ℝ} (hδ : δ < 1 / 2) {k : ℤ} (hk : |t - t₀ - k| < δ) :
    windowCoord t₀ δ t = (t - t₀ - k) / δ := by
  have he : round (t - t₀) = k := by
    have h1 := (round_le (t - t₀) k).trans_lt hk
    have h2 : |((round (t - t₀) - k : ℤ) : ℝ)| < 1 := by
      push_cast
      calc |(round (t - t₀) : ℝ) - k| ≤ |(round (t - t₀) : ℝ) - (t - t₀)| + |t - t₀ - k| :=
            abs_sub_le _ _ _
        _ < 1 := by rw [abs_sub_comm]; linarith
    rw [← sub_eq_zero, ← Int.abs_lt_one_iff]
    exact_mod_cast h2
  rw [windowCoord, he]

/-- The coordinate is in the window exactly near the time of the window, up to periods. -/
lemma abs_windowCoord_lt_one_iff {t₀ δ t : ℝ} (h0 : 0 < δ) (hδ : δ < 1 / 2) :
    |windowCoord t₀ δ t| < 1 ↔ ∃ k : ℤ, |t - t₀ - k| < δ := by
  refine ⟨fun h => ⟨round (t - t₀), ?_⟩, ?_⟩
  · rwa [windowCoord, abs_div, abs_of_pos h0, div_lt_one h0] at h
  · rintro ⟨k, hk⟩
    rwa [windowCoord_eq_of_abs_lt hδ hk, abs_div, abs_of_pos h0, div_lt_one h0]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

section WindowMap

variable {χ : EuclideanSpace ℝ (Fin 2) → F} {h : ℝ → ℝ} {δ : ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A window is smooth. -/
lemma contMDiff_windowMap (hχ : IsPlaneChartMap χ) (hh : ContDiff ℝ ∞ h) :
    ContMDiff (𝓡 3) thickeningModel ∞ (windowMap χ h δ) :=
  (hχ.smooth.comp planeProj.contMDiff).prodMk
    ((hh.comp (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff)).contMDiff

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Different points of space have different places in a window. -/
lemma windowMap_injective (hχ : IsPlaneChartMap χ) (hδ : δ ≠ 0) :
    Function.Injective (windowMap χ h δ) := fun p q e => by
  have h1 : planePoint p = planePoint q := hχ.isOpenEmbedding.injective (congrArg Prod.fst e)
  have e0 : p 0 = q 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  have e1 : p 1 = q 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  have e2 : h (p 1) + δ * p 2 = h (q 1) + δ * q 2 := congrArg Prod.snd e
  rw [e1] at e2
  ext i
  fin_cases i
  exacts [e0, e1, mul_left_cancel₀ hδ (add_left_cancel e2)]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a window. -/
lemma mfderiv_windowMap_apply (hχ : IsPlaneChartMap χ) (hh : ContDiff ℝ ∞ h) (p v : Space) :
    (mfderiv (𝓡 3) thickeningModel (windowMap χ h δ) p v : EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderiv (𝓡 2) (𝓡∂ 2) χ (planePoint p) (planePoint v),
        deriv h (p 1) * v 1 + δ * v 2) := by
  have hp : HasMFDerivAt (𝓡 3) (𝓡 2) planePoint p planeProj := planeProj.hasFDerivAt.hasMFDerivAt
  have h1 : HasMFDerivAt (𝓡 3) (𝓡∂ 2) (χ ∘ planePoint) p
      ((mfderiv (𝓡 2) (𝓡∂ 2) χ (planePoint p)).comp planeProj) :=
    ((hχ.smooth.mdifferentiableAt (by simp)).hasMFDerivAt).comp p hp
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ) (fun q : Space => h (q 1) + δ * q 2) p
      (deriv h (p 1) • (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ) +
        δ • EuclideanSpace.proj (2 : Fin 3)) :=
    (((hh.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
      (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt).add
      ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.const_mul δ)).hasMFDerivAt
  exact DFunLike.congr_fun (h1.prodMk h2).mfderiv v

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a window is injective. -/
lemma mfderiv_windowMap_injective (hχ : IsPlaneChartMap χ) (hh : ContDiff ℝ ∞ h) (hδ : δ ≠ 0)
    (p : Space) : Function.Injective (mfderiv (𝓡 3) thickeningModel (windowMap χ h δ) p) :=
  fun (v : Space) (w : Space) e => by
    have e' := ((mfderiv_windowMap_apply hχ hh p v).symm.trans e).trans
      (mfderiv_windowMap_apply hχ hh p w)
    have h1 : planePoint v = planePoint w :=
      (hχ.bijective (planePoint p)).1 (congrArg Prod.fst e')
    have e0 : v 0 = w 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h1
    have e1 : v 1 = w 1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h1
    have e2 : deriv h (p 1) * v 1 + δ * v 2 = deriv h (p 1) * w 1 + δ * w 2 :=
      congrArg Prod.snd e'
    rw [e1] at e2
    show (show Space from v) = w
    ext i
    fin_cases i
    exacts [e0, e1, mul_left_cancel₀ hδ (add_left_cancel e2)]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A vertical vector of the cube is moved to a vertical vector of length `δ`. -/
lemma framed_windowMap_vertical (hχ : IsPlaneChartMap χ) (hh : ContDiff ℝ ∞ h) (p : Space) :
    framed thickeningModel (windowMap χ h δ) (p, vertical) =
      vertPoint (χ (planePoint p)) (h (p 1) + δ * p 2) δ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  refine (mfderiv_windowMap_apply hχ hh p vertical).trans (Prod.ext ?_ ?_)
  · have e : planePoint vertical = 0 := by ext i; fin_cases i <;> simp [planePoint, vertical]
    simp only [e]
    exact map_zero _
  · show deriv h (p 1) * vertical 1 + δ * vertical 2 = δ
    simp [vertical]

end WindowMap

variable {T : Tangle F} {N : ℕ} {comp : Fin N → Fin T.numLoops ⊕ Fin T.numArcs}
  {time : Fin N → ℝ} {χ : Fin N → EuclideanSpace ℝ (Fin 2) → F} {h : Fin N → ℝ → ℝ} {δ : ℝ}
  {β : ℝ × ℝ → Space × Space}

open Classical in
/-- The strands of a tangle with the segments in the windows replaced by the stage `p.1` of a
family. -/
def splicedStrand (T : Tangle F) (comp : Fin N → Fin T.numLoops ⊕ Fin T.numArcs)
    (time : Fin N → ℝ) (χ : Fin N → EuclideanSpace ℝ (Fin 2) → F) (h : Fin N → ℝ → ℝ) (δ : ℝ)
    (β : ℝ × ℝ → Space × Space) (c : Fin T.numLoops ⊕ Fin T.numArcs) (p : ℝ × ℝ) :
    FramedPoint F :=
  if hp : ∃ a, comp a = c ∧ |windowCoord (time a) δ p.2| < 1 then
    framed thickeningModel (windowMap (χ hp.choose) (h hp.choose) δ)
      (β (p.1, windowCoord (time hp.choose) δ p.2))
  else T.strands c p.2

namespace IsWindowSystem

variable (W : IsWindowSystem T comp time χ h δ)
include W

/-- Windows are shorter than half a period. -/
lemma lt_half : δ < 1 / 2 := W.lt.trans (by norm_num)

/-- On an arc a time in a window is within its half length. -/
lemma eq_zero_of_near {a : Fin N} {i : Fin T.numArcs} {t : ℝ}
    (ht : t ∈ times (.inr i : Fin T.numLoops ⊕ Fin T.numArcs)) {k : ℤ}
    (hk : |t - time a - k| < δ) : k = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hk
  obtain ⟨h3, h4⟩ := W.time_mem a
  have h5 : (0 : ℝ) ≤ t ∧ t ≤ 1 := ht
  rw [← Int.abs_lt_one_iff]
  have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [h5.1, W.pos], by linarith [h5.2, W.pos]⟩
  exact_mod_cast this

/-- In a window the tangle is the axis. -/
lemma strands_eq_axis {a : Fin N} {t : ℝ} (ht : t ∈ times (comp a))
    (hw : |windowCoord (time a) δ t| < 1) :
    T.strands (comp a) t =
      framed thickeningModel (windowMap (χ a) (h a) δ)
        (axis (windowCoord (time a) δ t), vertical) := by
  obtain ⟨k, hk⟩ := (abs_windowCoord_lt_one_iff W.pos W.lt_half).1 hw
  set σ := windowCoord (time a) δ t with hσ
  have hσk : time a + δ * σ = t - k := by
    rw [hσ, windowCoord_eq_of_abs_lt W.lt_half hk, mul_div_cancel₀ _ W.pos.ne']
    ring
  have hper : T.strands (comp a) (t - k) = T.strands (comp a) t := by
    rcases hc : comp a with i | i
    · show T.loop i (t - k) = T.loop i t
      simpa using (T.isTangleBand.loops.periodic i).sub_int_mul_eq (x := t) k
    · simp [W.eq_zero_of_near (hc ▸ ht) hk]
  rw [framed_windowMap_vertical (W.chart a) (W.smooth a), ← hper, ← hσk]
  refine (W.point_eq a σ hw.le).trans ?_
  simp [planePoint, axis]

/-- A point of the tangle over the square of a window is in that window. -/
lemma mem_window {a : Fin N} {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ} (ht : t ∈ times c)
    (hp : (T.strands c t).proj.1 ∈ χ a '' (planePoint '' modelBox)) :
    comp a = c ∧ |windowCoord (time a) δ t| < 1 := by
  obtain ⟨rfl, k, hk⟩ := W.only a c t ht hp
  exact ⟨rfl, (abs_windowCoord_lt_one_iff W.pos W.lt_half).2 ⟨k, hk⟩⟩

/-- A time lies in at most one window. -/
lemma window_unique {a b : Fin N} {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ} (ht : t ∈ times c)
    (ha : comp a = c) (hwa : |windowCoord (time a) δ t| < 1)
    (hb : comp b = c) (hwb : |windowCoord (time b) δ t| < 1) : a = b := by
  by_contra hne
  subst ha
  have h1 := congrArg (fun z : FramedPoint F => z.proj.1) (W.strands_eq_axis ht hwa)
  have h2 : (T.strands (comp a) t).proj.1 =
      χ b (planePoint (axis (windowCoord (time b) δ t))) := by
    have := W.strands_eq_axis (a := b) (by rw [hb]; exact ht) hwb
    rw [hb] at this
    exact congrArg (fun z : FramedPoint F => z.proj.1) this
  exact Set.disjoint_left.1 (W.disjoint a b hne)
    ⟨_, mem_image_of_mem _ (LineKink.axis_mem_modelBox.2 hwa), rfl⟩
    ⟨_, mem_image_of_mem _ (LineKink.axis_mem_modelBox.2 hwb), h2.symm.trans h1⟩

/-- In a window the spliced strand is the member of the family. -/
lemma splicedStrand_of_window {a : Fin N} {t : ℝ} (ht : t ∈ times (comp a))
    (hw : |windowCoord (time a) δ t| < 1) (s : ℝ) :
    splicedStrand T comp time χ h δ β (comp a) (s, t) =
      framed thickeningModel (windowMap (χ a) (h a) δ) (β (s, windowCoord (time a) δ t)) := by
  have hp : ∃ b, comp b = comp a ∧ |windowCoord (time b) δ t| < 1 := ⟨a, rfl, hw⟩
  rw [splicedStrand, dif_pos hp,
    W.window_unique ht hp.choose_spec.1 hp.choose_spec.2 rfl hw]

omit W in
/-- Outside the windows the spliced strand is the strand. -/
lemma splicedStrand_of_outside {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (hw : ∀ a, comp a = c → 1 ≤ |windowCoord (time a) δ t|) (s : ℝ) :
    splicedStrand T comp time χ h δ β c (s, t) = T.strands c t :=
  dif_neg fun ⟨a, ha, h'⟩ => (hw a ha).not_gt h'

/-- Near the faces of the windows the spliced strand is the strand. -/
lemma splicedStrand_of_far (hβ : IsLocalFamily β) {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ times c) (hw : ∀ a, comp a = c → 1 / 2 ≤ |windowCoord (time a) δ t|) (s : ℝ) :
    splicedStrand T comp time χ h δ β c (s, t) = T.strands c t := by
  by_cases hp : ∃ a, comp a = c ∧ |windowCoord (time a) δ t| < 1
  · obtain ⟨a, rfl, ha⟩ := hp
    rw [W.splicedStrand_of_window ht ha, hβ.standard _ _ (hw a rfl), W.strands_eq_axis ht ha]
  · exact dif_neg hp

/-- Outside the windows a time stays far from their middles. -/
lemma eventually_far {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (hw : ∀ a, comp a = c → 1 ≤ |windowCoord (time a) δ t|) :
    ∀ᶠ u in 𝓝 t, ∀ a, comp a = c → 1 / 2 ≤ |windowCoord (time a) δ u| := by
  refine eventually_all.2 fun a => ?_
  by_cases ha : comp a = c
  · filter_upwards [Metric.ball_mem_nhds t (half_pos W.pos)] with u hu _
    have ht := hw a ha
    rw [windowCoord, abs_div, abs_of_pos W.pos, le_div_iff₀ W.pos] at ht ⊢
    have h1 := round_le (t - time a) (round (u - time a))
    have h2 := abs_sub_le (t - time a - round (u - time a)) (u - time a - round (u - time a)) 0
    rw [sub_zero, sub_zero, show t - time a - round (u - time a) -
      (u - time a - round (u - time a)) = -(u - t) by ring, abs_neg] at h2
    rw [Metric.mem_ball, Real.dist_eq] at hu
    linarith
  · exact .of_forall fun u e => absurd e ha

/-- Near a time in a window the spliced strand is the member at a linear coordinate. -/
lemma eventually_window {a : Fin N} {k : ℤ} {p : ℝ × ℝ} (hk : |p.2 - time a - k| < δ) :
    ∀ᶠ q in 𝓝[univ ×ˢ times (comp a)] p, splicedStrand T comp time χ h δ β (comp a) q =
      framed thickeningModel (windowMap (χ a) (h a) δ) (β (q.1, (q.2 - time a - k) / δ)) := by
  have ho : IsOpen {q : ℝ × ℝ | |q.2 - time a - k| < δ} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hk), self_mem_nhdsWithin] with q hq hq'
  rw [W.splicedStrand_of_window hq'.2 ((abs_windowCoord_lt_one_iff W.pos W.lt_half).2 ⟨k, hq⟩),
    windowCoord_eq_of_abs_lt W.lt_half hq]

/-- The spliced strands are smooth in the stage and the time. -/
lemma contMDiffOn_splicedStrand (hβ : IsLocalFamily β) (c : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (splicedStrand T comp time χ h δ β c)
      (univ ×ˢ times c) := by
  intro p hp
  by_cases hw : ∃ a, comp a = c ∧ |windowCoord (time a) δ p.2| < 1
  · obtain ⟨a, rfl, ha⟩ := hw
    obtain ⟨k, hk⟩ := (abs_windowCoord_lt_one_iff W.pos W.lt_half).1 ha
    have hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ fun q : ℝ × ℝ =>
        framed thickeningModel (windowMap (χ a) (h a) δ) (β (q.1, (q.2 - time a - k) / δ)) :=
      (LineKink.contMDiff_framed (contMDiff_windowMap (W.chart a) (W.smooth a))).comp
        (hβ.smooth.comp (contDiff_fst.prodMk
          (((contDiff_snd.sub contDiff_const).sub contDiff_const).div_const δ))).contMDiff
    have he := W.eventually_window (β := β) hk
    exact (hm p).contMDiffWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin hp)
  · have hout : ∀ a, comp a = c → 1 ≤ |windowCoord (time a) δ p.2| := fun a ha =>
      not_lt.1 fun h' => hw ⟨a, ha, h'⟩
    refine (T.isTangle_strands.contMDiffOn_family c p hp).congr_of_eventuallyEq ?_
      (splicedStrand_of_outside hout p.1)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_snd.tendsto p).eventually (W.eventually_far hout))] with q hq hq'
    exact W.splicedStrand_of_far hβ hq.2 hq' q.1

/-- The spliced strands are bands. -/
lemma isBandWithinAt_splicedStrand (hβ : IsLocalFamily β) (s : ℝ)
    (c : Fin T.numLoops ⊕ Fin T.numArcs) {t : ℝ} (ht : t ∈ times c) :
    IsBandWithinAt (fun u => splicedStrand T comp time χ h δ β c (s, u)) (times c) t := by
  have hlift : Tendsto (fun u : ℝ => (s, u)) (𝓝[times c] t) (𝓝[univ ×ˢ times c] (s, t)) :=
    ((continuous_const.prodMk continuous_id).continuousWithinAt).tendsto_nhdsWithin
      fun u hu => ⟨trivial, hu⟩
  by_cases hw : ∃ a, comp a = c ∧ |windowCoord (time a) δ t| < 1
  · obtain ⟨a, rfl, ha⟩ := hw
    obtain ⟨k, hk⟩ := (abs_windowCoord_lt_one_iff W.pos W.lt_half).1 ha
    have he := W.eventually_window (β := β) (p := (s, t)) hk
    refine IsBandWithinAt.congr (P := fun u =>
      framed thickeningModel (windowMap (χ a) (h a) δ) (β (s, (u - time a - k) / δ))) ?_
        (hlift.eventually he) (he.self_of_nhdsWithin (show (s, t) ∈ univ ×ˢ times (comp a) from
          ⟨trivial, ht⟩))
    refine IsBandWithinAt.mono ?_ (subset_univ _)
    have hin : HasDerivAt (fun u => (β (s, u)).1)
        (deriv (fun u => (β (s, u)).1) ((t - time a - k) / δ)) ((t - time a - k) / δ) :=
      ((contDiff_fst.comp (hβ.smooth.comp (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp) _).hasDerivAt
    have hd : HasDerivAt (fun u => (β (s, (u - time a - k) / δ)).1)
        (δ⁻¹ • deriv (fun u => (β (s, u)).1) ((t - time a - k) / δ)) t := by
      have := hin.scomp t ((((hasDerivAt_id' t).sub_const (time a)).sub_const (k : ℝ)).div_const δ)
      simpa [Function.comp_def] using this
    have hli : LinearIndependent ℝ ![δ⁻¹ • deriv (fun u => (β (s, u)).1) ((t - time a - k) / δ),
        (β (s, (t - time a - k) / δ)).2] := by
      have h0 := hβ.independent s ((t - time a - k) / δ)
      rw [LinearIndependent.pair_iff] at h0 ⊢
      intro x y hxy
      obtain ⟨h1, h2⟩ := h0 (x * δ⁻¹) y (by rwa [mul_smul])
      exact ⟨(mul_eq_zero.1 h1).resolve_right (inv_ne_zero W.pos.ne'), h2⟩
    have hs : ContMDiffAt 𝓘(ℝ) thickeningModel.tangent ∞ (fun u =>
        framed thickeningModel (windowMap (χ a) (h a) δ) (β (s, (u - time a - k) / δ))) t :=
      ((LineKink.contMDiff_framed (contMDiff_windowMap (W.chart a) (W.smooth a))).comp
        (hβ.smooth.comp (contDiff_const.prodMk
          (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const δ))).contMDiff) t
    refine ⟨hs.contMDiffWithinAt, _, (((Bundle.contMDiff_proj _).contMDiffAt.comp t hs
      ).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt, ?_⟩
    exact LineKink.linearIndependent_framed (contMDiff_windowMap (W.chart a) (W.smooth a))
      (mfderiv_windowMap_injective (W.chart a) (W.smooth a) W.pos.ne') hd hli
  · have hout : ∀ a, comp a = c → 1 ≤ |windowCoord (time a) δ t| := fun a ha =>
      not_lt.1 fun h' => hw ⟨a, ha, h'⟩
    have hband : IsBandWithinAt (T.strands c) (times c) t := by
      rcases c with i | i
      exacts [T.isBandWithinAt_loop i t, T.isBandWithinAt_arc i ht]
    refine hband.congr ?_ (splicedStrand_of_outside hout s)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (W.eventually_far hout)] with u hu hu'
    exact W.splicedStrand_of_far hβ hu hu' s

/-- A spliced strand in a window lies over the square of the window. -/
lemma proj_splicedStrand_mem (hβ : IsLocalFamily β) {a : Fin N} {t : ℝ}
    (ht : t ∈ times (comp a)) (hw : |windowCoord (time a) δ t| < 1) (s : ℝ) :
    (splicedStrand T comp time χ h δ β (comp a) (s, t)).proj.1 ∈
      χ a '' (planePoint '' modelBox) := by
  rw [W.splicedStrand_of_window ht hw]
  exact ⟨_, mem_image_of_mem _ ((hβ.mem_box_iff _ _).2 hw), rfl⟩

/-- Near an end of an arc the spliced strand is the strand. -/
lemma splicedStrand_near_end (hβ : IsLocalFamily β) (s : ℝ) (i : Fin T.numArcs) (b : Bool) :
    (fun u => splicedStrand T comp time χ h δ β (.inr i) (s, u)) =ᶠ[𝓝[Icc 0 1] endTime b]
      T.strands (.inr i) := by
  have hout : ∀ a, comp a = .inr i → 1 ≤ |windowCoord (time a) δ (endTime b)| := fun a _ => by
    refine not_lt.1 fun h' => ?_
    obtain ⟨k, hk⟩ := (abs_windowCoord_lt_one_iff W.pos W.lt_half).1 h'
    obtain ⟨h1, h2⟩ := W.time_mem a
    obtain ⟨h3, h4⟩ := abs_lt.1 hk
    rw [W.eq_zero_of_near (i := i) (endTime_mem b) hk, Int.cast_zero, sub_zero] at h3 h4
    cases b <;> simp [endTime] at h3 h4 <;> linarith
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (W.eventually_far hout)] with u hu hu'
  exact W.splicedStrand_of_far hβ hu hu' s

/-- The spliced strands form a tangle. -/
theorem isTangle_splicedStrand (hv : T.IsVertical) (hβ : IsLocalFamily β) (s : ℝ) :
    IsTangle fun c t => splicedStrand T comp time χ h δ β c (s, t) := by
  have hT := T.isTangle_strands
  refine IsTangle.of_band hT (fun c t ht => W.isBandWithinAt_splicedStrand hβ s c ht)
    (fun i t => ?_) (fun c c' t ht t' ht' e => ?_) (fun c t ht => ?_) (fun c t ht => ?_)
    (fun i b => ?_) fun i b => ?_
  · simp only [splicedStrand, LineKink.IsLineWindow.windowCoord_add_one, Tangle.strands,
      Sum.elim_inl, T.isTangleBand.loops.periodic i t]
  · have out : ∀ a u, u ∈ times (comp a) → |windowCoord (time a) δ u| < 1 →
        ∀ d v, v ∈ times d → (¬∃ b, comp b = d ∧ |windowCoord (time b) δ v| < 1) →
        (splicedStrand T comp time χ h δ β (comp a) (s, u)).proj ≠ (T.strands d v).proj :=
      fun a u hu hwu d v hv hn e => hn ⟨a, W.mem_window hv
        (congrArg Prod.fst e ▸ W.proj_splicedStrand_mem hβ hu hwu s)⟩
    by_cases hw : ∃ a, comp a = c ∧ |windowCoord (time a) δ t| < 1 <;>
      by_cases hw' : ∃ a, comp a = c' ∧ |windowCoord (time a) δ t'| < 1
    · obtain ⟨a, rfl, ha⟩ := hw
      obtain ⟨b, rfl, hb⟩ := hw'
      obtain rfl : a = b := by
        by_contra hne
        exact Set.disjoint_left.1 (W.disjoint a b hne) (W.proj_splicedStrand_mem hβ ht ha s)
          (congrArg Prod.fst e ▸ W.proj_splicedStrand_mem hβ ht' hb s)
      rw [W.splicedStrand_of_window ht ha, W.splicedStrand_of_window ht' hb] at e
      have hσ := hβ.injective s _ _ (windowMap_injective (W.chart a) W.pos.ne' e)
      obtain ⟨k, hk⟩ := (abs_windowCoord_lt_one_iff W.pos W.lt_half).1 ha
      obtain ⟨l, hl⟩ := (abs_windowCoord_lt_one_iff W.pos W.lt_half).1 hb
      rw [windowCoord_eq_of_abs_lt W.lt_half hk, windowCoord_eq_of_abs_lt W.lt_half hl] at hσ
      refine ⟨rfl, l - k, ?_, fun hr => ?_⟩
      · have := (div_left_inj' W.pos.ne').1 hσ
        push_cast
        linarith
      · obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
        rw [W.eq_zero_of_near (hi ▸ ht) hk, W.eq_zero_of_near (hi ▸ ht') hl, sub_zero]
    · obtain ⟨a, rfl, ha⟩ := hw
      have e' := e
      simp only [splicedStrand, dif_neg hw'] at e'
      exact absurd e' (by simpa only [splicedStrand] using out a t ht ha c' t' ht' hw')
    · obtain ⟨b, rfl, hb⟩ := hw'
      have e' := e
      simp only [splicedStrand, dif_neg hw] at e'
      exact absurd e'.symm (by simpa only [splicedStrand] using out b t' ht' hb c t ht hw)
    · simp only [splicedStrand, dif_neg hw, dif_neg hw'] at e
      exact hT.sameTime_of_proj_eq ht ht' e
  · by_cases hw : ∃ a, comp a = c ∧ |windowCoord (time a) δ t| < 1
    · obtain ⟨a, rfl, ha⟩ := hw
      rw [W.splicedStrand_of_window ht ha]
      exact W.height_mem a _ ((hβ.mem_box_iff _ _).2 ha)
    · simp only [splicedStrand, dif_neg hw]
      exact hT.height_mem ht
  · by_cases hw : ∃ a, comp a = c ∧ |windowCoord (time a) δ t| < 1
    · obtain ⟨a, rfl, ha⟩ := hw
      rw [W.splicedStrand_of_window (innerTimes_subset_times _ ht) ha]
      exact (W.chart a).isInteriorPoint _
    · simp only [splicedStrand, dif_neg hw]
      rcases c with i | i
      exacts [T.isTangleBand.loop_interior i t, T.isTangleBand.arc_interior i t ht]
  · exact (W.splicedStrand_near_end hβ s i b).fun_comp fun z => z.proj
  · have e := (W.splicedStrand_near_end hβ s i b).eq_of_nhdsWithin (endTime_mem b)
    obtain ⟨l, hl, hl'⟩ := hv.arc i (endTime b) (endTime_mem b)
    exact ⟨l, hl, (congrArg (fun z : FramedPoint F => z.vector) e).trans hl'⟩

/-- The stated tangle spliced with the stage `s` of a family. -/
def spliced (hv : T.IsVertical) (hβ : IsLocalFamily β) (σ : T.End → ℤˣ) (s : ℝ) : StatedTangle F :=
  .ofStrands (fun c t => splicedStrand T comp time χ h δ β c (s, t))
    (W.isTangle_splicedStrand hv hβ s) σ

/-- The members of one family give isotopic tangles. -/
theorem isIsotopic_spliced (hv : T.IsVertical) (hβ : IsLocalFamily β) (σ : T.End → ℤˣ) :
    (W.spliced hv hβ σ 0).IsIsotopic (W.spliced hv hβ σ 1) :=
  StatedTangle.isIsotopic_ofStrands_stages σ (fun c p => splicedStrand T comp time χ h δ β c p)
    (W.contMDiffOn_splicedStrand hβ) fun s => W.isTangle_splicedStrand hv hβ s

/-- Equal stages of two families give the same tangle. -/
lemma spliced_congr (hv : T.IsVertical) {β' : ℝ × ℝ → Space × Space} (hβ : IsLocalFamily β)
    (hβ' : IsLocalFamily β') (σ : T.End → ℤˣ) {s s' : ℝ} (e : ∀ u, β (s, u) = β' (s', u)) :
    W.spliced hv hβ σ s = W.spliced hv hβ' σ s' := by
  simp only [spliced, StatedTangle.ofStrands]
  simp [splicedStrand, e]

/-- Splicing keeps the signed ends. -/
lemma statedEnds_spliced (hv : T.IsVertical) (hβ : IsLocalFamily β) (σ : T.End → ℤˣ) (s : ℝ) :
    (W.spliced hv hβ σ s).statedEnds = StatedTangle.statedEnds ⟨T, σ⟩ :=
  congrArg range (funext fun p : T.End => Prod.ext (congrArg (fun z : FramedPoint F => z.proj)
    ((W.splicedStrand_near_end hβ s p.1 p.2).eq_of_nhdsWithin (endTime_mem p.2))) rfl)

end IsWindowSystem

end Canon.Skein

end
