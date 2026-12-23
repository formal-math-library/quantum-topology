import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CrossingBump
import Canon.Other.Proofs.Lemmas.Skein.Spin.CrossingChart
import Canon.Other.Proofs.Lemmas.Skein.Spin.GraphSign
import Canon.Other.Proofs.Lemmas.Skein.Spin.PlaneChart
import Canon.Other.Proofs.Lemmas.Skein.Spin.Splice
import Canon.Other.Proofs.Lemmas.Skein.Spin.SpliceHomotopy

/-!
# Loops of vectors with a straight detour

Every loop of nonzero vectors of a surface is homotopic to one that makes a straight detour at the
integers: in a chart it runs along the first axis through a point that the rest of the loop avoids,
with the second axis as vector. Such a loop is the right loop of splice pairs.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle Module

namespace Canon.Skein

/-- A periodic plateau: one within `c` of the integers and zero further than `2 * c` from them. -/
def periodicPlateau (c t : ℝ) : ℝ :=
  Real.smoothTransition (crossingBump (4 * c) 0 t / bend (1 / 16))

lemma contDiff_periodicPlateau {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 8) :
    ContDiff ℝ ∞ (periodicPlateau c) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_crossingBump (by linarith) (by linarith) 0).div_const _)

lemma periodic_periodicPlateau (c : ℝ) : Periodic (periodicPlateau c) 1 := fun t => by
  simp only [periodicPlateau, periodic_crossingBump (4 * c) 0 t]

lemma periodicPlateau_mem (c t : ℝ) : periodicPlateau c t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma periodicPlateau_eq_one {c t : ℝ} {k : ℤ} (hc : 0 < c) (hc' : c < 1 / 8) (h : |t - k| ≤ c) :
    periodicPlateau c t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (bend_pos (by norm_num)), show t = 0 + (t - k) + k by ring,
    crossingBump_add _ _ (by linarith) k]
  refine div_le_div_of_nonneg_right (Real.smoothTransition.monotone ?_) (by norm_num)
  have : ((t - k) / (4 * c)) ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs, abs_div, abs_of_pos (by linarith : 0 < 4 * c)]
    have h1 : |t - k| / (4 * c) ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith [div_nonneg (abs_nonneg (t - k)) (by linarith : (0 : ℝ) ≤ 4 * c)]
  linarith

lemma periodicPlateau_eq_zero {c t : ℝ} (hc : 0 < c) (h : ∀ k : ℤ, 2 * c ≤ |t - k|) :
    periodicPlateau c t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (le_of_eq ?_)
  rcases crossingBump_cases (show 0 < 4 * c by linarith) 0 t with e | ⟨b, k, hb, rfl, -⟩
  · rw [e, zero_div]
  · have := h k
    rw [zero_add, add_sub_cancel_right] at this
    linarith

/-- A function that is the identity to first order at zero, with values in `(-l, l)`. -/
def thinStrip (l y : ℝ) : ℝ := l / 3 * Torus.squashTail (y / l)

lemma abs_thinStrip_lt {l : ℝ} (hl : 0 < l) (y : ℝ) : |thinStrip l y| < l := by
  rw [thinStrip, abs_mul, abs_of_pos (by positivity : 0 < l / 3)]
  nlinarith [Torus.squashTail_abs_lt (y / l)]

lemma hasDerivAt_thinStrip_zero {l : ℝ} (hl : 0 < l) : HasDerivAt (thinStrip l) 1 0 := by
  have h : HasDerivAt Torus.squashTail 3 (0 / l) := by
    rw [zero_div]
    refine (((hasDerivAt_id' (0 : ℝ)).const_mul 3).fun_div
      ((((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_add 1).sqrt (by norm_num)) (by norm_num)
      ).congr_deriv ?_
    norm_num
  refine ((h.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).div_const l)).const_mul (l / 3)).congr_deriv ?_
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [BoundarylessManifold I F] [T2Space F]

/-- The loop with a detour in the chart, pulled back to the loop by `s`. -/
def detourFamily (ψ : ℝ × ℝ → F) (c r : ℝ) (f : ℝ → TangentBundle I F) (s t : ℝ) :
    TangentBundle I F :=
  open Classical in
  if ∃ k : ℤ, |t - k| ≤ r then
    chartVector I ψ (1 + s * periodicPlateau c t * (t - round t - 1),
      2 - 2 * (s * periodicPlateau c t))
  else f t

/-- **The detour.** Every class of loops of nonzero vectors has a loop with a detour, which pairs
with every loop that rests at its start. -/
theorem exists_detour (hE : finrank ℝ E = 2) {v₀ : NonzeroTangent I F}
    (g : FundamentalGroup (NonzeroTangent I F) v₀) :
    ∃ (ψ : ℝ × ℝ → F) (c₁ : ℝ) (w : ℝ → NonzeroTangent I F), 0 < c₁ ∧ LoopRepresents w g ∧
      ∀ c ∈ Ioc 0 c₁, ∀ u : ℝ → TangentBundle I F, ContMDiff 𝓘(ℝ) I.tangent ∞ u →
        Periodic u 1 → (∀ t, (u t).2 ≠ 0) → (∀ t, |t| ≤ c → u t = (w 0).1) →
          IsSplicePair ψ c u fun t => (w t).1 := by
  classical
  let N := NonzeroTangent.opens I F
  let g' : FundamentalGroup N (v₀ : N) := g
  obtain ⟨f₀, r₀, ℓ, hf₀, hfper, hr₀, hfrest, hℓ, hg⟩ := exists_resting_loop (I := I.tangent) g'
  set f : ℝ → TangentBundle I F := fun t => (f₀ t).1
  have hf : ContMDiff 𝓘(ℝ) I.tangent ∞ f := contMDiff_subtype_val.comp hf₀
  have hfp : Periodic f 1 := fun t => congrArg Subtype.val (hfper t)
  set r := min r₀ (1 / 4)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hr4 : r ≤ 1 / 4 := min_le_right _ _
  set c₀ := r / 4 with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  have hc₀' : c₀ < 1 / 8 := by linarith
  have hrest : ∀ (t : ℝ) (k : ℤ), |t - k| ≤ r → f t = v₀.1 := fun t k h =>
    congrArg Subtype.val (hfrest t k (h.trans (min_le_left _ _)))
  -- the chart
  obtain ⟨χ, hχe, hχ, hχb, hχ0, hχavoid⟩ := exists_plane (I := I) hE v₀.1.proj
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ × ℝ, tangentMap 𝓘(ℝ, ℝ × ℝ) I χ ⟨0, ξ⟩ = v₀.1 := by
    obtain ⟨⟨x, v⟩, hv⟩ := v₀
    obtain rfl : x = χ 0 := hχ0.symm
    obtain ⟨ξ, hξ⟩ := (hχb 0).2 v
    exact ⟨ξ, congrArg (TotalSpace.mk (χ 0)) hξ⟩
  have hξ0 : ξ ≠ 0 := fun h0 => v₀.2 (by
    rw [← hξ, h0]; exact map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I χ 0))
  have hγ : ContMDiff 𝓘(ℝ) I ∞ fun t => (f t).proj :=
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : F → Type _)).comp hf
  obtain ⟨a, ha, haline⟩ := hχavoid _ hγ ξ
  set η : ℝ × ℝ := -a - (2 : ℝ) • ξ with hη
  let M : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight η +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ξ
  have hM : ∀ q, M q = q.1 • η + q.2 • ξ := fun q => rfl
  have hMi : Injective M := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rw [hM] at hq
    rcases eq_or_ne q.1 0 with h1 | h1
    · rw [h1, zero_smul, zero_add] at hq
      exact Prod.ext h1 ((smul_eq_zero.1 hq).resolve_right hξ0)
    · refine absurd ?_ (haline (q.1⁻¹ * q.2 - 2))
      have e : η + (q.1⁻¹ * q.2) • ξ = 0 := by
        have := congrArg (q.1⁻¹ • ·) hq
        simpa [smul_add, smul_smul, h1] using this
      rw [hη] at e
      rw [sub_smul, ← sub_eq_zero]
      linear_combination (norm := module) -e
  let A : ℝ × ℝ → ℝ × ℝ := fun q => a + M q
  have hA : ∀ q, HasFDerivAt A M q := fun q => M.hasFDerivAt.const_add a
  have hMb : Bijective M :=
    ⟨hMi, (LinearMap.injective_iff_surjective (f := M.toLinearMap)).1 hMi⟩
  obtain ⟨hψ₀e, hψ₀, hψ₀b⟩ := isPlane_comp hχ hχe.injective hχb (g := A)
    (contDiff_const.add M.contDiff) (fun p q e => hMi (add_left_cancel e))
    (fun q => by rw [(hA q).fderiv]; exact hMb)
  set ψ₀ := χ ∘ A
  have hA12 : A (1, 2) = 0 := by
    show a + M (1, 2) = 0
    rw [hM, hη]
    module
  have hbase : chartVector I ψ₀ (1, 2) = v₀.1 := by
    rw [← hξ, chartVector, tangentMap_comp_at _ (hχ.mdifferentiableAt (by simp))
      ((hA _).differentiableAt.mdifferentiableAt)]
    congr 1
    refine TotalSpace.ext hA12 (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) A (1, 2) ((0 : ℝ), (1 : ℝ)) = ξ
    rw [mfderiv_eq_fderiv, (hA _).fderiv]
    exact (hM _).trans (by simp)
  -- away from the feet of the loop
  have hclosed : IsClosed (range fun t => (f t).proj) := by
    have hp : Periodic (fun t => (f t).proj) 1 := fun t => congrArg TotalSpace.proj (hfp t)
    rw [← hp.image_Icc one_pos 0]
    exact (isCompact_Icc.image hγ.continuous).isClosed
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hclosed.isOpen_compl.preimage hψ₀.continuous)
    (0 : ℝ × ℝ) (show ψ₀ 0 ∉ _ by
      show χ (a + M 0) ∉ _
      rw [map_zero, add_zero]; exact ha)
  set l := min (min ρ (c₀ / 2)) 1 with hldef
  have hl : 0 < l := by positivity
  let θ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, thinStrip l q.2)
  have hstrip : ContDiff ℝ ∞ (thinStrip l) :=
    contDiff_const.mul (Torus.contDiff_squashTail.comp (contDiff_id.div_const l))
  have hstrip' : ∀ y, 0 < deriv (thinStrip l) y := fun y => by
    have h : HasDerivAt (thinStrip l) (l / 3 * (deriv Torus.squashTail (y / l) * (1 / l))) y :=
      ((Torus.contDiff_squashTail.differentiable (by simp) _).hasDerivAt.comp y
        ((hasDerivAt_id' y).div_const l)).const_mul (l / 3)
    rw [h.deriv]
    have := Torus.deriv_squashTail_pos (y / l)
    positivity
  have hθd : ∀ q, HasFDerivAt θ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((deriv (thinStrip l) q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q =>
    hasFDerivAt_fst.prodMk
      ((hstrip.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd)
  obtain ⟨hψe, hψ, hψb⟩ := isPlane_comp hψ₀ hψ₀e.injective hψ₀b (g := θ)
    (contDiff_fst.prodMk (hstrip.comp contDiff_snd))
    (fun p q e => Prod.ext (congrArg Prod.fst e :)
      ((strictMono_of_deriv_pos hstrip').injective (congrArg Prod.snd e :)))
    (fun q => by
      rw [(hθd q).fderiv]
      have hi : Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((deriv (thinStrip l) q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun x y e =>
        Prod.ext (congrArg Prod.fst e :)
          (mul_left_cancel₀ (hstrip' q.2).ne' (congrArg Prod.snd e :))
      exact ⟨hi, (LinearMap.injective_iff_surjective
        (f := ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((deriv (thinStrip l) q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap)).1 hi⟩)
  set ψ := ψ₀ ∘ θ
  have hseg : ∀ y, segmentVector I ψ y = chartVector I ψ₀ (y, 0) := fun y => by
    have h0 : θ (y, 0) = (y, 0) := Prod.ext rfl (by simp [θ, thinStrip, Torus.squashTail])
    rw [segmentVector, chartVector, tangentMap_comp_at _ (hψ₀.mdifferentiableAt (by simp))
      ((hθd _).differentiableAt.mdifferentiableAt)]
    congr 1
    refine TotalSpace.ext h0 (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) θ (y, 0) ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ))
    rw [mfderiv_eq_fderiv, (hθd _).fderiv, (hasDerivAt_thinStrip_zero hl).deriv, one_smul]
    rfl
  -- the loop and the homotopy to it
  have hnear : ∀ s {t : ℝ} {k : ℤ}, |t - k| ≤ r → detourFamily ψ₀ c₀ r f s t =
      chartVector I ψ₀ (1 + s * periodicPlateau c₀ t * (t - k - 1),
        2 - 2 * (s * periodicPlateau c₀ t)) :=
    fun s t k h => by
      have hk : round t = k := round_eq_iff.2 (by
        obtain ⟨h1, h2⟩ := abs_le.1 h
        exact ⟨by linarith, by linarith⟩)
      rw [detourFamily, if_pos ⟨k, h⟩, hk]
  have hflat : ∀ s t, s * periodicPlateau c₀ t = 0 → detourFamily ψ₀ c₀ r f s t = f t :=
      fun s t h => by
    unfold detourFamily
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      rw [h, hrest t k hk]
      simpa using hbase
    · rfl
  have hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p : ℝ × ℝ =>
      detourFamily ψ₀ c₀ r f p.1 p.2 := by
    have hP := (contDiff_periodicPlateau hc₀ hc₀').comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    intro p
    by_cases hk : ∃ k : ℤ, |p.2 - k| < r
    · obtain ⟨k, hk⟩ := hk
      have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun q : ℝ × ℝ => chartVector I ψ₀
          (1 + q.1 * periodicPlateau c₀ q.2 * (q.2 - k - 1),
            2 - 2 * (q.1 * periodicPlateau c₀ q.2)) := by
        refine (hψ₀.contMDiff_tangentMap (m := ∞) (by simp)).comp ?_
        exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)).comp
          (((contDiff_const.add ((contDiff_fst.mul hP).mul
            ((contDiff_snd.sub contDiff_const).sub contDiff_const))).prodMk
            (contDiff_const.sub (contDiff_const.mul (contDiff_fst.mul hP)))).prodMk
              contDiff_const).contMDiff
      refine (hg p).congr_of_eventuallyEq ?_
      filter_upwards [(show Continuous fun q : ℝ × ℝ => |q.2 - k| by fun_prop).continuousAt
        |>.eventually_lt continuousAt_const hk] with q hq
      exact hnear q.1 hq.le
    · push Not at hk
      refine ((hf.comp (contDiff_snd (E := ℝ) (F := ℝ)).contMDiff) p).congr_of_eventuallyEq ?_
      filter_upwards [(show Continuous fun q : ℝ × ℝ => |q.2 - p.2| by fun_prop).continuousAt
        |>.eventually_lt continuousAt_const (show |p.2 - p.2| < c₀ by simp [hc₀])] with q hq
      refine hflat _ _ ?_
      rw [periodicPlateau_eq_zero hc₀ fun k => ?_, mul_zero]
      linarith [abs_sub_le p.2 q.2 (k : ℝ), abs_sub_comm p.2 q.2, hk k]
  have hper : ∀ s, Periodic (detourFamily ψ₀ c₀ r f s) 1 := fun s t => by
    have hiff : (∃ k : ℤ, |t + 1 - k| ≤ r) ↔ ∃ k : ℤ, |t - k| ≤ r :=
      ⟨fun ⟨k, hk⟩ => ⟨k - 1, by push_cast; rwa [sub_sub_eq_add_sub]⟩,
        fun ⟨k, hk⟩ => ⟨k + 1, by push_cast; rwa [add_sub_add_right_eq_sub]⟩⟩
    unfold detourFamily
    by_cases hk : ∃ k : ℤ, |t - k| ≤ r
    · rw [if_pos hk, if_pos (hiff.2 hk), periodic_periodicPlateau c₀ t, round_add_one]
      push_cast
      rw [add_sub_add_right_eq_sub]
    · rw [if_neg hk, if_neg (hk ∘ hiff.1), hfp t]
  have hne : ∀ s t, (detourFamily ψ₀ c₀ r f s t).2 ≠ 0 := fun s t => by
    by_cases hk : ∃ k : ℤ, |t - k| ≤ r
    · obtain ⟨k, hk⟩ := hk
      rw [hnear s hk]
      intro e
      exact one_ne_zero (α := ℝ)
        (Prod.ext_iff.1 ((hψ₀b _).1 (e.trans (map_zero _).symm))).2
    · rw [show detourFamily ψ₀ c₀ r f s t = f t from if_neg hk]
      exact (f₀ t).2
  let w : ℝ → NonzeroTangent I F := fun t => ⟨detourFamily ψ₀ c₀ r f 1 t, hne 1 t⟩
  have hwseg : ∀ t, |t| ≤ c₀ → (w t).1 = segmentVector I ψ t := fun t ht => by
    show detourFamily ψ₀ c₀ r f 1 t = _
    rw [hnear 1 (k := 0) (by simpa using ht.trans (by linarith)),
      periodicPlateau_eq_one hc₀ hc₀' (k := 0) (by simpa using ht), hseg]
    congr 2
    · simp
    · norm_num
  refine ⟨ψ, min (min (c₀ / 4) (ρ / 2)) (1 / 4), w, by positivity, ?_,
    fun c hc u hu hup hune hurest => ?_⟩
  · let K : C(ℝ × ℝ, NonzeroTangent I F) := ⟨fun p => ⟨detourFamily ψ₀ c₀ r f p.1 p.2, hne _ _⟩,
      hD.continuous.subtype_mk _⟩
    have h0 : ∀ t, K (0, t) = f₀ t := fun t => Subtype.ext (hflat 0 t (zero_mul _))
    have hf0 : f₀ 0 = v₀ := hfrest 0 0 (by simpa using hr₀.le)
    have hstart : K (0, 0) = v₀ := (h0 0).trans hf0
    refine LoopRepresents.of_homotopy (H := K) (fun s t => Subtype.ext (hper s t)) ?_
    refine ⟨(show Path (v₀ : N) v₀ from ℓ).cast hstart hstart, (Path.refl _).cast rfl hstart,
      fun t => (hℓ t).trans (h0 t).symm, ?_⟩
    refine hg.trans ?_
    congr 1
    show Path.Homotopic.Quotient.mk ℓ = Path.Homotopic.Quotient.mk
      (((Path.refl (v₀ : N)).trans ℓ).trans (Path.refl (v₀ : N)).symm)
    simp only [Path.refl_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
    exact (Path.Homotopic.Quotient.refl_trans _).symm
  · obtain ⟨hc0, hc1⟩ := hc
    have hcc : c ≤ c₀ / 4 := hc1.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hcρ : c ≤ ρ / 2 := hc1.trans ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨hc0, hc1.trans (min_le_right _ _), hψe, hψ, fun p => (hψb p).1, hu, hup, hune,
      hD.comp (contDiff_const.prodMk contDiff_id).contMDiff, hper 1, hne 1,
      fun t ht => ?_, fun t ht => hwseg t (ht.trans (by linarith)), fun t ht => ?_⟩
    · rw [hurest t ht, ← hwseg 0 (by simpa using hc₀.le)]
    · obtain ⟨p, ⟨hp1, -⟩, hp⟩ := ht
      have hg2 := abs_thinStrip_lt hl p.2
      have hp1' : |p.1| ≤ c := abs_le.2 hp1
      change ψ₀ (p.1, thinStrip l p.2) = (detourFamily ψ₀ c₀ r f 1 t).proj at hp
      by_cases hk : ∃ k : ℤ, |t - k| ≤ r
      · obtain ⟨k, hk⟩ := hk
        rw [hnear 1 hk, proj_chartVector, one_mul] at hp
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hψ₀e.injective hp)
        simp only at e1 e2
        obtain ⟨P0, P1⟩ := periodicPlateau_mem c₀ t
        set P := periodicPlateau c₀ t with hP
        have hP' : 1 - l / 2 ≤ P := by linarith [(abs_lt.1 hg2).2]
        have hl2 : l ≤ c₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hl3 : l ≤ 1 := min_le_right _ _
        have hb : |P * (t - k)| ≤ c + l / 2 := by
          rw [show P * (t - k) = p.1 - (1 - P) by rw [e1]; ring]
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (sub_nonneg.2 P1)]
          linarith
        rw [abs_mul, abs_of_nonneg P0] at hb
        have hx : |t - k| ≤ c₀ := by nlinarith [abs_nonneg (t - k)]
        have h1 := periodicPlateau_eq_one hc₀ hc₀' hx
        refine ⟨k, ?_⟩
        rw [show t - k = p.1 by rw [e1, hP, h1]; ring]
        exact hp1'
      · exfalso
        rw [show detourFamily ψ₀ c₀ r f 1 t = f t from if_neg hk] at hp
        have hmem : ((p.1, thinStrip l p.2) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ρ := by
          rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
          exact ⟨by simpa using hp1'.trans_lt (by linarith),
            by simpa using hg2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
        exact hball hmem ⟨t, hp.symm⟩

end Canon.Skein

end
