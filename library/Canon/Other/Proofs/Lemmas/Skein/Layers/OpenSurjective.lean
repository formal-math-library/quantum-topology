import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Generation
import Canon.Other.Proofs.Lemmas.Skein.Layers.DropCurve
import Canon.Other.Proofs.Lemmas.Skein.Layers.PushCurve
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# When the skein algebra comes from an open part of the surface

Let `p` be a point of an open part `U` of a connected surface. If every path off `p` with ends
in `U` can be deformed, off `p` and with fixed ends, into a path in `U`, then the skein algebra of
`U` maps onto that of the surface: a simple closed curve is pushed through `p`, becomes a knot
with one drop there, and this knot only depends on the homotopy class of the rest off `p`.

## Main results

* `Canon.SkeinAlgebra.mapOpens_surjective_of_homotopic`: the criterion.
-/

noncomputable section

open Set Function Filter Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon

open Skein Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- Round every interior point of an open set there is a plane chart in it defined on the whole
plane, positive for one of the two orientations. -/
theorem ManifoldOrientation.exists_planeChart_univ (o : ManifoldOrientation I F)
    (hE : finrank ℝ E = 2) {U : Set F} {p : F} (hU : U ∈ 𝓝 p) (hp : I.IsInteriorPoint p) :
    ∃ (o' : ManifoldOrientation I F) (φ : OpenPartialHomeomorph Plane F),
      IsPlaneChart o' φ ∧ φ.source = univ ∧ φ 0 = p ∧ range φ ⊆ U := by
  obtain ⟨W, φ₀, -, hpW, hWU, -, hφ₀, hφW, -, hWφ⟩ := exists_cell o hE p hU
  have hpT : p ∈ φ₀.target := hWφ ⟨hpW, hp⟩
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 φ₀.open_source _ (φ₀.map_target hpT)
  set u := OpenPartialHomeomorph.univBall (φ₀.symm p) r
  have hut : u.target = ball (φ₀.symm p) r := OpenPartialHomeomorph.univBall_target _ hr
  have hu : ∀ x, u x ∈ φ₀.source := fun x =>
    hball (hut ▸ u.map_source (by simp [u]))
  set φ := u.trans φ₀
  have hsrc : φ.source = univ := eq_univ_of_forall fun x => ⟨by simp [u], hu x⟩
  have hφs : ContMDiff (𝓡 2) I ∞ φ := fun x =>
    (hφ₀.smooth.contMDiffAt (φ₀.open_source.mem_nhds (hu x))).comp x
      (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffAt
  have htar : φ.target ⊆ φ₀.target := fun y hy => hy.1
  have hsymm : ContMDiffOn I (𝓡 2) ∞ φ.symm φ.target :=
    (OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contMDiffOn.comp
      (hφ₀.smooth_symm.mono htar) fun y hy => hut ▸ hy.2
  have hbij : ∀ x, Bijective (differential (𝓡 2) I φ x) := by
    intro x
    have hd : MDifferentiableAt (𝓡 2) I φ x := hφs.mdifferentiableAt (by simp)
    have hd' : MDifferentiableAt I (𝓡 2) φ.symm (φ x) :=
      (hsymm.contMDiffAt
          (φ.open_target.mem_nhds (φ.map_source (hsrc ▸ mem_univ x)))).mdifferentiableAt
        (by simp)
    have hid : (differential I (𝓡 2) φ.symm (φ x)).comp (differential (𝓡 2) I φ x) =
        ContinuousLinearMap.id ℝ Plane := by
      rw [← differential_comp hd' hd, differential,
        show φ.symm ∘ φ = id from funext fun q => φ.left_inv (hsrc ▸ mem_univ q)]
      exact mfderiv_id
    have hinj : Injective (differential (𝓡 2) I φ x) := fun a b h => by
      simpa using (congrArg (fun T : Plane →L[ℝ] Plane => T a) hid).symm.trans
        ((congrArg (differential I (𝓡 2) φ.symm (φ x)) h).trans
          (congrArg (fun T : Plane →L[ℝ] Plane => T b) hid))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential (𝓡 2) I φ x).toLinearMap) (by simp [hE])).1 hinj⟩
  obtain ⟨o', ho'⟩ : ∃ o' : ManifoldOrientation I F,
      PreservesOrientationAt (standardOrientation 2) o' φ 0 := by
    rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := o) (hbij 0) with h | h
    exacts [⟨o, h⟩, ⟨-o, h⟩]
  refine ⟨o', φ, ⟨by rw [hsrc]; exact convex_univ, hφs.contMDiffOn, hsymm,
    fun y hy => hφ₀.target_subset (htar hy), fun x _ =>
      ho'.of_isPreconnected isPreconnected_univ (fun y _ => (hφs y).of_le (by simp))
        (fun y _ => hbij y) (mem_univ 0) (mem_univ x)⟩, hsrc, ?_, ?_⟩
  · show φ₀ (u 0) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero, φ₀.right_inv hpT]
  · rintro _ ⟨x, rfl⟩
    exact hWU (hφW (φ₀.map_source (hu x)))

variable [I.Boundaryless]

/-- The distance of a real number to the integers. -/
private def intDist (x : ℝ) : ℝ := |x - round x|

private lemma continuous_intDist : Continuous intDist := by
  have : intDist = fun x : ℝ => ‖(x : UnitAddCircle)‖ := funext fun x => UnitAddCircle.norm_eq.symm
  rw [this]
  exact continuous_norm.comp (AddCircle.continuous_mk' 1)

private lemma intDist_fract (x : ℝ) : intDist (Int.fract x) = intDist x := by
  simp only [intDist, Int.fract, round_sub_intCast]
  push_cast
  ring_nf

private lemma intDist_le (x : ℝ) (k : ℤ) : intDist x ≤ |x - k| := round_le x k

private lemma le_intDist {σ t : ℝ} (h : t ∈ Icc σ (1 - σ)) : σ ≤ intDist t := by
  rcases le_or_gt (round t) 0 with hk | hk
  · have : (round t : ℝ) ≤ 0 := by exact_mod_cast hk
    exact le_trans (by linarith [h.1]) (le_abs_self _)
  · have : (1 : ℝ) ≤ round t := by exact_mod_cast hk
    exact le_trans (by linarith [h.2]) (neg_le_abs _)

variable [T2Space F]

omit [I.Boundaryless] in
/-- Inside a surface a drop path is homotopic, off its drop point, to one in an open set `U`, when
all paths off that point with ends in `U` are. -/
private lemma exists_isDropPath_mem
    {φ : OpenPartialHomeomorph Plane F} (hsrc : φ.source = univ)
    {U : Set F} (hUo : IsOpen U) (hφU : range φ ⊆ U)
    (hU : ∀ x y : ({φ 0}ᶜ : Set F), (x : F) ∈ U → (y : F) ∈ U → ∀ γ : Path x y,
      ∃ δ : Path x y, γ.Homotopic δ ∧ ∀ t, (δ t : F) ∈ U)
    {e : Plane} {s : ℝ} {P : ℝ → F} (h : IsDropPath I φ e s P) :
    ∃ (P' : ℝ → F) (G : ℝ × ℝ → F), IsDropPath I φ e (s / 4) P' ∧ (∀ t, P' t ∈ U) ∧
      ContinuousOn G (Icc 0 1 ×ˢ Icc (s / 4) (1 - s / 4)) ∧
      (∀ q ∈ Icc 0 1 ×ˢ Icc (s / 4) (1 - s / 4), G q ≠ φ 0) ∧
      (∀ t ∈ Icc (s / 4) (1 - s / 4), G (0, t) = P t) ∧
      (∀ t ∈ Icc (s / 4) (1 - s / 4), G (1, t) = P' t) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, G (r, s / 4) = P (s / 4)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, G (r, 1 - s / 4) = P (1 - s / 4) := by
  have hs := h.pos
  have hs' := h.lt_half
  have hemb : Topology.IsOpenEmbedding φ := φ.isOpenEmbedding hsrc
  have hP : Continuous P := h.smooth.continuous
  have hper : ∀ x : ℝ, ∀ k : ℤ, P (x - k) = P x := fun x k => by
    simpa using h.periodic.sub_int_mul_eq (x := x) k
  have hnear : ∀ x, intDist x < s → P x = φ ((x - round x) • e) := fun x hx => by
    rw [← hper x (round x)]
    exact h.drop _ (le_of_lt hx)
  have hne : ∀ x ∈ Icc s (1 - s), P x ∈ ({φ 0}ᶜ : Set F) := fun x hx he => h.bulk x hx
    ⟨0, by simpa using hs, (mem_singleton_iff.1 he).symm⟩
  have hmem : ∀ x, intDist x ≤ s → P x ∈ U := fun x hx => by
    rw [← hper x (round x), h.drop _ hx]
    exact hφU (mem_range_self _)
  -- the rest of the path and its deformation
  let γ₀ : Path (⟨P s, hne s ⟨le_rfl, by linarith⟩⟩ : ({φ 0}ᶜ : Set F))
      ⟨P (1 - s), hne _ ⟨by linarith, le_rfl⟩⟩ :=
    { toFun := fun t => ⟨P (s + t * (1 - 2 * s)), hne _
        ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩⟩
      continuous_toFun := (hP.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp; ring_nf) }
  obtain ⟨δ₀, ⟨K⟩, hδ₀⟩ := hU _ _
    (hmem s ((intDist_le s 0).trans (by simp [abs_of_pos hs])))
    (hmem (1 - s) ((intDist_le _ 1).trans (by simp [abs_of_pos hs]))) γ₀
  let K' : ℝ → ℝ → F := fun r u => K (projIcc 0 1 zero_le_one (2 * r),
    projIcc 0 1 zero_le_one ((u - s) / (1 - 2 * s)))
  have hK' : Continuous (uncurry K') := continuous_subtype_val.comp (K.continuous.comp
    ((continuous_projIcc.comp (by fun_prop)).prodMk (continuous_projIcc.comp (by fun_prop))))
  have hK'ne : ∀ r u, K' r u ≠ φ 0 := fun r u => (K _).2
  have hK's : ∀ r, K' r s = P s := fun r => by
    have h0 : projIcc (0 : ℝ) 1 zero_le_one ((s - s) / (1 - 2 * s)) = 0 := by simp
    simp only [K', h0, Path.Homotopy.source]
  have hK't : ∀ r, K' r (1 - s) = P (1 - s) := fun r => by
    have h1 : (1 - s - s) / (1 - 2 * s) = 1 := by rw [div_eq_one_iff_eq] <;> linarith
    simp only [K', h1, projIcc_right]
    exact congrArg Subtype.val (Path.Homotopy.target K _)
  -- the family of closed curves
  let f₀ : ℝ → ℝ → F := fun r u => if u ≤ 1 - s then radialPush φ s (K' r u) else P u
  let rep : ℝ → ℝ := fun t => s + Int.fract (t - s)
  have hrep : ∀ t, rep t ∈ Ico s (s + 1) := fun t =>
    ⟨by simp [rep], by simp [rep, Int.fract_lt_one]⟩
  have hrepk : ∀ t, P (rep t) = P t := fun t => by
    rw [show rep t = t - (⌊t - s⌋ : ℤ) by simp only [rep, Int.fract]; ring, hper]
  let f : ℝ × ℝ → F := fun q => f₀ q.1 (rep q.2)
  have hpush : ∀ x ∈ Icc s (1 - s), radialPush φ s (P x) = P x := fun x hx =>
    radialPush_eq_self hemb (h.bulk x hx) hs
  have hfc : Continuous f := by
    have hc : ContinuousOn (uncurry fun r v => f₀ r (s + v)) (univ ×ˢ Icc (0 : ℝ) 1) := by
      refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
      · have : s + q.2 = 1 - s := frontier_le_subset_eq (f := fun q : ℝ × ℝ => s + q.2)
          (g := fun _ => 1 - s) (by fun_prop) continuous_const hq.2
        rw [this, hK't, hpush _ ⟨by linarith, le_rfl⟩]
      · exact ((continuousOn_radialPush hemb hs).comp_continuous (hK'.comp
          (continuous_fst.prodMk (continuous_const.add continuous_snd)))
          fun q => hK'ne _ _).continuousOn
      · exact (hP.comp (continuous_const.add continuous_snd)).continuousOn
    refine (hc.comp_fract' fun r => ?_).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const) :
        Continuous fun q : ℝ × ℝ => (q.1, q.2 - s))
    simp only [f₀, add_zero]
    rw [if_pos (by linarith), if_neg (by linarith), hK's, hpush s ⟨le_rfl, by linarith⟩]
    exact (h.periodic s).symm
  have hfper : ∀ r, Periodic (fun t => f (r, t)) 1 := fun r t => by
    simp [f, rep, add_sub_right_comm]
  have hfnear : ∀ r t, intDist t < s → f (r, t) = P t := fun r t ht => by
    have hk := abs_lt.1 ht
    have he : ⌊t - s⌋ = round t - 1 := Int.floor_eq_iff.2
      ⟨by push_cast; linarith [hk.1], by push_cast; linarith [hk.2]⟩
    show f₀ r (rep t) = P t
    simp only [f₀]
    rw [if_neg, hrepk]
    simp only [rep, Int.fract, he]
    push_cast
    linarith [hk.1]
  have hfar : ∀ t, s ≤ intDist t → rep t ≤ 1 - s := fun t ht => by
    by_contra hlt
    rw [not_le] at hlt
    have hr : rep t = t - (⌊t - s⌋ : ℤ) := by simp only [rep, Int.fract]; ring
    have h1 := intDist_le t (⌊t - s⌋ + 1)
    have h2 := (hrep t).2
    rw [hr] at hlt h2
    push_cast at h1
    rcases abs_cases (t - (⌊t - s⌋ + 1 : ℝ)) with ⟨ha, -⟩ | ⟨ha, -⟩ <;> linarith
  have hflow : ∀ r ≤ 0, ∀ t, f (r, t) = P t := fun r hr t => by
    by_cases ht : intDist t < s
    · exact hfnear r t ht
    have hu := hfar t (not_lt.1 ht)
    show f₀ r (rep t) = P t
    simp only [f₀]
    rw [if_pos hu]
    have h0 : projIcc (0 : ℝ) 1 zero_le_one (2 * r) = 0 :=
      projIcc_of_le_left _ (by linarith)
    have hu' : (rep t - s) / (1 - 2 * s) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [(hrep t).1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩
    have e0 : ∀ t, K (0, t) = γ₀ t := fun t => K.apply_zero t
    simp only [K', h0, projIcc_of_mem _ hu', e0]
    show radialPush φ s (P (s + (rep t - s) / (1 - 2 * s) * (1 - 2 * s))) = P t
    rw [show s + (rep t - s) / (1 - 2 * s) * (1 - 2 * s) = rep t by
      rw [div_mul_cancel₀ _ (by linarith)]; ring, hpush _ ⟨(hrep t).1, hu⟩, hrepk]
  -- the closed set where the family is kept, and the open condition
  let Z : Set (ℝ × ℝ) := {q | q.1 ≤ -(1 / 4) ∨ intDist q.2 ≤ 7 * s / 8}
  let V : Set (ℝ × ℝ) := {q | q.1 < 0 ∨ intDist q.2 < s}
  let O : Set ((ℝ × ℝ) × F) := {y | y.1.1 < 3 / 4 ∨ y.2 ∈ U} ∩
    {y | intDist y.1.2 < 3 * s / 4 ∨ y.2 ∉ φ '' closedBall 0 (s / 2)}
  have hd := continuous_intDist
  have hO : IsOpen O :=
    ((isOpen_lt (f := fun y : (ℝ × ℝ) × F => y.1.1) (continuous_fst.comp continuous_fst)
        continuous_const).union (hUo.preimage continuous_snd)).inter
      ((isOpen_lt (f := fun y : (ℝ × ℝ) × F => intDist y.1.2)
        (hd.comp (continuous_snd.comp continuous_fst)) continuous_const).union
        (((isCompact_closedBall 0 (s / 2)).image hemb.continuous).isClosed.isOpen_compl.preimage
          continuous_snd))
  have hfO : ∀ q, (q, f q) ∈ O := by
    rintro ⟨r, t⟩
    by_cases ht : intDist t < s
    · refine ⟨Or.inr (by rw [hfnear r t ht]; exact hmem t ht.le), ?_⟩
      by_cases ht' : intDist t < 3 * s / 4
      · exact Or.inl ht'
      refine Or.inr fun hx => ht' ?_
      rw [hfnear r t ht, hnear t ht] at hx
      rw [hemb.injective.mem_set_image, mem_closedBall, dist_zero_right, norm_smul, h.norm_eq,
        mul_one, Real.norm_eq_abs] at hx
      linarith [show intDist t ≤ s / 2 from hx]
    have hu := hfar t (not_lt.1 ht)
    have hf : f (r, t) = radialPush φ s (K' r (rep t)) := if_pos hu
    refine ⟨?_, Or.inr fun hx => ?_⟩
    · by_cases hr : r < 3 / 4
      · exact Or.inl hr
      refine Or.inr ?_
      show f (r, t) ∈ U
      rw [hf]
      have hmemU : K' r (rep t) ∈ U := by
        have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * r) = 1 :=
          projIcc_of_right_le _ (by linarith)
        have e1 : ∀ t, K (1, t) = δ₀ t := fun t => K.apply_one t
        simp only [K', h1, e1]
        exact hδ₀ _
      by_cases hx : K' r (rep t) ∈ range φ
      · obtain ⟨v, hv⟩ := hx
        rw [← hv, radialPush_apply hemb]
        exact hφU (mem_range_self _)
      · rw [radialPush_eq_self hemb (fun h' => hx (image_subset_range _ _ h')) hs]
        exact hmemU
    · exact radialPush_notMem hemb hs (hK'ne r (rep t))
        (hf ▸ image_mono (closedBall_subset_ball (by linarith)) hx)
  have hsm : ∀ q ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f q := by
    intro q hq
    refine ((h.smooth.comp contDiff_snd.contMDiff) q).congr_of_eventuallyEq ?_
    have hVo : IsOpen V :=
      (isOpen_lt continuous_fst continuous_const).union
        (isOpen_lt (hd.comp continuous_snd) continuous_const)
    filter_upwards [hVo.mem_nhds hq] with z hz
    rcases hz with hz | hz
    · exact hflow z.1 hz.le z.2
    · exact hfnear z.1 z.2 hz
  obtain ⟨g, hgc, hgper, hgZ, hgO, -, hgI⟩ := exists_smoothed_family_rel (I := I) ⟨f, hfc⟩ hfper
    (Z := Z) (V := V)
    ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le (hd.comp continuous_snd) continuous_const))
    ((isOpen_lt continuous_fst continuous_const).union
      (isOpen_lt (hd.comp continuous_snd) continuous_const))
    (fun q hq => hq.imp (fun h1 => lt_of_le_of_lt h1 (by norm_num))
      fun h1 => lt_of_le_of_lt h1 (by linarith))
    (fun q => by simp only [Z, mem_ofPred_eq, intDist_fract]) hsm hO hfO (-1) 1
  have hgO' : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ t, ((r, t), g (r, t)) ∈ O := fun r hr t => by
    have h1 := hgO (r, Int.fract t) ⟨hr, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have h2 : g (r, Int.fract t) = g (r, t) := by
      have h3 := (hgper r).sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at h3
      exact h3
    rw [h2] at h1
    exact ⟨h1.1, by simpa [intDist_fract] using h1.2⟩
  have hZnear : ∀ r t, intDist t ≤ 7 * s / 8 → g (r, t) = P t := fun r t ht =>
    (hgZ _ (Or.inr ht)).trans (hfnear r t (by linarith))
  have hball : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ t, s / 4 ≤ intDist t →
      g (r, t) ∉ φ '' ball 0 (s / 4) := fun r hr t ht hx => by
    by_cases ht' : intDist t ≤ 7 * s / 8
    · rw [hZnear r t ht', hnear t (by linarith), hemb.injective.mem_set_image, mem_ball,
        dist_zero_right, norm_smul, h.norm_eq, mul_one, Real.norm_eq_abs] at hx
      linarith [show intDist t < s / 4 from hx]
    · rcases (hgO' r hr t).2 with h1 | h1
      · exact ht' (by linarith [show intDist t < 3 * s / 4 from h1])
      · exact h1 (image_mono (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by linarith))) hx)
  have hedge : ∀ t, |t| ≤ s / 4 → intDist t ≤ 7 * s / 8 := fun t ht =>
    (intDist_le t 0).trans (by simpa using ht.trans (by linarith))
  refine ⟨fun t => g (1, t), fun q => g (5 / 4 * q.1 - 1 / 4, q.2),
    { smooth := fun t => (hgI (1, t) ⟨by norm_num, le_rfl⟩).comp t
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
      periodic := hgper 1
      pos := by positivity
      lt_half := by linarith
      norm_eq := h.norm_eq
      drop := fun t ht => (hZnear 1 t (hedge t ht)).trans (h.drop t (ht.trans (by linarith)))
      bulk := fun t ht => hball 1 ⟨by norm_num, le_rfl⟩ t (le_intDist ht)
      regular := fun t ht => ?_ },
    fun t => ((hgO' 1 ⟨by norm_num, le_rfl⟩ t).1).resolve_left (by norm_num),
    (hgc.comp (by fun_prop)).continuousOn, fun q hq he => ?_, fun t _ => ?_, fun t _ => ?_,
    fun r _ => hZnear _ _ (hedge _ (by rw [abs_of_pos (by positivity)])), fun r _ => ?_⟩
  · have hev : (fun u => g (1, u)) =ᶠ[𝓝 t] P := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |t| < s / 4 from ht)] with u hu
      exact hZnear 1 u (hedge u (le_of_lt hu))
    show mfderiv 𝓘(ℝ) I (fun u => g (1, u)) t (1 : ℝ) ≠ 0
    rw [hev.mfderiv_eq]
    exact h.regular t (lt_of_lt_of_le ht (by linarith))
  · exact hball _ ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ q.2 (le_intDist hq.2)
      ⟨0, by simpa using hs, he.symm⟩
  · show g (5 / 4 * 0 - 1 / 4, t) = P t
    exact (hgZ _ (Or.inl (by norm_num))).trans (hflow _ (by norm_num) t)
  · norm_num
  · refine hZnear _ _ ((intDist_le _ 1).trans ?_)
    push_cast
    rw [abs_le]
    constructor <;> linarith

namespace SkeinAlgebra

/-- If every path off a point `p` of the open set `U` with ends in `U` is homotopic, off `p` and
relative to its ends, to a path in `U`, then every element of the skein algebra of the connected
surface comes from `U`. -/
theorem mapOpens_surjective_of_homotopic [PreconnectedSpace F] (hE : finrank ℝ E = 2)
    (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ) {U : Opens F} {p : F}
    (hp : p ∈ U)
    (hU : ∀ x y : ({p}ᶜ : Set F), (x : F) ∈ U → (y : F) ∈ U → ∀ γ : Path x y,
      ∃ δ : Path x y, γ.Homotopic δ ∧ ∀ t, (δ t : F) ∈ U) :
    Surjective (mapOpens o R A U) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_simpleClosedCurve_eq_top o R A hE]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨γ', hiso, hγ'⟩ := γ.exists_isIsotopic_apply_eq hE p
  obtain ⟨o', φ, hφ, hsrc, hφ0, hφU⟩ :=
    o.exists_planeChart_univ hE (U.isOpen.mem_nhds hp)
      (BoundarylessManifold.isInteriorPoint (I := I) (x := p))
  obtain ⟨δ, hδ, s, hs⟩ := exists_isIsotopic_isDropPath hφ hsrc (e := EuclideanSpace.single 0 1)
    (by simp) γ' (by rw [hφ0]; exact hγ')
  subst hφ0
  show mk o R A γ.flatLift ∈ _
  rw [mk_eq_of_isIsotopic o R A hiso.flatLift, mk_eq_of_isIsotopic o R A hδ.flatLift]
  have hemb : Topology.IsOpenEmbedding φ := φ.isOpenEmbedding hsrc
  obtain ⟨P', G, hP', hP'U, hG, hG', hG0, hG1, hGa, hGb⟩ :=
    exists_isDropPath_mem hsrc U.isOpen hφU hU hs
  have hsσ := hs.mono hemb.injective hP'.pos (by linarith [hs.pos])
  obtain ⟨K, hK, hLK⟩ := hsσ.exists_isDropKnot_isFramingMultiple (o := o) (R := R) (A := A) hE
    hemb.injective (L := δ.flatLift) rfl (fun _ _ => rfl) δ.immersion fun _ t ht u hu he htu => by
      obtain ⟨n, hn⟩ := δ.injective_mod t u he
      have h0 : (0 : ℝ) < n := by linarith
      have h1 : (n : ℝ) < 1 := by linarith [ht.1, hu.2, hP'.pos]
      norm_cast at h0 h1
      omega
  obtain ⟨K', hK'⟩ := hP'.exists_isDropKnot hE hemb.injective
  obtain ⟨k, hk⟩ := hLK.trans
    (hsσ.mk_isFramingMultiple hE hemb hP' hK hK' G hG hG' hG0 hG1 hGa hGb)
  rw [hk]
  refine Subalgebra.smul_mem _ (mk_mem_range_map R A U K' fun x hx => ?_) _
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
  show (K'.curve i t).1 ∈ (U : Set F)
  rw [hK'.2 i t]
  exact hP'U t

end SkeinAlgebra

end Canon
