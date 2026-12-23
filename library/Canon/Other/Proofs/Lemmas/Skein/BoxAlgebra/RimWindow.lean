import Canon.Other.Proofs.Lemmas.Analysis.CrossingGraph
import Canon.Other.Proofs.Lemmas.Analysis.Finger
import Canon.Other.Proofs.Lemmas.Analysis.KnotInterpolation
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.FlatMatching
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.RimBlocks

/-!
# A window along the rim of a disc

The plane without one ray is charted by the distance from the origin and the place of the
direction on the edge of a half plane. In these coordinates a flat link that crosses the unit
circle transversally is, near it, finitely many graphs over the distance. So for the first
points of the rim in the order of the edge there is a smaller window just inside the circle in
which their strands are straight and which meets no other strand.

## Main definitions

* `Canon.polarPlace`: the point at a distance in the direction of a place.

## Main results

* `Canon.Skein.BoxAlgebra.IsFlatOver.exists_rimGraphs`
* `Canon.Skein.BoxAlgebra.IsFlatOver.exists_rimWindow`
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

/-- The point at distance `q.2` from the origin in the direction of the place `q.1`: the inverse
of `z ↦ z.1 / (‖z‖ + z.2)` on the circle of that radius. -/
def polarPlace (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2 * (2 * q.1 / (1 + q.1 ^ 2)), q.2 * ((1 - q.1 ^ 2) / (1 + q.1 ^ 2)))

/-- The place and the distance of a point. -/
def placeCoord (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / (√(z.1 ^ 2 + z.2 ^ 2) + z.2), √(z.1 ^ 2 + z.2 ^ 2))

lemma contDiff_polarPlace : ContDiff ℝ ∞ polarPlace := by
  have h : ∀ q : ℝ × ℝ, 1 + q.1 ^ 2 ≠ 0 := fun q => by positivity
  exact (contDiff_snd.mul ((contDiff_const.mul contDiff_fst).div (by fun_prop) h)).prodMk
    (contDiff_snd.mul ((contDiff_const.sub (contDiff_fst.pow 2)).div (by fun_prop) h))

lemma sq_polarPlace (q : ℝ × ℝ) : (polarPlace q).1 ^ 2 + (polarPlace q).2 ^ 2 = q.2 ^ 2 := by
  have h : 1 + q.1 ^ 2 ≠ 0 := by positivity
  simp only [polarPlace]
  field_simp
  ring

lemma placeCoord_polarPlace {q : ℝ × ℝ} (hq : 0 < q.2) : placeCoord (polarPlace q) = q := by
  have h : 1 + q.1 ^ 2 ≠ 0 := by positivity
  rw [placeCoord, sq_polarPlace, Real.sqrt_sq hq.le]
  refine Prod.ext ?_ rfl
  simp only [polarPlace]
  have := hq.ne'
  field_simp
  ring

/-- A point off the ray below the origin is the point of its place at its distance. -/
lemma polarPlace_placeCoord {z : ℝ × ℝ} (h : √(z.1 ^ 2 + z.2 ^ 2) + z.2 ≠ 0) :
    polarPlace (placeCoord z) = z := by
  have hs : √(z.1 ^ 2 + z.2 ^ 2) ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
  simp only [polarPlace, placeCoord]
  set r := √(z.1 ^ 2 + z.2 ^ 2)
  have h1 : 1 + (z.1 / (r + z.2)) ^ 2 = 2 * r / (r + z.2) := by
    field_simp; linear_combination -hs
  have hr : r ≠ 0 := fun e => h (by
    rw [e] at hs ⊢; nlinarith [sq_nonneg z.1, sq_nonneg z.2])
  rw [h1]
  refine Prod.ext ?_ ?_
  · field_simp
  · field_simp; linear_combination hs

lemma contDiffAt_placeCoord {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 ≠ 0)
    (h : √(z.1 ^ 2 + z.2 ^ 2) + z.2 ≠ 0) : ContDiffAt ℝ ∞ placeCoord z := by
  have hr : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => √(w.1 ^ 2 + w.2 ^ 2)) z :=
    (ContDiffAt.sqrt ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)) hz)
  exact (contDiffAt_fst.div (hr.add contDiffAt_snd) h).prodMk hr

/-- The coordinates of place and distance are regular. -/
lemma injective_fderiv_polarPlace {q : ℝ × ℝ} (hq : 0 < q.2) :
    Injective (fderiv ℝ polarPlace q) := by
  have hz : (polarPlace q).1 ^ 2 + (polarPlace q).2 ^ 2 ≠ 0 := by rw [sq_polarPlace]; positivity
  have h : √((polarPlace q).1 ^ 2 + (polarPlace q).2 ^ 2) + (polarPlace q).2 ≠ 0 := by
    have h' : 1 + q.1 ^ 2 ≠ 0 := by positivity
    rw [sq_polarPlace, Real.sqrt_sq hq.le]
    simp only [polarPlace]
    rw [show q.2 + q.2 * ((1 - q.1 ^ 2) / (1 + q.1 ^ 2)) = 2 * q.2 / (1 + q.1 ^ 2) by
      field_simp; ring]
    positivity
  have hd := ((contDiffAt_placeCoord hz h).differentiableAt (by simp)).hasFDerivAt.comp q
    ((contDiff_polarPlace.differentiable (by simp)) q).hasFDerivAt
  have he : placeCoord ∘ polarPlace =ᶠ[𝓝 q] id := by
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hq)] with w hw
    exact placeCoord_polarPlace hw
  have hid := hd.unique ((hasFDerivAt_id q).congr_of_eventuallyEq he)
  intro v w e
  have := congrArg (fderiv ℝ placeCoord (polarPlace q)) e
  have hv := DFunLike.congr_fun hid v
  have hw := DFunLike.congr_fun hid w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  rwa [hv, hw] at this

/-- The coordinates of place and distance are positively oriented. -/
lemma det_fderiv_polarPlace_pos {q : ℝ × ℝ} (hq : 0 < q.2) :
    0 < (fderiv ℝ polarPlace q (1, 0)).1 * (fderiv ℝ polarPlace q (0, 1)).2 -
      (fderiv ℝ polarPlace q (1, 0)).2 * (fderiv ℝ polarPlace q (0, 1)).1 := by
  have hd := (contDiff_polarPlace.differentiable (by simp) q).hasFDerivAt
  have hne : 1 + q.1 ^ 2 ≠ 0 := by positivity
  have h2 := (hasDerivAt_id q.1).pow 2
  have hsq : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * q.1) q.1 := by
    simpa using h2.const_add 1
  have hu : HasDerivAt (fun u : ℝ => polarPlace (u, q.2))
      (q.2 * (2 * (1 - q.1 ^ 2) / (1 + q.1 ^ 2) ^ 2), q.2 * (-4 * q.1 / (1 + q.1 ^ 2) ^ 2)) q.1 :=
    (((((hasDerivAt_id q.1).const_mul 2).div hsq hne).congr_deriv
      (by simp only [id]; ring)).const_mul q.2).prodMk
    ((((show HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * q.1)) q.1 by
      simpa using h2.const_sub 1).div hsq hne).congr_deriv (by ring)).const_mul q.2)
  have hr1 : HasDerivAt (fun r : ℝ => r * (2 * q.1 / (1 + q.1 ^ 2)))
      (2 * q.1 / (1 + q.1 ^ 2)) q.2 := by
    simpa using (hasDerivAt_id q.2).mul_const (2 * q.1 / (1 + q.1 ^ 2))
  have hr2 : HasDerivAt (fun r : ℝ => r * ((1 - q.1 ^ 2) / (1 + q.1 ^ 2)))
      ((1 - q.1 ^ 2) / (1 + q.1 ^ 2)) q.2 := by
    simpa using (hasDerivAt_id q.2).mul_const ((1 - q.1 ^ 2) / (1 + q.1 ^ 2))
  have hr : HasDerivAt (fun r : ℝ => polarPlace (q.1, r)) _ q.2 := hr1.prodMk hr2
  have e₁ : HasDerivAt (fun u : ℝ => polarPlace (u, q.2)) (fderiv ℝ polarPlace q (1, 0)) q.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, q.2)) q.1 hd
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const _ q.2))
  have e₂ : HasDerivAt (fun r : ℝ => polarPlace (q.1, r)) (fderiv ℝ polarPlace q (0, 1)) q.2 :=
    HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (q.1, r)) q.2 hd
      ((hasDerivAt_const _ q.1).prodMk (hasDerivAt_id q.2))
  rw [← hu.unique e₁, ← hr.unique e₂]
  rw [show q.2 * (2 * (1 - q.1 ^ 2) / (1 + q.1 ^ 2) ^ 2) * ((1 - q.1 ^ 2) / (1 + q.1 ^ 2)) -
      q.2 * (-4 * q.1 / (1 + q.1 ^ 2) ^ 2) * (2 * q.1 / (1 + q.1 ^ 2)) =
        2 * q.2 / (1 + q.1 ^ 2) by field_simp; ring]
  positivity

namespace Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}
  {W : FibreWindow I o p} {L : FramedLink J M} {S : Set (ℝ × ℝ)}

/-- The point of space over the point of the window at distance one in the direction of a
place. -/
def rimPt (W : FibreWindow I o p) (u : ℝ) : M := W.space (flatPt (polarPlace (u, 1)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
lemma IsFlatOver.space_flatPt_mem_iff (h : IsFlatOver W L S) {z : ℝ × ℝ} :
    W.space (flatPt z) ∈ L.image ↔ z ∈ S := by
  constructor
  · intro hz
    obtain ⟨w, hw, e⟩ := h.image_over_eq.subset ⟨hz, _, (W.proj_space _).symm⟩
    have := congrArg Canon.planeProj (W.isPositiveEmbedding.1.injective e)
    rw [planeProj_flatPt, planeProj_flatPt] at this
    exact this ▸ hw
  · exact fun hz => (h.image_over_eq.symm.subset ⟨z, hz, rfl⟩).1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
@[simp] lemma rimPlace_rimPt (u : ℝ) : W.rimPlace (rimPt W u) = u := by
  have h := placeCoord_polarPlace (q := (u, 1)) one_pos
  have hs := sq_polarPlace (u, 1)
  rw [placeCoord, hs, show √((1 : ℝ) ^ 2) = 1 by simp] at h
  rw [rimPt, FibreWindow.rimPlace, W.proj_space,
    leftInverse_invFun W.isSurfaceWindow.2.1 (Canon.planeProj _), planeProj_flatPt]
  exact congrArg Prod.fst h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The rim of a flat link that misses the pole consists of the points at the places in the
set. -/
lemma IsFlatOver.mem_rim_iff (h : IsFlatOver W L S)
    (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1)) {y : M} :
    y ∈ W.rim L ↔ ∃ u, polarPlace (u, 1) ∈ S ∧ rimPt W u = y := by
  constructor
  · rintro ⟨hy, q, hq, rfl⟩
    obtain ⟨z, hz, e⟩ := h.image_over_eq.subset ⟨hy, _, (W.proj_space _).symm⟩
    obtain rfl := W.isPositiveEmbedding.1.injective e
    have hz1 : z.1 ^ 2 + z.2 ^ 2 = 1 := hq
    have hne : √(z.1 ^ 2 + z.2 ^ 2) + z.2 ≠ 0 := fun e' => by
      refine hpole (W.space (flatPt z)) ⟨hy, _, hq, rfl⟩ ?_
      rw [W.proj_space, leftInverse_invFun W.isSurfaceWindow.2.1 (Canon.planeProj _),
        planeProj_flatPt]
      rw [hz1, Real.sqrt_one] at e'
      exact Prod.ext (show z.1 = 0 by nlinarith) (show z.2 = -1 by linarith)
    have hp := polarPlace_placeCoord hne
    rw [placeCoord, hz1, Real.sqrt_one] at hp
    exact ⟨_, hp.symm ▸ hz, congrArg (fun w => W.space (flatPt w)) hp⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨h.space_flatPt_mem_iff.2 hu, _, ?_, rfl⟩
    show (polarPlace (u, 1)).1 ^ 2 + (polarPlace (u, 1)).2 ^ 2 = 1
    rw [sq_polarPlace]; norm_num

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- At a point of the rim the link is a graph over the distance. -/
private lemma exists_branch (h : IsFlatOver W L S)
    (ht : W.IsTransverseToRim L) (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1))
    {i : Fin L.numComponents} {τ : ℝ} (hτ : L.curve i τ ∈ W.rim L) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ rimPt W (f 1) = L.curve i τ ∧
      (∀ᶠ t in 𝓝 τ, ∃ ρ > 0, L.curve i t = W.space (flatPt (polarPlace (f ρ, ρ)))) ∧
      ∀ᶠ ρ in 𝓝 1, polarPlace (f ρ, ρ) ∈ S := by
  obtain ⟨u₀, hu₀, hy₀⟩ := (h.mem_rim_iff hpole).1 hτ
  set g := W.coord L i
  have hr₀ : p (L.curve i τ) ∈ range W.base :=
    W.proj_mem_range_of_mem_tube (W.rim_subset L hτ).2
  -- a neighbourhood where the coordinates are regular
  have hflat : ∀ {t}, p (L.curve i t) ∈ range W.base →
      g t = flatPt (Canon.planeProj (g t)) ∧ Canon.planeProj (g t) ∈ S := fun {t} hr => by
    obtain ⟨w, hw, e⟩ := h.image_over_eq.subset ⟨L.proj_band_mem_image i t, hr⟩
    have e' : g t = flatPt w :=
      W.isPositiveEmbedding.1.injective ((W.space_coord L hr).trans e.symm)
    rw [e', planeProj_flatPt]
    exact ⟨rfl, hw⟩
  have hgτ : Canon.planeProj (g τ) = polarPlace (u₀, 1) := by
    rw [show g τ = flatPt (polarPlace (u₀, 1)) from
      W.isPositiveEmbedding.1.injective ((W.space_coord L hr₀).trans hy₀.symm), planeProj_flatPt]
  have hregular : ∀ᶠ t in 𝓝 τ, p (L.curve i t) ∈ range W.base ∧
      (Canon.planeProj (g t)).1 ^ 2 + (Canon.planeProj (g t)).2 ^ 2 ≠ 0 ∧
      √((Canon.planeProj (g t)).1 ^ 2 + (Canon.planeProj (g t)).2 ^ 2) +
        (Canon.planeProj (g t)).2 ≠ 0 := by
    have hc : ContinuousAt (fun t => Canon.planeProj (g t)) τ :=
      (contDiff_planeProj.continuous.continuousAt).comp (W.contDiffAt_coord L hr₀).continuousAt
    have h1 : Continuous fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2 := by fun_prop
    have h2 : Continuous fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2) + z.2 := by fun_prop
    refine (((L.continuous_curve i).continuousAt.eventually_mem
      (W.isPositiveEmbedding.1.isOpen_range.mem_nhds
        ⟨_, W.space_coord L hr₀⟩)).mono fun t ht' => W.range_space.subset ht').and
            (((h1.continuousAt.comp hc).eventually_ne ?_).and
        ((h2.continuousAt.comp hc).eventually_ne ?_))
    · simp only [comp_apply]
      rw [hgτ, sq_polarPlace]; norm_num
    · simp only [comp_apply]
      rw [hgτ, sq_polarPlace]
      simp only [polarPlace, one_mul]
      rw [show √((1 : ℝ) ^ 2) + (1 - u₀ ^ 2) / (1 + u₀ ^ 2) = 2 / (1 + u₀ ^ 2) by
        rw [show √((1 : ℝ) ^ 2) = 1 by simp]; field_simp; ring]
      positivity
  obtain ⟨η, hη, hηV⟩ := Metric.eventually_nhds_iff.1 hregular
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ :=
    exists_evenWeight (show 0 < η / 3 by positivity) (show η / 3 < η / 2 by linarith)
  set κ : ℝ → ℝ := fun t => τ + (t - τ) * χ (t - τ) with hκdef
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.add
    ((contDiff_id.sub contDiff_const).mul (hχ.comp (contDiff_id.sub contDiff_const)))
  have hκm : ∀ t, dist (κ t) τ < η := fun t => by
    rw [Real.dist_eq, hκdef, add_sub_cancel_left]
    rcases le_or_gt (η / 2) |t - τ| with h | h
    · rw [hχ0 _ h, mul_zero, abs_zero]; exact hη
    · rw [abs_mul, abs_of_nonneg (hχ01 _).1]
      exact ((mul_le_of_le_one_right (abs_nonneg _) (hχ01 _).2).trans_lt h).trans (half_lt_self hη)
  set k : ℝ → ℝ × ℝ := fun t => placeCoord (Canon.planeProj (g (κ t))) - ((0 : ℝ), (1 : ℝ))
  have hk : ContDiff ℝ ∞ k := contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨hr, h1, h2⟩ := hηV (hκm t)
    exact ((contDiffAt_placeCoord h1 h2).comp t ((contDiff_planeProj.contDiffAt).comp t
      ((W.contDiffAt_coord L hr).comp t hκ.contDiffAt))).sub contDiffAt_const
  have hκid : ∀ᶠ t in 𝓝 τ, κ t = t := by
    filter_upwards [Metric.ball_mem_nhds τ (show 0 < η / 3 by positivity)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    simp [hκdef, hχ1 _ ht.le]
  have hkτ : k τ = (u₀, 0) := by
    have hκτ : κ τ = τ := hκid.self_of_nhds
    simp only [k, hκτ, hgτ, placeCoord_polarPlace (q := (u₀, 1)) one_pos]
    simp
  -- the distance has nonzero derivative
  have hne : (deriv k τ).2 ≠ 0 := fun h0 => by
    refine ht i τ hτ ?_
    have hd2 : HasDerivAt (fun t => (k t).2) (deriv k τ).2 τ :=
      (hasFDerivAt_snd (p := k τ)).comp_hasDerivAt τ ((hk.differentiable (by simp)) τ).hasDerivAt
    have he : (fun t => axisDistSq (g t)) =ᶠ[𝓝 τ] fun t => ((k t).2 + 1) ^ 2 := by
      filter_upwards [hκid] with t ht'
      simp only [k, ht', Prod.snd_sub, sub_add_cancel, placeCoord]
      rw [Real.sq_sqrt (by positivity)]
      rfl
    rw [he.deriv_eq, (show HasDerivAt (fun t => ((k t).2 + 1) ^ 2) _ τ from
      (hd2.add_const 1).pow 2).deriv, h0, mul_zero]
  obtain ⟨e, U, hU, hU0, he, he0, hke, hek⟩ :=
    exists_graph_of_transverse hk (congrArg Prod.snd hkτ) hne
  rw [hkτ] at he0
  obtain ⟨w, hw, hwU⟩ := Metric.isOpen_iff.1 hU 0 hU0
  obtain ⟨χ', hχ', hχ'01, hχ'1, hχ'0⟩ :=
    exists_evenWeight (show 0 < w / 3 by positivity) (show w / 3 < w / 2 by linarith)
  set f : ℝ → ℝ := fun ρ => e ((ρ - 1) * χ' (ρ - 1))
  have hf : ContDiff ℝ ∞ f := contDiffOn_univ.1 (he.comp (((contDiff_id.sub contDiff_const).mul
    (hχ'.comp (contDiff_id.sub contDiff_const))).contDiffOn) fun ρ _ => hwU (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      rcases le_or_gt (w / 2) |ρ - 1| with h' | h'
      · show |(ρ - 1) * χ' (ρ - 1)| < w
        rw [hχ'0 _ h', mul_zero, abs_zero]; exact hw
      · show |(ρ - 1) * χ' (ρ - 1)| < w
        rw [abs_mul, abs_of_nonneg (hχ'01 _).1]
        exact ((mul_le_of_le_one_right (abs_nonneg _) (hχ'01 _).2).trans_lt h').trans
          (half_lt_self hw)))
  have hfe : ∀ d, |d| ≤ w / 3 → f (d + 1) = e d := fun d hd => by
    simp [f, hχ'1 d hd]
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [show f 1 = u₀ by simpa [f] using he0]
    exact hy₀
  · have hsmall : ∀ᶠ t in 𝓝 τ, |(k t).2| ≤ w / 3 ∧ -1 < (k t).2 := by
      have hc : ContinuousAt (fun t => (k t).2) τ := hk.continuous.snd.continuousAt
      refine ((continuous_abs.continuousAt.comp hc).eventually (ge_mem_nhds ?_)).and
        (hc.eventually (lt_mem_nhds ?_))
      · show |(k τ).2| < w / 3
        rw [hkτ]; simp; positivity
      · show -1 < (k τ).2
        rw [hkτ]; norm_num
    filter_upwards [hκid, hke, hsmall, hregular] with t hκt hket hsm hreg'
    obtain ⟨hd, hd'⟩ := hsm
    obtain ⟨hr, -, h2⟩ := hreg'
    refine ⟨(k t).2 + 1, by linarith, ?_⟩
    rw [← W.space_coord L hr]
    show W.space (g t) = _
    rw [hfe _ hd, ← hket, show ((k t).1, (k t).2 + 1) = placeCoord (Canon.planeProj (g t)) from
      Prod.ext (by simp [k, hκt]) (by simp [k, hκt]), polarPlace_placeCoord h2, ← (hflat hr).1]
  · have hev : ∀ᶠ d in 𝓝 (0 : ℝ), polarPlace (f (d + 1), d + 1) ∈ S := by
      filter_upwards [hek _ (Filter.inter_mem hκid hregular),
        Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < w / 3 by positivity)] with d ⟨t, ht', hkt⟩ hd
      obtain ⟨hκt, hr, -, h2⟩ := ht'
      have hd' : |d| ≤ w / 3 := by simpa using hd
      rw [hfe d hd', show (e d, d + 1) = placeCoord (Canon.planeProj (g t)) by
        have e1 := congrArg Prod.fst hkt
        have e2 := congrArg Prod.snd hkt
        simp only [k, show κ t = t from hκt, Prod.fst_sub, Prod.snd_sub, sub_zero] at e1 e2
        exact Prod.ext e1.symm (by linarith), polarPlace_placeCoord h2]
      exact (hflat hr).2
    have ht1 : Tendsto (fun ρ : ℝ => ρ - 1) (𝓝 1) (𝓝 0) := by
      simpa using (continuous_sub_right (1 : ℝ)).tendsto (1 : ℝ)
    exact (ht1.eventually hev).mono fun ρ hρ => by simpa using hρ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- **Graphs at the rim.** Near the unit circle a flat link that meets it transversally away from
the pole is finitely many graphs of places over the distance. -/
theorem IsFlatOver.exists_rimGraphs (hp : Continuous p) (h : IsFlatOver W L S)
    (ht : W.IsTransverseToRim L) (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1)) :
    ∃ (n : ℕ) (f : Fin n → ℝ → ℝ), (∀ k, ContDiff ℝ ∞ (f k)) ∧ StrictMono (fun k => f k 1) ∧
      W.rim L = range (fun k => rimPt W (f k 1)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ u ρ, |ρ - 1| < ε →
        (polarPlace (u, ρ) ∈ S ↔ ∃ k, u = f k ρ) := by
  classical
  have hfin : (W.rimPlace '' W.rim L).Finite := (W.finite_rim hp ht).image _
  set c := hfin.toFinset.orderEmbOfFin rfl
  have hc : ∀ u, (∃ k, c k = u) ↔ polarPlace (u, 1) ∈ S := fun u => by
    have hr : u ∈ range c ↔ u ∈ W.rimPlace '' W.rim L := by
      rw [Finset.range_orderEmbOfFin, Finite.coe_toFinset]
    refine hr.trans ⟨?_, fun hu => ⟨_, (h.mem_rim_iff hpole).2 ⟨u, hu, rfl⟩, rimPlace_rimPt u⟩⟩
    rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (h.mem_rim_iff hpole).1 hy
    rwa [rimPlace_rimPt]
  have hrimc : ∀ k, rimPt W (c k) ∈ W.rim L := fun k =>
    (h.mem_rim_iff hpole).2 ⟨_, (hc _).1 ⟨k, rfl⟩, rfl⟩
  choose i₀ t₀ ht₀ using fun k => FramedLink.mem_image_iff.1 (hrimc k).1
  choose f hf hf1 hfev hfS using fun k =>
    exists_branch h ht hpole (i := i₀ k) (τ := t₀ k) ((ht₀ k).symm ▸ hrimc k)
  have hfc : ∀ k, f k 1 = c k := fun k => by
    rw [← rimPlace_rimPt (W := W) (f k 1), hf1, ht₀, rimPlace_rimPt]
  refine ⟨_, f, hf, by simpa only [hfc] using c.strictMono, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨u, hu, rfl⟩ := (h.mem_rim_iff hpole).1 hy
      obtain ⟨k, rfl⟩ := (hc u).2 hu
      exact ⟨k, congrArg (rimPt W) (hfc k)⟩
    · rintro ⟨k, rfl⟩
      show rimPt W (f k 1) ∈ W.rim L
      rw [hfc]
      exact hrimc k
  let G : Set M := {y | ∃ k, ∃ ρ > 0, y = W.space (flatPt (polarPlace (f k ρ, ρ)))}
  have hkey : ∀ i τ, L.curve i τ ∈ W.rim L → ∀ᶠ t in 𝓝 τ, L.curve i t ∈ G := by
    intro i τ hτ
    obtain ⟨u, hu, e⟩ := (h.mem_rim_iff hpole).1 hτ
    obtain ⟨k, rfl⟩ := (hc u).2 hu
    obtain ⟨rfl, m, hm⟩ := L.isFramedLinkBand.injective (i₀ k) i (t₀ k) τ ((ht₀ k).trans e)
    have hl : Tendsto (fun v : ℝ => v - (m : ℝ)) (𝓝 τ) (𝓝 (t₀ k)) := by
      have := (continuous_sub_right (m : ℝ)).tendsto τ
      rwa [show τ - (m : ℝ) = t₀ k by rw [hm]; ring] at this
    filter_upwards [hl.eventually (hfev k)] with v ⟨ρ, hρ, hv⟩
    refine ⟨k, ρ, hρ, ?_⟩
    rw [← hv]
    simpa using ((L.periodic_curve (i₀ k)).sub_int_mul_eq m (x := v)).symm
  let K : Set M := ⋃ i, L.curve i '' (Icc 0 1 \ interior {t | L.curve i t ∈ G})
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_Icc.diff isOpen_interior).image (L.continuous_curve i)
  let T : Set (ℝ × ℝ) :=
    {z | z.1 ^ 2 + z.2 ^ 2 ≤ 4} ∩ (fun z => W.space (flatPt z)) ⁻¹' K
  have hT : IsCompact T := by
    refine IsCompact.inter_right ?_ (hK.isClosed.preimage
      (W.isPositiveEmbedding.1.continuous.comp continuous_flatPt))
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
      (isBounded_iff_forall_norm_le.2 ⟨2, fun z (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 4) => ?_⟩)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith
  have hTne : ∀ z ∈ T, √(z.1 ^ 2 + z.2 ^ 2) ≠ 1 := fun z hz e => by
    obtain ⟨i, t, ⟨-, htG⟩, e'⟩ := mem_iUnion.1 hz.2
    refine htG (mem_interior_iff_mem_nhds.2 (hkey i t ⟨L.proj_band_mem_image i t, _, ?_, e'.symm⟩))
    show z.1 ^ 2 + z.2 ^ 2 = 1
    rwa [Real.sqrt_eq_one] at e
  obtain ⟨δ, hδ, hδT⟩ : ∃ δ > 0, ∀ z ∈ T, δ ≤ |√(z.1 ^ 2 + z.2 ^ 2) - 1| := by
    rcases T.eq_empty_or_nonempty with hT0 | hT0
    · exact ⟨1, one_pos, by simp [hT0]⟩
    obtain ⟨z, hz, hmin⟩ := hT.exists_isMinOn hT0
      (f := fun z => |√(z.1 ^ 2 + z.2 ^ 2) - 1|) (Continuous.continuousOn (by fun_prop))
    exact ⟨_, abs_pos.2 (sub_ne_zero.2 (hTne z hz)), fun w hw => hmin hw⟩
  obtain ⟨ε₁, hε₁, hevS⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hfS)
  refine ⟨min (min δ ε₁) (1 / 2), by positivity,
    (min_le_right _ _).trans_lt (by norm_num), fun u ρ hρ => ⟨fun hu => ?_, ?_⟩⟩
  · have hρ0 : 0 < ρ := by linarith [(abs_lt.1 hρ).1, min_le_right (min δ ε₁) (1 / 2)]
    have hρ2 : ρ ≤ 2 := by linarith [(abs_lt.1 hρ).2, min_le_right (min δ ε₁) (1 / 2)]
    obtain ⟨i, t, hit⟩ := FramedLink.mem_image_iff.1 (h.space_flatPt_mem_iff.2 hu)
    have hfr : L.curve i (Int.fract t) = L.curve i t := by
      rw [show Int.fract t = t - ⌊t⌋ * 1 by rw [mul_one, Int.self_sub_floor]]
      exact (L.periodic_curve i).sub_int_mul_eq _
    have hG : L.curve i (Int.fract t) ∈ G := by
      by_contra hG
      have hzK : W.space (flatPt (polarPlace (u, ρ))) ∈ K := mem_iUnion.2 ⟨i, Int.fract t,
        ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, fun hh => hG (interior_subset hh :)⟩,
        hfr.trans hit⟩
      have := hδT _ ⟨show _ ≤ (4 : ℝ) by rw [sq_polarPlace]; nlinarith, hzK⟩
      rw [sq_polarPlace, Real.sqrt_sq hρ0.le] at this
      exact not_lt.2 this (hρ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    obtain ⟨k, ρ', hρ', e⟩ := hG
    rw [hfr, hit] at e
    have e' := congrArg Canon.planeProj (W.isPositiveEmbedding.1.injective e)
    rw [planeProj_flatPt, planeProj_flatPt] at e'
    have := congrArg placeCoord e'
    rw [placeCoord_polarPlace hρ0, placeCoord_polarPlace hρ', Prod.mk.injEq] at this
    exact ⟨k, this.1.trans (by rw [this.2])⟩
  · rintro ⟨k, rfl⟩
    refine hevS ?_ k
    rw [Real.dist_eq]
    exact hρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))

/-- A smaller window along the rim, read in the plane by `P`: the link runs in it in the straight
lines of the row `x`, which reach the unit circle at level two at the places `v`, and its box
lies within the radius `r`. -/
structure IsRimWindow (W W' : FibreWindow I o p) (P : ℝ × ℝ → ℝ × ℝ) (S : Set (ℝ × ℝ)) {N : ℕ}
    (x v : Fin N → ℝ) (r : ℝ) : Prop where
  isSubWindow : IsSubWindow W W' P
  abs_lt : ∀ k, |x k| < 1
  strictMono : StrictMono x
  preimage : P ⁻¹' S = rowLines x
  sq_lt_one : r ^ 2 < 1
  image_square : ∀ z ∈ square, (P z).1 ^ 2 + (P z).2 ^ 2 ≤ r ^ 2
  sq_le_one : ∀ z : ℝ × ℝ, z.2 ≤ 2 → (P z).1 ^ 2 + (P z).2 ^ 2 ≤ 1
  rimPt_eq : ∀ k, P (x k, 2) = polarPlace (v k, 1)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- **A window along the rim.** For places of the rim that precede all others there is a window
along the rim. -/
theorem IsFlatOver.exists_rimWindow (hp : Continuous p) (h : IsFlatOver W L S)
    (ht : W.IsTransverseToRim L) (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1))
    {N : ℕ} {v : Fin N → ℝ} (hv : StrictMono v) (hmem : ∀ k, rimPt W (v k) ∈ W.rim L)
    (hfirst : ∀ y ∈ W.rim L, W.rimPlace y ∈ range v ∨ ∀ k, v k < W.rimPlace y) :
    ∃ (W' : FibreWindow I o p) (P : ℝ × ℝ → ℝ × ℝ) (x : Fin N → ℝ) (r : ℝ),
      IsRimWindow W W' P S x v r := by
  classical
  obtain ⟨n, f, hf, hfm, hrim, ε, hε, hε1, hgraph⟩ := h.exists_rimGraphs hp ht hpole
  have he : ∀ k, ∃ m, f m 1 = v k := fun k => by
    obtain ⟨m, hm⟩ := hrim.subset (hmem k)
    exact ⟨m, by simpa using congrArg W.rimPlace hm⟩
  choose e he using he
  -- places that bound those of the window
  obtain ⟨l, hl⟩ : ∃ l, ∀ m, l < f m 1 :=
    ⟨-(∑ m, |f m 1|) - 1, fun m => by
      linarith [Finset.single_le_sum (f := fun m => |f m 1|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ m), neg_abs_le (f m 1)]⟩
  obtain ⟨u, hlu, huv, huf⟩ : ∃ u, l < u ∧ (∀ k, v k < u) ∧
      ∀ m, (∀ k, e k ≠ m) → u < f m 1 := by
    set A : Finset ℝ := insert l (Finset.univ.image v)
    set B : Finset ℝ := (Finset.univ.image fun m => f m 1).filter fun s =>
      A.max' (Finset.insert_nonempty _ _) < s
    obtain ⟨u, hu, huB⟩ : ∃ u, A.max' (Finset.insert_nonempty _ _) < u ∧ ∀ s ∈ B, u < s := by
      rcases B.eq_empty_or_nonempty with hB | hB
      · exact ⟨_, lt_add_one _, by simp [hB]⟩
      have := (Finset.mem_filter.1 (B.min'_mem hB)).2
      exact ⟨(A.max' (Finset.insert_nonempty _ _) + B.min' hB) / 2, by linarith,
        fun s hs => by linarith [B.min'_le s hs]⟩
    refine ⟨u, (A.le_max' _ (Finset.mem_insert_self _ _)).trans_lt hu,
      fun k => (A.le_max' _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem v (Finset.mem_univ k)))).trans_lt hu, fun m hm => ?_⟩
    rcases hfirst _ (hrim.symm.subset ⟨m, rfl⟩) with ⟨k, hk⟩ | hk
    · rw [rimPlace_rimPt] at hk
      exact absurd (hfm.injective ((he k).trans hk)) (hm k)
    refine huB _ (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ m),
      (Finset.max'_lt_iff _ _).2 fun s hs => ?_⟩)
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hl m
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
      simpa using hk k
  -- the knots
  set g := Skein.intervalSqueeze 1 1
  have hg : StrictMono g :=
    strictMono_of_deriv_pos (Skein.deriv_intervalSqueeze_pos one_pos one_pos)
  have hg1 : ∀ t, |g t| < 1 := fun t => Skein.abs_intervalSqueeze_lt one_pos 1 t
  set x : Fin N → ℝ := fun k => (k : ℝ) / (N + 1)
  have hxm : StrictMono x := fun i j hij => by
    have : (i : ℝ) < j := by exact_mod_cast hij
    exact div_lt_div_of_pos_right this (by positivity)
  have hx1 : ∀ k, |x k| < 1 := fun k => by
    have : (k : ℝ) < N + 1 := by
      have : (k : ℝ) < N := by exact_mod_cast k.2
      linarith
    rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]
    exact this
  obtain ⟨R, hR, K, -, hK, hKy⟩ := KnotInterpolation.exists_of_sameOrder (y₀ := (1 : ℝ))
    (a := fun i : Fin N ⊕ Bool => fun _ : ℝ =>
      i.elim (fun k => g (x k)) fun d => if d then (1 : ℝ) else -1)
    (b := fun i : Fin N ⊕ Bool => i.elim (fun k => f (e k)) fun d _ => if d then u else l)
    isOpen_univ (mem_univ _) (fun _ => contDiffOn_const)
    (fun i => by
      rcases i with k | d
      exacts [(hf _).contDiffOn, contDiffOn_const])
    (by
      rintro (i | d) (j | d') e' <;> simp only [Sum.elim_inl, Sum.elim_inr] at e'
      · exact congrArg _ (hxm.injective (hg.injective e'))
      · have := abs_lt.1 (hg1 (x i)); cases d' <;> simp at e' <;> linarith
      · have := abs_lt.1 (hg1 (x j)); cases d <;> simp at e' <;> linarith
      · cases d <;> cases d' <;> simp at e' ⊢ <;> norm_num at e')
    (by
      rintro (i | d) (j | d') e' <;> simp only [Sum.elim_inl, Sum.elim_inr] at e' ⊢
      · rw [he, he]; exact hv (hxm.lt_iff_lt.1 (hg.lt_iff_lt.1 e'))
      · have := abs_lt.1 (hg1 (x i)); rw [he]
        cases d' <;> simp at e' ⊢
        · linarith
        · exact huv i
      · have := abs_lt.1 (hg1 (x j))
        cases d <;> simp at e' ⊢
        · exact hl _
        · linarith
      · cases d <;> cases d' <;> simp at e' ⊢ <;> linarith)
  -- the distances
  have hev : ∀ᶠ ρ in 𝓝 (1 : ℝ), ∀ m, (∀ k, e k ≠ m) → u < f m ρ :=
    eventually_all.2 fun m => by
      by_cases hm : ∀ k, e k ≠ m
      · exact ((hf m).continuous.continuousAt.eventually (lt_mem_nhds (huf m hm))).mono
          fun ρ h _ => h
      · exact Eventually.of_forall fun ρ h => absurd h hm
  obtain ⟨η₁, hη₁, hevη⟩ := Metric.eventually_nhds_iff.1 hev
  set η := min (min ε η₁) R
  have hη : 0 < η := lt_min (lt_min hε hη₁) hR
  set ρ : ℝ → ℝ := fun t => 1 + Skein.intervalSqueeze η 1 (t - 2)
  have hρd : ∀ t, HasDerivAt ρ (deriv (Skein.intervalSqueeze η 1) (t - 2)) t := fun t => by
    have := ((((Skein.contDiff_intervalSqueeze η 1).differentiable
        (by simp)) (t - 2)).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const 2)).const_add 1
    simpa [ρ] using this
  have hρm : StrictMono ρ := strictMono_of_deriv_pos fun t => by
    rw [(hρd t).deriv]; exact Skein.deriv_intervalSqueeze_pos hη one_pos _
  have hρ2 : ρ 2 = 1 := by simp [ρ]
  have hρη : ∀ t, |ρ t - 1| < η := fun t => by
    simpa [ρ] using Skein.abs_intervalSqueeze_lt hη 1 (t - 2)
  have hρε : ∀ t, |ρ t - 1| < ε := fun t =>
    (hρη t).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρ0 : ∀ t, 0 < ρ t := fun t => by linarith [(abs_lt.1 (hρε t)).1]
  have hρI : ∀ t, ρ t ∈ Ioo (1 - R) (1 + R) := fun t => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ((hρη t).trans_le (min_le_right _ _))
    constructor <;> linarith
  have hρc : ContDiff ℝ ∞ ρ :=
    contDiff_const.add ((Skein.contDiff_intervalSqueeze η 1).comp (contDiff_id.sub contDiff_const))
  have hgc : ContDiff ℝ ∞ g := Skein.contDiff_intervalSqueeze 1 1
  -- the map of the plane
  set Q : ℝ × ℝ → ℝ × ℝ := fun z => (K (g z.1, ρ z.2), ρ z.2)
  have hQ : ContDiff ℝ ∞ Q := (contDiffOn_univ.1 (hK.comp
    ((hgc.comp contDiff_fst).prodMk (hρc.comp contDiff_snd)).contDiffOn
    fun z _ => ⟨trivial, hρI z.2⟩)).prodMk (hρc.comp contDiff_snd)
  set P := polarPlace ∘ Q
  have hP : ContDiff ℝ ∞ P := contDiff_polarPlace.comp hQ
  have hKd : ∀ s y, y ∈ Ioo (1 - R) (1 + R) → HasDerivAt (fun s => K (s, y))
      (fderiv ℝ K (s, y) (1, 0)) s := fun s y hy =>
    (((hK.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy⟩)).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
  have hKpos : ∀ s y, y ∈ Ioo (1 - R) (1 + R) → 0 < fderiv ℝ K (s, y) (1, 0) := fun s y hy => by
    obtain ⟨-, δ, hδ, hδK⟩ := hKy y hy
    rw [← (hKd s y hy).deriv]
    exact hδ.trans_le (hδK s)
  have hKm : ∀ y, y ∈ Ioo (1 - R) (1 + R) → StrictMono fun s => K (s, y) := fun y hy =>
    strictMono_of_deriv_pos fun s => by rw [(hKd s y hy).deriv]; exact hKpos s y hy
  have hQd : ∀ z w, fderiv ℝ Q z w = (fderiv ℝ K (g z.1, ρ z.2)
      (deriv g z.1 * w.1, deriv ρ z.2 * w.2), deriv ρ z.2 * w.2) := fun z w => by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => (g z.1, ρ z.2)) _ z :=
      ((((hgc.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt z
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))).prodMk
          ((((hρc.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt z
            (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)))))
    have h2 := (((hK.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (g z.1, ρ z.2) ∈ univ ×ˢ Ioo (1 - R) (1 + R) from ⟨trivial, hρI z.2⟩))).differentiableAt
        (by simp)).hasFDerivAt.comp z h1).prodMk
          (((hρc.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt z
            (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)))
    rw [show fderiv ℝ Q z = _ from h2.fderiv]
    simp
  have hPd : ∀ z w, fderiv ℝ P z w = fderiv ℝ polarPlace (Q z) (fderiv ℝ Q z w) := fun z w => by
    rw [fderiv_comp z (contDiff_polarPlace.differentiable (by simp) _)
      (hQ.differentiable (by simp) z)]
    rfl
  have hPinj : Injective P := fun z w e' => by
    have e'' : Q z = Q w := by
      have := congrArg placeCoord e'
      rwa [show placeCoord (P z) = Q z from placeCoord_polarPlace (hρ0 z.2),
        show placeCoord (P w) = Q w from placeCoord_polarPlace (hρ0 w.2)] at this
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e''
    simp only [Q] at e1 e2
    have h2 := hρm.injective e2
    rw [h2] at e1
    exact Prod.ext (hg.injective ((hKm _ (hρI w.2)).injective e1)) h2
  have hdg : ∀ t, 0 < deriv g t := Skein.deriv_intervalSqueeze_pos one_pos one_pos
  have hdρ : ∀ t, 0 < deriv ρ t := fun t => by
    rw [(hρd t).deriv]; exact Skein.deriv_intervalSqueeze_pos hη one_pos _
  have hPdi : ∀ z, Injective (fderiv ℝ P z) := fun z => by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [hPd] at hw
    have := injective_fderiv_polarPlace (q := Q z) (hρ0 z.2) (hw.trans (map_zero _).symm)
    rw [hQd, Prod.mk_eq_zero] at this
    obtain ⟨h1, h2⟩ := this
    have hw2 : w.2 = 0 := (mul_eq_zero.1 h2).resolve_left (hdρ _).ne'
    rw [hw2, mul_zero, show ((deriv g z.1 * w.1, (0 : ℝ)) : ℝ × ℝ) =
      (deriv g z.1 * w.1) • ((1, 0) : ℝ × ℝ) by simp, map_smul, smul_eq_mul] at h1
    exact Prod.ext (by simpa [(hdg z.1).ne', (hKpos _ _ (hρI z.2)).ne'] using h1) hw2
  have hdet : 0 < (fderiv ℝ P 0 (1, 0)).1 * (fderiv ℝ P 0 (0, 1)).2 -
      (fderiv ℝ P 0 (1, 0)).2 * (fderiv ℝ P 0 (0, 1)).1 := by
    rw [hPd, hPd, hQd, hQd]
    set A := fderiv ℝ polarPlace (Q 0)
    have hA := det_fderiv_polarPlace_pos (q := Q 0) (hρ0 _)
    have hlin : ∀ a b : ℝ, A (a, b) = a • A (1, 0) + b • A (0, 1) := fun a b => by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1; simp
    have hz : ((0 : ℝ × ℝ).1) = 0 ∧ ((0 : ℝ × ℝ).2) = 0 := ⟨rfl, rfl⟩
    simp only [mul_zero, mul_one]
    rw [hlin, hlin (fderiv ℝ K _ _)]
    have hc : fderiv ℝ K (g (0 : ℝ × ℝ).1, ρ (0 : ℝ × ℝ).2) (deriv g (0 : ℝ × ℝ).1, 0) =
        deriv g (0 : ℝ × ℝ).1 * fderiv ℝ K (g (0 : ℝ × ℝ).1, ρ (0 : ℝ × ℝ).2) (1, 0) := by
      rw [← smul_eq_mul, ← map_smul]; congr 1; simp
    rw [hc]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_mul,
      add_zero]
    nlinarith [mul_pos (mul_pos (mul_pos (hdg (0 : ℝ × ℝ).1) (hKpos (g (0 : ℝ × ℝ).1) _
      (hρI (0 : ℝ × ℝ).2))) (hdρ (0 : ℝ × ℝ).2)) hA]
  obtain ⟨W', hb, hs⟩ := W.exists_reparam (h := fun _ => 0) (κ := 1) hP hPinj hPdi hdet
    contDiff_const one_pos
  have hsq : ∀ z, (P z).1 ^ 2 + (P z).2 ^ 2 = ρ z.2 ^ 2 := fun z => sq_polarPlace _
  have hrow : P ⁻¹' S = rowLines x := by
    ext z
    obtain ⟨hk, -⟩ := hKy _ (hρI z.2)
    show polarPlace (Q z) ∈ S ↔ ∃ i, z.1 = x i
    rw [hgraph _ _ (hρε z.2)]
    constructor
    · rintro ⟨m, hm⟩
      by_cases hem : ∀ k, e k ≠ m
      · have h1 : K (g z.1, ρ z.2) < u := by
          have := hKm _ (hρI z.2) (abs_lt.1 (hg1 z.1)).2
          simpa [show K (1, ρ z.2) = u from hk (.inr true)] using this
        have h2 := hevη (show dist (ρ z.2) 1 < η₁ by
          rw [Real.dist_eq]
          exact (hρη _).trans_le ((min_le_left _ _).trans (min_le_right _ _))) m hem
        exact absurd hm (h1.trans h2).ne
      · push Not at hem
        obtain ⟨k, rfl⟩ := hem
        exact ⟨k, hg.injective ((hKm _ (hρI z.2)).injective (hm.trans (hk (.inl k)).symm))⟩
    · rintro ⟨k, hk'⟩
      exact ⟨e k, by rw [hk']; exact hk (.inl k)⟩
  refine ⟨W', P, x, ρ 1, ⟨⟨hPinj, hP, hb, hs⟩, hx1, hxm, hrow, ?_, fun z hz => ?_, fun z hz => ?_,
    fun k => ?_⟩⟩
  · rw [sq_lt_one_iff_abs_lt_one, abs_of_pos (hρ0 _)]
    have := hρm (show (1 : ℝ) < 2 by norm_num)
    rwa [hρ2] at this
  · rw [hsq]
    exact pow_le_pow_left₀ (hρ0 _).le (hρm.monotone (abs_lt.1 hz.2).2.le) 2
  · rw [hsq]
    exact pow_le_one₀ (hρ0 _).le (hρ2 ▸ hρm.monotone hz)
  · show polarPlace (K (g (x k), ρ 2), ρ 2) = _
    rw [(hKy _ (hρI 2)).1 (.inl k) |> fun h => show K (g (x k), ρ 2) = f (e k) (ρ 2) from h, hρ2,
        he]

end Skein.BoxAlgebra

end Canon
