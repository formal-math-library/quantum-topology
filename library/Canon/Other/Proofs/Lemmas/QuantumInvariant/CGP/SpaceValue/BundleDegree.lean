import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BundleBlowUp
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Picture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMapColours
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepCurve
import Canon.Other.Proofs.Lemmas.Topology.DiscCirclesSum

/-!
# The degree of a bundle

When an isotopy off the wall makes a graph a bundle over the disc, each upward end of the bundle
has the value of a compatible class on a small anticlockwise circle round its place as its degree,
and each downward end minus that. These circles sum to the boundary of the disc, so the value of
the class on the boundary is the degree of the bundle.

## Main results

* `Canon.SpaceRibbonGraph.weightDegree_of_isDiscBundle`
-/

noncomputable section

open CategoryTheory Set Function Real
open scoped Manifold ContDiff Topology

namespace Canon

open Skein (lanePlace abs_lanePlace_lt)
open Skein.Encircled (side side_mul_self)
open Skein.RibbonExamples (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space} {s : List (TangleEnd κ)}

/-- A quarter of the distance of two places. -/
private def tolerance (n : ℕ) : ℝ := 1 / (4 * (n + 1))

private lemma tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

private lemma tolerance_le (n : ℕ) : tolerance n ≤ 1 / 4 := by
  unfold tolerance
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma four_tolerance_le {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    4 * tolerance n ≤ |lanePlace n i - lanePlace n j| := by
  have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h | h
    · have h' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [show lanePlace n i - lanePlace n j =
      (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((n : ℝ) + 1) by simp only [lanePlace]; ring,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
    show 4 * tolerance n = 1 / ((n : ℝ) + 1) by unfold tolerance; field_simp]
  gcongr

namespace EmbeddedRibbonGraph.IsDiscBundle

/-- Next to a place and in the cylinder the graph is the strand there. -/
private lemma eq_place (h : T.IsDiscBundle 2 s) (j : Fin s.length) {x : Space} (hx : x ∈ T.image)
    (hC : x ∈ bundleCylinder 2) (hj : |x 0 - lanePlace s.length j| < 4 * tolerance s.length) :
    x 0 = lanePlace s.length j ∧ x 1 = 0 := by
  rcases hx with hx | hx
  · obtain ⟨a, u, hu, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i, h0, h1, -⟩ := h.exists_place a u hu hC
    obtain rfl : i = j := by
      by_contra hne
      linarith [four_tolerance_le hne, h0 ▸ hj]
    exact ⟨h0, h1⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact absurd hC (h.coupon_notMem c q hq)

/-- A stretch of the strand through a place, on which the height changes in its direction. -/
private lemma exists_segment (h : T.IsDiscBundle 2 s) (hT : T.numEnds = 0) (j : Fin s.length) :
    ∃ (e : T.Strand) (u₀ ρ : ℝ), 0 < ρ ∧ T.strandColour e = (s.get j).1 ∧ T.curve e u₀ 2 = 0 ∧
      ContDiffOn ℝ ∞ (fun u => T.curve e u 2) (Ioo (u₀ - ρ) (u₀ + ρ)) ∧
      ∀ u ∈ Ioo (u₀ - ρ) (u₀ + ρ), u ∈ T.domain e ∧ T.curve e u 0 = lanePlace s.length j ∧
        T.curve e u 1 = 0 ∧ |T.curve e u 2| < 2 ∧
        0 < side (s.get j).2 * deriv (fun u => T.curve e u 2) u := by
  set p := lanePlace s.length j
  obtain ⟨a, u, hu, ha⟩ := h.exists_param j 0 ⟨by norm_num, by norm_num⟩
  set P : Space := !₂[p, 0, 0]
  have hp := abs_lt.1 (abs_lanePlace_lt s.length j)
  have hPQ : P ∉ T.couponImage := fun hc => by
    obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hc
    refine h.coupon_notMem c q hq (e ▸ ⟨?_, by simp [P]⟩)
    simp [P, p]
    nlinarith
  set N : Set Space :=
    {x | |x 0 - p| < tolerance s.length ∧ |x 1| < 1 / 2 ∧ |x 2| < 2}
  have hN : N ∈ 𝓝 P := by
    refine (IsOpen.inter
      (isOpen_lt (by fun_prop : Continuous fun x : Space => |x 0 - p|) continuous_const)
      (IsOpen.inter (isOpen_lt (by fun_prop : Continuous fun x : Space => |x 1|) continuous_const)
        (isOpen_lt (by fun_prop : Continuous fun x : Space => |x 2|) continuous_const))).mem_nhds ?_
    exact ⟨by simp [P, tolerance_pos], by simp [P], by simp [P]⟩
  obtain ⟨e, φ, -, -, -, hφN, hφ0, -, -, sp, hsp, hspc, hax⟩ :=
    T.exists_strandChart hT (.inl (mem_iUnion.2 ⟨a, u, hu, ha⟩)) hPQ hN
  set u₀ := sp 0
  set ρ := min (u₀ - sp (-1)) (sp 1 - u₀)
  have hρ : 0 < ρ := lt_min (sub_pos.2 (hsp (by norm_num))) (sub_pos.2 (hsp (by norm_num)))
  have hon : ∀ v ∈ Ioo (u₀ - ρ) (u₀ + ρ), v ∈ T.domain e ∧ T.curve e v ∈ N := fun v hv => by
    obtain ⟨z, -, rfl⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hspc.continuousOn
      (show v ∈ Icc (sp (-1)) (sp 1) from
        ⟨by linarith [hv.1, min_le_left (u₀ - sp (-1)) (sp 1 - u₀)],
          by linarith [hv.2, min_le_right (u₀ - sp (-1)) (sp 1 - u₀)]⟩)
    exact ⟨(hax z).1, (hax z).2 ▸ hφN ⟨_, rfl⟩⟩
  have hcyl : ∀ v ∈ Ioo (u₀ - ρ) (u₀ + ρ), T.curve e v ∈ bundleCylinder 2 := fun v hv => by
    obtain ⟨-, h0, h1, h2⟩ := hon v hv
    have := abs_lt.1 h0
    have := abs_lt.1 h1
    have := tolerance_le s.length
    exact ⟨by nlinarith, h2.le⟩
  have hplace : ∀ v ∈ Ioo (u₀ - ρ) (u₀ + ρ), T.curve e v 0 = p ∧ T.curve e v 1 = 0 ∧
      T.strandColour e = (s.get j).1 ∧
      ∃ w : ℝ, 0 < side (s.get j).2 * w ∧ T.velocity e v = w • EuclideanSpace.single 2 1 := by
    intro v hv
    obtain ⟨i, h0, h1, hcol, w, b, -, hw, hvel, -⟩ := h.exists_place e v (hon v hv).1 (hcyl v hv)
    obtain rfl : i = j := by
      by_contra hne
      linarith [four_tolerance_le hne, h0 ▸ (hon v hv).2.1, tolerance_pos s.length]
    refine ⟨h0, h1, hcol, w, ?_, hvel⟩
    rcases Bool.eq_false_or_eq_true (s.get i).2 with hd | hd <;>
      simp only [hd, side, cond_true, cond_false] at hw ⊢ <;> linarith
  have hmem : u₀ ∈ Ioo (u₀ - ρ) (u₀ + ρ) := ⟨by linarith, by linarith⟩
  refine ⟨e, u₀, ρ, hρ, (hplace u₀ hmem).2.2.1, ?_, ?_, fun v hv => ?_⟩
  · rw [← (hax 0).2, show (!₂[(0 : ℝ), 0, 0] : Space) = 0 by ext i; fin_cases i <;> simp, hφ0]
    simp [P]
  · exact ((contDiff_euclidean.1 contDiff_id 2).comp_contDiffOn
      (Skein.RibbonTangle.contDiffOn_curve T e)).mono fun v hv => (hon v hv).1
  · obtain ⟨h0, h1, -, w, hw, hvel⟩ := hplace v hv
    refine ⟨(hon v hv).1, h0, h1, (hon v hv).2.2.2, ?_⟩
    have hd := (Skein.RibbonTangle.hasDerivWithinAt_coord T e 2 (hon v hv).1).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hv) fun q hq => (hon q hq).1)
    rw [hd.deriv, Skein.RibbonTangle.speed, hvel]
    simpa using hw

/-- A positive copy of space at a place that meets the bundle in the axis only, running forwards
along the strand there. -/
private lemma exists_placeChart (h : T.IsDiscBundle 2 s) (hT : T.numEnds = 0) (j : Fin s.length) :
    ∃ (e : T.Strand) (k : ℝ) (ψ : Space → Space) (sp : ℝ → ℝ), 0 < k ∧
      2 * k ≤ tolerance s.length ∧ T.strandColour e = (s.get j).1 ∧
      (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x) ∧ Injective ψ ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) ψ ∧
      (∀ x, ψ x ∈ T.image ↔ x 0 = 0 ∧ x 1 = 0) ∧ StrictMono sp ∧ Continuous sp ∧
      (∀ z, sp z ∈ T.domain e ∧ ψ !₂[0, 0, z] = T.curve e (sp z)) ∧
      ∀ x, x 2 = 0 → ψ x = !₂[lanePlace s.length j + k * arctan (x 0),
        side (s.get j).2 * (k * arctan (x 1)), 0] := by
  obtain ⟨e, u₀, ρ, hρ, hcol, hg0, hg, hseg⟩ := h.exists_segment hT j
  set p := lanePlace s.length j
  set d := side (s.get j).2
  set g := fun u => T.curve e u 2 with hgdef
  set k := min ρ (tolerance s.length) / 2
  have hk : 0 < k := by have := lt_min hρ (tolerance_pos s.length); positivity
  have hk2 : 2 * k ≤ tolerance s.length := by
    linarith [min_le_right ρ (tolerance s.length), show 2 * k = min ρ _ by ring]
  have hkρ : 2 * k ≤ ρ := by
    linarith [min_le_left ρ (tolerance s.length), show 2 * k = min ρ _ by ring]
  have harc : ∀ a : ℝ, |k * arctan a| < 2 * k := fun a => by
    rw [abs_mul, abs_of_pos hk, mul_comm (2 : ℝ)]
    exact mul_lt_mul_of_pos_left ((abs_lt.2 ⟨neg_pi_div_two_lt_arctan a,
      arctan_lt_pi_div_two a⟩).trans_le (by linarith [pi_le_four])) hk
  have hin : ∀ a, u₀ + k * arctan a ∈ Ioo (u₀ - ρ) (u₀ + ρ) := fun a =>
    ⟨by linarith [(abs_lt.1 (harc a)).1], by linarith [(abs_lt.1 (harc a)).2]⟩
  have hdd : d * d = 1 := side_mul_self _
  have hd0 : d ≠ 0 := fun h0 => by simp [h0] at hdd
  have hmono : StrictMonoOn (fun u => d * g u) (Ioo (u₀ - ρ) (u₀ + ρ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_const.mul hg.continuousOn)
      fun u hu => ?_
    rw [interior_Ioo] at hu
    rw [deriv_const_mul _
      ((hg.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hu))]
    exact (hseg u hu).2.2.2.2
  let ψ : Space → Space := fun x =>
    !₂[p + k * arctan (x 0), d * (k * arctan (x 1)), g (u₀ + k * arctan (x 2))]
  have harc' : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : Space => k * arctan (x i) := fun i =>
    contDiff_const.mul (contDiff_arctan.comp (contDiff_euclidean.1 contDiff_id i))
  have hψs : ContDiff ℝ ∞ ψ := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [ψ]
    · exact contDiff_const.add (harc' 0)
    · exact contDiff_const.mul (harc' 1)
    · exact hg.comp_contDiff (contDiff_const.add (harc' 2)) fun x => hin _
  have hfd : ∀ x v i, fderiv ℝ ψ x v i = (![k / (1 + x 0 ^ 2), d * (k / (1 + x 1 ^ 2)),
      deriv g (u₀ + k * arctan (x 2)) * (k / (1 + x 2 ^ 2))] i) * v i := by
    intro x v i
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      ((hψs.differentiable (by simp)) x).hasFDerivAt
    have ha : ∀ m : Fin 3, HasFDerivAt (fun y : Space => k * arctan (y m))
        ((k / (1 + x m ^ 2)) • (EuclideanSpace.proj m : Space →L[ℝ] ℝ)) x := fun m =>
      (((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt (x := x)).arctan.const_mul k).congr_fderiv
        (by ext y; simp; ring)
    fin_cases i
    · exact (DFunLike.congr_fun (h1.unique ((ha 0).const_add p)) v).trans (by simp)
    · exact (DFunLike.congr_fun (h1.unique ((ha 1).const_mul d)) v).trans (by simp; ring)
    · refine (DFunLike.congr_fun (h1.unique ((((hg.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds (hin (x 2)))).hasDerivAt).comp_hasFDerivAt x
          ((ha 2).const_add u₀))) v).trans (by simp; ring)
  have hdet : ∀ x, 0 < LinearMap.det (fderiv ℝ ψ x).toLinearMap := fun x => by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hfd]
    have hd' := (hseg _ (hin (x 2))).2.2.2.2
    have h1 : 0 < k / (1 + x 0 ^ 2) := by positivity
    have h2 : 0 < k / (1 + x 1 ^ 2) := by positivity
    have h3 : 0 < k / (1 + x 2 ^ 2) := by positivity
    calc (0 : ℝ) < k / (1 + x 0 ^ 2) * (k / (1 + x 1 ^ 2)) * (k / (1 + x 2 ^ 2)) *
          (d * deriv g (u₀ + k * arctan (x 2))) := by positivity
      _ = _ := by ring
  refine ⟨e, k, ψ, fun z => u₀ + k * arctan z, hk, hk2, hcol, fun x => ?_, fun x y hxy => ?_,
    fun x => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun a b hab => by
      simpa [hk] using arctan_strictMono hab,
    continuous_const.add (continuous_const.mul continuous_arctan),
    fun z => ⟨(hseg _ (hin z)).1, ?_⟩,
    fun x hx => ?_⟩
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hψs.contMDiff.contMDiffOn
      (mem_univ x) ?_
    rw [mfderiv_eq_fderiv]
    exact (LinearMap.equivOfDetNeZero _ (hdet x).ne').bijective
  · have h0 := congrArg (fun q : Space => q 0) hxy
    have h1 := congrArg (fun q : Space => q 1) hxy
    have h2 := congrArg (fun q : Space => q 2) hxy
    simp [ψ, hk.ne', hd0] at h0 h1 h2
    have h2' := hmono.injOn (hin (x 2)) (hin (y 2)) (congrArg (d * ·) h2)
    simp [hk.ne'] at h2'
    ext i
    fin_cases i
    exacts [h0, h1, h2']
  · show PreservesOrientationAt _ _ ψ x
    rw [GraphSplitting.preservesOrientationAt_iff_det_pos]
    exact hdet x
  · have hz := (hseg _ (hin (x 2))).2.2.2.1
    have e0 := abs_lt.1 (harc (x 0))
    have e1 := abs_lt.1 (harc (x 1))
    have := tolerance_le s.length
    have := tolerance_pos s.length
    have hp := abs_lt.1 (abs_lanePlace_lt s.length j)
    have hde : d = 1 ∨ d = -1 := mul_self_eq_one_iff.1 hdd
    have hC : ψ x ∈ bundleCylinder 2 := by
      refine ⟨?_, by simpa [ψ] using hz.le⟩
      simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hde with hde | hde <;> rw [hde] <;> nlinarith
    obtain ⟨h0, h1⟩ := h.eq_place j hx hC (by
      simp only [ψ, p, Matrix.cons_val_zero, add_sub_cancel_left]
      linarith [harc (x 0)])
    simp [ψ, p, hk.ne', hd0] at h0 h1
    exact ⟨h0, h1⟩
  · refine .inl (mem_iUnion.2 ⟨e, _, (hseg _ (hin (x 2))).1, ?_⟩)
    obtain ⟨-, h0, h1, -⟩ := hseg _ (hin (x 2))
    ext i
    fin_cases i <;> simp [ψ, g, h0, h1, hx.1, hx.2]
  · obtain ⟨-, h0, h1, -⟩ := hseg _ (hin z)
    ext i
    fin_cases i <;> simp [ψ, g, h0, h1]
  · simp [ψ, hx, hg0, hgdef]

end EmbeddedRibbonGraph.IsDiscBundle

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- The value of a compatible class on the boundary of the disc of a bundle, run anticlockwise, is
the degree of the bundle. -/
theorem SpaceRibbonGraph.weightDegree_of_isDiscBundle (R : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (R.sphereTriple θ).IsCompatible) {h : Space → Space}
    (hh : IsIsotopicToIdIn (𝓡 3) twistWallᶜ h) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h)
    (hi : Injective h) (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x))
    {s : List (TangleEnd (UnrolledWeightModule r))}
    (hb : (R.1.map hs hi hm).IsDiscBundle 2 s) (o : Bool)
    (γ : C(Circle, ↥R.inSphere.imageᶜ))
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) =
      toSphereThree !₂[cos (2 * π * t), side o * sin (2 * π * t), 0]) :
    weightDegree (bif o then θ (loopHomologyClass γ) else -θ (loopHomologyClass γ))
      (endsObject id s) := by
  obtain ⟨Φ, hΦ, hΦs, hΦ0, hΦ1, K, hK, hKU, hKfix⟩ := hh
  set H : Space → Space := ⇑(Φ 1).symm
  have hHh : ∀ x, H (h x) = x := fun x => by rw [← hΦ1]; exact (Φ 1).symm_apply_apply x
  have hhH : ∀ x, h (H x) = x := fun x => by rw [← hΦ1]; exact (Φ 1).apply_symm_apply x
  have hHor : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) H :=
    IsCompactlyIsotopicToId.isOrientationPreserving (I := 𝓡 3)
      ⟨fun t => (Φ t).symm, hΦs, hΦ, fun x => (Φ 0).symm_apply_eq.2 (hΦ0 x).symm, rfl, K, hK,
        fun t x hx => (Φ t).symm_apply_eq.2 (hKfix t x hx).symm⟩
  set T := R.1.map hs hi hm
  have hmem : ∀ x, toSphereThree (H x) ∈ R.inSphere.image ↔ x ∈ T.image := fun x => by
    rw [show R.inSphere.image = toSphereThree '' R.1.image from EmbeddedRibbonGraph.image_map ..,
      toSphereThree_injective.mem_set_image,
      show T.image = h '' R.1.image from EmbeddedRibbonGraph.image_map ..]
    exact ⟨fun hx => ⟨_, hx, hhH x⟩, fun ⟨y, hy, e⟩ => by rwa [← e, hHh]⟩
  set p : Fin s.length → ℝ := lanePlace s.length
  set η := tolerance s.length
  let f : ℂ → SphereThree := fun w => toSphereThree (H !₂[w.re, w.im, 0])
  have hfc : Continuous f := (contMDiff_toSphereThree.continuous.comp (Φ 1).symm.continuous).comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
  have hfS : ∀ w : ℂ, ‖w‖ ≤ 1 → (∀ i, w ≠ p i) → f w ∈ R.inSphere.imageᶜ := fun w hw hne hx => by
    have hx' := (hmem _).1 hx
    have hC : (!₂[w.re, w.im, 0] : Space) ∈ bundleCylinder 2 := by
      refine ⟨?_, by simp⟩
      have := Complex.sq_norm w
      rw [Complex.normSq_apply] at this
      simp
      nlinarith [norm_nonneg w]
    rcases hx' with hx' | hx'
    · obtain ⟨a, u, hu, e⟩ := mem_iUnion.1 hx'
      obtain ⟨i, h0, h1, -⟩ := hb.exists_place a u hu (e ▸ hC)
      rw [e] at h0 h1
      exact hne i (Complex.ext (by simpa using h0) (by simpa using h1))
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hx'
      exact hb.coupon_notMem c q hq (e ▸ hC)
  have hsq : ∀ b : Bool, side b ^ 2 = 1 := fun b => by rw [sq, side_mul_self]
  -- the meridians at the places
  have key : ∀ j : Fin s.length, ∃ v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      weightDegree v (s.get j).1 ∧ ∀ b : C(Circle, ↥R.inSphere.imageᶜ),
        (∀ t : ℝ, (b (Circle.exp (2 * π * t)) : SphereThree) =
          f ⟨p j + η * cos (2 * π * t), side o * η * sin (2 * π * t)⟩) →
        θ (loopHomologyClass b) = if (s.get j).2 = o then v else -v := by
    intro j
    obtain ⟨e, k, ψ, sp, hk, hkη, hcol, hψl, hψi, hψo, hψm, hsp, hspc, hax, hflat⟩ :=
      hb.exists_placeChart R.2 j
    set d := side (s.get j).2
    have hηpos : 0 < η := tolerance_pos _
    have hη4 : η ≤ 1 / 4 := tolerance_le _
    have hψc : Continuous fun w : Circle =>
        toSphereThree (H (ψ !₂[(w : ℂ).re, (w : ℂ).im, 0])) :=
      ((contMDiff_toSphereThree.continuous.comp (Φ 1).symm.continuous).comp
        (IsLocalDiffeomorph.contMDiff hψl).continuous).comp ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
    let μ : C(Circle, ↥R.inSphere.imageᶜ) := ⟨fun w => ⟨_, fun hw => by
      have hax' := (hψm _).1 ((hmem _).1 hw)
      simp at hax'
      have := w.normSq_coe
      rw [Complex.normSq_apply, hax'.1, hax'.2] at this
      simp at this⟩, hψc.subtype_mk _⟩
    have hHl : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H x := fun x =>
      (Φ 1).symm.isLocalDiffeomorph x
    have hμ : IsMeridianLoop (ManifoldOrientation.sphere 3) R.inSphere.image
        (R.inSphere.curve e) (R.inSphere.domain e) μ := by
      refine ⟨toSphereThree ∘ H ∘ ψ, fun x =>
        ((hψl x).comp (K := 𝓡 3) (P := Space) (hHl _)).comp (K := 𝓡 3) (P := SphereThree)
          (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _),
        toSphereThree_injective.comp ((Φ 1).symm.injective.comp hψi), fun x => ?_,
        fun x => (hmem (ψ x)).trans (hψm x), ⟨sp, hsp, hspc, fun z => ⟨?_, ?_⟩⟩, fun w => rfl⟩
      · exact PreservesOrientationAt.comp (preservesOrientationAt_toSphereThree _)
          (PreservesOrientationAt.comp (hHor _) (hψo x) ((hHl _).mdifferentiableAt (by simp))
            ((hψl x).mdifferentiableAt (by simp)))
          (contMDiff_toSphereThree.mdifferentiableAt (by simp))
          (((hHl _).mdifferentiableAt (by simp)).comp x ((hψl x).mdifferentiableAt (by simp)))
      · rcases e with i | i <;> exact (hax z).1
      · show toSphereThree (H (ψ _)) = _
        rw [(hax z).2]
        rcases e with i | i <;> exact congrArg toSphereThree (hHh _)
    have hdeg : weightDegree (θ (loopHomologyClass μ)) (R.1.strandColour e) := by
      have := hθ e μ hμ
      rcases e with i | i <;> exact this
    refine ⟨θ (loopHomologyClass μ), ?_, fun b hb' => ?_⟩
    · rw [← hcol]
      rcases e with i | i <;> exact hdeg
    let a₀ : C(Circle, ↥R.inSphere.imageᶜ) :=
      if (s.get j).2 = o then μ else μ.comp ⟨fun w => w⁻¹, continuous_inv⟩
    have ha₀ : ∀ t : ℝ, (a₀ (Circle.exp (2 * π * t)) : SphereThree) =
        f ⟨p j + k * arctan (cos (2 * π * t)), side o * (k * arctan (sin (2 * π * t)))⟩ :=
      fun t => by
      have hre : ∀ x : ℝ, (Circle.exp x : ℂ).re = cos x := fun x => by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have him : ∀ x : ℝ, (Circle.exp x : ℂ).im = sin x := fun x => by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      by_cases hdo : (s.get j).2 = o
      · simp only [a₀, if_pos hdo]
        show toSphereThree (H (ψ _)) = _
        rw [hflat _ (by simp)]
        simp only [d, hdo, hre, him, Matrix.cons_val_zero, Matrix.cons_val_one]
        rfl
      · have hd' : d = -side o := by
          simp only [d, Bool.eq_not_of_ne hdo]
          cases o <;> simp [side]
        simp only [a₀, if_neg hdo]
        show toSphereThree (H (ψ !₂[((Circle.exp (2 * π * t))⁻¹ : Circle).1.re,
          ((Circle.exp (2 * π * t))⁻¹ : Circle).1.im, 0])) = _
        rw [hflat _ (by simp), ← Circle.exp_neg, hre, him, hd']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cos_neg, sin_neg, arctan_neg, mul_neg,
          neg_mul, neg_neg]
        rfl
    have hclass : loopHomologyClass b = loopHomologyClass a₀ := by
      refine (loopHomologyClass_eq_of_periodic (H := fun u t =>
        f ⟨p j + ((1 - u) * (k * arctan (cos (2 * π * t))) + u * (η * cos (2 * π * t))),
          side o * ((1 - u) * (k * arctan (sin (2 * π * t))) + u * (η * sin (2 * π * t)))⟩)
        (hfc.comp ?_) (fun u t => by simp [mul_add]) (fun u hu t => hfS _ ?_ fun i hi => ?_)
        (fun t => by simp [ha₀ t]) fun t => by rw [hb']; simp [mul_assoc]).symm
      · exact Complex.equivRealProdCLM.symm.continuous.comp
          (Continuous.prodMk (by fun_prop) (by fun_prop))
      · set C := cos (2 * π * t)
        set S := sin (2 * π * t)
        have hb2 : ∀ a : ℝ, |a| ≤ 1 → |(1 - u) * (k * arctan a) + u * (η * a)| ≤ η := fun a ha => by
          have h1 : |k * arctan a| ≤ η := by
            rw [abs_mul, abs_of_pos hk]
            nlinarith [abs_le.2 ⟨(neg_pi_div_two_lt_arctan a).le, (arctan_lt_pi_div_two a).le⟩,
              pi_le_four]
          have h2 : |η * a| ≤ η := by
            rw [abs_mul, abs_of_pos hηpos]
            exact mul_le_of_le_one_right hηpos.le ha
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul (1 - u), abs_mul u, abs_of_nonneg (sub_nonneg.2 hu.2), abs_of_nonneg hu.1]
          nlinarith [hu.1, hu.2]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only
        rw [abs_mul (side o), (by cases o <;> simp [side] : |side o| = 1), one_mul]
        linarith [abs_add_le (p j) ((1 - u) * (k * arctan C) + u * (η * C)),
          hb2 C (abs_cos_le_one _), hb2 S (abs_sin_le_one _), abs_lanePlace_lt s.length j]
      · set C := cos (2 * π * t)
        set S := sin (2 * π * t)
        have e0 := congrArg Complex.re hi
        have e1 := congrArg Complex.im hi
        simp at e0 e1
        have hzero : ∀ a : ℝ, (1 - u) * (k * arctan a) + u * (η * a) = 0 → a = 0 := fun a ha => by
          have hmono : StrictMono fun a => (1 - u) * (k * arctan a) + u * (η * a) := by
            rcases hu.1.lt_or_eq with h0 | h0
            · exact (((arctan_strictMono.monotone.const_mul hk.le).const_mul
                (sub_nonneg.2 hu.2)).add_strictMono
                ((strictMono_id.const_mul hηpos).const_mul h0))
            · subst h0
              simpa using arctan_strictMono.const_mul hk
          exact hmono.injective (a₁ := a) (a₂ := 0) (by simpa using ha)
        have hS : S = 0 := hzero S (e1.resolve_left fun h0 => by
          have := hsq o; simp [h0] at this)
        rcases eq_or_ne i j with rfl | hij
        · have hC : C = 0 := hzero C (by linarith)
          have := sin_sq_add_cos_sq (2 * π * t)
          simp [C, S] at hC hS
          simp [hC, hS] at this
        · have h4 := four_tolerance_le hij
          have hb1 : |(1 - u) * (k * arctan C) + u * (η * C)| ≤ 2 * η := by
            have h1 : |k * arctan C| ≤ 2 * η := by
              rw [abs_mul, abs_of_pos hk]
              nlinarith [abs_le.2 ⟨(neg_pi_div_two_lt_arctan C).le, (arctan_lt_pi_div_two C).le⟩,
                pi_le_four]
            have h2 : |η * C| ≤ 2 * η := by
              rw [abs_mul, abs_of_pos hηpos]
              nlinarith [abs_cos_le_one (2 * π * t)]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul (1 - u), abs_mul u, abs_of_nonneg (sub_nonneg.2 hu.2), abs_of_nonneg hu.1]
            nlinarith [hu.1, hu.2]
          rw [show (1 - u) * (k * arctan C) + u * (η * C) = p i - p j by linarith] at hb1
          linarith
    rw [hclass]
    by_cases hdo : (s.get j).2 = o
    · simp only [a₀, if_pos hdo]
    · simp only [a₀, if_neg hdo, loopHomologyClass_inv, map_neg]
  choose v hvdeg hvloop using key
  -- the circle is the sum of the small ones
  have hwne : ∀ j (t : ℝ), f ⟨p j + η * cos (2 * π * t), side o * η * sin (2 * π * t)⟩ ∈
      R.inSphere.imageᶜ := fun j t => by
    have hη0 := tolerance_pos s.length
    have := tolerance_le s.length
    refine hfS _ ?_ fun i hi => ?_
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only
      rw [abs_mul (side o * η), abs_mul (side o), (by cases o <;> simp [side] : |side o| = 1),
        abs_of_pos hη0]
      nlinarith [abs_add_le (p j) (η * cos (2 * π * t)), abs_cos_le_one (2 * π * t),
        abs_sin_le_one (2 * π * t), abs_lanePlace_lt s.length j, abs_mul η (cos (2 * π * t)),
        abs_of_pos hη0]
    · have e0 := congrArg Complex.re hi
      have e1 := congrArg Complex.im hi
      simp at e0 e1
      have hsin : sin (2 * π * t) = 0 := by
        rcases e1 with (h1 | h1) | h1
        · have := hsq o; simp [h1] at this
        · exact absurd h1 hη0.ne'
        · exact h1
      have hc : cos (2 * π * t) ^ 2 = 1 := by simpa [hsin] using sin_sq_add_cos_sq (2 * π * t)
      rcases eq_or_ne i j with rfl | hij
      · have hC : cos (2 * π * t) = 0 :=
          (mul_eq_zero.1 (by linarith : η * cos (2 * π * t) = 0)).resolve_left hη0.ne'
        simp [hC] at hc
      · have := four_tolerance_le hij
        rw [show p i - p j = η * cos (2 * π * t) by linarith, abs_mul, abs_of_pos hη0] at this
        nlinarith [abs_cos_le_one (2 * π * t)]
  choose b hbl using fun j => exists_circleLoop (S := R.inSphere.imageᶜ)
    (hfc.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (f := fun t : ℝ => p j + η * cos (2 * π * t))
        (g := fun t : ℝ => side o * η * sin (2 * π * t)) (by fun_prop) (by fun_prop))))
    (fun t => by simp [mul_add]) (hwne j)
  have hwall : ∀ t : ℝ, H !₂[cos (2 * π * t), side o * sin (2 * π * t), 0] =
      !₂[cos (2 * π * t), side o * sin (2 * π * t), 0] := fun t =>
    (Φ 1).symm_apply_eq.2 (hKfix 1 _ fun hx => hKU hx ⟨by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination sin (2 * π * t) ^ 2 * side_mul_self o + cos_sq_add_sin_sq (2 * π * t),
      by simp⟩).symm
  have hsum : loopHomologyClass γ = ∑ j, loopHomologyClass (b j) :=
    loopHomologyClass_unitCircle_eq_sum p (hsq o) (tolerance_pos _) (fun i => by
      linarith [abs_lanePlace_lt s.length i, tolerance_le s.length])
      (fun i j hij => by linarith [four_tolerance_le hij, tolerance_pos s.length])
      hfc.continuousOn hfS γ (fun t => (hγ t).trans (congrArg toSphereThree (hwall t)).symm) b hbl
  -- the ends, numbered
  let F : Fin s.length → UnrolledWeightModule r := fun j => (s.get j).1
  set s' : List (TangleEnd (Fin s.length)) := List.ofFn fun j => (j, (s.get j).2)
  have hs' : s'.map (Prod.map F id) = s := by
    rw [List.map_ofFn]
    exact List.ofFn_get s
  have hW := weightDegree_endsObject (F := F) (g := v) s' fun a _ => hvdeg a.1
  have hval : (bif o then θ (loopHomologyClass γ) else -θ (loopHomologyClass γ)) =
      (s'.map fun a => if a.2 then v a.1 else -v a.1).sum := by
    rw [List.map_ofFn, List.sum_ofFn, hsum, map_sum,
      Finset.sum_congr rfl fun j _ => hvloop j (b j) (hbl j)]
    cases o
    · rw [cond_false, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rcases Bool.eq_false_or_eq_true (s.get j).2 with hd | hd <;>
          simp only [Function.comp, hd] <;> simp
    · exact Finset.sum_congr rfl fun j _ => by
        rcases Bool.eq_false_or_eq_true (s.get j).2 with hd | hd <;>
          simp [Function.comp, -List.get_eq_getElem, hd]
  rw [hval]
  have he := endsObject_map_comp (id : UnrolledWeightModule r → _) F s'
  rw [hs'] at he
  exact he ▸ hW

end Canon

end
