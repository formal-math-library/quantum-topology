import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Coordinates
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.HalfPlaneCharts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Charts in which two arcs start straight

Near an end the shadow of an arc is the graph of a smooth function of the distance from the edge.
Two such graphs are the lines `y = ± 1/4` of a positive half plane chart, which over the half box
stays as near as wished to the segment of the edge around the two ends.

## Main results

* `Canon.Skein.exists_endGraph`, `Canon.Skein.exists_graphChart`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

/-- A smooth map of the closed half plane, injective, keeping the edge and of positive Jacobian,
is a positive half plane chart of the half plane. -/
lemma isPositiveHalfPlaneChart_planeCoords_of_contDiffOn
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffOn ℝ ∞ f {v | 0 ≤ v 0}) (hinj : InjOn f {v | 0 ≤ v 0})
    (h0 : ∀ v, 0 ≤ v 0 → 0 ≤ f v 0) (hedge : ∀ v, v 0 = 0 → f v 0 = 0)
    (hpos : ∀ v, 0 ≤ v 0 → 0 < SmoothDisc.cross
      (fderivWithin ℝ f {v | 0 ≤ v 0} v (EuclideanSpace.single 0 1))
      (fderivWithin ℝ f {v | 0 ≤ v 0} v (EuclideanSpace.single 1 1))) :
    IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2)
      fun p => planeCoords (f p.1 0) (f p.1 1) := by
  set H : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 ≤ v 0}
  set G : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun p => planeCoords (f p.1 0) (f p.1 1)
  have hv : ∀ p : EuclideanHalfSpace 2, (G p).1 = f p.1 := fun p =>
    val_planeCoords (h0 _ p.2)
  have hr : range (𝓡∂ 2) = H :=
    range_modelWithCornersEuclideanHalfSpace 2
  have hc : Continuous G := Topology.IsInducing.subtypeVal.continuous_iff.2
    ((hf.continuousOn.comp_continuous continuous_subtype_val fun p => p.2).congr fun p =>
      (hv p).symm)
  have hi : Injective G := fun p q e =>
    Subtype.ext (hinj p.2 q.2 ((hv p).symm.trans ((congrArg Subtype.val e).trans (hv q))))
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have ho : IsOpenMap G := fun U hU =>
    isOpen_image_of_boundary hU hc.continuousOn hi.injOn fun x _ hx =>
      (isBoundaryPoint_halfPlane _).2 (by
        rw [hv]
        exact hedge _ ((isBoundaryPoint_halfPlane _).1 hx))
  refine ⟨.of_continuous_injective_isOpenMap hc hi ho, ?_, fun p => ?_⟩
  · refine contMDiff_iff.2 ⟨hc, fun a b => ?_⟩
    simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
    refine (hf.mono ?_).congr fun x hx => ?_
    · rw [← hr]
    obtain ⟨q, rfl⟩ := hx
    simp only [Function.comp_apply, (𝓡∂ 2).left_inv]
    exact hv q
  · have hd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) G p (fderivWithin ℝ f H p.1) := by
      refine ⟨hc.continuousAt, ?_⟩
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
        mfld_simps]
      rw [hr]
      refine ((hf.differentiableOn (by simp)) p.1 p.2).hasFDerivWithinAt.congr'
        (fun x hx => ?_) p.2
      rw [← hr] at hx
      obtain ⟨q, rfl⟩ := hx
      simp only [Function.comp_apply, (𝓡∂ 2).left_inv]
      exact hv q
    simp only [show differential (𝓡∂ 2) (𝓡∂ 2) G p = fderivWithin ℝ f H p.1
      from hd.mfderiv]
    exact (isPositiveFrame_pair (g := fun j => fderivWithin ℝ f H p.1
      (EuclideanSpace.single j (1 : ℝ))) rfl rfl).2 (hpos p.1 p.2)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}

/-- Near an end the shadow of an arc is a graph over the distance from the edge. -/
theorem exists_endGraph (hψ : IsPositiveHalfPlaneChart o ψ) (T : Tangle F) (p : T.End) {a : ℝ}
    (ha : (T.endPoint p).proj.1 = ψ (planeCoords 0 a)) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ X g : ℝ → ℝ, StrictMonoOn X (Icc 0 δ) ∧ ContinuousOn X (Icc 0 δ) ∧
      X 0 = 0 ∧ ContDiffOn ℝ ∞ g (Icc 0 (X δ)) ∧ g 0 = a ∧
      ∀ u ∈ Icc 0 δ, (T.arc p.1 (endParam p.2 u)).proj.1 = ψ (planeCoords (X u) (g (X u))) := by
  obtain ⟨δ₀, hδ₀, Q, Z, W, hQ, -, -, hframe, hQ0, -, -, -, hX0⟩ := exists_endCoordinates hψ T p ha
  set X := fun u => Q u 0
  have hX : ContDiffOn ℝ ∞ X (Icc 0 δ₀) := (contDiff_piLp_apply 2).comp_contDiffOn hQ
  set X' := derivWithin X (Icc 0 δ₀)
  set c := X' 0 / 2 with hcdef
  have hc : 0 < c := half_pos hX0
  obtain ⟨r, hr, hgood⟩ := Metric.mem_nhdsWithin_iff.1
    (((hX.continuousOn_derivWithin (uniqueDiffOn_Icc hδ₀.1) (by simp)) 0
      ⟨le_rfl, hδ₀.1.le⟩).preimage_mem_nhdsWithin (Ioi_mem_nhds (show c < X' 0 by linarith)))
  set δ := min δ₀ (r / 2)
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hδ₀.1 (half_pos hr), (min_le_left _ _).trans hδ₀.2⟩
  have hsub : Icc 0 δ ⊆ Icc 0 δ₀ := Icc_subset_Icc le_rfl (min_le_left _ _)
  have hd : ∀ u ∈ Icc 0 δ, c < X' u := fun u hu => hgood ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith [hu.2.trans (min_le_right δ₀ (r / 2))], hsub hu⟩
  have hX00 : X 0 = 0 := by simp [X, hQ0]
  have hmono : MonotoneOn (fun u => X u - c * u) (Icc 0 δ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun u => X' u - c * 1)
      ((hX.continuousOn.mono hsub).sub (continuousOn_const.mul continuousOn_id))
      (fun x hx => ?_) fun x hx => ?_
    · exact (((hX.differentiableOn (by simp) x (hsub (interior_subset hx))).hasDerivWithinAt).mono
        (interior_subset.trans hsub)).sub ((hasDerivWithinAt_id _ _).const_mul c)
    · linarith [hd x (interior_subset hx)]
  have hlip : ∀ x ∈ Icc 0 δ, ∀ y ∈ Icc 0 δ, c * |x - y| ≤ |X x - X y| := by
    intro x hx y hy
    rcases le_total x y with h | h
    · have := hmono hx hy h
      rw [abs_sub_comm x, abs_sub_comm (X x), abs_of_nonneg (sub_nonneg.2 h)]
      simp only at this
      exact le_trans (by linarith) (le_abs_self _)
    · have := hmono hy hx h
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      simp only at this
      exact le_trans (by linarith) (le_abs_self _)
  have hstrict : StrictMonoOn X (Icc 0 δ) := fun x hx y hy h => by
    have := hmono hx hy h.le
    simp only at this
    nlinarith
  have himg : X '' Icc 0 δ = Icc 0 (X δ) := by
    refine Subset.antisymm ?_ ?_
    rintro _ ⟨u, hu, rfl⟩
    · exact ⟨hX00.symm.le.trans (hstrict.monotoneOn ⟨le_rfl, hδ.1.le⟩ hu hu.1),
        hstrict.monotoneOn hu ⟨hδ.1.le, le_rfl⟩ hu.2⟩
    · have := intermediate_value_Icc hδ.1.le (hX.continuousOn.mono hsub)
      rwa [hX00] at this
  set v := invFunOn X (Icc 0 δ)
  have hv : ∀ x ∈ Icc 0 (X δ), v x ∈ Icc 0 δ ∧ X (v x) = x := fun x hx =>
    invFunOn_pos (himg.ge hx)
  have hvc : ContinuousOn v (Icc 0 (X δ)) := by
    refine (LipschitzOnWith.of_dist_le' (K := c⁻¹) fun x hx y hy => ?_).continuousOn
    have := hlip _ (hv x hx).1 _ (hv y hy).1
    rw [(hv x hx).2, (hv y hy).2] at this
    rw [Real.dist_eq, Real.dist_eq, ← div_eq_inv_mul, le_div_iff₀ hc]
    linarith
  have hXδ : 0 < X δ := by
    have := hstrict ⟨le_rfl, hδ.1.le⟩ ⟨hδ.1.le, le_rfl⟩ hδ.1
    rwa [hX00] at this
  have hvs : ContDiffOn ℝ ∞ v (Icc 0 (X δ)) := by
    refine contDiffOn_of_comp_eq_of_isInvertible (uniqueDiffOn_Icc hXδ) (uniqueDiffOn_Icc hδ.1)
      contDiffOn_id (hX.mono hsub) hvc (fun x hx => (hv x hx).1) (fun x hx => (hv x hx).2)
      fun w hw => ?_
    have hu : UniqueDiffWithinAt ℝ (Icc 0 δ) w := uniqueDiffOn_Icc hδ.1 w hw
    have e : fderivWithin ℝ X (Icc 0 δ) w =
        (ContinuousLinearEquiv.smulLeft (Units.mk0 _ (hc.trans (hd w hw)).ne') :
          ℝ ≃L[ℝ] ℝ).toContinuousLinearMap := by
      rw [((hX.differentiableOn (by simp) w (hsub hw)).hasDerivWithinAt.mono hsub
        ).hasFDerivWithinAt.fderivWithin hu]
      ext
      simp [X']
    rw [e]
    exact ⟨_, rfl⟩
  refine ⟨δ, hδ, X, fun x => Q (v x) 1, hstrict, hX.continuousOn.mono hsub, hX00, ?_, ?_,
    fun u hu => ?_⟩
  · exact ((contDiff_piLp_apply 2).comp_contDiffOn (hQ.mono hsub)).comp hvs fun x hx => (hv x hx).1
  · have : v 0 = 0 := by
      have h0 := hv 0 ⟨le_rfl, hXδ.le⟩
      exact hstrict.injOn h0.1 ⟨le_rfl, hδ.1.le⟩ (h0.2.trans hX00.symm)
    simp [this, hQ0]
  · have : v (X u) = u :=
      hstrict.injOn (hv _ (himg.le ⟨u, hu, rfl⟩)).1 hu (hv _ (himg.le ⟨u, hu, rfl⟩)).2
    rw [← (hframe u (hsub hu)).2, proj_halfChartFrame]
    simp only [this]
    rfl

/-- Two graphs over the edge are the lines `y = ∓ 1/4` of a chart which over the half box stays
near the segment of the edge around their starts. -/
theorem exists_graphChart (hψ : IsPositiveHalfPlaneChart o ψ) {a b lam ε : ℝ} (hab : a < b)
    (hlam : 0 < lam) (hε : 0 < ε) {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiffOn ℝ ∞ g₁ (Icc 0 lam))
    (hg₂ : ContDiffOn ℝ ∞ g₂ (Icc 0 lam)) (h₁ : g₁ 0 = a) (h₂ : g₂ 0 = b) :
    ∃ (ψ' : EuclideanHalfSpace 2 → F) (ξ : ℝ → ℝ), IsPositiveHalfPlaneChart o ψ' ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ x 0 →
      ξ (x 0) ∈ Ico 0 (min lam ε) ∧ (ξ (x 0) = 0 ↔ x 0 = 0) ∧
      ∃ Y, ψ' (halfPlanePoint x) = ψ (planeCoords (ξ (x 0)) Y) ∧
        |Y - ((a + b) / 2 + 2 * (b - a) * x 1)| < ε ∧
        (x 1 = -(1 / 4) → Y = g₁ (ξ (x 0))) ∧ (x 1 = 1 / 4 → Y = g₂ (ξ (x 0))) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ :=
    ((χ.contDiff (n := ⊤)).continuous_deriv (by simp)).bounded_above_of_compact_support
    χ.hasCompactSupport.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set k := 2 * (b - a) with hk
  have hk0 : 0 < k := by linarith
  set η := min (ε / 3) (k / (3 * (C + 1)))
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hηC : η * (3 * (C + 1)) ≤ k := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.continuousWithinAt_iff.1
    (hg₁.continuousOn 0 ⟨le_rfl, hlam.le⟩) η hη
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.continuousWithinAt_iff.1
    (hg₂.continuousOn 0 ⟨le_rfl, hlam.le⟩) η hη
  set ρ := min (min lam ε) (min r₁ r₂)
  have hρ : 0 < ρ := lt_min (lt_min hlam hε) (lt_min hr₁ hr₂)
  set X : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => ρ * (Real.arctan (v 0) / π)
  set Φ : ℝ → ℝ → ℝ := fun x y =>
    (a + b) / 2 + k * y + χ (y + 1 / 4) * (g₁ x - a) + χ (y - 1 / 4) * (g₂ x - b)
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => !₂[X v, Φ (X v) (v 1)]
  set H : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 ≤ v 0}
  have hXρ : ∀ v ∈ H, X v ∈ Ico 0 ρ := fun v hv => by
    have h1 : 0 ≤ Real.arctan (v 0) := by
      rw [← Real.arctan_zero]
      exact Real.arctan_mono hv
    have h2 := Real.arctan_lt_pi_div_two (v 0)
    refine ⟨mul_nonneg hρ.le (div_nonneg h1 Real.pi_pos.le), mul_lt_of_lt_one_right hρ ?_⟩
    rw [div_lt_one Real.pi_pos]
    linarith [Real.pi_pos]
  have hXmem : ∀ v ∈ H, X v ∈ Icc 0 lam := fun v hv =>
    ⟨(hXρ v hv).1, (hXρ v hv).2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hsmall : ∀ v ∈ H, |g₁ (X v) - a| ≤ η ∧ |g₂ (X v) - b| ≤ η := fun v hv => by
    have hd : ∀ r, ρ ≤ r → dist (X v) 0 < r := fun r hr => by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hXρ v hv).1]
      exact (hXρ v hv).2.trans_le hr
    exact ⟨h₁ ▸ (hb₁ (hXmem v hv) (hd _ ((min_le_right _ _).trans (min_le_left _ _)))).le,
      h₂ ▸ (hb₂ (hXmem v hv) (hd _ ((min_le_right _ _).trans (min_le_right _ _)))).le⟩
  have hXd : ContDiff ℝ ∞ X := contDiff_const.mul
    ((Real.contDiff_arctan.comp (contDiff_piLp_apply 2)).div_const _)
  have hy : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 := contDiff_piLp_apply 2
  have hΦd : ContDiffOn ℝ ∞ (fun v => Φ (X v) (v 1)) H :=
    ((contDiff_const.add (contDiff_const.mul hy)).contDiffOn.add
      ((χ.contDiff.comp (hy.add contDiff_const)).contDiffOn.mul
        ((hg₁.comp hXd.contDiffOn hXmem).sub contDiffOn_const))).add
      ((χ.contDiff.comp (hy.sub contDiff_const)).contDiffOn.mul
        ((hg₂.comp hXd.contDiffOn hXmem).sub contDiffOn_const))
  have hfd : ContDiffOn ℝ ∞ f H := (contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
    · exact (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ)) :
      ContDiff ℝ ∞ fun q : ℝ × ℝ => (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2))).comp_contDiffOn
    (hXd.contDiffOn.prodMk hΦd)
  -- the slope along the edge
  have hΦy : ∀ v ∈ H, ∀ y, ∃ s, 0 < s ∧ HasDerivAt (Φ (X v)) s y := by
    intro v hv y
    obtain ⟨e₁, e₂⟩ := hsmall v hv
    refine ⟨_, ?_, ((((hasDerivAt_id y).const_mul k).const_add _).add
      ((((χ.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp y
        ((hasDerivAt_id y).add_const (1 / 4))).mul_const _)).add
      ((((χ.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp y
        ((hasDerivAt_id y).sub_const (1 / 4))).mul_const _)⟩
    have b₁ := abs_le.1 ((abs_mul _ _).le.trans
      (mul_le_mul (hC (y + 1 / 4)) e₁ (abs_nonneg _) hC0))
    have b₂ := abs_le.1 ((abs_mul _ _).le.trans
      (mul_le_mul (hC (y - 1 / 4)) e₂ (abs_nonneg _) hC0))
    simp only [id_eq, mul_one]
    nlinarith [b₁.1, b₂.1]
  have hΦm : ∀ v ∈ H, StrictMono (Φ (X v)) := fun v hv => strictMono_of_deriv_pos fun y => by
    obtain ⟨s, hs, hd⟩ := hΦy v hv y
    rwa [hd.deriv]
  have hfinj : InjOn f H := by
    intro v hv w hw e
    have e0 : X v = X w := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) e
    have e1 : Φ (X v) (v 1) = Φ (X w) (w 1) := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) e
    rw [← e0] at e1
    have e0' : v 0 = w 0 := by
      refine Real.arctan_injective ?_
      have := mul_left_cancel₀ hρ.ne' e0
      field_simp at this
      exact this
    ext i
    fin_cases i
    exacts [e0', (hΦm v hv).injective e1]
  have hX0 : ∀ v, X v = 0 ↔ v 0 = 0 := fun v => by
    simp [X, hρ.ne', Real.pi_ne_zero, Real.arctan_eq_zero_iff]
  have hHu : UniqueDiffOn ℝ H := by
    have := (𝓡∂ 2).uniqueDiffOn
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  refine ⟨_, fun t => ρ * (Real.arctan t / π),
    hψ.comp (isPositiveHalfPlaneChart_planeCoords_of_contDiffOn hfd hfinj
      (fun v hv => (hXρ v hv).1) (fun v hv => (hX0 v).2 hv) fun v hv => ?_), fun x hx => ?_⟩
  · have hD := ((hfd.differentiableOn (by simp)) v hv).hasFDerivWithinAt
    set A := fderivWithin ℝ f H v
    have hA0 : ∀ w, A w 0 = ρ * (1 / (1 + v 0 ^ 2) * w 0 / π) := fun w => by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt v hD)
      have h' : HasFDerivWithinAt X (ρ • π⁻¹ • (1 / (1 + v 0 ^ 2)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) H v := by
        have := (((Real.hasDerivAt_arctan (v 0)).comp_hasFDerivAt v
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).const_mul π⁻¹).const_mul ρ
        refine (this.congr_of_eventuallyEq (.of_forall fun w => ?_)).hasFDerivWithinAt
        simp [X, div_eq_inv_mul]
      have := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L w) ((hHu v hv).eq h h')
      simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] at this
      refine this.trans ?_
      simp only [PiLp.proj_apply]
      field_simp
    have hA1 : 0 < A (EuclideanSpace.single 1 1) 1 := by
      obtain ⟨s, hs, hds⟩ := hΦy v hv (v 1)
      set ℓ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => v + t • EuclideanSpace.single 1 1
      have hℓ : HasDerivWithinAt ℓ (EuclideanSpace.single 1 1) univ 0 := by
        simpa [ℓ] using (((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add v).hasDerivWithinAt (s := univ)
      have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt v
        hD).comp_hasDerivWithinAt_of_eq (0 : ℝ) hℓ (fun t _ => by simpa [H, ℓ] using hv)
        (by simp [ℓ]))
      rw [hasDerivWithinAt_univ] at h1
      have h2 : HasDerivAt (fun t => Φ (X v) (v 1 + t)) s 0 := by
        have := HasDerivAt.comp_const_add (v 1) 0 (by simpa using hds)
        exact this
      have e : (fun t => Φ (X v) (v 1 + t)) =
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ f) ∘ ℓ := by
        funext t
        simp [f, ℓ, X]
      rw [e] at h2
      have := h2.unique h1
      simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at this
      rwa [← this]
    have h00 := hA0 (EuclideanSpace.single 0 1)
    have h01 := hA0 (EuclideanSpace.single 1 1)
    simp only [PiLp.single_eq_same, PiLp.single_eq_of_ne, ne_eq, zero_ne_one,
      not_false_eq_true, mul_zero, mul_one, zero_div] at h00 h01
    simp only [SmoothDisc.cross]
    rw [h00, h01, mul_zero, sub_zero]
    positivity
  · set v : EuclideanSpace ℝ (Fin 2) := (halfPlanePoint x).1
    have hv : v ∈ H := (halfPlanePoint x).2
    have hv0 : v 0 = x 0 := by simp [v, val_halfPlanePoint hx]
    have hv1 : v 1 = x 1 := by simp [v, val_halfPlanePoint hx]
    obtain ⟨e₁, e₂⟩ := hsmall v hv
    have hX : X v = ρ * (Real.arctan (x 0) / π) := by simp only [X, hv0]
    simp only [← hX]
    refine ⟨⟨(hXρ v hv).1, (hXρ v hv).2.trans_le (min_le_left _ _)⟩,
      (hX0 v).trans (by rw [hv0]), Φ (X v) (v 1), rfl, ?_, fun h => ?_, fun h => ?_⟩
    · rw [← hv1]
      have hχ : ∀ y, |χ y| ≤ 1 := fun y => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
      have b₁ := abs_le.1 ((abs_mul _ _).le.trans
        (mul_le_mul (hχ (v 1 + 1 / 4)) e₁ (abs_nonneg _) zero_le_one))
      have b₂ := abs_le.1 ((abs_mul _ _).le.trans
        (mul_le_mul (hχ (v 1 - 1 / 4)) e₂ (abs_nonneg _) zero_le_one))
      have : η ≤ ε / 3 := min_le_left _ _
      rw [abs_lt]
      simp only [Φ]
      constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2]
    all_goals
      have hz : ∀ y : ℝ, 1 / 8 ≤ |y| → χ y = 0 := fun y hy =>
        χ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hy)
      have ho : χ (0 : ℝ) = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      simp only [Φ, hv1, h]
      norm_num [hz, ho, k]
      ring

end Canon.Skein

end
