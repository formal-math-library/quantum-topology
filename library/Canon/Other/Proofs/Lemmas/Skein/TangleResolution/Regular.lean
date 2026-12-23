import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.BandWithin
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.LocalReparam
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash

/-!
# Regular shadows of vertically framed tangles

Through every point of a vertically framed tangle over the interior of the surface runs a branch:
a smooth curve in the tangle, immersed on the surface, which covers the tangle near the point.
The shadow of the tangle is regular when its double points are finitely many, lie in the interior
and are crossed transversally by exactly two branches. This is told by the points alone.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (T : Tangle F)

/-- The points of the surface under two points of the tangle. -/
def shadowCrossings : Set F :=
  {x | ∃ y ∈ T.image, ∃ z ∈ T.image, y ≠ z ∧ y.1 = x ∧ z.1 = x}

/-- A curve in the thickening that runs inside the tangle near time zero, where it passes `y`. -/
structure IsCurveThrough (c : ℝ → F × ℝ) (y : F × ℝ) : Prop where
  smooth : ∀ᶠ u in 𝓝 0, ContMDiffAt 𝓘(ℝ) thickeningModel ∞ c u
  zero : c 0 = y
  eventually_mem : ∀ᶠ u in 𝓝 0, c u ∈ T.image

/-- The velocity at time zero of the shadow of a curve in the thickening. -/
def shadowVelocityZero (c : ℝ → F × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  curveVelocity (𝓡∂ 2) (fun u => (c u).1) 0

/-- The framed path of a component: a loop or an arc. -/
def compPath : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → FramedPoint F := Sum.elim T.loop T.arc

/-- The times of a component at which it lies over the interior of the surface. -/
def innerTimes : Fin T.numLoops ⊕ Fin T.numArcs → Set ℝ :=
  Sum.elim (fun _ => univ) fun _ => Ioo 0 1

/-- Above `x`, an interior point, two branches of the tangle cross transversally and there is
nothing else. -/
structure IsTransverseAt (x : F) : Prop where
  interior : (𝓡∂ 2).IsInteriorPoint x
  noTriple : ∀ y ∈ T.image, ∀ z ∈ T.image, ∀ w ∈ T.image, y.1 = x → z.1 = x → w.1 = x →
    y = z ∨ y = w ∨ z = w
  independent : ∀ y ∈ T.image, ∀ z ∈ T.image, y ≠ z → y.1 = x → z.1 = x →
    ∃ c d, T.IsCurveThrough c y ∧ T.IsCurveThrough d z ∧
      LinearIndependent ℝ ![shadowVelocityZero c, shadowVelocityZero d]

/-- The tangle is vertically framed and its shadow has finitely many double points, all in the
interior and transversal. -/
structure IsRegular : Prop where
  isVertical : T.IsVertical
  finite : T.shadowCrossings.Finite
  transverse : ∀ x ∈ T.shadowCrossings, T.IsTransverseAt x

/-- A smooth curve in the tangle which is immersed on the surface at time zero and covers the
tangle near its point there. -/
structure IsBranch (γ : ℝ → F × ℝ) (y : F × ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ) thickeningModel ∞ γ
  zero : γ 0 = y
  mem : ∀ u, γ u ∈ T.image
  immersed : shadowVelocityZero γ ≠ 0
  covers : ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝[T.image] y, ∃ u, |u| < ε ∧ γ u = z

variable {T}

/-- The points of a tangle are those of its components. -/
lemma mem_image_iff_componentImage {y : F × ℝ} :
    y ∈ T.image ↔ ∃ k, y ∈ T.componentImage k := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact exists_componentImage_of_mem_support hx
  · rintro ⟨i | i, h⟩
    · obtain ⟨t, rfl⟩ := h
      exact ⟨_, .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩), rfl⟩
    · obtain ⟨t, ht, rfl⟩ := h
      exact ⟨_, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩), rfl⟩

/-- A band with vertical vector has an immersed shadow. -/
lemma shadowVelocityZero_ne_zero {P : ℝ → FramedPoint F} {c : ℝ} (hc : c ≠ 0)
    (h : IsBandWithinAt P univ 0) (hv : (P 0).vector = (0, c)) :
    shadowVelocityZero (fun u => (P u).proj) ≠ 0 := by
  obtain ⟨v, hd, hi⟩ := h.2
  have h1 := fst_ne_zero_of_linearIndependent hc (hv ▸ hi)
  have hd' := hasMFDerivWithinAt_univ.1 hd
  have e := (HasMFDerivAt.comp (0 : ℝ) (g := Prod.fst) (hasMFDerivAt_fst _) hd').mfderiv
  rw [shadowVelocityZero, curveVelocity]
  exact fun h0 => h1 ((DFunLike.congr_fun e (1 : ℝ)).symm.trans h0)

variable [T2Space F]

omit [T2Space F] in
/-- The points of a tangle form a compact set. -/
lemma isCompact_image : IsCompact T.image := by
  have : T.image = ⋃ k, T.componentImage k := by
    ext y; simp [mem_image_iff_componentImage]
  rw [this]
  refine isCompact_iUnion fun k => ?_
  rcases k with i | i
  · exact Periodic.compact_of_continuous (T.closedPart.periodic_curve i) one_ne_zero
      (T.closedPart.contMDiff_curve i).continuous
  · exact isCompact_Icc.image_of_continuousOn (T.contMDiffOn_arcCurve i).continuousOn

/-- Other components keep away from a point of one component. -/
lemma eventually_componentImage {k : Fin T.numLoops ⊕ Fin T.numArcs} {y : F × ℝ}
    (hy : y ∈ T.componentImage k) : ∀ᶠ z in 𝓝[T.image] y, z ∈ T.componentImage k := by
  have hcl : IsClosed (⋃ l ∈ ({k}ᶜ : Set _), T.componentImage l) :=
    (toFinite _).isClosed_biUnion fun l _ => T.isClosed_componentImage l
  have hny : y ∉ ⋃ l ∈ ({k}ᶜ : Set _), T.componentImage l := fun h => by
    obtain ⟨l, hl, h'⟩ := mem_iUnion₂.1 h
    exact hl (T.componentImage_unique h' hy)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hny)]
    with z hz hz'
  obtain ⟨l, hl⟩ := mem_image_iff_componentImage.1 hz
  by_contra hne
  exact hz' (mem_iUnion₂.2 ⟨l, fun e => hne (e ▸ hl), hl⟩)

/-- A loop has a branch through each of its points. -/
lemma exists_branch_loop (hT : T.IsVertical) (i : Fin T.numLoops) (t₀ : ℝ) :
    ∃ γ, T.IsBranch γ (T.loop i t₀).proj ∧ ∃ r > (0 : ℝ), ∀ u, |u| ≤ r →
      t₀ + u ∈ T.innerTimes (.inl i) ∧ γ u = (T.compPath (.inl i) (t₀ + u)).proj := by
  obtain ⟨c, hc, hv⟩ := hT.loop i t₀
  have hsm : ContMDiff 𝓘(ℝ) thickeningModel ∞ fun u => (T.loop i (t₀ + 1 * u)).proj :=
    (T.closedPart.contMDiff_curve i).comp (contDiff_const.add
      (contDiff_const.mul contDiff_id)).contMDiff
  refine ⟨fun u => (T.loop i (t₀ + 1 * u)).proj, ⟨hsm, by simp, fun u => ?_, ?_, fun ε hε => ?_⟩,
    1, one_pos, fun u _ => ⟨mem_univ _, by simp [compPath]⟩⟩
  · exact mem_image_iff_componentImage.2 ⟨.inl i, mem_range_self _⟩
  · refine shadowVelocityZero_ne_zero hc.ne' ((T.isBandWithinAt_loop i _).comp_affine one_ne_zero
      (mapsTo_univ _ _)) ?_
    simpa using hv
  · obtain ⟨R, hR, hyR, hnear⟩ := T.closedPart.exists_isClosed_remote i t₀ hε
    have hk : (T.loop i t₀).proj ∈ T.componentImage (.inl i) := mem_range_self (f := fun t =>
      T.closedPart.curve i t) t₀
    filter_upwards [eventually_componentImage hk,
      nhdsWithin_le_nhds (hR.isOpen_compl.mem_nhds hyR)] with z ⟨w, hw⟩ hzR
    rw [← hw] at hzR
    obtain ⟨-, k, hkε⟩ := hnear i w hzR
    refine ⟨w + k - t₀, hkε, ?_⟩
    show T.closedPart.curve i _ = z
    rw [show t₀ + 1 * (w + k - t₀) = w + k by ring, ← hw]
    simpa using (T.closedPart.periodic_curve i).int_mul k w

/-- An arc has a branch through each of its inner points. -/
lemma exists_branch_arc (hT : T.IsVertical) (i : Fin T.numArcs) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) : ∃ γ, T.IsBranch γ (T.arc i t₀).proj ∧ ∃ r > (0 : ℝ), ∀ u,
      |u| ≤ r → t₀ + u ∈ T.innerTimes (.inr i) ∧ γ u = (T.compPath (.inr i) (t₀ + u)).proj := by
  obtain ⟨r, hr, h0, h1⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r ≤ t₀ ∧ 3 * r ≤ 1 - t₀ := by
    have := lt_min ht₀.1 (sub_pos.2 ht₀.2)
    exact ⟨min t₀ (1 - t₀) / 3, by positivity, by linarith [min_le_left t₀ (1 - t₀)],
      by linarith [min_le_right t₀ (1 - t₀)]⟩
  obtain ⟨c, hc, hv⟩ := hT.arc i t₀ (Ioo_subset_Icc_self ht₀)
  set ρ : ℝ → ℝ := fun u => t₀ + r * Torus.squash (u / r) with hρ
  have hρs : ContDiff ℝ ∞ ρ :=
    contDiff_const.add (contDiff_const.mul (Torus.contDiff_squash.comp (contDiff_id.div_const r)))
  have hρm : ∀ u, ρ u ∈ Ioo (0 : ℝ) 1 := fun u => by
    obtain ⟨a, b⟩ := abs_lt.1 (Torus.squash_abs_lt (u / r))
    constructor <;> simp only [hρ] <;> nlinarith
  have hρe : ∀ u, |u| ≤ r → ρ u = t₀ + 1 * u := fun u hu => by
    simp only [hρ]
    rw [Torus.squash_eq_self (by rw [abs_div, abs_of_pos hr]; exact (div_le_one hr).2 hu)]
    field_simp
  have hsm : ContMDiff 𝓘(ℝ) thickeningModel ∞ fun u => (T.arc i (ρ u)).proj :=
    ((T.contMDiffOn_arcCurve i).comp_contMDiff hρs.contMDiff fun u =>
      Ioo_subset_Icc_self (hρm u) :)
  refine ⟨_, ⟨hsm, by simp [hρe 0 (by simpa using hr.le)], fun u => ?_, ?_, fun ε hε => ?_⟩,
    r, hr, fun u hu => ⟨?_, by simp [compPath, hρe u hu]⟩⟩
  · exact mem_image_iff_componentImage.2
      ⟨.inr i, mem_image_of_mem _ (Ioo_subset_Icc_self (hρm u))⟩
  · have hb : IsBandWithinAt (fun u => T.arc i (t₀ + 1 * u)) univ 0 := by
      have h := ((T.isBandWithinAt_arc i (Ioo_subset_Icc_self ht₀)).mono_of_mem_nhdsWithin
        (s' := univ) (nhdsWithin_le_nhds (Icc_mem_nhds ht₀.1 ht₀.2)))
      exact IsBandWithinAt.comp_affine (a := t₀) (d := 1) (by simpa using h) one_ne_zero
        (mapsTo_univ _ _)
    refine shadowVelocityZero_ne_zero hc.ne' (hb.congr ?_ ?_) ?_
    · rw [nhdsWithin_univ]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with u hu
      rw [hρe u (by simpa using (Metric.mem_ball.1 hu).le)]
    · rw [hρe 0 (by simpa using hr.le)]
    · simpa [hρe 0 (by simpa using hr.le)] using hv
  · have hy : T.arcCurve i t₀ ∉ T.arcCurve i '' (Icc 0 1 \ Metric.ball t₀ (min ε r)) := by
      rintro ⟨w, ⟨hw, hw'⟩, e⟩
      exact hw' (by rw [T.injOn_arcCurve i hw (Ioo_subset_Icc_self ht₀) e]
                    exact Metric.mem_ball_self (lt_min hε hr))
    have hcl : IsClosed (T.arcCurve i '' (Icc 0 1 \ Metric.ball t₀ (min ε r))) :=
      ((isCompact_Icc.diff Metric.isOpen_ball).image_of_continuousOn
        ((T.contMDiffOn_arcCurve i).continuousOn.mono sdiff_subset)).isClosed
    filter_upwards [eventually_componentImage (k := .inr i)
        (mem_image_of_mem _ (Ioo_subset_Icc_self ht₀)),
      nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hy)] with z ⟨w, hw, e⟩ hz
    have hb : |w - t₀| < min ε r := by
      by_contra hb
      exact hz ⟨w, ⟨hw, fun h => hb (by simpa [Real.dist_eq] using h)⟩, e⟩
    refine ⟨w - t₀, hb.trans_le (min_le_left _ _), ?_⟩
    rw [hρe _ (hb.le.trans (min_le_right _ _))]
    simpa [arcCurve] using e
  · obtain ⟨a, b⟩ := abs_le.1 hu
    constructor <;> linarith

/-- Through every point of a vertically framed tangle over the interior runs a branch. -/
lemma exists_branch (hT : T.IsVertical) {y : F × ℝ} (hy : y ∈ T.image)
    (hi : (𝓡∂ 2).IsInteriorPoint y.1) : ∃ γ k t₀, T.IsBranch γ y ∧
      (T.compPath k t₀).proj = y ∧ ∃ r > (0 : ℝ), ∀ u, |u| ≤ r →
        t₀ + u ∈ T.innerTimes k ∧ γ u = (T.compPath k (t₀ + u)).proj := by
  obtain ⟨x, hx | hx, rfl⟩ := hy
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨γ, h, h'⟩ := exists_branch_loop hT i t
    exact ⟨γ, .inl i, t, h, rfl, h'⟩
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      refine (exists_endTime_eq ht).resolve_right ?_
      rintro ⟨b, rfl⟩
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
        (T.isTangleBand.end_boundary i b)
    obtain ⟨γ, h, h'⟩ := exists_branch_arc hT i ht'
    exact ⟨γ, .inr i, t, h, rfl, h'⟩

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The shadow of a smooth curve in the thickening is smooth. -/
lemma contMDiffAt_fst_comp {c : ℝ → F × ℝ} {u : ℝ}
    (h : ContMDiffAt 𝓘(ℝ) thickeningModel ∞ c u) :
    ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ (fun v => (c v).1) u :=
  contMDiff_fst.contMDiffAt.comp u h

omit [T2Space F] in
/-- A curve in the tangle moves on the surface along the branch through its point. -/
lemma IsBranch.exists_smul {γ c : ℝ → F × ℝ} {y : F × ℝ} (h : T.IsBranch γ y)
    (hc : T.IsCurveThrough c y) :
    ∃ k : ℝ, shadowVelocityZero c = k • shadowVelocityZero γ := by
  have hv : curveVelocity thickeningModel γ 0 ≠ 0 := fun h0 => h.immersed <| by
    have e := (HasMFDerivAt.comp (0 : ℝ) (g := Prod.fst) (f := γ) (hasMFDerivAt_fst _)
      (h.smooth.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    refine (DFunLike.congr_fun e (1 : ℝ)).trans ?_
    show (mfderiv 𝓘(ℝ) thickeningModel γ 0 (1 : ℝ)).1 = 0
    rw [curveVelocity] at h0
    rw [h0]
    rfl
  obtain ⟨ψ, hψ, hleft⟩ := exists_contMDiffAt_leftInverse h.smooth hv
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hleft
  rw [h.zero] at hψ
  have hcont : Tendsto c (𝓝 0) (𝓝[T.image] y) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hc.zero] using hc.smooth.self_of_nhds.continuousAt.tendsto,
      hc.eventually_mem⟩
  have heq : c =ᶠ[𝓝 0] γ ∘ (ψ ∘ c) := by
    filter_upwards [hcont.eventually (h.covers ε hε)] with v ⟨u, hu, e⟩
    show c v = γ (ψ (c v))
    rw [← e, hball (by simpa [Real.dist_eq] using hu)]
  have hu : ContDiffAt ℝ ∞ (ψ ∘ c) 0 := contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp 0 (by rw [hc.zero]; exact hψ) hc.smooth.self_of_nhds)
  have h0 : (ψ ∘ c) 0 = 0 := by
    show ψ (c 0) = 0
    rw [hc.zero, ← h.zero]
    exact hleft.self_of_nhds
  refine ⟨deriv (ψ ∘ c) 0, ?_⟩
  have he : (fun v => (c v).1) =ᶠ[𝓝 0] (fun v => (γ v).1) ∘ (ψ ∘ c) := heq.fun_comp Prod.fst
  have hcomp := curveVelocity_comp (I := 𝓡∂ 2) (γ := fun v => (γ v).1) (h := ψ ∘ c) (t := (0 : ℝ))
    ((contMDiffAt_fst_comp (h.smooth _)).mdifferentiableAt (by simp))
    (hu.differentiableAt (by simp))
  rw [shadowVelocityZero, shadowVelocityZero, curveVelocity, he.mfderiv_eq]
  simp only [curveVelocity] at hcomp
  rw [h0] at hcomp
  exact hcomp

omit [T2Space F] in
/-- At a transversal double point the two branches have independent velocities. -/
lemma IsTransverseAt.linearIndependent {x : F} (h : T.IsTransverseAt x) {γ₁ γ₂ : ℝ → F × ℝ}
    {y z : F × ℝ} (h₁ : T.IsBranch γ₁ y) (h₂ : T.IsBranch γ₂ z) (hne : y ≠ z) (hy : y.1 = x)
    (hz : z.1 = x) :
    LinearIndependent ℝ ![shadowVelocityZero γ₁, shadowVelocityZero γ₂] := by
  obtain ⟨c, d, hc, hd, hli⟩ :=
    h.independent y (h₁.zero ▸ h₁.mem 0) z (h₂.zero ▸ h₂.mem 0) hne hy hz
  obtain ⟨k, hk⟩ := h₁.exists_smul hc
  obtain ⟨l, hl⟩ := h₂.exists_smul hd
  rw [hk, hl, LinearIndependent.pair_iff] at hli
  have hk0 : k ≠ 0 := by rintro rfl; simpa using hli 1 0 (by simp)
  have hl0 : l ≠ 0 := by rintro rfl; simpa using hli 0 1 (by simp)
  refine LinearIndependent.pair_iff.2 fun a b e => ?_
  obtain ⟨ha, hb⟩ := hli (a / k) (b / l) (by
    rw [smul_smul, smul_smul, div_mul_cancel₀ a hk0, div_mul_cancel₀ b hl0]; exact e)
  exact ⟨by simpa [hk0] using ha, by simpa [hl0] using hb⟩

end Canon.Skein.Tangle

end
