/-
Tests for compact domains with collared boundary.
-/
import Canon.Lemmas.Links2.RegularDomain.FirstCoordinate
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.RadialShell
import Canon.Published2.CollaredDomain
import Canon.Published2.RegularDomain.Basic

/-!
# Tests for `Published2.CollaredDomain`

* Examples: the closed unit disc of the plane, whose boundary is a circle, and a closed annulus,
  whose boundary is two circles.
* Properties: the domain is a regular domain of the manifold and the closure of its interior, its
  boundary is compact, and at every boundary point it has a tangent half-space.
* Non-examples: a square, which has corners, and a segment.
-/

namespace Published2.CollaredDomainSanity

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

/-- To the right of a point with positive derivative a function is larger. -/
private theorem eventually_gt {f : ℝ → ℝ} {c : ℝ} (hf : HasDerivAt f c 0) (hc : 0 < c) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), f 0 < f s := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono _ fun s (hs : 0 < s) => hs.ne')
  filter_upwards [h.eventually (lt_mem_nhds hc), self_mem_nhdsWithin] with s hs hs'
  exact (slope_pos_iff_of_le (le_of_lt hs')).1 hs

section General

variable {ET HT EM HM : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {J : ModelWithCorners ℝ ET HT} {T : Type*} [TopologicalSpace T] [ChartedSpace HT T]
  [IsManifold J ∞ T] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The side of a point of the collar. -/
theorem collar_mem_iff (D : CollaredDomain J T I M) (p : T) (t : ℝ) :
    D.collar (p, t) ∈ D.carrier ↔ 0 ≤ t := by
  have h := D.isBicollarBounding_compl.2.2.2.2 p t
  rw [mem_compl_iff, ← not_le] at h
  exact not_iff_not.1 h

/-- The boundary of the domain is the level zero of the collar. -/
theorem frontier_eq (D : CollaredDomain J T I M) :
    frontier D.carrier = range fun p => D.collar (p, 0) := by
  rw [← frontier_compl, D.isBicollarBounding_compl.2.2.2.1]
  ext x
  constructor
  · rintro ⟨⟨p, t⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩

/-- The domain is the closure of its interior. -/
theorem closure_interior (D : CollaredDomain J T I M) :
    closure (interior D.carrier) = D.carrier := by
  have hc : IsClosed D.carrier := isOpen_compl_iff.1 D.isBicollarBounding_compl.2.2.1
  refine (closure_minimal interior_subset hc).antisymm fun x hx => ?_
  by_cases hi : x ∈ interior D.carrier
  · exact subset_closure hi
  obtain ⟨p, rfl⟩ := (frontier_eq D).subset ⟨subset_closure hx, hi⟩
  have hcont : Tendsto (fun t : ℝ => D.collar (p, t)) (𝓝[>] 0) (𝓝 (D.collar (p, 0))) :=
    ((D.isBicollarBounding_compl.1.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hcont (eventually_nhdsWithin_of_forall fun t ht => ?_)
  refine interior_maximal ?_ (D.isBicollarBounding_compl.1.isOpenMap _
    (isOpen_univ.prod (isOpen_Ioi (a := (0 : ℝ))))) ⟨(p, t), ⟨mem_univ _, ht⟩, rfl⟩
  rintro _ ⟨⟨q, s⟩, ⟨-, hs⟩, rfl⟩
  exact (collar_mem_iff D q s).2 (le_of_lt hs)

/-- The domain is a regular domain of the manifold. -/
theorem isRegularDomain {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (D : CollaredDomain J T (𝓡 n) N) : IsRegularDomain n D.carrier := by
  have hC := D.isBicollarBounding_compl.1
  refine ⟨isOpen_compl_iff.1 D.isBicollarBounding_compl.2.2.1, fun x hx => ?_⟩
  by_cases hi : x ∈ interior D.carrier
  · obtain ⟨e, he, hxe, heD, hpos⟩ :=
      Manifold.exists_mem_maximalAtlas_apply_zero_pos (n := n) isOpen_interior hi
    exact ⟨e, hxe, he, notMem_empty _, fun y hy => by
      simp [interior_subset (heD hy), (hpos y hy).le]⟩
  obtain ⟨p, rfl⟩ := (frontier_eq D).subset ⟨subset_closure hx, hi⟩
  have hL := hC (p, 0)
  have hV := hL.localInverse_open_source
  have hx0 : D.collar (p, 0) ∈ hL.localInverse.source := hL.localInverse_mem_source
  have hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (fun y => (hL.localInverse y).2) hL.localInverse.source :=
    contMDiff_snd.comp_contMDiffOn hL.localInverse_contMDiffOn
  obtain ⟨e, he, hxe, heV, hef⟩ := Manifold.exists_mem_maximalAtlas_apply_zero_eq (n := n)
    hV hx0 hf fun h0 => by
      have hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 n) (fun t : ℝ => D.collar (p, t)) 0 :=
        (hC.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
      have h1 := ((hf.contMDiffAt (hV.mem_nhds hx0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
        (0 : ℝ) hγ.hasMFDerivAt
      rw [h0] at h1
      have h2 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) 0 _ := h1.congr_of_eventuallyEq (by
        have ht : Tendsto (fun t : ℝ => (p, t)) (𝓝 0) (𝓝 (p, 0)) := by
          exact (continuous_const.prodMk continuous_id).tendsto 0
        filter_upwards [ht.eventually hL.localInverse_eventuallyEq_left] with t ht
        exact (congrArg Prod.snd ht).symm)
      exact zero_ne_one (α := ℝ) (DFunLike.congr_fun (h2.mfderiv.symm.trans mfderiv_id) (1 : ℝ))
  refine ⟨e, hxe, he, notMem_empty _, fun y hy => ?_⟩
  rw [hef y hy]
  conv_lhs => rw [← hL.localInverse_right_inv (heV hy)]
  simpa using collar_mem_iff D (hL.localInverse y).1 (hL.localInverse y).2

/-- The boundary is compact. -/
theorem compactSpace (D : CollaredDomain J T I M) : CompactSpace T := by
  have hc : IsClosed D.carrier := isOpen_compl_iff.1 D.isBicollarBounding_compl.2.2.1
  have he : Topology.IsEmbedding fun p : T => D.collar (p, 0) :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      D.isBicollarBounding_compl.1.contMDiff.continuous D.isBicollarBounding_compl.2.1
      D.isBicollarBounding_compl.1.isOpenMap).isEmbedding.comp (isEmbedding_prodMkLeft 0)
  refine ⟨(he.isCompact_iff).2 ?_⟩
  rw [image_univ, ← frontier_eq]
  exact D.isCompact_carrier.of_isClosed_subset isClosed_frontier hc.frontier_subset

/-- At every boundary point a domain in a vector space has a tangent half-space: a non-zero linear
functional `ℓ` such that the directions with `ℓ > 0` point into the domain and those with `ℓ < 0`
point out of it. -/
theorem exists_tangent_halfSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : CollaredDomain J T 𝓘(ℝ, F) F) {x : F} (hx : x ∈ frontier D.carrier) :
    ∃ ℓ : F →L[ℝ] ℝ, ℓ ≠ 0 ∧
      (∀ v, 0 < ℓ v → ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • v ∈ D.carrier) ∧
      ∀ v, ℓ v < 0 → ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • v ∉ D.carrier := by
  obtain ⟨p, rfl⟩ := (frontier_eq D).subset hx
  have hl := D.isBicollarBounding_compl.1 (p, 0)
  let h : F → ℝ := fun y => (hl.localInverse y).2
  have hh : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ h (D.collar (p, 0)) :=
    contMDiffAt_snd.comp _ hl.localInverse_contMDiffAt
  have hh' : DifferentiableAt ℝ h (D.collar (p, 0)) :=
    (contMDiffAt_iff_contDiffAt.1 hh).differentiableAt (by simp)
  have h0 : h (D.collar (p, 0)) = 0 := by
    simp only [h, hl.localInverse_left_inv hl.localInverse_mem_target]
  have hmem : ∀ᶠ y in 𝓝 (D.collar (p, 0)), y ∈ D.carrier ↔ 0 ≤ h y := by
    filter_upwards [hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source] with y hy
    conv_lhs => rw [← hl.localInverse_right_inv hy]
    exact collar_mem_iff D _ _
  have hray : ∀ v : F, Tendsto (fun s : ℝ => D.collar (p, 0) + s • v) (𝓝[>] 0)
      (𝓝 (D.collar (p, 0))) := fun v => by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun s : ℝ => D.collar (p, 0) + s • v := by fun_prop
    simpa using this.tendsto 0
  have hder : ∀ v : F, HasDerivAt (fun s : ℝ => h (D.collar (p, 0) + s • v))
      (fderiv ℝ h (D.collar (p, 0)) v) 0 := fun v => by
    have h1 : HasDerivAt (fun s : ℝ => D.collar (p, 0) + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (D.collar (p, 0))
    have h2 : HasFDerivAt h (fderiv ℝ h (D.collar (p, 0))) (D.collar (p, 0) + (0 : ℝ) • v) := by
      simpa using hh'.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  refine ⟨fderiv ℝ h (D.collar (p, 0)), fun hz => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have hc : DifferentiableAt ℝ (fun t : ℝ => D.collar (p, t)) 0 := by
      have : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (fun t : ℝ => D.collar (p, t)) 0 :=
        hl.contMDiffAt.comp (0 : ℝ) (contMDiffAt_const.prodMk contMDiffAt_id)
      exact (contMDiffAt_iff_contDiffAt.1 this).differentiableAt (by simp)
    have h1 : HasDerivAt (fun t : ℝ => h (D.collar (p, t))) 0 0 := by
      have := (hh'.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hc.hasDerivAt
      rwa [hz, _root_.zero_apply] at this
    have h2 : (fun t : ℝ => h (D.collar (p, t))) =ᶠ[𝓝 0] id := by
      have hc' : Tendsto (fun t : ℝ => ((p, t) : T × ℝ)) (𝓝 0) (𝓝 (p, 0)) :=
        (continuous_const.prodMk continuous_id).tendsto 0
      filter_upwards [hc'.eventually hl.localInverse_eventuallyEq_left] with t ht
      exact congrArg Prod.snd ht
    exact zero_ne_one (h1.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq h2))
  · filter_upwards [eventually_gt (hder v) hv, (hray v).eventually hmem] with s hs hs'
    exact hs'.2 (by simpa [h0] using hs.le)
  · filter_upwards [eventually_gt (hder v).neg (neg_pos.2 hv), (hray v).eventually hmem]
      with s hs hs'
    exact fun hD => (hs'.1 hD).not_gt (by simpa [h0] using hs)

end General

section Plane

/-- The distance of a shell about the origin. -/
private theorem norm_shellMap {h : ℝ → ℝ} (hh : ∀ t, 0 < h t) (q : Circle × ℝ) :
    ‖Manifold.shellMap 0 h q‖ = h q.2 := by
  rw [← Manifold.norm_shellMap_sub (w := 0) (hh q.2).le, sub_zero]

/-- The points of norm `h t` are those of the shell at height `t`. -/
private theorem exists_shellMap_eq {h : ℝ → ℝ} (hh : ∀ t, 0 < h t) {z : ℂ} {t : ℝ}
    (hz : ‖z‖ = h t) : ∃ u, Manifold.shellMap 0 h (u, t) = z := by
  refine ⟨⟨z / h t, ?_⟩, ?_⟩
  · simp [Submonoid.unitSphere, hz, abs_of_pos (hh t), (hh t).ne']
  · have : (h t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hh t).ne'
    simp only [Manifold.shellMap, zero_add]
    field_simp

/-- The frontier of a closed set with a collar, when the set without the level zero is open. -/
private theorem frontier_compl_eq {T : Type*} [TopologicalSpace T] {C : T × ℝ → ℂ} {D U : Set ℂ}
    (hC : Continuous C) (hD : IsClosed D) (hU : IsOpen U) (hUD : U ⊆ D)
    (hsub : D \ U ⊆ C '' (univ ×ˢ {0})) (hmem : ∀ p t, C (p, t) ∈ Dᶜ ↔ t < 0) :
    frontier Dᶜ = C '' (univ ×ˢ {0}) := by
  rw [frontier_compl]
  refine Subset.antisymm (fun z hz => hsub ⟨hD.frontier_subset hz, fun hzU =>
    hz.2 (interior_maximal hUD hU hzU)⟩) ?_
  rintro _ ⟨⟨p, t⟩, ⟨-, rfl⟩, rfl⟩
  refine ⟨subset_closure (not_not.1 fun h => lt_irrefl _ ((hmem p 0).1 h)), fun hi => ?_⟩
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, C (p, t) ∈ D :=
    ((hC.comp (continuous_const.prodMk continuous_id)).tendsto 0).eventually
      (mem_interior_iff_mem_nhds.1 hi)
  obtain ⟨t, ht, ht'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  exact (hmem p t).2 ht' ht

/-- The closed unit disc of the plane; its boundary is a circle. -/
def disc : CollaredDomain (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ where
  carrier := Metric.closedBall 0 1
  collar := Manifold.shellMap 0 fun t => Real.exp (-t)
  isCompact_carrier := isCompact_closedBall 0 1
  isBicollarBounding_compl := by
    have hp : ∀ t : ℝ, 0 < Real.exp (-t) := fun t => Real.exp_pos _
    have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := fun t => by
      simpa using (hasDerivAt_neg t).exp
    have hm : ∀ (z : Circle) (t : ℝ),
        Manifold.shellMap 0 (fun t => Real.exp (-t)) (z, t) ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ ↔
          t < 0 := fun z t => by
      rw [mem_compl_iff, mem_closedBall_zero_iff, norm_shellMap hp]
      simp
    refine ⟨Manifold.isLocalDiffeomorph_shellMap (by fun_prop) hp fun t => ?_,
      Manifold.injective_shellMap (fun s t h => neg_injective (Real.exp_injective h)) hp,
      Metric.isClosed_closedBall.isOpen_compl,
      frontier_compl_eq (Manifold.contMDiff_shellMap (by fun_prop)).continuous
        Metric.isClosed_closedBall Metric.isOpen_ball Metric.ball_subset_closedBall
        (fun z hz => ?_) hm, hm⟩
    · rw [(hd t).deriv]
      exact (neg_neg_of_pos (hp t)).ne
    · obtain ⟨u, rfl⟩ := exists_shellMap_eq (t := 0) hp (z := z) (by
        rw [Metric.closedBall_sdiff_ball, mem_sphere_zero_iff_norm] at hz
        simp [hz])
      exact ⟨(u, 0), ⟨mem_univ _, rfl⟩, rfl⟩

/-- The closed annulus `1 ≤ |z| ≤ 4`; its boundary is two circles. -/
def annulus : CollaredDomain (𝓡 1) (Circle ⊕ Circle) 𝓘(ℝ, ℂ) ℂ where
  carrier := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 4}
  collar q := Sum.elim (fun z => Manifold.shellMap 0 (fun t => 2 / (1 + Real.exp (-t))) (z, q.2))
    (fun z => Manifold.shellMap 0 (fun t => 2 * (1 + Real.exp (-t))) (z, q.2)) q.1
  isCompact_carrier := by
    refine (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset ?_ fun z hz => by simpa using hz.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  isBicollarBounding_compl := by
    have he : ∀ t : ℝ, 0 < Real.exp (-t) := fun t => Real.exp_pos _
    have hp : ∀ t : ℝ, 0 < 2 / (1 + Real.exp (-t)) := fun t => by positivity
    have hq : ∀ t : ℝ, 0 < 2 * (1 + Real.exp (-t)) := fun t => by positivity
    have hd : ∀ t : ℝ, HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-t)) t := fun t => by
      simpa using (hasDerivAt_neg t).exp.const_add 1
    have hdp : ∀ t : ℝ, deriv (fun t => 2 / (1 + Real.exp (-t))) t ≠ 0 := fun t => by
      rw [((hasDerivAt_const t (2 : ℝ)).fun_div (hd t) (by positivity)).deriv]
      have := he t
      exact (div_pos (by nlinarith) (by positivity)).ne'
    have hdq : ∀ t : ℝ, deriv (fun t => 2 * (1 + Real.exp (-t))) t ≠ 0 := fun t => by
      rw [((hd t).const_mul 2).deriv]
      have := he t
      nlinarith
    have hcp : ContDiff ℝ ∞ fun t : ℝ => 2 / (1 + Real.exp (-t)) :=
      contDiff_const.div (by fun_prop) fun t => by positivity
    have hcq : ContDiff ℝ ∞ fun t : ℝ => 2 * (1 + Real.exp (-t)) := by fun_prop
    have hlt : ∀ t : ℝ, 2 / (1 + Real.exp (-t)) < 2 := fun t => by
      rw [div_lt_iff₀ (by positivity)]
      linarith [he t]
    have hgt : ∀ t : ℝ, 2 < 2 * (1 + Real.exp (-t)) := fun t => by linarith [he t]
    have hm : ∀ (z : Circle ⊕ Circle) (t : ℝ),
        Sum.elim (fun z => Manifold.shellMap 0 (fun t => 2 / (1 + Real.exp (-t))) (z, t))
          (fun z => Manifold.shellMap 0 (fun t => 2 * (1 + Real.exp (-t))) (z, t)) z ∈
            {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 4}ᶜ ↔ t < 0 := by
      rintro (z | z) t
      · have h1 : 1 ≤ 2 / (1 + Real.exp (-t)) ↔ 0 ≤ t := by
          rw [le_div_iff₀ (by positivity), ← Left.neg_nonpos_iff, ← Real.exp_le_one_iff]
          constructor <;> intro h <;> linarith
        rw [Sum.elim_inl, mem_compl_iff, mem_ofPred_eq, norm_shellMap hp, h1,
          and_iff_left (by linarith [hlt t]), not_le]
      · have h1 : 2 * (1 + Real.exp (-t)) ≤ 4 ↔ 0 ≤ t := by
          rw [← Left.neg_nonpos_iff, ← Real.exp_le_one_iff]
          constructor <;> intro h <;> linarith
        rw [Sum.elim_inr, mem_compl_iff, mem_ofPred_eq, norm_shellMap hq, h1,
          and_iff_right (by linarith [hgt t]), not_le]
    have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun q : (Circle ⊕ Circle) × ℝ =>
        Sum.elim (fun z => Manifold.shellMap 0 (fun t => 2 / (1 + Real.exp (-t))) (z, q.2))
          (fun z => Manifold.shellMap 0 (fun t => 2 * (1 + Real.exp (-t))) (z, q.2)) q.1 := by
      rintro ⟨z | z, t⟩
      · exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map Sum.inl id) (w := (z, t))
          ((isLocalDiffeomorphAt_inl z).prodMap
            ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t))
          (Manifold.isLocalDiffeomorph_shellMap hcp hp hdp (z, t))
      · exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map Sum.inr id) (w := (z, t))
          ((isLocalDiffeomorphAt_inr z).prodMap
            ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t))
          (Manifold.isLocalDiffeomorph_shellMap hcq hq hdq (z, t))
    have hc : IsClosed {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 4} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    refine ⟨hl, ?_, hc.isOpen_compl, frontier_compl_eq hl.contMDiff.continuous hc
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const) : IsOpen {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 4})
      (fun z (hz : 1 < ‖z‖ ∧ ‖z‖ < 4) => ⟨hz.1.le, hz.2.le⟩) ?_ hm, hm⟩
    · have hi : ∀ {h : ℝ → ℝ}, (∀ s t, h s = h t → Real.exp (-s) = Real.exp (-t)) → Injective h :=
        fun hh s t e => neg_injective (Real.exp_injective (hh s t e))
      have hpi := Manifold.injective_shellMap (w := 0) (hi fun s t e => by
        rw [div_eq_div_iff (by positivity) (by positivity)] at e
        linarith) hp
      have hqi := Manifold.injective_shellMap (w := 0) (hi fun s t e => by linarith) hq
      have hne : ∀ p q : Circle × ℝ, Manifold.shellMap 0 (fun t => 2 / (1 + Real.exp (-t))) p ≠
          Manifold.shellMap 0 (fun t => 2 * (1 + Real.exp (-t))) q := fun p q e => by
        have := congrArg norm e
        rw [norm_shellMap hp, norm_shellMap hq] at this
        linarith [hlt p.2, hgt q.2]
      rintro ⟨z | z, t⟩ ⟨w | w, s⟩ e
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hpi e)
        rfl
      · exact absurd e (hne _ _)
      · exact absurd e.symm (hne _ _)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hqi e)
        rfl
    · rintro z ⟨⟨h1, h2⟩, h3⟩
      rcases h1.eq_or_lt with h1 | h1
      · obtain ⟨u, hu⟩ := exists_shellMap_eq hp (t := 0) (z := z) (by norm_num [← h1])
        exact ⟨(Sum.inl u, 0), ⟨mem_univ _, rfl⟩, hu⟩
      · have h4 : ‖z‖ = 4 := h2.antisymm (not_lt.1 fun h => h3 ⟨h1, h⟩)
        obtain ⟨u, hu⟩ := exists_shellMap_eq hq (t := 0) (z := z) (by norm_num [h4])
        exact ⟨(Sum.inr u, 0), ⟨mem_univ _, rfl⟩, hu⟩

variable {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {J : ModelWithCorners ℝ ET HT} {T : Type*} [TopologicalSpace T] [ChartedSpace HT T]
  [IsManifold J ∞ T]

/-- The levels `t ≥ 0` of the collar lie on the side of the domain. -/
theorem collar_one_mem (D : CollaredDomain (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ) (z : Circle) :
    D.collar (z, 1) ∈ D.carrier :=
  (collar_mem_iff D z 1).2 zero_le_one

/-- The closed upper half-plane has a smooth boundary, but it is not compact. -/
theorem not_halfPlane (D : CollaredDomain 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℂ) ℂ) : D.carrier ≠ {z | 0 ≤ z.im} := by
  intro hD
  obtain ⟨R, hR⟩ := D.isCompact_carrier.isBounded.exists_norm_le
  have h1 : ((|R| + 1 : ℝ) : ℂ) ∈ D.carrier := hD ▸ by simp
  have h2 := hR _ h1
  rw [Complex.norm_of_nonneg (by positivity)] at h2
  linarith [le_abs_self R]

/-- A closed square has corners, and so it is not the domain of any collar. -/
theorem not_square (D : CollaredDomain J T 𝓘(ℝ, ℂ) ℂ) :
    D.carrier ≠ {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ 1} := by
  intro hD
  have h0 : (0 : ℂ) ∈ frontier D.carrier := by
    refine ⟨subset_closure (by simp [hD]), fun hi => ?_⟩
    have h1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[<] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs'⟩ := ((h1.eventually (mem_interior_iff_mem_nhds.1 hi)).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    rw [hD] at hs
    exact absurd hs.1 (not_le.2 (by simpa using hs'))
  obtain ⟨ℓ, hℓ, hin, -⟩ := exists_tangent_halfSpace D h0
  have hpos : ∀ v : ℂ, 0 < ℓ v → 0 ≤ v.re ∧ 0 ≤ v.im := fun v hv => by
    obtain ⟨s, hs, hs'⟩ := ((hin v hv).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    rw [hD, zero_add] at hs
    obtain ⟨h1, -, h2, -⟩ := hs
    rw [Complex.smul_re, smul_eq_mul] at h1
    rw [Complex.smul_im, smul_eq_mul] at h2
    exact ⟨nonneg_of_mul_nonneg_right h1 hs', nonneg_of_mul_nonneg_right h2 hs'⟩
  set a := ℓ 1
  set b := ℓ Complex.I
  have hv : ∀ v : ℂ, ℓ v = v.re * a + v.im * b := fun v => by
    conv_lhs => rw [← Complex.re_add_im v]
    rw [map_add, show (v.re : ℂ) = v.re • (1 : ℂ) by simp,
      show (v.im : ℂ) * Complex.I = v.im • Complex.I by simp, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hℓ (ContinuousLinearMap.ext fun v => by simp [hv, ha, hb])
  have key : ∀ N : ℝ, 0 ≤ a + N * b ∧ 0 ≤ b - N * a := fun N =>
    hpos ⟨a + N * b, b - N * a⟩ (by rw [hv]; nlinarith)
  rcases eq_or_ne b 0 with hb | hb
  · have ha : a ≠ 0 := fun ha => by simp [ha, hb] at hab
    have := (key (1 / a)).2
    rw [hb, one_div_mul_cancel ha] at this
    linarith
  · have := (key (-(a + 1) / b)).1
    rw [div_mul_cancel₀ _ hb] at this
    linarith

/-- A segment has no interior, and so it is not the domain of any collar. -/
theorem not_segment (D : CollaredDomain J T 𝓘(ℝ, ℂ) ℂ) :
    D.carrier ≠ segment ℝ 0 1 := by
  intro hD
  have him : ∀ z ∈ D.carrier, z.im = 0 := fun z hz => by
    rw [hD, segment_eq_image] at hz
    obtain ⟨s, -, rfl⟩ := hz
    simp
  have hi : interior D.carrier = ∅ := eq_empty_of_forall_notMem fun z hz => by
    have h1 : Tendsto (fun s : ℝ => z + s * Complex.I) (𝓝[>] 0) (𝓝 z) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun s : ℝ => z + s * Complex.I := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨s, hs, hs'⟩ := ((h1.eventually (mem_interior_iff_mem_nhds.1 hz)).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h2 := him _ hs
    rw [Complex.add_im, him z (interior_subset hz)] at h2
    simp at h2
    exact hs'.ne' h2
  have h0 : (0 : ℂ) ∈ D.carrier := hD ▸ left_mem_segment ℝ 0 1
  rw [← closure_interior, hi, closure_empty] at h0
  exact h0

end Plane

end

end Published2.CollaredDomainSanity
