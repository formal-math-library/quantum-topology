/-
Tests for meridian classes.
-/
import Canon.Lemmas.ComplementaryLemmas.FourManifold.FibreCircle
import Canon.Lemmas.ComplementaryLemmas.FourManifold.TiltedPlanes
import Canon.Published3.FourManifold.MeridianClass
import Canon.Published3.Topology.PlaneChart
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Links3.FourManifold.CircleWinding

/-!
# Tests for `Published3.IsMeridianClass`

`CircleWinding.planes h` are the thickened parallel planes `ℂ × (h i)` of `ℂ²`.

* The class of the unit circle around the plane `ℂ × 0` is a meridian of it at every point; its
  inverse and the trivial element are not.
* The class of a circle around two parallel planes is no meridian of one of them.
* The coordinate planes of `ℂ²` have no meridian at the double point.
* The meridians at a point form a conjugacy class.
* If the surfaces have no double points and the thickening of one of them is a plane chart, a
  trivialised tubular neighbourhood, its meridians are the elements `Published3.meridianClasses` of
  this chart.
-/

namespace Published3.MeridianClassSanity

open CircleWinding FundamentalGroup Filter Topology ComplementaryLemmas.MeridianClass

/-- The meridian loop at the time `t`, through the point of the unit circle at this time. -/
theorem meridianLoop_eq {S M : Type*} (F : S × ℂ → M) (x : S) (r t : ℝ) :
    meridianLoop F x r t = F (x, r * (Circle.exp (2 * Real.pi * t) : ℂ)) := by
  have h : (2 * Real.pi * Complex.I * t : ℂ) = (2 * Real.pi * t : ℝ) * Complex.I := by
    push_cast
    ring
  rw [meridianLoop, h, Circle.coe_exp]

/-- Off the planes the second coordinate avoids the heights. -/
theorem snd_ne_of_planes {ι : Type*} (h : ι → ℂ) (i : ι) (y : ↥(coreUnion (planes h))ᶜ) :
    y.1.2 ≠ h i := fun hy =>
  y.2 (Set.mem_iUnion.2 ⟨i, y.1.1, Prod.ext rfl (by simp [planes, hy])⟩)

/-- Example: the class of the unit circle around the plane `ℂ × 0` is a meridian at every point. -/
theorem isMeridianClass_plane {p : ↥(coreUnion (planes fun _ : Unit => 0))ᶜ}
    {g : FundamentalGroup ↥(coreUnion (planes fun _ : Unit => 0))ᶜ p}
    (c : C(Circle, ↥(coreUnion (planes fun _ : Unit => 0))ᶜ))
    (hc : ∀ z : Circle, (c z : ℂ × ℂ) = (0, (z : ℂ))) (hg : RepresentsLoop g c) (x : ℂ) :
    IsMeridianClass (planes fun _ : Unit => 0) () x g := by
  have hm : ∀ v : ℂ × ℂ, v.2 ≠ 0 → v ∈ (coreUnion (planes fun _ : Unit => 0))ᶜ := by
    rintro v hv h
    obtain ⟨_, y, hy⟩ := Set.mem_iUnion.1 h
    exact hv (by rw [← hy]; simp [planes])
  have hid : planes (fun _ : Unit => (0 : ℂ)) () = id := funext fun ⟨a, b⟩ => by simp [planes]
  have hemb : IsOpenEmbedding (planes (fun _ : Unit => (0 : ℂ)) ()) := by
    rw [hid]
    exact (Homeomorph.refl (ℂ × ℂ)).isOpenEmbedding
  refine ⟨fun q _ => hemb.isLocalHomeomorph q, Eventually.of_forall ?_, ?_⟩
  · rintro q ⟨⟩ y hy
    obtain rfl := hemb.injective hy
    rfl
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  refine ⟨⟨fun z => ⟨(x, r * z), hm _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
    (Circle.coe_ne_zero z))⟩, by fun_prop⟩, fun t => ?_, hg.of_homotopic ⟨?_⟩⟩
  · rw [meridianLoop_eq]
    simp [planes]
  · have hpos : ∀ t : unitInterval, (((1 - t + t * r : ℝ)) : ℂ) ≠ 0 := fun t => by
      refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
      nlinarith [t.2.1, t.2.2, mul_nonneg t.2.1 hr.le]
    exact
      { toFun := fun q => ⟨((q.1 : ℝ) * x, ((1 - q.1 + q.1 * r : ℝ) : ℂ) * q.2),
          hm _ (mul_ne_zero (hpos q.1) (Circle.coe_ne_zero q.2))⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => Subtype.ext (by simp [hc])
        map_one_left := fun z => Subtype.ext (by simp) }

/-- Non-example: the inverse of the class of the unit circle is no meridian. -/
theorem not_isMeridianClass_inv {p : ↥(coreUnion (planes fun _ : Unit => 0))ᶜ}
    {g : FundamentalGroup ↥(coreUnion (planes fun _ : Unit => 0))ᶜ p}
    (c : C(Circle, ↥(coreUnion (planes fun _ : Unit => 0))ᶜ))
    (hc : ∀ z : Circle, (c z : ℂ × ℂ) = (0, (z : ℂ))) (hg : RepresentsLoop g c) (x : ℂ) :
    ¬ IsMeridianClass (planes fun _ : Unit => 0) () x g⁻¹ := by
  intro h
  obtain ⟨r, ⟨c', hc', h'⟩, hr⟩ := (h.representsLoop.and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  refine not_representsLoop_inv (m := 0) (m' := 0) (ρ := r) (ρ' := 1)
    (⟨fun y => y.1.2, by fun_prop⟩ : C(↥(coreUnion (planes fun _ : Unit => 0))ᶜ, ℂ))
    (snd_ne_of_planes _ ()) h' (fun z => ?_) (fun z => ?_) ?_ ?_
    (hg.inv (γ' := c.comp ⟨fun z => z⁻¹, by fun_prop⟩) fun z => rfl)
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    simp [hc', meridianLoop_eq, planes]
  · simp [hc]
  · simpa using hr.ne'
  · simp

/-- Non-example: the trivial element is no meridian of a plane. -/
theorem not_isMeridianClass_one {p : ↥(coreUnion (planes fun _ : Unit => 0))ᶜ} (x : ℂ) :
    ¬ IsMeridianClass (planes fun _ : Unit => 0) () x
      (1 : FundamentalGroup ↥(coreUnion (planes fun _ : Unit => 0))ᶜ p) := by
  intro h
  obtain ⟨r, ⟨c', hc', h'⟩, hr⟩ := (h.representsLoop.and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  refine norm_lt_of_representsLoop (m := 0) (m' := p.1.2) (ρ := r) (ρ' := 0)
    (⟨fun y => y.1.2, by fun_prop⟩ : C(↥(coreUnion (planes fun _ : Unit => 0))ᶜ, ℂ))
    (snd_ne_of_planes _ ()) h' ((representsLoop_const_iff p).2 ⟨Joined.refl p, rfl⟩) (fun z => ?_)
    (fun z => by simp) (by simpa using hr.ne') (by simpa using snd_ne_of_planes _ () p)
  obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
  simp [hc', meridianLoop_eq, planes]

/-- Non-example: the class of a circle around two parallel planes is no meridian of one of
them. -/
theorem not_isMeridianClass_both {p : ↥(coreUnion (planes fun i : Fin 2 => (i : ℂ)))ᶜ}
    {g : FundamentalGroup ↥(coreUnion (planes fun i : Fin 2 => (i : ℂ)))ᶜ p}
    (c : C(Circle, ↥(coreUnion (planes fun i : Fin 2 => (i : ℂ)))ᶜ))
    (hc : ∀ z : Circle, (c z : ℂ × ℂ) = (0, 2 * (z : ℂ))) (hg : RepresentsLoop g c) :
    ¬ IsMeridianClass (planes fun i : Fin 2 => (i : ℂ)) 0 0 g := by
  intro h
  obtain ⟨r, ⟨c', hc', h'⟩, hr, hr1⟩ := (h.representsLoop.and (Ioo_mem_nhdsGT one_pos)).exists
  refine norm_lt_of_representsLoop (a := 1) (m := 0) (m' := 0) (ρ := 2) (ρ' := r)
    (⟨fun y => y.1.2, by fun_prop⟩ : C(↥(coreUnion (planes fun i : Fin 2 => (i : ℂ)))ᶜ, ℂ))
    (by simpa using snd_ne_of_planes (fun i : Fin 2 => (i : ℂ)) 1) hg h' (fun z => ?_)
    (fun z => ?_) (by simp) (by simpa [abs_of_pos hr] using hr1)
  · simp [hc]
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    simp [hc', meridianLoop_eq, planes]

/-- Non-example: two planes that cross have no meridian at the double point. -/
theorem not_isMeridianClass_doublePoint
    {p : ↥(coreUnion fun b : Bool => (if b then Prod.swap else id : ℂ × ℂ → ℂ × ℂ))ᶜ}
    (g : FundamentalGroup
      ↥(coreUnion fun b : Bool => (if b then Prod.swap else id : ℂ × ℂ → ℂ × ℂ))ᶜ p) :
    ¬ IsMeridianClass (fun b : Bool => (if b then Prod.swap else id : ℂ × ℂ → ℂ × ℂ)) false 0
      g := by
  intro h
  obtain ⟨r, c, hc, -⟩ := h.representsLoop.exists
  refine (c (Circle.exp (2 * Real.pi * (0 : ℝ)))).2 (Set.mem_iUnion.2 ⟨true, r, ?_⟩)
  rw [hc]
  simp [meridianLoop]

section General

variable {ι : Type*} {S : ι → Type*} {M : Type*} [∀ i, TopologicalSpace (S i)]
  [TopologicalSpace M] {F : ∀ i, S i × ℂ → M}
  {i : ι} {x : S i} {p : ↥(coreUnion F)ᶜ} {g g' : FundamentalGroup ↥(coreUnion F)ᶜ p}

/-- **The small discs meet the surfaces in their centres only.** The small circles that represent a
meridian are meridian circles of the surface. -/
theorem eventually_isMeridianCircle (h : IsMeridianClass F i x g) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, IsMeridianCircle F ∅ i x r := by
  have h1 : ∀ᶠ v : ℂ in 𝓝 0, ∀ (j : ι) (y : S j), F j (y, 0) = F i (x, v) →
      (⟨j, y, 0⟩ : Σ j, S j × ℂ) = ⟨i, x, v⟩ :=
    (Continuous.tendsto' (by fun_prop) _ _ rfl : Tendsto (fun v : ℂ => (x, v)) (𝓝 0)
      (𝓝 (x, 0))).eventually h.eventually_eq
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  refine ⟨hr.1, fun _ _ => Set.notMem_empty _, fun v hv j y hy => ?_⟩
  have h3 := h2 (by simpa using hv.trans_lt hr.2) j y hy
  obtain rfl : j = i := congrArg Sigma.fst h3
  have h4 := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h3).2)
  exact ⟨h4.2.symm, by rw [h4.1]⟩

/-- If the points of a disc of the fibre over `x`, other than its centre, are not on the surfaces,
then the elements that its boundary circle represents are meridians. -/
theorem isMeridianClass_of_circle (h1 : IsLocalHomeomorphOn (F i) {(x, 0)})
    (h2 : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), ∀ (j : ι) (y : S j), F j (y, 0) = F i q →
      (⟨j, y, 0⟩ : Σ j, S j × ℂ) = ⟨i, q⟩)
    {R : ℝ} (hR : 0 < R) (hf : ContinuousOn (fun v : ℂ => F i (x, v)) (Metric.closedBall 0 R))
    (hn : ∀ v : ℂ, v ≠ 0 → ‖v‖ ≤ R → F i (x, v) ∉ coreUnion F) {c : C(Circle, ↥(coreUnion F)ᶜ)}
    (hc : ∀ z : Circle, (c z : M) = F i (x, R * z)) (hg : RepresentsLoop g c) :
    IsMeridianClass F i x g := by
  refine ⟨h1, h2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hmin : min R r = r := min_eq_right hr.2.le
  have hmax : max R r = R := max_eq_left hr.2.le
  obtain ⟨c', hc', hg'⟩ := exists_representsLoop_circle hR hr.1
    (hf.mono fun v hv => mem_closedBall_zero_iff.2 (hv.2.trans_eq hmax))
    (fun v hv hv' => hn v (norm_pos_iff.1 (hr.1.trans_le (hmin.symm.trans_le hv)))
      (hv'.trans_eq hmax)) hc hg
  exact ⟨c', fun t => by rw [hc', meridianLoop_eq], hg'⟩

/-- **Meridians exist.** At a point near which `F i` is a tubular neighbourhood that meets no other
sheet there is a meridian, if the complement of the surfaces is path connected. -/
theorem exists_isMeridianClass [PathConnectedSpace ↥(coreUnion F)ᶜ]
    (h1 : IsLocalHomeomorphOn (F i) {(x, 0)})
    (h2 : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), ∀ (j : ι) (y : S j), F j (y, 0) = F i q →
      (⟨j, y, 0⟩ : Σ j, S j × ℂ) = ⟨i, q⟩) (p : ↥(coreUnion F)ᶜ) :
    ∃ g : FundamentalGroup ↥(coreUnion F)ᶜ p, IsMeridianClass F i x g := by
  obtain ⟨e, he, hFe⟩ := h1 _ rfl
  have hx : Continuous fun v : ℂ => (x, v) := by fun_prop
  have h3 : ∀ᶠ v : ℂ in 𝓝 0, (x, v) ∈ e.source ∧ ∀ (j : ι) (y : S j), F j (y, 0) = F i (x, v) →
      (⟨j, y, 0⟩ : Σ j, S j × ℂ) = ⟨i, x, v⟩ :=
    (hx.tendsto' _ _ rfl).eventually ((e.open_source.eventually_mem he).and h2)
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
  have hR : 0 < ε / 2 := half_pos hε
  have h5 : ∀ v : ℂ, ‖v‖ ≤ ε / 2 → dist v 0 < ε := fun v hv => by
    rw [dist_zero_right]
    linarith
  have hf : ContinuousOn (fun v : ℂ => F i (x, v)) (Metric.closedBall 0 (ε / 2)) := by
    rw [hFe]
    exact e.continuousOn.comp hx.continuousOn fun v hv =>
      (h4 (h5 v (mem_closedBall_zero_iff.1 hv))).1
  have hn : ∀ v : ℂ, v ≠ 0 → ‖v‖ ≤ ε / 2 → F i (x, v) ∉ coreUnion F := fun v hv hv' hF => by
    obtain ⟨j, y, hy⟩ := Set.mem_iUnion.1 hF
    have h6 := (h4 (h5 v hv')).2 j y hy
    obtain rfl : j = i := congrArg Sigma.fst h6
    exact hv (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h6).2)).2.symm
  have hz : ∀ z : Circle, ‖((ε / 2 : ℝ) : ℂ) * z‖ = ε / 2 := fun z => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]
  let c : C(Circle, ↥(coreUnion F)ᶜ) :=
    ⟨fun z => ⟨F i (x, ((ε / 2 : ℝ) : ℂ) * z), hn _ (norm_pos_iff.1 (hR.trans_eq (hz z).symm))
      (hz z).le⟩, (hf.comp_continuous (by fun_prop) fun z =>
        mem_closedBall_zero_iff.2 (hz z).le).subtype_mk _⟩
  obtain ⟨q⟩ := PathConnectedSpace.joined p (c 1)
  exact ⟨(fundamentalGroupMulEquivOfPath q).symm (circleClass c),
    isMeridianClass_of_circle h1 h2 hR hf hn (fun z => rfl)
      ⟨q, MulEquiv.apply_symm_apply _ _⟩⟩

/-- Conjugates of a meridian are meridians. -/
theorem isMeridianClass_conj (h : IsMeridianClass F i x g)
    (a : FundamentalGroup ↥(coreUnion F)ᶜ p) : IsMeridianClass F i x (a * g * a⁻¹) :=
  ⟨h.isLocalHomeomorphOn, h.eventually_eq,
    h.representsLoop.mono fun _ ⟨c, hc, hg⟩ => ⟨c, hc, hg.conj a⟩⟩

/-- Two meridians at one point are conjugate. -/
theorem isConj_of_isMeridianClass (h : IsMeridianClass F i x g) (h' : IsMeridianClass F i x g') :
    IsConj g g' := by
  obtain ⟨r, ⟨c, hc, hg⟩, c', hc', hg'⟩ := (h.representsLoop.and h'.representsLoop).exists
  have e : c = c' := ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    exact Subtype.ext ((hc t).trans (hc' t).symm)
  exact hg.isConj (e ▸ hg')

/-- If the surfaces have no double points, then in a plane chart the meridians of a surface are the
elements that the unit circle of the normal fibre represents. -/
theorem isMeridianClass_iff_mem_meridianClasses
    (hinj : Function.Injective fun s : Σ j, S j => F s.1 (s.2, 0))
    (h : IsPlaneChart (coreUnion F) fun q : ℂ × S i => F i (q.2, q.1)) :
    IsMeridianClass F i x g ↔
      g ∈ meridianClasses (fun q : ℂ × S i => F i (q.2, q.1)) x (coreUnion F)ᶜ p := by
  have hne : ∀ v : ℂ, v ≠ 0 → F i (x, v) ∈ (coreUnion F)ᶜ := fun v hv hF =>
    hv ((h.mem_iff (v, x)).1 hF)
  have hcont : Continuous fun v : ℂ => F i (x, v) :=
    h.isOpenEmbedding.continuous.comp (by fun_prop : Continuous fun v : ℂ => (v, x))
  have hpos : ∀ (t : unitInterval) {r s : ℝ}, 0 < r → 0 < s →
      ((((1 - t) * r + t * s : ℝ)) : ℂ) ≠ 0 := fun t r s hr hs => by
    refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · simpa [← h0] using hr
    · nlinarith [mul_pos h0 hs, mul_nonneg (sub_nonneg.2 t.2.2) hr.le]
  -- circles of different radii are homotopic
  have key : ∀ {r s : ℝ} {c c' : C(Circle, ↥(coreUnion F)ᶜ)}, 0 < r → 0 < s →
      (∀ z : Circle, (c z : M) = F i (x, r * z)) → (∀ z : Circle, (c' z : M) = F i (x, s * z)) →
      RepresentsLoop g c → RepresentsLoop g c' := by
    intro r s c c' hr hs hc hc' hg
    refine hg.of_homotopic ⟨?_⟩
    exact
      { toFun := fun q => ⟨F i (x, (((1 - q.1) * r + q.1 * s : ℝ) : ℂ) * q.2),
          hne _ (mul_ne_zero (hpos q.1 hr hs) (Circle.coe_ne_zero q.2))⟩
        continuous_toFun := (hcont.comp (by fun_prop)).subtype_mk _
        map_zero_left := fun z => Subtype.ext (by simp [hc])
        map_one_left := fun z => Subtype.ext (by simp [hc']) }
  constructor
  · intro hg
    obtain ⟨r, ⟨c, hc, hg⟩, hr⟩ := (hg.representsLoop.and self_mem_nhdsWithin).exists
    refine ⟨⟨fun z => ⟨F i (x, z), hne _ (Circle.coe_ne_zero z)⟩,
      (hcont.comp (by fun_prop)).subtype_mk _⟩, fun z => rfl, key hr one_pos (fun z => ?_)
        (fun z => ?_) hg⟩
    · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      rw [hc, meridianLoop_eq]
    · simp
  · rintro ⟨c, hc, hg⟩
    have hcomp := h.isOpenEmbedding.comp (Homeomorph.prodComm (S i) ℂ).isOpenEmbedding
    have hemb : IsOpenEmbedding (F i) := hcomp
    refine ⟨fun q _ => hemb.isLocalHomeomorph q, Eventually.of_forall ?_, ?_⟩
    · rintro ⟨a, v⟩ j y hy
      have hm : F i (a, v) ∈ coreUnion F := by
        rw [← hy]
        exact Set.mem_iUnion.2 ⟨j, y, rfl⟩
      obtain rfl : v = 0 := (h.mem_iff (v, a)).1 hm
      have e := congrArg (fun s : Σ j, S j => (⟨s.1, s.2, 0⟩ : Σ j, S j × ℂ))
        (@hinj ⟨j, y⟩ ⟨i, a⟩ hy)
      exact e
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    refine ⟨⟨fun z => ⟨F i (x, r * z), hne _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
      (Circle.coe_ne_zero z))⟩, (hcont.comp (by fun_prop)).subtype_mk _⟩, fun t => ?_,
        key one_pos hr (fun z => ?_) (fun z => rfl) hg⟩
    · rw [meridianLoop_eq]
      rfl
    · simp [hc]

end General

/-- The two surfaces are the coordinate planes. -/
theorem mem_coreUnion_tiltedPlanes {v : ℂ × ℂ} :
    v ∈ coreUnion tiltedPlanes ↔ v.1 = 0 ∨ v.2 = 0 := by
  constructor
  · intro h
    obtain ⟨b, y, rfl⟩ := Set.mem_iUnion.1 h
    cases b <;> simp [tiltedPlanes]
  · rintro (h | h)
    · exact Set.mem_iUnion.2 ⟨true, v.2, Prod.ext h.symm rfl⟩
    · exact Set.mem_iUnion.2 ⟨false, v.1, Prod.ext (add_zero _) h.symm⟩

/-- Example: a plane that crosses another plane has a meridian at each of its simple points. -/
theorem isMeridianClass_tiltedPlanes {x : ℂ} {R : ℝ} (hR : 0 < R) (hx : R < ‖x‖)
    {p : ↥(coreUnion tiltedPlanes)ᶜ} {g : FundamentalGroup ↥(coreUnion tiltedPlanes)ᶜ p}
    (c : C(Circle, ↥(coreUnion tiltedPlanes)ᶜ))
    (hc : ∀ z : Circle, (c z : ℂ × ℂ) = (x + R * z, R * (z : ℂ))) (hg : RepresentsLoop g c) :
    IsMeridianClass tiltedPlanes false x g := by
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hR.trans hx)
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (x, 0), q.1 + q.2 ≠ 0 :=
    (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds (by simpa using hx0)
  refine isMeridianClass_of_circle ((isLocalHomeomorph_tiltedPlanes _).isLocalHomeomorphOn.mono
    (Set.subset_univ _)) (h1.mono fun q hq j y hy => ?_) hR
    ((isLocalHomeomorph_tiltedPlanes _).continuous.comp (by fun_prop)).continuousOn
    (fun v hv hvR hF => ?_) (fun z => by simp [hc, tiltedPlanes]) hg
  · cases j
    · obtain ⟨h2, h3⟩ := Prod.mk.inj (by simpa [tiltedPlanes] using hy : (y, (0 : ℂ)) = _)
      exact congrArg _ (Prod.ext (by simpa [← h3] using h2) h3)
    · exact absurd (congrArg Prod.fst hy).symm (by simpa [tiltedPlanes] using hq)
  · rcases mem_coreUnion_tiltedPlanes.1 hF with h2 | h2
    · have h3 : x + v = 0 := h2
      rw [eq_neg_of_add_eq_zero_left h3, norm_neg] at hx
      exact absurd hvR (not_le.2 hx)
    · exact hv (by simpa [tiltedPlanes] using h2)

/-- Non-example: if the double point is removed from the second plane, then the small circles over
it still run round both planes, and they give no meridian. -/
theorem not_isMeridianClass_puncturedPlanes {p : ↥(coreUnion puncturedPlanes)ᶜ}
    (g : FundamentalGroup ↥(coreUnion puncturedPlanes)ᶜ p) :
    ¬ IsMeridianClass puncturedPlanes false ⟨0, by simp⟩ g := by
  intro h
  have h1 : Tendsto (fun y : ℂ => ((⟨-y, by simp⟩, y) : {y : ℂ // false = true → y ≠ 0} × ℂ))
      (𝓝[≠] 0) (𝓝 (⟨0, by simp⟩, 0)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨y, h2, hy⟩ := ((h1.eventually h.eventually_eq).and self_mem_nhdsWithin).exists
  exact absurd (congrArg Sigma.fst (h2 true ⟨y, fun _ => hy⟩
    (by simp [puncturedPlanes, tiltedPlanes]))) (by simp)

/-- Non-example: if the circles of the fibres wind twice round the plane, then they give no
meridian. -/
theorem not_isMeridianClass_doubledPlane {p : ↥(coreUnion fun _ : Unit => doubledPlane)ᶜ}
    (g : FundamentalGroup ↥(coreUnion fun _ : Unit => doubledPlane)ᶜ p) :
    ¬ IsMeridianClass (fun _ : Unit => doubledPlane) () 0 g := by
  intro h
  obtain ⟨e, he, hFe⟩ := h.isLocalHomeomorphOn _ rfl
  have h1 : ∀ a : ℂ, Tendsto (fun v : ℂ => ((0 : ℂ), a * v)) (𝓝[≠] 0) (𝓝 (0, 0)) := fun a =>
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have h2 := e.open_source.eventually_mem he
  obtain ⟨v, ⟨h3, h4⟩, hv⟩ :=
    ((((h1 1).eventually h2).and ((h1 (-1)).eventually h2)).and self_mem_nhdsWithin).exists
  have h5 := e.injOn h3 h4 (by simp [← hFe, doubledPlane])
  exact hv (self_eq_neg.1 (by simpa using congrArg Prod.snd h5))

end Published3.MeridianClassSanity
