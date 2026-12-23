import Canon.Other.Proofs.Lemmas.Topology.Flow.Attractor

/-!
# The orbits leaving a linear rest point

An orbit tends backwards to a linear rest point exactly when it is that point or meets the
expanded factor, so the attractor of a flow consists of the sinks and of the orbits that tend
backwards to saddles.
-/

open Set Filter Topology Metric
open scoped Topology

namespace Canon.FlowAttractor

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {p : M} {Eu Es : Type*}
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [NormedAddCommGroup Es] [NormedSpace ℝ Es]

namespace LinearRestPoint

variable (ψ : LinearRestPoint φ p Eu Es)

/-- The rest point is fixed. -/
theorem map_self (ψ : LinearRestPoint φ p Eu Es) (t : ℝ) : φ t p = p := by
  have h : ∀ s : ℝ, 0 ≤ s → φ s p = p := fun s hs => by
    have := ψ.map_flow 0 0 s hs (by simp [ψ.radius_pos.le]) (by simp [ψ.radius_pos.le])
    simpa [Prod.mk_zero_zero, ψ.map_zero] using this
  rcases le_total 0 t with ht | ht
  · exact h t ht
  · conv_lhs => rw [← h (-t) (by linarith)]
    rw [← φ.map_add, add_neg_cancel, φ.map_zero_apply]

/-- Backwards, the flow contracts the expanded factor. -/
theorem map_neg_toFun {a : Eu} (ha : ‖a‖ ≤ ψ.radius) {s : ℝ} (hs : 0 ≤ s) :
    φ (-s) (ψ.toFun (a, 0)) = ψ.toFun (Real.exp (-s) • a, 0) := by
  have h := ψ.map_flow (Real.exp (-s) • a) 0 s hs ?_ (by simp [ψ.radius_pos.le])
  · rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, smul_zero] at h
    rw [← h, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp (-s)),
      mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact ha

/-- The orbits in the expanded factor tend backwards to the rest point. -/
theorem tendsto_atBot_toFun {a : Eu} (ha : ‖a‖ ≤ ψ.radius) :
    Tendsto (fun t => φ t (ψ.toFun (a, 0))) atBot (𝓝 p) := by
  have h : Tendsto (fun t : ℝ => ψ.toFun (Real.exp t • a, (0 : Es))) atBot (𝓝 p) := by
    have h0 := ((Real.tendsto_exp_atBot.smul_const a).prodMk_nhds
      (tendsto_const_nhds (x := (0 : Es))))
    rw [zero_smul, Prod.mk_zero_zero] at h0
    have := (ψ.isOpenEmbedding.continuous.tendsto 0).comp h0
    rwa [ψ.map_zero] at this
  refine h.congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  simpa using (ψ.map_neg_toFun ha (neg_nonneg.2 ht)).symm

/-- An orbit tending backwards to the rest point meets the expanded factor. -/
theorem exists_eq_of_tendsto_atBot {x : M} (hx : Tendsto (fun t => φ t x) atBot (𝓝 p)) :
    ∃ T a, ‖a‖ ≤ ψ.radius ∧ φ T x = ψ.toFun (a, 0) := by
  obtain ⟨T, hT⟩ := eventually_atBot.1
    (hx.eventually (ψ.box_mem_nhds (half_pos ψ.radius_pos) ψ.radius_pos))
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hT T le_rfl
  rw [mem_ball_zero_iff] at ha hb
  dsimp only at ha hb
  refine ⟨T, a, by linarith [ψ.radius_pos], ?_⟩
  rcases eq_or_ne b 0 with rfl | hne
  · exact hab.symm
  exfalso
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hne
  set s := Real.log (2 * ψ.radius / ‖b‖) with hs
  have hs0 : 0 ≤ s := Real.log_nonneg (by rw [le_div_iff₀ hbpos]; linarith [ψ.radius_pos])
  obtain ⟨⟨a', b'⟩, ⟨ha', hb'⟩, hab'⟩ := hT (T - s) (by linarith)
  rw [mem_ball_zero_iff] at ha' hb'
  dsimp only at ha' hb'
  have hsmall : ‖a'‖ * Real.exp s ≤ ψ.radius := by
    by_contra hbig
    rw [not_le] at hbig
    have ha'pos : 0 < ‖a'‖ := by
      rcases (norm_nonneg a').eq_or_lt with h0 | h0
      · rw [← h0, zero_mul] at hbig; linarith [ψ.radius_pos]
      · exact h0
    have hexp := Real.exp_log (div_pos ψ.radius_pos ha'pos)
    set u := Real.log (ψ.radius / ‖a'‖)
    have hu0 : 0 ≤ u := Real.log_nonneg (by rw [le_div_iff₀ ha'pos]; linarith [ψ.radius_pos])
    have hus : u ≤ s := by
      rw [Real.log_le_iff_le_exp (div_pos ψ.radius_pos ha'pos), div_le_iff₀ ha'pos]
      linarith
    obtain ⟨⟨a'', b''⟩, ⟨ha'', -⟩, e⟩ := hT (u + (T - s)) (by linarith)
    rw [φ.map_add, ← hab', ψ.map_flow a' b' u hu0
      (by rw [hexp, mul_div_cancel₀ _ ha'pos.ne']) hb'.le] at e
    rw [congrArg Prod.fst (ψ.isOpenEmbedding.injective e), mem_ball_zero_iff, norm_smul, hexp,
      Real.norm_eq_abs, abs_of_pos (div_pos ψ.radius_pos ha'pos),
      div_mul_cancel₀ _ ha'pos.ne'] at ha''
    linarith [ψ.radius_pos]
  have e : ψ.toFun (a, b) = ψ.toFun (Real.exp s • a', Real.exp (-s) • b') := by
    rw [hab, ← ψ.map_flow a' b' s hs0 hsmall hb'.le, hab', ← φ.map_add, add_sub_cancel]
  have hb2 : ‖b‖ = Real.exp (-s) * ‖b'‖ := by
    have h' := congrArg Prod.snd (ψ.isOpenEmbedding.injective e)
    dsimp only at h'
    rw [h', norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Real.exp_neg, hs, Real.exp_log (div_pos (by linarith [ψ.radius_pos]) hbpos), inv_div,
    div_mul_eq_mul_div, eq_div_iff (by linarith [ψ.radius_pos] : (2 * ψ.radius) ≠ 0)] at hb2
  nlinarith

/-- Only the rest point tends backwards to it when no direction is expanded. -/
theorem eq_of_tendsto_atBot [Subsingleton Eu] (ψ : LinearRestPoint φ p Eu Es) {x : M}
    (hx : Tendsto (fun t => φ t x) atBot (𝓝 p)) : x = p := by
  obtain ⟨T, a, -, e⟩ := ψ.exists_eq_of_tendsto_atBot hx
  rw [Subsingleton.elim a 0, Prod.mk_zero_zero, ψ.map_zero] at e
  have := congrArg (φ (-T)) e
  rwa [← φ.map_add, neg_add_cancel, φ.map_zero_apply, ψ.map_self] at this

/-- Two points of the sphere of the expanded factor lie on different orbits. -/
theorem eq_of_map_toFun {a b : Eu} (ha : ‖a‖ = ψ.radius) (hb : ‖b‖ = ψ.radius) {t : ℝ}
    (h : φ t (ψ.toFun (a, 0)) = ψ.toFun (b, 0)) : a = b := by
  suffices H : ∀ {a b : Eu} {s : ℝ}, 0 ≤ s → ‖a‖ = ψ.radius → ‖b‖ = ψ.radius →
      φ (-s) (ψ.toFun (b, 0)) = ψ.toFun (a, 0) → a = b by
    rcases le_total 0 t with ht | ht
    · refine H ht ha hb ?_
      rw [← h, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
    · refine (H (neg_nonneg.2 ht) hb ha ?_).symm
      rwa [neg_neg]
  intro a b s hs ha hb e
  rw [ψ.map_neg_toFun hb.le hs] at e
  have h' := (congrArg Prod.fst (ψ.isOpenEmbedding.injective e)).symm
  simp only at h'
  have hn := congrArg norm h'
  rw [norm_smul, ha, hb, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), eq_comm,
    mul_eq_right₀ ψ.radius_pos.ne'] at hn
  rw [h', hn, one_smul]

/-- An orbit other than the rest point that tends backwards to it meets the sphere of the
expanded factor. -/
theorem exists_sphere_eq_of_tendsto_atBot {x : M} (hne : x ≠ p)
    (hx : Tendsto (fun t => φ t x) atBot (𝓝 p)) :
    ∃ t a, ‖a‖ = ψ.radius ∧ φ t (ψ.toFun (a, 0)) = x := by
  obtain ⟨T, a, ha, e⟩ := ψ.exists_eq_of_tendsto_atBot hx
  have hx' : φ (-T) (ψ.toFun (a, 0)) = x := by
    rw [← e, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 fun h0 =>
    hne (by rw [← hx', h0, Prod.mk_zero_zero, ψ.map_zero, ψ.map_self])
  have hexp := Real.exp_log (div_pos ψ.radius_pos hapos)
  set s := Real.log (ψ.radius / ‖a‖)
  have hs : 0 ≤ s := Real.log_nonneg (by rwa [le_div_iff₀ hapos, one_mul])
  have hn : ‖Real.exp s • a‖ = ψ.radius := by
    rw [norm_smul, hexp, Real.norm_eq_abs, abs_of_pos (div_pos ψ.radius_pos hapos),
      div_mul_cancel₀ _ hapos.ne']
  refine ⟨-T - s, _, hn, ?_⟩
  rw [sub_eq_add_neg, φ.map_add, ψ.map_neg_toFun hn.le hs, smul_smul, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_smul, hx']

/-- The spheres of two systems of coordinates at a rest point are matched by the orbits. -/
theorem exists_injOn_sphere {Eu' Es' : Type*} [NormedAddCommGroup Eu'] [NormedSpace ℝ Eu']
    [NormedAddCommGroup Es'] [NormedSpace ℝ Es'] (ψ' : LinearRestPoint φ p Eu' Es') :
    ∃ g : Eu → Eu', MapsTo g (sphere 0 ψ.radius) (sphere 0 ψ'.radius) ∧
      InjOn g (sphere 0 ψ.radius) := by
  have h : ∀ a : Eu, ‖a‖ = ψ.radius →
      ∃ a', ‖a'‖ = ψ'.radius ∧ ∃ t, φ t (ψ'.toFun (a', 0)) = ψ.toFun (a, 0) := fun a ha => by
    have hne : ψ.toFun (a, 0) ≠ p := fun h => by
      have h' := congrArg Prod.fst (ψ.isOpenEmbedding.injective (h.trans ψ.map_zero.symm))
      simp only [Prod.fst_zero] at h'
      rw [h', norm_zero] at ha
      exact ψ.radius_pos.ne ha
    obtain ⟨t, a', ha', e⟩ :=
      ψ'.exists_sphere_eq_of_tendsto_atBot hne (ψ.tendsto_atBot_toFun ha.le)
    exact ⟨a', ha', t, e⟩
  choose! g hg ht using h
  refine ⟨g, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · rw [mem_sphere_zero_iff_norm] at ha ⊢
    exact hg a ha
  rw [mem_sphere_zero_iff_norm] at ha hb
  obtain ⟨t, e⟩ := ht a ha
  obtain ⟨u, e'⟩ := ht b hb
  refine ψ.eq_of_map_toFun ha hb (t := u - t) ?_
  rw [← e, ← φ.map_add, sub_add_cancel, hab, e']

end LinearRestPoint

variable {ι : Type*} {q : ι → M} {S : Set M} (ψ : ∀ i, LinearRestPoint φ (q i) Eu Es)

/-- The attractor is the set of sinks and of the points tending backwards to saddles. -/
theorem attractor_eq : attractor ψ S = S ∪ {x | ∃ i, Tendsto (fun t => φ t x) atBot (𝓝 (q i))} := by
  ext x
  constructor
  · rintro ((hx | ⟨i, rfl⟩) | ⟨i, a, t, ha, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨i, by simpa [(ψ i).map_self] using tendsto_const_nhds⟩
    · refine Or.inr ⟨i, ?_⟩
      refine (((ψ i).tendsto_atBot_toFun ha.le).comp
        (tendsto_atBot_add_const_right _ t tendsto_id)).congr fun u => ?_
      exact φ.map_add u t _
  · rintro (hx | ⟨i, hx⟩)
    · exact Or.inl (Or.inl hx)
    · by_cases hne : x = q i
      · exact Or.inl (Or.inr ⟨i, hne.symm⟩)
      · obtain ⟨t, a, ha, e⟩ := (ψ i).exists_sphere_eq_of_tendsto_atBot hne hx
        exact Or.inr ⟨i, a, t, ha, e⟩

/-- The branch hypothesis of the attractor lemmas, read on points. -/
theorem forall_branch
    (h : ∀ i x, x ≠ q i → Tendsto (fun t => φ t x) atBot (𝓝 (q i)) →
      ∃ s ∈ S, Tendsto (fun t => φ t x) atTop (𝓝 s))
    (i : ι) (a : Eu) (ha : ‖a‖ = (ψ i).radius) :
    ∃ s ∈ S, Tendsto (fun t => φ t ((ψ i).toFun (a, 0))) atTop (𝓝 s) := by
  refine h i _ (fun he => ?_) ((ψ i).tendsto_atBot_toFun ha.le)
  have h' : (a, (0 : Es)) = 0 := (ψ i).isOpenEmbedding.injective (he.trans (ψ i).map_zero.symm)
  rw [show a = 0 from congrArg Prod.fst h', norm_zero] at ha
  exact (ψ i).radius_pos.ne ha

end Canon.FlowAttractor
