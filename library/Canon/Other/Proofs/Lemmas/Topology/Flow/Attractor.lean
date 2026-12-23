import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Flows with a strictly decreasing function and linear rest points

On a compact space, let a flow have finitely many rest points and let a function decrease strictly
along every other orbit. Every orbit tends to a rest point. Near a rest point in linear coordinates
the points tending to it lie on the contracted factor, so those tending to a rest point with an
expanded direction have empty interior. The sinks together with the orbits leaving the saddles
attract every compact set of points that tend to a sink or a saddle, when these orbits tend to
sinks.
-/

open Set Filter Topology Metric
open scoped Topology

namespace Canon.FlowAttractor

variable {M : Type*} [TopologicalSpace M] (φ : Flow ℝ M)

/-- The rest points of a flow. -/
def restPoints : Set M := {x | ∀ t, φ t x = x}

/-- The function decreases strictly along the orbits that are not rest points. -/
def IsStrictlyDecreasing (f : M → ℝ) : Prop :=
  ∀ x ∉ restPoints φ, ∀ t, 0 < t → f (φ t x) < f x

/-- The rest point `p` is stable: orbits that start near it stay near it. -/
def IsStable (p : M) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, ∀ y ∈ V, ∀ t, 0 ≤ t → φ t y ∈ U

variable {φ} {f : M → ℝ}

/-- The function does not increase along any orbit. -/
theorem IsStrictlyDecreasing.antitone (h : IsStrictlyDecreasing φ f) (x : M) :
    Antitone fun t => f (φ t x) := by
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  show f (φ t x) ≤ f (φ s x)
  rw [show φ t x = φ (t - s) (φ s x) by rw [← φ.map_add, sub_add_cancel]]
  by_cases hs : φ s x ∈ restPoints φ
  · rw [hs]
  · exact (h _ hs _ (sub_pos.2 hlt)).le

/-- Every orbit tends to a rest point. -/
theorem IsStrictlyDecreasing.exists_tendsto [T2Space M] [CompactSpace M]
    (h : IsStrictlyDecreasing φ f) (hf : Continuous f) (hfin : (restPoints φ).Finite) (x : M) :
    ∃ p ∈ restPoints φ, Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  set L := ⨅ t : ℝ, f (φ t x) with hL
  have hbdd : BddBelow (range fun t => f (φ t x)) :=
    (isCompact_range hf).bddBelow.mono (range_subset_iff.2 fun t => mem_range_self _)
  have hlim : Tendsto (fun t => f (φ t x)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf (h.antitone x) hbdd
  have hcl : ∀ y, MapClusterPt y atTop (fun t => φ t x) → y ∈ restPoints φ := by
    intro y hy
    by_contra hne
    have hval : ∀ s : ℝ, f (φ s y) = L := fun s => by
      have h₁ : MapClusterPt (f (φ s y)) atTop (fun t => f (φ (s + t) x)) := by
        simpa [Function.comp_def, φ.map_add] using hy.continuousAt_comp (f := fun z => f (φ s z))
          (hf.comp (φ.continuous_toFun s)).continuousAt
      have h₂ : Tendsto (fun t => f (φ (s + t) x)) atTop (𝓝 L) :=
        hlim.comp (tendsto_atTop_add_const_left _ s tendsto_id)
      exact eq_of_nhds_neBot (h₁.clusterPt.neBot.mono (inf_le_inf_left _ h₂))
    have h₁ := h y hne 1 one_pos
    have h0 : f y = L := by simpa using hval 0
    rw [hval 1, h0] at h₁
    exact lt_irrefl _ h₁
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  have hev : ∀ᶠ t in atTop, φ t x ∈ ⋃ p ∈ restPoints φ, U p := by
    by_contra hnot
    obtain ⟨y, hy, hyc⟩ := (isOpen_biUnion fun p _ => (hU p).2).isClosed_compl.isCompact
      |>.exists_mapClusterPt_of_frequently (not_eventually.1 hnot)
    exact hy (mem_biUnion (hcl y hyc) (hU y).1)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  obtain ⟨p, hp, hTp⟩ := mem_iUnion₂.1 (hT T le_rfl)
  refine ⟨p, hp, isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun _ => mem_univ _) fun y _ hy => ?_⟩
  by_contra hne
  have hall : ∀ t, T ≤ t → φ t x ∈ U p := by
    intro t ht
    have hconn : IsPreconnected ((fun t => φ t x) '' Icc T t) :=
      isPreconnected_Icc.image _ (φ.continuous continuous_id continuous_const).continuousOn
    refine hconn.subset_left_of_subset_union (hU p).2
      (isOpen_biUnion fun q _ => (hU q).2 : IsOpen (⋃ q ∈ restPoints φ \ {p}, U q))
      (disjoint_iUnion₂_right.2 fun q hq => hdisj hp hq.1 (Ne.symm hq.2))
      ?_ ⟨φ T x, mem_image_of_mem (fun t => φ t x) (left_mem_Icc.2 ht), hTp⟩
      (mem_image_of_mem (fun t => φ t x) (right_mem_Icc.2 ht))
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨q, hq, hqs⟩ := mem_iUnion₂.1 (hT s hs.1)
    by_cases hqp : q = p
    · exact Or.inl (hqp ▸ hqs)
    · exact Or.inr (mem_biUnion ⟨hq, hqp⟩ hqs)
  obtain ⟨t, ht⟩ := ((mapClusterPt_iff_frequently.1 hy _ ((hU y).2.mem_nhds
    (hU y).1)).and_eventually (eventually_ge_atTop T)).exists
  exact (hdisj hp (hcl y hy) (Ne.symm hne)).le_bot ⟨hall t ht.2, ht.1⟩

section Linear

variable {Eu Es : Type*} [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]

/-- Coordinates around a rest point in which the flow expands the first factor and contracts the
second at unit rate, as long as the point stays within radius `R`. -/
structure LinearRestPoint (φ : Flow ℝ M) (p : M) (Eu Es : Type*) [NormedAddCommGroup Eu]
    [NormedSpace ℝ Eu] [NormedAddCommGroup Es] [NormedSpace ℝ Es] where
  /-- The coordinates. -/
  toFun : Eu × Es → M
  /-- The radius up to which the flow is linear. -/
  radius : ℝ
  radius_pos : 0 < radius
  isOpenEmbedding : IsOpenEmbedding toFun
  map_zero : toFun 0 = p
  map_flow : ∀ (a : Eu) (b : Es) (t : ℝ), 0 ≤ t → ‖a‖ * Real.exp t ≤ radius → ‖b‖ ≤ radius →
    φ t (toFun (a, b)) = toFun (Real.exp t • a, Real.exp (-t) • b)

namespace LinearRestPoint

variable {p : M} (ψ : LinearRestPoint φ p Eu Es)

/-- The open box of radii `r` and `s` is a neighbourhood of the rest point. -/
theorem box_mem_nhds {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ψ.toFun '' (ball 0 r ×ˢ ball 0 s) ∈ 𝓝 p := by
  refine (ψ.isOpenEmbedding.isOpenMap _ (isOpen_ball.prod isOpen_ball)).mem_nhds ?_
  exact ⟨0, ⟨mem_ball_self hr, mem_ball_self hs⟩, ψ.map_zero⟩

/-- A neighbourhood of the rest point contains a closed box. -/
theorem exists_box_subset {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ r, 0 < r ∧ r ≤ ψ.radius ∧ ψ.toFun '' (closedBall 0 r ×ˢ closedBall 0 r) ⊆ U := by
  have h : ψ.toFun ⁻¹' U ∈ 𝓝 (0 : Eu × Es) :=
    ψ.isOpenEmbedding.continuous.continuousAt (by rwa [ψ.map_zero])
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 h
  refine ⟨min r ψ.radius, lt_min hr ψ.radius_pos, min_le_right _ _, image_subset_iff.2 ?_⟩
  refine Subset.trans ?_ hrU
  rw [← Prod.mk_zero_zero, ← closedBall_prod_same]
  exact prod_mono (closedBall_subset_closedBall (min_le_left _ _))
    (closedBall_subset_closedBall (min_le_left _ _))

/-- The rest point with no expanded direction is stable. -/
theorem isStable (ψ : LinearRestPoint φ p Eu Es) [Subsingleton Eu] : IsStable φ p := by
  intro U hU
  obtain ⟨r, hr, hrR, hrU⟩ := ψ.exists_box_subset hU
  refine ⟨_, ψ.box_mem_nhds hr hr, ?_⟩
  rintro _ ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩ t ht
  rw [mem_ball_zero_iff] at hb
  rw [ψ.map_flow a b t ht (by simp [Subsingleton.elim a 0, ψ.radius_pos.le])
    (hb.le.trans hrR)]
  refine hrU ⟨_, ⟨by simp [Subsingleton.elim a 0, hr.le], ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (norm_nonneg b) (Real.exp_le_one_iff.2 (by linarith))).trans hb.le

/-- An orbit tending to the rest point enters the contracted factor. -/
theorem exists_eq_of_tendsto {x : M} (hx : Tendsto (fun t => φ t x) atTop (𝓝 p)) :
    ∃ T : ℕ, ∃ b ∈ closedBall (0 : Es) ψ.radius, φ T x = ψ.toFun (0, b) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hx.eventually (ψ.box_mem_nhds (half_pos ψ.radius_pos) ψ.radius_pos))
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hT₀ _ (Nat.le_ceil T₀)
  rw [mem_ball_zero_iff] at ha hb
  refine ⟨⌈T₀⌉₊, b, by simpa using hb.le, ?_⟩
  rcases eq_or_ne a 0 with rfl | hne
  · exact hab.symm
  exfalso
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 hne
  have hexp : Real.exp (Real.log (ψ.radius / ‖a‖)) = ψ.radius / ‖a‖ :=
    Real.exp_log (div_pos ψ.radius_pos hapos)
  have hs0 : 0 ≤ Real.log (ψ.radius / ‖a‖) :=
    Real.log_nonneg (by rw [le_div_iff₀ hapos]; linarith [ψ.radius_pos])
  obtain ⟨⟨a', b'⟩, ⟨ha', -⟩, e⟩ := hT₀ (Real.log (ψ.radius / ‖a‖) + ⌈T₀⌉₊)
    (by linarith [Nat.le_ceil T₀])
  rw [φ.map_add, ← hab, ψ.map_flow a b _ hs0 (by rw [hexp, mul_div_cancel₀ _ hapos.ne']) hb.le]
    at e
  have := congrArg Prod.fst (ψ.isOpenEmbedding.injective e)
  simp only at this
  rw [mem_ball_zero_iff, this, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hexp,
    div_mul_cancel₀ _ hapos.ne'] at ha'
  linarith [ψ.radius_pos]

/-- The local stable set has empty interior when a direction is expanded. -/
theorem interior_contracted_eq_empty [Nontrivial Eu] :
    interior (ψ.toFun '' ({(0 : Eu)} ×ˢ closedBall (0 : Es) ψ.radius)) = ∅ := by
  by_contra hne
  obtain ⟨_, hy⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨z, -, rfl⟩ := interior_subset hy
  have hz : z ∈ interior ({(0 : Eu)} ×ˢ closedBall (0 : Es) ψ.radius) := by
    have := ψ.isOpenEmbedding.continuous.continuousAt (isOpen_interior.mem_nhds hy)
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset this fun w hw => ?_)
    obtain ⟨w', hw', e⟩ := interior_subset (mem_preimage.1 hw)
    exact ψ.isOpenEmbedding.injective e ▸ hw'
  rw [interior_prod_eq, interior_singleton, empty_prod] at hz
  exact hz

end LinearRestPoint

/-- The points that tend to one of countably many rest points with an expanded direction form a
set with dense complement. -/
theorem dense_setOf_forall_not_tendsto [T2Space M] [CompactSpace M] {ι : Type*} [Countable ι]
    {Eu Es : ι → Type*} [∀ i, NormedAddCommGroup (Eu i)] [∀ i, NormedSpace ℝ (Eu i)]
    [∀ i, NormedAddCommGroup (Es i)] [∀ i, NormedSpace ℝ (Es i)]
    [∀ i, FiniteDimensional ℝ (Es i)] [∀ i, Nontrivial (Eu i)] {p : ι → M}
    (ψ : ∀ i, LinearRestPoint φ (p i) (Eu i) (Es i)) :
    Dense {x | ∀ i, ¬ Tendsto (fun t => φ t x) atTop (𝓝 (p i))} := by
  have := fun i => FiniteDimensional.proper ℝ (Es i)
  set L : ι × ℕ → Set M := fun q =>
    φ q.2 ⁻¹' ((ψ q.1).toFun '' ({(0 : Eu q.1)} ×ˢ closedBall (0 : Es q.1) (ψ q.1).radius)) with hL
  have hclosed : ∀ q, IsClosed (L q) := fun q =>
    IsClosed.preimage (φ.continuous_toFun _) ((isCompact_singleton.prod
      (isCompact_closedBall _ _)).image (ψ q.1).isOpenEmbedding.continuous).isClosed
  have hempty : ∀ q, interior (L q) = ∅ := fun q => by
    rw [hL]
    exact ((φ.toHomeomorph (q.2 : ℝ)).preimage_interior _).symm.trans
      (by rw [(ψ q.1).interior_contracted_eq_empty, preimage_empty])
  refine (dense_iInter_of_isOpen (fun q => (hclosed q).isOpen_compl)
    fun q => interior_eq_empty_iff_dense_compl.1 (hempty q)).mono fun x hx i hi => ?_
  obtain ⟨T, b, hb, e⟩ := (ψ i).exists_eq_of_tendsto hi
  exact mem_iInter.1 hx (i, T) ⟨(0, b), ⟨rfl, hb⟩, e.symm⟩

end Linear

section Attractor

/-- The points whose forward orbit stays in `U`. -/
def forwardStaying (φ : Flow ℝ M) (U : Set M) : Set M := {y | ∀ t, 0 ≤ t → φ t y ∈ U}

/-- An orbit segment in an open set that ends well inside is well inside. -/
theorem mem_interior_forwardStaying {U : Set M} (hU : IsOpen U) {y : M} {T : ℝ}
    (hseg : ∀ t ∈ Icc 0 T, φ t y ∈ U) (hend : φ T y ∈ interior (forwardStaying φ U)) :
    y ∈ interior (forwardStaying φ U) := by
  have h₁ : ∀ᶠ z in 𝓝 y, ∀ t ∈ Icc 0 T, φ t z ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (φ.continuous continuous_snd continuous_fst).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hseg t ht))
  have h₂ : ∀ᶠ z in 𝓝 y, φ T z ∈ interior (forwardStaying φ U) :=
    (φ.continuous_toFun T).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hend)
  refine mem_interior_iff_mem_nhds.2 ((h₁.and h₂).mono fun z hz t ht => ?_)
  rcases le_total t T with h | h
  · exact hz.1 t ⟨ht, h⟩
  · rw [show φ t z = φ (t - T) (φ T z) by rw [← φ.map_add, sub_add_cancel]]
    exact interior_subset hz.2 _ (sub_nonneg.2 h)

variable {Eu Es : Type*} [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [FiniteDimensional ℝ Eu]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es] {ι : Type*} {p : ι → M} {S : Set M}
  (ψ : ∀ i, LinearRestPoint φ (p i) Eu Es)

/-- The points of the sinks `S`, of the saddles and of the orbits leaving the saddles. -/
def attractor (S : Set M) : Set M :=
  S ∪ range p ∪
    {y | ∃ i a t, ‖a‖ = (ψ i).radius ∧ φ t ((ψ i).toFun (a, 0)) = y}

omit [FiniteDimensional ℝ Eu] in
/-- Around a saddle all of the expanded factor lies in the attractor. -/
theorem toFun_mem_attractor (i : ι) {a : Eu} (ha : ‖a‖ ≤ (ψ i).radius) :
    (ψ i).toFun (a, 0) ∈ attractor ψ S := by
  rcases eq_or_ne a 0 with rfl | hne
  · exact Or.inl (Or.inr ⟨i, (ψ i).map_zero.symm⟩)
  refine Or.inr ⟨i, ((ψ i).radius / ‖a‖) • a, -Real.log ((ψ i).radius / ‖a‖),
    by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (ψ i).radius_pos (norm_pos_iff.2 hne)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne)], ?_⟩
  have hexp := Real.exp_log (div_pos (ψ i).radius_pos (norm_pos_iff.2 hne))
  have hmap := (ψ i).map_flow a 0 (Real.log ((ψ i).radius / ‖a‖))
    (Real.log_nonneg (by rwa [le_div_iff₀ (norm_pos_iff.2 hne), one_mul]))
    (by rw [hexp, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hne)]) (by simp [(ψ i).radius_pos.le])
  rw [hexp, smul_zero] at hmap
  rw [← hmap, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]

variable (hS : ∀ q ∈ S, IsStable φ q)
  (hbranch : ∀ i a, ‖a‖ = (ψ i).radius →
    ∃ q ∈ S, Tendsto (fun t => φ t ((ψ i).toFun (a, 0))) atTop (𝓝 q))
include hS hbranch

/-- Every neighbourhood of the attractor contains the forward orbits of the points of a smaller
one. -/
theorem attractor_subset_interior {U : Set M} (hU : IsOpen U) (hKU : attractor ψ S ⊆ U) :
    attractor ψ S ⊆ interior (forwardStaying φ U) := by
  have hsink : S ⊆ interior (forwardStaying φ U) := fun q hq => by
    obtain ⟨V, hV, hVU⟩ := hS q hq U (hU.mem_nhds (hKU (Or.inl (Or.inl hq))))
    exact mem_interior_iff_mem_nhds.2 (mem_of_superset hV hVU)
  have horbit : ∀ i a t, ‖a‖ = (ψ i).radius →
      φ t ((ψ i).toFun (a, 0)) ∈ interior (forwardStaying φ U) := by
    intro i a t ha
    obtain ⟨q, hq, hlim⟩ := hbranch i a ha
    obtain ⟨T, hT₁⟩ := (hlim.eventually (isOpen_interior.mem_nhds (hsink hq))).exists
    refine mem_interior_forwardStaying hU (T := T - t) (fun s _ => ?_) ?_
    · rw [← φ.map_add]
      exact hKU (Or.inr ⟨i, a, _, ha, rfl⟩)
    · rwa [← φ.map_add, sub_add_cancel]
  rintro y ((hy | ⟨i, rfl⟩) | ⟨i, a, t, ha, rfl⟩)
  · exact hsink hy
  · obtain ⟨r, hr, hrR, hrU⟩ :=
      (ψ i).exists_box_subset (hU.mem_nhds (hKU (Or.inl (Or.inr ⟨i, rfl⟩))))
    have := FiniteDimensional.proper ℝ Eu
    have hexit : ∀ᶠ b in 𝓝 (0 : Es), ∀ a ∈ sphere (0 : Eu) r,
        (ψ i).toFun (a, b) ∈ interior (forwardStaying φ U) := by
      refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun a ha => ?_
      refine ((ψ i).isOpenEmbedding.continuous.comp continuous_swap).continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds ?_)
      obtain ⟨b, c, s, hb, e⟩ | hm := (show (ψ i).toFun (a, 0) ∈ attractor ψ S from
        toFun_mem_attractor ψ i ((mem_sphere_zero_iff_norm.1 ha).trans_le hrR)).symm
      · show (ψ i).toFun (a, 0) ∈ _
        rw [← e]
        exact horbit b c s hb
      · rcases hm with hm | ⟨j, hj⟩
        · exact hsink hm
        · exfalso
          have hrest : φ (Real.log 2) ((ψ j).toFun (0, 0)) = (ψ j).toFun (0, 0) := by
            simpa using (ψ j).map_flow 0 0 (Real.log 2) (Real.log_nonneg one_le_two)
              (by simp [(ψ j).radius_pos.le]) (by simp [(ψ j).radius_pos.le])
          rw [Prod.mk_zero_zero, (ψ j).map_zero, hj] at hrest
          have hna : ‖a‖ = r := mem_sphere_zero_iff_norm.1 ha
          have h2 : φ (Real.log 2) ((ψ i).toFun ((2 : ℝ)⁻¹ • a, 0)) = (ψ i).toFun (a, 0) := by
            rw [(ψ i).map_flow _ 0 _ (Real.log_nonneg one_le_two) (by
              rw [norm_smul, Real.exp_log two_pos, hna]; norm_num; linarith)
              (by simp [(ψ i).radius_pos.le]), Real.exp_log two_pos, smul_smul]
            simp
          have h3 : (ψ i).toFun ((2 : ℝ)⁻¹ • a, 0) = (ψ i).toFun (a, 0) := by
            have := congrArg (φ (-Real.log 2)) (h2.trans hrest.symm)
            simpa [← φ.map_add] using this
          have h4 := congrArg (fun z => ‖z.1‖) ((ψ i).isOpenEmbedding.injective h3)
          simp [norm_smul, hna] at h4
          linarith
    obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff_ball.1 hexit
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset
      ((ψ i).box_mem_nhds hr (lt_min hδ hr)) ?_)
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ t ht
    rw [mem_ball_zero_iff] at ha hb
    have hbound : ∀ s, 0 ≤ s → ‖Real.exp (-s) • b‖ ≤ ‖b‖ := fun s hs => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg b) (Real.exp_le_one_iff.2 (by linarith))
    have hbR : ‖b‖ ≤ (ψ i).radius := (hb.le.trans (min_le_right _ _)).trans hrR
    by_cases hsmall : ‖a‖ * Real.exp t ≤ r
    · rw [(ψ i).map_flow a b t ht (hsmall.trans hrR) hbR]
      refine hrU ⟨_, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        linarith
      · rw [mem_closedBall_zero_iff]
        exact (hbound t ht).trans (hb.le.trans (min_le_right _ _))
    · have hapos : 0 < ‖a‖ := by
        rcases (norm_nonneg a).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at hsmall; exact absurd hr.le hsmall
        · exact h0
      have hexp := Real.exp_log (div_pos hr hapos)
      have hs₀ : 0 ≤ Real.log (r / ‖a‖) :=
        Real.log_nonneg (by rw [le_div_iff₀ hapos]; linarith)
      have hs₁ : Real.log (r / ‖a‖) ≤ t := by
        rw [Real.log_le_iff_le_exp (div_pos hr hapos), div_le_iff₀ hapos]
        linarith [not_le.1 hsmall]
      rw [show φ t ((ψ i).toFun (a, b)) =
        φ (t - Real.log (r / ‖a‖)) (φ (Real.log (r / ‖a‖)) ((ψ i).toFun (a, b))) by
          rw [← φ.map_add, sub_add_cancel],
        (ψ i).map_flow a b _ hs₀ (by rw [hexp, mul_div_cancel₀ _ hapos.ne']; exact hrR) hbR]
      refine interior_subset (hδU _ ?_ _ ?_) _ (sub_nonneg.2 hs₁)
      · exact mem_ball_zero_iff.2 ((hbound _ hs₀).trans_lt (hb.trans_le (min_le_left _ _)))
      · rw [mem_sphere_zero_iff_norm, norm_smul, hexp, Real.norm_eq_abs,
          abs_of_pos (div_pos hr hapos), div_mul_cancel₀ _ hapos.ne']
  · exact horbit i a t ha

/-- A compact set of points tending to sinks and saddles flows into any neighbourhood of the
attractor and stays there. -/
theorem exists_time_mapsTo {U C : Set M} (hU : IsOpen U) (hKU : attractor ψ S ⊆ U)
    (hC : IsCompact C)
    (hlim : ∀ x ∈ C, ∃ q ∈ S ∪ range p, Tendsto (fun t => φ t x) atTop (𝓝 q)) :
    ∃ T, ∀ t, T ≤ t → MapsTo (φ t) C U := by
  have hK := attractor_subset_interior ψ hS hbranch hU hKU
  have hx : ∀ x ∈ C, ∃ T : ℕ, φ T x ∈ interior (forwardStaying φ U) := fun x hx => by
    obtain ⟨q, hq, hq'⟩ := hlim x hx
    exact ((hq'.comp tendsto_natCast_atTop_atTop).eventually
      (isOpen_interior.mem_nhds (hK (Or.inl hq)))).exists
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover
    (fun T : ℕ => φ T ⁻¹' interior (forwardStaying φ U))
    (fun T => isOpen_interior.preimage (φ.continuous_toFun _))
    fun x hxC => mem_iUnion.2 (hx x hxC)
  refine ⟨((F.sup id : ℕ) : ℝ), fun t ht x hxC => ?_⟩
  obtain ⟨T, hTF, hT⟩ := mem_iUnion₂.1 (hF hxC)
  have hle : (T : ℝ) ≤ t := (Nat.cast_le.2 (Finset.le_sup (f := id) hTF)).trans ht
  rw [show φ t x = φ (t - T) (φ T x) by rw [← φ.map_add, sub_add_cancel]]
  exact interior_subset hT _ (sub_nonneg.2 hle)

/-- The attractor is compact. -/
theorem isCompact_attractor [T2Space M] [CompactSpace M] [Finite ι] (hSfin : S.Finite) :
    IsCompact (attractor ψ S) := by
  have := FiniteDimensional.proper ℝ Eu
  refine IsClosed.isCompact (isClosed_of_closure_subset fun z hz => ?_)
  by_contra hzK
  have hzS : z ∉ S ∪ range p := fun h => hzK (Or.inl h)
  obtain ⟨U, V, hU, hV, hSU, hzV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hSfin.union (finite_range p)).isCompact (isCompact_singleton (x := z))
    (disjoint_singleton_right.2 hzS)
  -- the pieces inside the boxes and the orbits until they are trapped near the sinks
  have key : ∀ i, ∃ T : ℝ, ∀ a, ‖a‖ = (ψ i).radius → ∀ t, T ≤ t →
      φ t ((ψ i).toFun (a, 0)) ∈ U := by
    intro i
    have hsink : S ⊆ interior (forwardStaying φ U) := fun q hq => by
      obtain ⟨W, hW, hWU⟩ := hS q hq U (hU.mem_nhds (hSU (Or.inl hq)))
      exact mem_interior_iff_mem_nhds.2 (mem_of_superset hW hWU)
    obtain ⟨F, hF⟩ := ((isCompact_sphere (0 : Eu) (ψ i).radius).image
      ((ψ i).isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const
        : Continuous fun a : Eu => (a, (0 : Es))))).elim_finite_subcover
      (fun T : ℕ => φ T ⁻¹' interior (forwardStaying φ U))
      (fun T => isOpen_interior.preimage (φ.continuous_toFun _)) (by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨q, hq, hq'⟩ := hbranch i a (mem_sphere_zero_iff_norm.1 ha)
        exact mem_iUnion.2 ((hq'.comp tendsto_natCast_atTop_atTop).eventually
          (isOpen_interior.mem_nhds (hsink hq))).exists)
    refine ⟨((F.sup id : ℕ) : ℝ), fun a ha t ht => ?_⟩
    obtain ⟨T, hTF, hT⟩ := mem_iUnion₂.1 (hF ⟨a, mem_sphere_zero_iff_norm.2 ha, rfl⟩)
    have hle : (T : ℝ) ≤ t := (Nat.cast_le.2 (Finset.le_sup (f := id) hTF)).trans ht
    rw [show φ t ((ψ i).toFun (a, 0)) = φ (t - T) (φ T ((ψ i).toFun (a, 0))) by
      rw [← φ.map_add, sub_add_cancel]]
    exact interior_subset hT _ (sub_nonneg.2 hle)
  choose T hT using key
  set A := ⋃ i, (fun q : ℝ × Eu => φ q.1 ((ψ i).toFun (q.2, 0))) ''
    (Icc 0 (max (T i) 0) ×ˢ sphere 0 (ψ i).radius) ∪
    (fun a : Eu => (ψ i).toFun (a, 0)) '' closedBall 0 (ψ i).radius with hA
  have hAc : IsCompact A := isCompact_iUnion fun i =>
    ((isCompact_Icc.prod (isCompact_sphere _ _)).image (φ.continuous continuous_fst
      ((ψ i).isOpenEmbedding.continuous.comp (continuous_snd.prodMk continuous_const)))).union
    ((isCompact_closedBall _ _).image
      ((ψ i).isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)))
  have hsub : attractor ψ S ⊆ A ∪ closure U := by
    rintro y ((hy | ⟨i, rfl⟩) | ⟨i, a, t, ha, rfl⟩)
    · exact Or.inr (subset_closure (hSU (Or.inl hy)))
    · exact Or.inr (subset_closure (hSU (Or.inr ⟨i, rfl⟩)))
    rcases le_or_gt 0 t with ht | ht
    · rcases le_or_gt t (max (T i) 0) with h | h
      · exact Or.inl (mem_iUnion.2 ⟨i, Or.inl ⟨(t, a), ⟨⟨ht, h⟩, by simpa using ha⟩, rfl⟩⟩)
      · exact Or.inr (subset_closure (hT i a ha t ((le_max_left _ _).trans h.le)))
    · refine Or.inl (mem_iUnion.2 ⟨i, Or.inr ⟨Real.exp t • a, ?_, ?_⟩⟩)
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ha]
        exact mul_le_of_le_one_left (ψ i).radius_pos.le (Real.exp_le_one_iff.2 ht.le)
      · have h := (ψ i).map_flow (Real.exp t • a) 0 (-t) (by linarith) (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ha, mul_comm (Real.exp t),
            mul_assoc, ← Real.exp_add]
          simp) (by simp [(ψ i).radius_pos.le])
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, smul_zero] at h
        show (ψ i).toFun (Real.exp t • a, 0) = _
        rw [← h, ← φ.map_add, add_neg_cancel, φ.map_zero_apply]
  rcases closure_mono hsub hz |> fun h => closure_union.le h with h | h
  · rw [hAc.isClosed.closure_eq] at h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases hi with ⟨⟨t, a⟩, ⟨-, ha⟩, rfl⟩ | ⟨a, ha, rfl⟩
    · exact hzK (Or.inr ⟨i, a, t, mem_sphere_zero_iff_norm.1 ha, rfl⟩)
    · exact hzK (toFun_mem_attractor ψ i (mem_closedBall_zero_iff.1 ha))
  · rw [closure_closure, mem_closure_iff_nhds] at h
    obtain ⟨w, hwV, hwU⟩ := h V (hV.mem_nhds (hzV rfl))
    exact hUV.le_bot ⟨hwU, hwV⟩

end Attractor

end Canon.FlowAttractor
