import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Join

/-!
# Arrangements near a junction

Near a junction the decorated points of a joinable arrangement are those of the curve through it.
So where the pictures of two arrangements agree near a junction of each, the two junctions have
one curve, on each side the arcs of one run along those of the other, and an arc of one goes on
as an arc of the other.

## Main results

* `Canon.Skein.RibbonArrangement.exists_junction_at`.
* `Canon.Skein.RibbonArrangement.exists_common_curve`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a differentiable curve run by an increasing function. -/
lemma velocityIn_comp_univ {g : ℝ → TangentBundle I M} {α : ℝ → ℝ} {D : Set ℝ} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ) I (fun u => (g u).proj) (α t)) (hα : ContDiff ℝ ∞ α)
    (hu : UniqueDiffWithinAt ℝ D t) :
    velocityIn (fun x => g (α x)) D t = deriv α t • velocityIn g univ (α t) := by
  have hd := hα.differentiable (by simp) t
  refine (mfderivWithin_curve_reparam (γ := fun u => (g u).proj) hg.mdifferentiableWithinAt
    hd.differentiableWithinAt (mapsTo_univ _ _) hu).trans ?_
  rw [hd.derivWithin hu]
  rfl

variable [IsManifold I ∞ M]

namespace RibbonArrangement

variable {A B : RibbonArrangement κ Coupon I M}

namespace IsJoint

variable {k l : A.Arc} {g : ℝ → TangentBundle I M} {α β : ℝ → ℝ} (h : A.IsJoint k l g α β)
include h

/-- The joint passes through the end of the first arc. -/
lemma left_apply : A.arc k 1 = g 0 := by
  simp only [h.eq_left.self_of_nhdsWithin (right_mem_Icc.2 zero_le_one), h.left_one]

/-- The joint passes through the start of the second arc. -/
lemma right_apply : A.arc l 0 = g 0 := by
  simp only [h.eq_right.self_of_nhdsWithin (left_mem_Icc.2 zero_le_one), h.right_zero]

/-- The core of the joint is differentiable at the junction. -/
lemma mdifferentiableAt : MDifferentiableAt 𝓘(ℝ) I (fun u => (g u).proj) 0 :=
  ((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).contMDiffAt.comp 0
    h.smooth.self_of_nhds).mdifferentiableAt (by simp)

/-- The velocity at the end of the first arc. -/
lemma left_velocity :
    velocityIn (A.arc k) (Icc 0 1) 1 = deriv α 1 • velocityIn g univ 0 := by
  rw [velocityIn_congr_nhds h.eq_left (right_mem_Icc.2 zero_le_one),
    velocityIn_comp_univ (by rw [h.left_one]; exact h.mdifferentiableAt) h.smooth_left
      (uniqueDiffOn_Icc zero_lt_one _ (right_mem_Icc.2 zero_le_one)), h.left_one]

/-- The velocity at the start of the second arc. -/
lemma right_velocity :
    velocityIn (A.arc l) (Icc 0 1) 0 = deriv β 0 • velocityIn g univ 0 := by
  rw [velocityIn_congr_nhds h.eq_right (left_mem_Icc.2 zero_le_one),
    velocityIn_comp_univ (by rw [h.right_zero]; exact h.mdifferentiableAt) h.smooth_right
      (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.2 zero_le_one)), h.right_zero]

/-- The velocity of the joint does not vanish. -/
lemma velocity_ne_zero (hA : A.IsJoinable) : velocityIn g univ 0 ≠ 0 := fun h0 =>
  (hA.arc_regular k).velocityIn_ne_zero (right_mem_Icc.2 zero_le_one)
    (by rw [h.left_velocity, h0, smul_zero])

/-- The decorated points of the first arc at its end are those of the second at its start. -/
lemma decorated_eq (r : ℝ) :
    ((A.arc k 1, ⟨(A.arc k 1).proj, (r * deriv β 0) • velocityIn (A.arc k) (Icc 0 1) 1⟩,
        A.arcColour k) : RibbonPoint κ I M) =
      (A.arc l 0, ⟨(A.arc l 0).proj, (r * deriv α 1) • velocityIn (A.arc l) (Icc 0 1) 0⟩,
        A.arcColour l) := by
  rw [h.left_velocity, h.right_velocity, h.left_apply, h.right_apply, h.colour_eq, smul_smul,
    smul_smul, mul_right_comm]

/-- A decorated point of either arc at the junction is one of the other. -/
lemma mem_framedPoints_iff (hA : A.IsJoinable) {d : RibbonPoint κ I M}
    (hd : d.framed.proj = (g 0).proj) :
    d ∈ framedPoints (A.arc k) (A.arcColour k) (Icc 0 1) ↔
      d ∈ framedPoints (A.arc l) (A.arcColour l) (Icc 0 1) := by
  have ha := h.deriv_left 1
  have hb := h.deriv_right 0
  constructor <;> rintro ⟨t, ht, r, hr, rfl⟩
  · have e : (A.arc k t).proj = (A.arc k 1).proj := by rw [h.left_apply]; exact hd
    rcases hA.arc_meet k k t ht 1 (right_mem_Icc.2 zero_le_one) e with
      ⟨-, rfl⟩ | ⟨-, h0, -⟩ | ⟨rfl, -, hj⟩
    · refine ⟨0, left_mem_Icc.2 zero_le_one, r / deriv β 0 * deriv α 1, by positivity, ?_⟩
      rw [← h.decorated_eq (r / deriv β 0), div_mul_cancel₀ _ hb.ne']
    · exact absurd h0 one_ne_zero
    · obtain rfl := hA.junction_right_unique hj ⟨g, α, β, h⟩
      exact ⟨0, ht, r, hr, rfl⟩
  · have e : (A.arc l t).proj = (A.arc l 0).proj := by rw [h.right_apply]; exact hd
    rcases hA.arc_meet l l t ht 0 (left_mem_Icc.2 zero_le_one) e with
      ⟨-, rfl⟩ | ⟨rfl, -, hj⟩ | ⟨-, h1, -⟩
    · refine ⟨1, right_mem_Icc.2 zero_le_one, r / deriv α 1 * deriv β 0, by positivity, ?_⟩
      rw [h.decorated_eq (r / deriv α 1), div_mul_cancel₀ _ ha.ne']
    · obtain rfl := hA.junction_left_unique hj ⟨g, α, β, h⟩
      exact ⟨1, ht, r, hr, rfl⟩
    · exact absurd h1 zero_ne_one

/-- Near a junction a decorated point of the picture is a point of the joint. -/
lemma eventually_eq [T2Space M] (hA : A.IsJoinable) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (g 0).proj, ∀ d ∈ A.picture.ribbons, d.framed.proj = y →
      ∃ w, |w| < ε ∧ d.framed = g w := by
  obtain ⟨Vk, hVk, hk⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h.eq_left.and
    (((h.smooth_left.continuous.tendsto' 1 0 h.left_one).mono_left nhdsWithin_le_nhds).eventually
      (Metric.ball_mem_nhds 0 hε)))
  obtain ⟨Vl, hVl, hl⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h.eq_right.and
    (((h.smooth_right.continuous.tendsto' 0 0 h.right_zero).mono_left nhdsWithin_le_nhds).eventually
      (Metric.ball_mem_nhds 0 hε)))
  obtain ⟨Vk', hVksub, hVko, hVk1⟩ := mem_nhds_iff.1 hVk
  obtain ⟨Vl', hVlsub, hVlo, hVl0⟩ := mem_nhds_iff.1 hVl
  classical
  let W : A.Arc → Set ℝ := fun m => Icc 0 1 ∩ ((if m = k then Vk'ᶜ else univ) ∩
    if m = l then Vl'ᶜ else univ)
  have hW : ∀ m, IsCompact (W m) := fun m => by
    refine isCompact_Icc.inter_right (IsClosed.inter ?_ ?_) <;> split_ifs
    exacts [hVko.isClosed_compl, isClosed_univ, hVlo.isClosed_compl, isClosed_univ]
  set K : Set M := (⋃ i, (fun t => (A.loop i t).proj) '' Icc 0 1) ∪
    ⋃ m, (fun t => (A.arc m t).proj) '' W m
  have hcl : ∀ i, Continuous fun t => (A.loop i t).proj := fun i =>
    (FiberBundle.continuous_proj _ _).comp
      (contMDiffOn_univ.1 (hA.loop_regular i).smooth).continuous
  have hK : IsClosed K := by
    refine ((isCompact_iUnion fun i => isCompact_Icc.image (hcl i)).union
      (isCompact_iUnion fun m => (hW m).image_of_continuousOn ?_)).isClosed
    exact ((FiberBundle.continuous_proj _ _).comp_continuousOn
      (hA.arc_regular m).smooth.continuousOn).mono inter_subset_left
  have hg0 : (g 0).proj = (A.arc k 1).proj := by rw [h.left_apply]
  have hx : (g 0).proj ∉ K := by
    rw [hg0]
    rintro (hx | hx) <;> simp only [mem_iUnion] at hx
    · obtain ⟨i, t, -, e⟩ := hx
      exact hA.loop_ne_arc i k t 1 (right_mem_Icc.2 zero_le_one) e
    · obtain ⟨m, t, ⟨ht, ht₁, ht₂⟩, e⟩ := hx
      rcases hA.arc_meet m k t ht 1 (right_mem_Icc.2 zero_le_one) e with
        ⟨rfl, rfl⟩ | ⟨-, he, -⟩ | ⟨rfl, -, hj⟩
      · rw [if_pos rfl] at ht₁
        exact ht₁ hVk1
      · exact one_ne_zero he
      · obtain rfl := hA.junction_right_unique hj ⟨g, α, β, h⟩
        rw [if_pos rfl] at ht₂
        exact ht₂ hVl0
  filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy d hd hdy
  rcases hd with hd | hd <;> obtain ⟨i, hd⟩ := mem_iUnion.1 hd
  · obtain ⟨t, -, e⟩ := exists_of_mem_framedPoints hd
    refine absurd (show y ∈ K from .inl (mem_iUnion.2 ⟨i, Int.fract t,
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩)) hy
    have := (hA.loop_periodic i).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at this
    show (A.loop i (t - ⌊t⌋)).proj = y
    rw [this, e, hdy]
  · obtain ⟨t, ht, r, hr, rfl⟩ := hd
    by_cases htk : i = k ∧ t ∈ Vk'
    · obtain ⟨rfl, htV⟩ := htk
      obtain ⟨he, hlt⟩ := hk ⟨hVksub htV, ht⟩
      exact ⟨α t, by simpa [Real.dist_eq] using hlt, he⟩
    by_cases htl : i = l ∧ t ∈ Vl'
    · obtain ⟨rfl, htV⟩ := htl
      obtain ⟨he, hlt⟩ := hl ⟨hVlsub htV, ht⟩
      exact ⟨β t, by simpa [Real.dist_eq] using hlt, he⟩
    refine absurd (show y ∈ K from .inr (mem_iUnion.2 ⟨i, t, ⟨ht, ?_, ?_⟩, hdy⟩)) hy
    · split_ifs with e
      exacts [fun hV => htk ⟨e, hV⟩, mem_univ _]
    · split_ifs with e
      exacts [fun hV => htl ⟨e, hV⟩, mem_univ _]

end IsJoint

/-- In a joinable arrangement a point of the picture off the squares and not inside an arc or
circle is a junction, when its ends are paired. -/
lemma exists_junction_at {S : Set M} (hp : A.IsPairedIn S) {x : M}
    (hx : x ∈ A.picture.ribbonSet) (hS : x ∈ S)
    (hin : x ∉ (⋃ i, range fun t => (A.loop i t).proj) ∪
      ⋃ m, (fun t => (A.arc m t).proj) '' Ioo 0 1)
    (hsq : ∀ c, x ∉ A.square c '' Icc (0 : ℝ × ℝ) 1) :
    ∃ k l g α β, A.IsJoint k l g α β ∧ (g 0).proj = x := by
  have hna : ∀ q, A.endPoint q = x → ¬A.IsAttached q := fun q hq ⟨⟨c, p⟩, hp⟩ =>
    hsq c ⟨_, (A.label c).portPoint_mem p, hp.symm.trans hq⟩
  suffices ∃ k l, A.IsJunction k l ∧ (A.arc k 1).proj = x by
    obtain ⟨k, l, hj, e⟩ := this
    obtain ⟨g, α, β, hg⟩ := hj
    exact ⟨k, l, g, α, β, hg, by rw [← hg.left_apply, e]⟩
  obtain ⟨d, hd | hd, rfl⟩ := hx <;> obtain ⟨i, hd⟩ := mem_iUnion.1 hd
  · obtain ⟨t, -, e⟩ := exists_of_mem_framedPoints hd
    exact absurd (.inl (mem_iUnion.2 ⟨i, t, e⟩)) hin
  · obtain ⟨t, ht, e⟩ := exists_of_mem_framedPoints hd
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · have hpt : A.endPoint (i, 0) = d.framed.proj := by simpa [endPoint] using e
      obtain ⟨k, hk⟩ := (hp i).2 (hna _ hpt) (by rw [hpt]; exact hS)
      exact ⟨k, i, hk, by rw [hk.arc_eq]; exact e⟩
    · have hpt : A.endPoint (i, 1) = d.framed.proj := by simpa [endPoint] using e
      obtain ⟨l, hl⟩ := (hp i).1 (hna _ hpt) (by rw [hpt]; exact hS)
      exact ⟨i, l, hl, e⟩
    · exact absurd (.inr (mem_iUnion.2 ⟨i, t, h, e⟩)) hin

/-- Junctions of two arrangements at a point near which the pictures agree have one curve: the
second runs along the first by an increasing change of parameter. -/
theorem exists_common_curve [T2Space M] (hA : A.IsJoinable) {k l : A.Arc}
    {g : ℝ → TangentBundle I M} {α β : ℝ → ℝ} (h : A.IsJoint k l g α β) {k' l' : B.Arc}
    {g' : ℝ → TangentBundle I M} {α' β' : ℝ → ℝ} (h' : B.IsJoint k' l' g' α' β')
    (hx : (g' 0).proj = (g 0).proj) {V : Set M} (hV : IsOpen V) (hxV : (g 0).proj ∈ V)
    (hagree : ∀ d ∈ B.picture.ribbons, d.framed.proj ∈ V → d ∈ A.picture.ribbons) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧ F 0 = 0 ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), g' u = g (F u)) ∧ A.arcColour k = B.arcColour k' := by
  obtain ⟨L, S, hSo, hxS, hL, hLg⟩ :=
    exists_coordinate_along h.smooth (h.velocity_ne_zero hA)
  obtain ⟨ε, hε, hεL⟩ := Metric.eventually_nhds_iff.1 hLg
  -- the points of the second curve are on the first
  have hcore : ContinuousAt (fun u => (g' u).proj) 0 :=
    ((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).contMDiffAt.comp 0
      h'.smooth.self_of_nhds).continuousAt
  have hpic : ∀ᶠ u in 𝓝 (0 : ℝ), ∃ d ∈ B.picture.ribbons, d.framed = g' u := by
    obtain ⟨G, hG, hG', hG0, -, hαG⟩ := exists_increasing_inverse h'.smooth_left h'.deriv_left 1
    obtain ⟨F, hF, hF', hF0, -, hβF⟩ := exists_increasing_inverse h'.smooth_right h'.deriv_right 0
    rw [h'.left_one] at hG0 hαG
    rw [h'.right_zero] at hF0 hβF
    have hsl := strictMono_of_deriv_pos hG'
    have hsr := strictMono_of_deriv_pos hF'
    have hGt : Tendsto G (𝓝[≤] 0) (𝓝[Icc (0 : ℝ) 1] 1) := by
      rw [nhdsWithin_Icc_eq_nhdsLE zero_lt_one]
      exact tendsto_nhdsWithin_iff.2 ⟨(hG.continuous.tendsto' 0 1 hG0).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun u hu => hG0 ▸ hsl.monotone hu⟩
    have hFt : Tendsto F (𝓝[≥] 0) (𝓝[Icc (0 : ℝ) 1] 0) := by
      rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
      exact tendsto_nhdsWithin_iff.2 ⟨(hF.continuous.tendsto' 0 0 hF0).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun u hu => hF0 ▸ hsr.monotone hu⟩
    rw [← nhdsLE_sup_nhdsGE, eventually_sup]
    constructor
    · filter_upwards [hGt.eventually (h'.eq_left.and self_mem_nhdsWithin),
        nhdsWithin_le_nhds hαG] with u ⟨hu, hI⟩ hu'
      exact ⟨_, .inr (mem_iUnion.2 ⟨k', mem_framedPoints hI⟩), by simp only [hu, hu']⟩
    · filter_upwards [hFt.eventually (h'.eq_right.and self_mem_nhdsWithin),
        nhdsWithin_le_nhds hβF] with u ⟨hu, hI⟩ hu'
      exact ⟨_, .inr (mem_iUnion.2 ⟨l', mem_framedPoints hI⟩), by simp only [hu, hu']⟩
  set f : ℝ → ℝ := fun u => L (g' u).proj
  have hto : Tendsto (fun u => (g' u).proj) (𝓝 0) (𝓝 (g 0).proj) := hx ▸ hcore.tendsto
  have hgf : ∀ᶠ u in 𝓝 (0 : ℝ), g' u = g (f u) := by
    filter_upwards [hpic, hto.eventually (hV.mem_nhds hxV),
      hto.eventually (h.eventually_eq hA hε)] with u ⟨d, hd, hdu⟩ huV hu
    obtain ⟨w, hw, e⟩ := hu d (hagree d hd (by rw [hdu]; exact huV)) (by rw [hdu])
    have hLw : L (g w).proj = w := hεL (by simpa [Real.dist_eq] using hw)
    rw [hdu] at e
    show g' u = g (L (g' u).proj)
    rw [e, hLw]
  have hf : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ f u := by
    filter_upwards [h'.smooth, hto.eventually (hSo.mem_nhds hxS)] with u hu huS
    exact ((hL.contMDiffAt (hSo.mem_nhds huS)).comp u
      ((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).contMDiffAt.comp u
        hu)).contDiffAt
  have hf0 : f 0 = 0 := by
    show L (g' 0).proj = 0
    rw [hx]
    exact hLg.self_of_nhds
  -- the directions agree
  have hv' : velocityIn g' univ 0 = deriv f 0 • velocityIn g univ 0 := by
    have hd := hf.self_of_nhds.differentiableAt (by simp)
    have hgf' : g' =ᶠ[𝓝[univ] (0 : ℝ)] fun u => g (f u) := nhdsWithin_univ (0 : ℝ) ▸ hgf
    rw [velocityIn_congr_nhds hgf' (mem_univ (0 : ℝ))]
    refine (mfderivWithin_curve_reparam (γ := fun u => (g u).proj)
      (by rw [hf0]; exact h.mdifferentiableAt.mdifferentiableWithinAt)
      hd.differentiableWithinAt (mapsTo_univ _ _) uniqueDiffWithinAt_univ).trans ?_
    rw [derivWithin_univ, hf0]
    rfl
  have hd' : ((g' 0, ⟨(g' 0).proj, (velocityIn (B.arc k') (Icc 0 1) 1 : E)⟩, B.arcColour k') :
      RibbonPoint κ I M) ∈ A.picture.ribbons := by
    refine hagree _ (.inr (mem_iUnion.2 ⟨k', ?_⟩)) (by show (g' 0).proj ∈ V; rw [hx]; exact hxV)
    rw [← h'.left_apply]
    exact mem_framedPoints (right_mem_Icc.2 zero_le_one)
  obtain ⟨c, hc, hceq, hcol⟩ : ∃ c : ℝ, 0 < c ∧
      velocityIn (B.arc k') (Icc 0 1) 1 = c • velocityIn g univ 0 ∧
        A.arcColour k = B.arcColour k' := by
    rcases hd' with hd' | hd' <;> obtain ⟨i, t, ht, r, hr, e⟩ := mem_iUnion.1 hd'
    · have e1 : (g 0).proj = (A.loop i t).proj :=
        hx ▸ congrArg (fun d : RibbonPoint κ I M => d.framed.proj) e
      rw [← h.left_apply] at e1
      exact absurd e1.symm (hA.loop_ne_arc i k t 1 (right_mem_Icc.2 zero_le_one))
    · have e1 : (A.arc k 1).proj = (A.arc i t).proj :=
        (congrArg (fun x : TangentBundle I M => x.proj) h.left_apply).trans
          (hx ▸ congrArg (fun d : RibbonPoint κ I M => d.framed.proj) e)
      have e2 := congrArg (fun d : RibbonPoint κ I M => ((d.direction.2 : E))) e
      have e3 := congrArg (fun d : RibbonPoint κ I M => d.colour) e
      dsimp only at e2 e3
      rcases hA.arc_meet k i 1 (right_mem_Icc.2 zero_le_one) t ht e1 with
        ⟨rfl, rfl⟩ | ⟨-, rfl, hj⟩ | ⟨h10, -, -⟩
      · exact ⟨r * deriv α 1, mul_pos hr (h.deriv_left 1),
          e2.trans (by rw [h.left_velocity, smul_smul]), e3.symm⟩
      · obtain rfl := hA.junction_right_unique hj ⟨g, α, β, h⟩
        exact ⟨r * deriv β 0, mul_pos hr (h.deriv_right 0),
          e2.trans (by rw [h.right_velocity, smul_smul]), h.colour_eq.trans e3.symm⟩
      · exact absurd h10 one_ne_zero
  have hfd : 0 < deriv f 0 := by
    rw [h'.left_velocity, hv', smul_smul] at hceq
    have := smul_left_injective ℝ (h.velocity_ne_zero hA) hceq
    exact (pos_iff_pos_of_mul_pos (this.symm ▸ hc)).1 (h'.deriv_left 1)
  obtain ⟨F, hF, hF', hFf⟩ := exists_increasing_of_germ hf hfd
  refine ⟨F, hF, hF', hFf.self_of_nhds.trans hf0, ?_, hcol⟩
  filter_upwards [hgf, hFf] with u hu hu'
  rw [hu, hu']

end RibbonArrangement

end Canon.Skein

end
