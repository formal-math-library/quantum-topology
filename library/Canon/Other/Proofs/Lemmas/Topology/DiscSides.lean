import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# A hypersurface in a simply connected space has two sides

A set in a simply connected Hausdorff space is called flat when every compact part of it lies in
the middle level of an open product neighbourhood. Its two sides at any point are not joined by a
path missing it: the angle across the product would turn once round the loop closed by such a
path. The set need be neither compact nor have a product neighbourhood as a whole.

## Main results

* `Canon.DiscSides.not_joinedIn_compl`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval Real

namespace Canon.DiscSides

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Nonempty Y] {φ : Y × ℝ → X}

/-- The height in a product is continuous on it. -/
lemma continuousAt_height (hφ : IsOpenEmbedding φ) {z : X} (hz : z ∈ range φ) :
    ContinuousAt (fun x => (Function.invFun φ x).2) z := by
  obtain ⟨q, rfl⟩ := hz
  rw [hφ.continuousAt_iff.symm]
  exact continuous_snd.continuousAt.congr
    (Eventually.of_forall fun q' => by simp [Function.leftInverse_invFun hφ.injective q'])

/-- On a compact set a product neighbourhood of the middle level gives a map to the circle which
is `1` exactly at the middle level and winds once across it. -/
theorem exists_angle [T2Space X] [T2Space Y] (hφ : IsOpenEmbedding φ) {D K : Set X} {B : Set Y}
    (hB : IsCompact B) (hφD : ∀ y, φ (y, 0) ∈ D) (hK : IsCompact K)
    (hDK : D ∩ K ⊆ φ '' (interior B ×ˢ {0})) :
    ∃ (θ : C(K, Circle)) (ε : ℝ), 0 < ε ∧ (∀ z : K, θ z = 1 ↔ (z : X) ∈ D) ∧
      ∀ y h (z : K), y ∈ interior B → |h| < ε → (z : X) = φ (y, h) →
        θ z = Circle.exp (π * h / ε) := by
  classical
  obtain ⟨ε, hε, hfr⟩ : ∃ ε > 0, ∀ y ∈ frontier B, ∀ h, |h| ≤ ε → φ (y, h) ∉ K := by
    have hcF : IsCompact (frontier B) := hB.of_isClosed_subset isClosed_frontier
      hB.isClosed.frontier_subset
    have hopen : IsOpen (φ ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage hφ.continuous
    have hsub : frontier B ×ˢ ({0} : Set ℝ) ⊆ φ ⁻¹' Kᶜ := by
      rintro ⟨y, h⟩ ⟨hy, rfl : h = 0⟩ hyK
      obtain ⟨⟨y', h'⟩, ⟨hy', -⟩, he⟩ := hDK ⟨hφD y, hyK⟩
      obtain rfl := (Prod.ext_iff.1 (hφ.injective he)).1
      exact hy.2 hy'
    obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ :=
      generalized_tube_lemma hcF isCompact_singleton hopen hsub
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
    refine ⟨δ / 2, half_pos hδ, fun y hy h hh => hUV (mk_mem_prod (hU hy) (hball ?_))⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  set O := φ '' (interior B ×ˢ Ioo (-ε) ε)
  set f : X → Circle := fun x => Circle.exp (π * (Function.invFun φ x).2 / ε)
  have hfφ : ∀ q, f (φ q) = Circle.exp (π * q.2 / ε) := fun q => by
    simp [f, Function.leftInverse_invFun hφ.injective q]
  have hO : IsOpen O := hφ.isOpenMap _ (isOpen_interior.prod isOpen_Ioo)
  have hC : IsCompact (φ '' (B ×ˢ Icc (-ε) ε)) := (hB.prod isCompact_Icc).image hφ.continuous
  have hedge : ∀ x ∈ K, x ∈ φ '' (B ×ˢ Icc (-ε) ε) → x ∉ O → f x = Circle.exp π := by
    rintro _ hxK ⟨⟨y, h⟩, ⟨hy, hh⟩, rfl⟩ hxO
    have hyi : y ∈ interior B := by
      by_contra hyi
      exact hfr y ⟨subset_closure hy, hyi⟩ h (abs_le.2 hh) hxK
    have hhb : h = ε ∨ h = -ε := by
      by_contra hne
      simp only [not_or] at hne
      exact hxO ⟨(y, h), ⟨hyi, lt_of_le_of_ne hh.1 (Ne.symm hne.2), lt_of_le_of_ne hh.2 hne.1⟩,
        rfl⟩
    rcases hhb with rfl | rfl
    · rw [hfφ, mul_div_assoc, div_self hε.ne', mul_one]
    · rw [hfφ, mul_div_assoc, neg_div, div_self hε.ne', mul_neg, mul_one]
      exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  set g : X → Circle := fun x => if x ∈ O then f x else Circle.exp π
  have hg : ContinuousOn g K := by
    have h1 : ContinuousOn g (K ∩ φ '' (B ×ˢ Icc (-ε) ε)) := by
      refine ContinuousOn.congr (fun x hx => ?_) (f := f) fun x hx => ?_
      · refine (Circle.exp.continuous.continuousAt.comp
          (f := fun x => π * (Function.invFun φ x).2 / ε)
          ((continuousAt_const.mul (continuousAt_height hφ ?_)).div_const ε)).continuousWithinAt
        exact image_subset_range _ _ hx.2
      · by_cases hxO : x ∈ O
        · simp [g, hxO]
        · simp [g, hxO, hedge x hx.1 hx.2 hxO]
    have h2 : ContinuousOn g (K \ O) :=
      (continuousOn_const (c := Circle.exp π)).congr fun x hx => if_neg hx.2
    refine (h1.union_of_isClosed h2 (hK.isClosed.inter hC.isClosed)
      (hK.isClosed.sdiff hO)).mono fun x hx => ?_
    by_cases hxO : x ∈ O
    · obtain ⟨q, hq, rfl⟩ := hxO
      exact .inl ⟨hx, q, ⟨interior_subset hq.1, Ioo_subset_Icc_self hq.2⟩, rfl⟩
    · exact .inr ⟨hx, hxO⟩
  refine ⟨⟨K.domRestrict g, hg.domRestrict⟩, ε, hε, fun z => ⟨fun hz => ?_, fun hz => ?_⟩,
    fun y h z hy hh hz => ?_⟩
  · change g z = 1 at hz
    by_cases hzO : (z : X) ∈ O
    · obtain ⟨⟨y, h⟩, ⟨hy, hh⟩, he⟩ := hzO
      have hzO' : (z : X) ∈ O := ⟨(y, h), ⟨hy, hh⟩, he⟩
      rw [show g z = f z from if_pos hzO', ← he, hfφ] at hz
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 hz
      have hm' : h = 2 * m * ε := by
        field_simp at hm
        linarith
      have hm0 : m = 0 := by
        have h2 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith [hh.1], by nlinarith [hh.2]⟩
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      obtain rfl : h = 0 := by rw [hm', hm0]; simp
      exact he ▸ hφD y
    · simp only [g, if_neg hzO] at hz
      have := congrArg (Subtype.val) hz
      simp [Complex.exp_pi_mul_I] at this
      norm_num at this
  · obtain ⟨⟨y, h⟩, ⟨hy, rfl : h = 0⟩, he⟩ := hDK ⟨hz, z.2⟩
    have hzO : (z : X) ∈ O := ⟨(y, 0), ⟨hy, neg_lt_zero.2 hε, hε⟩, he⟩
    show g z = 1
    rw [show g z = f z from if_pos hzO, ← he, hfφ]
    simp
  · have hzO : (z : X) ∈ O := ⟨(y, h), ⟨hy, abs_lt.1 hh⟩, hz.symm⟩
    show g z = _
    rw [show g z = f z from if_pos hzO, hz, hfφ]

/-- A continuous real function whose exponential is never `1` on an interval stays between two
consecutive multiples of `2 π`. -/
lemma mem_Ioo_of_exp_ne_one {s : Set ℝ} (hs : IsPreconnected s) {L : ℝ → ℝ}
    (hL : ContinuousOn L s) (hne : ∀ t ∈ s, Circle.exp (L t) ≠ 1) {a b : ℝ} (ha : a ∈ s)
    (hb : b ∈ s) {m : ℤ} (hm : L a ∈ Ioo (2 * π * m) (2 * π * (m + 1))) :
    L b ∈ Ioo (2 * π * m) (2 * π * (m + 1)) := by
  have key : ∀ k : ℤ, 2 * π * k ∈ L '' s → False := by
    rintro k ⟨t, ht, he⟩
    exact hne t ht (Circle.exp_eq_one.2 ⟨k, by rw [he]; ring⟩)
  constructor
  · by_contra h
    refine key m (hs.intermediate_value hb ha hL ⟨not_lt.1 h, hm.1.le⟩)
  · by_contra h
    refine key (m + 1) ?_
    push_cast
    exact hs.intermediate_value ha hb hL ⟨hm.2.le, not_lt.1 h⟩

/-- The two sides of a flat set at a point of it are not joined by a path missing it. -/
theorem not_joinedIn_compl [T2Space X] [T2Space Y] [SimplyConnectedSpace X]
    [LocallyConnectedSpace Z] {D : Set X}
    (hflat : ∀ K : Set X, IsCompact K → ∃ (φ : Y × ℝ → X) (B : Set Y), IsOpenEmbedding φ ∧
      IsCompact B ∧ (∀ y, φ (y, 0) ∈ D) ∧ D ∩ K ⊆ φ '' (interior B ×ˢ {0}))
    {ψ : Z × ℝ → X} (hψ : IsOpenEmbedding ψ) (hψD : ∀ q, ψ q ∈ D ↔ q.2 = 0) (z₀ : Z) {s : ℝ}
    (hs : 0 < s) : ¬ JoinedIn Dᶜ (ψ (z₀, s)) (ψ (z₀, -s)) := by
  rintro ⟨α, hα⟩
  -- the loop across and back
  let cr : Path (ψ (z₀, -s)) (ψ (z₀, s)) :=
    { toFun := fun u => ψ (z₀, (2 * (u : ℝ) - 1) * s)
      continuous_toFun := hψ.continuous.comp (by fun_prop)
      source' := by simp
      target' := by norm_num }
  let γ := cr.trans α
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (Path.refl (ψ (z₀, -s))) γ
  obtain ⟨φ, B, hφ, hB, hφD, hDK⟩ := hflat (range H) (isCompact_range H.continuous)
  obtain ⟨θ, ε, hε, hθD, hθ⟩ := exists_angle hφ hB hφD (isCompact_range H.continuous) hDK
  -- a real lift along the loop with equal ends
  let G : C(I × I, Circle) := θ.comp ⟨fun q => ⟨H q, mem_range_self q⟩, by fun_prop⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (G (0, 0))
  have hG0 : ∀ t, G (0, t) = Circle.exp (ContinuousMap.const I a t) := fun t => by
    simp only [ContinuousMap.const_apply, ha]
    exact congrArg θ (Subtype.ext ((H.apply_zero t).trans (H.apply_zero 0).symm))
  let L := Circle.isCoveringMap_exp.liftHomotopy G (ContinuousMap.const I a) hG0
  have hL : ∀ q, Circle.exp (L q) = G q :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G _ hG0)
  have hside : ∀ e : I, (∀ u, H (u, e) = H (0, e)) → L (1, e) = L (0, e) := fun e he =>
    Circle.isCoveringMap_exp.const_of_comp (g := fun u => L (u, e))
      (L.continuous.comp (by fun_prop))
      (fun u v => by simp only [hL]; exact congrArg θ (Subtype.ext ((he u).trans (he v).symm))) 1 0
  have hends : L (1, 0) = L (1, 1) := by
    rw [hside 0 fun u => by rw [Path.Homotopy.source, Path.Homotopy.source],
      hside 1 fun u => by rw [Path.Homotopy.target, Path.Homotopy.target],
      Circle.isCoveringMap_exp.liftHomotopy_zero, Circle.isCoveringMap_exp.liftHomotopy_zero]
    rfl
  -- the lift along the two halves
  let l : ℝ → ℝ := fun u => L (1, projIcc 0 1 zero_le_one u)
  have hl : Continuous l := L.continuous.comp (by fun_prop)
  have hlD : ∀ u : I, Circle.exp (l u) = 1 ↔ γ u ∈ D := fun u => by
    simp only [l, projIcc_val, hL]
    refine (hθD _).trans ?_
    show H (1, u) ∈ D ↔ γ u ∈ D
    rw [H.apply_one]
    rfl
  have hhalf : ∀ u : I, (u : ℝ) ≤ 1 / 2 → γ u = ψ (z₀, (4 * (u : ℝ) - 1) * s) := fun u hu => by
    simp only [γ, Path.trans_apply, dif_pos hu]
    show ψ _ = _
    congr 2
    ring
  have hne1 : ∀ u ∈ Ioc (1 / 4 : ℝ) 1, Circle.exp (l u) ≠ 1 := by
    intro u hu h
    have huI : u ∈ I := ⟨by linarith [hu.1], hu.2⟩
    have hD := (hlD ⟨u, huI⟩).1 h
    rcases le_or_gt u (1 / 2) with h2 | h2
    · rw [hhalf _ h2, hψD] at hD
      simp only [mul_eq_zero, hs.ne', or_false] at hD
      linarith [hu.1]
    · simp only [γ, Path.trans_apply, dif_neg (not_le.2 h2)] at hD
      exact hα _ hD
  have hne0 : ∀ u ∈ Ico (0 : ℝ) (1 / 4), Circle.exp (l u) ≠ 1 := by
    intro u hu h
    have huI : u ∈ I := ⟨hu.1, by linarith [hu.2]⟩
    have hD := (hlD ⟨u, huI⟩).1 h
    rw [hhalf ⟨u, huI⟩ (by show u ≤ 1 / 2; linarith [hu.2]), hψD] at hD
    simp only [mul_eq_zero, hs.ne', or_false] at hD
    linarith [hu.2]
  -- the height changes sign at the crossing
  have hmid : ψ (z₀, 0) ∈ D ∩ range H := ⟨(hψD _).2 rfl, (1, ⟨1 / 4, by norm_num, by norm_num⟩), by
    rw [H.apply_one]
    exact (hhalf _ (by show (1 / 4 : ℝ) ≤ 1 / 2; norm_num)).trans (by norm_num)⟩
  obtain ⟨⟨y₀, h₀⟩, ⟨hy₀, rfl : h₀ = 0⟩, hy⟩ := hDK hmid
  set T := φ '' (interior B ×ˢ Ioo (-ε) ε) with hT
  have hTo : IsOpen T := hφ.isOpenMap _ (isOpen_interior.prod isOpen_Ioo)
  have hmidT : ψ (z₀, 0) ∈ T := ⟨(y₀, 0), ⟨hy₀, neg_lt_zero.2 hε, hε⟩, hy⟩
  obtain ⟨V₁, J, hV₁, hJ, hz₁, h0J, hVJ⟩ :=
    isOpen_prod_iff.1 (hTo.preimage hψ.continuous) z₀ 0 hmidT
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hJ 0 h0J
  set V := connectedComponentIn V₁ z₀
  have hV : V ⊆ V₁ := connectedComponentIn_subset _ _
  have hVo : IsOpen V := hV₁.connectedComponentIn
  have hz₀ : z₀ ∈ V := mem_connectedComponentIn hz₁
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  let h' : Z × ℝ → ℝ := fun q => (Function.invFun φ (ψ q)).2
  have hW : V ×ˢ Ioo (-δ) δ ⊆ ψ ⁻¹' T := fun q hq => hVJ ⟨hV hq.1, hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.2 hq.2)⟩
  have hsign : ∀ S ⊆ V ×ˢ Ioo (-δ) δ, IsPreconnected S → (∀ q ∈ S, q.2 ≠ 0) → ∀ a ∈ S, ∀ b ∈ S,
      0 < h' a → 0 < h' b := by
    intro S hS hSc hS0 a ha b hb hpos
    by_contra hb'
    obtain ⟨q, hq, hq0⟩ := hSc.intermediate_value hb ha (f := h') (fun q hq =>
      ((continuousAt_height hφ (image_subset_range _ _ (hW (hS hq) :))).comp
        hψ.continuous.continuousAt).continuousWithinAt) ⟨not_lt.1 hb', hpos.le⟩
    obtain ⟨⟨y, h⟩, -, he⟩ := hW (hS hq)
    refine hS0 q hq ((hψD q).1 ?_)
    rw [← he]
    simp only [h', ← he, Function.leftInverse_invFun hφ.injective (y, h)] at hq0
    exact hq0 ▸ hφD y
  set Sp := V ×ˢ Ioo (0 : ℝ) δ
  set Sn := V ×ˢ Ioo (-δ) (0 : ℝ)
  have hSp : Sp ⊆ V ×ˢ Ioo (-δ) δ := prod_mono_right (Ioo_subset_Ioo_left (by linarith))
  have hSn : Sn ⊆ V ×ˢ Ioo (-δ) δ := prod_mono_right (Ioo_subset_Ioo_right (by linarith))
  have hcont : ∀ q ∈ V ×ˢ Ioo (-δ) δ, ContinuousAt h' q := fun q hq =>
    (continuousAt_height hφ (image_subset_range _ _ (hW hq))).comp hψ.continuous.continuousAt
  have hnz : ∀ q ∈ V ×ˢ Ioo (-δ) δ, q.2 ≠ 0 → h' q ≠ 0 := fun q hq hq2 h0 => by
    obtain ⟨⟨y, h⟩, -, he⟩ := hW hq
    refine hq2 ((hψD q).1 ?_)
    simp only [h', ← he, Function.leftInverse_invFun hφ.injective (y, h)] at h0
    exact he ▸ h0 ▸ hφD y
  have hopp : ∀ p ∈ Sp, ∀ n ∈ Sn, ¬ (0 < h' p ↔ 0 < h' n) := by
    intro p hp n hn hiff
    have hpc : IsPreconnected Sp := hVc.prod isPreconnected_Ioo
    have hnc : IsPreconnected Sn := hVc.prod isPreconnected_Ioo
    have hoff : ∀ q ∈ V ×ˢ Ioo (-δ) δ, q.2 ≠ 0 → (0 < h' q ↔ 0 < h' p) := fun q hq hq2 => by
      rcases lt_or_gt_of_ne hq2 with hneg | hpos
      · rw [hiff]
        exact ⟨hsign Sn hSn hnc (fun r hr => hr.2.2.ne) q ⟨hq.1, hq.2.1, hneg⟩ n hn,
          hsign Sn hSn hnc (fun r hr => hr.2.2.ne) n hn q ⟨hq.1, hq.2.1, hneg⟩⟩
      · exact ⟨hsign Sp hSp hpc (fun r hr => hr.2.1.ne') q ⟨hq.1, hpos, hq.2.2⟩ p hp,
          hsign Sp hSp hpc (fun r hr => hr.2.1.ne') p hp q ⟨hq.1, hpos, hq.2.2⟩⟩
    have hlim : ∀ q ∈ V ×ˢ Ioo (-δ) δ, ∀ c : ℝ, (∀ r ∈ V ×ˢ Ioo (-δ) δ, r.2 ≠ 0 → 0 ≤ c * h' r) →
        0 ≤ c * h' q := fun q hq c hc => by
      rcases ne_or_eq q.2 0 with h2 | h2
      · exact hc q hq h2
      obtain ⟨x, u₀⟩ := q
      obtain rfl : u₀ = 0 := h2
      have ht : ContinuousAt (fun u : ℝ => c * h' (x, u)) 0 := continuousAt_const.mul
        (ContinuousAt.comp (f := fun u : ℝ => (x, u)) (hcont _ hq)
          (Continuous.prodMk_right x).continuousAt)
      refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (ht.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
      exact hc _ ⟨hq.1, (neg_lt_zero.2 hδ).trans hu.1, hu.2⟩ hu.1.ne'
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), φ (y₀, t) ∈ ψ '' (V ×ˢ Ioo (-δ) δ) :=
      (hφ.continuous.comp (Continuous.prodMk_right y₀)).continuousAt
        ((hψ.isOpenMap _ (hVo.prod isOpen_Ioo)).mem_nhds
          ⟨(z₀, 0), ⟨hz₀, by simp [hδ]⟩, hy.symm⟩)
    obtain ⟨η, hη, hball'⟩ := Metric.eventually_nhds_iff.1 hev
    have key : ∀ c : ℝ, (∀ r ∈ V ×ˢ Ioo (-δ) δ, r.2 ≠ 0 → 0 ≤ c * h' r) → c = 0 := by
      intro c hc
      have hat : ∀ t : ℝ, |t| < η → 0 ≤ c * t := fun t ht => by
        obtain ⟨q, hq, he⟩ := hball' (show dist t 0 < η by rwa [Real.dist_eq, sub_zero])
        have := hlim q hq c hc
        simpa only [h', he, Function.leftInverse_invFun hφ.injective (y₀, t)] using this
      have h1 := hat (η / 2) (by rw [abs_of_pos (half_pos hη)]; linarith)
      have h2 := hat (-(η / 2)) (by rw [abs_neg, abs_of_pos (half_pos hη)]; linarith)
      nlinarith
    rcases em (0 < h' p) with hp' | hp'
    · exact one_ne_zero (key 1 fun r hr hr2 => by rw [one_mul]; exact ((hoff r hr hr2).2 hp').le)
    · exact neg_ne_zero.2 one_ne_zero (key (-1) fun r hr hr2 => by
        have : ¬ 0 < h' r := fun h => hp' ((hoff r hr hr2).1 h)
        linarith [not_lt.1 this])
  -- so the lift leaves the crossing on opposite sides
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 ((hlD ⟨1 / 4, by norm_num, by norm_num⟩).2 (by
    rw [hhalf _ (by show (1 / 4 : ℝ) ≤ 1 / 2; norm_num)]
    exact (hψD _).2 (by norm_num)))
  obtain ⟨η, hη, hη4, hnear⟩ : ∃ η > 0, η < 1 / 4 ∧ ∀ u, |u - 1 / 4| < η →
      ((z₀, (4 * u - 1) * s) : Z × ℝ) ∈ V ×ˢ Ioo (-δ) δ ∧
      l u = 2 * π * k + π * h' (z₀, (4 * u - 1) * s) / ε := by
    have hu0 : ∀ᶠ u in 𝓝 (1 / 4 : ℝ), ((z₀, (4 * u - 1) * s) : Z × ℝ) ∈ V ×ˢ Ioo (-δ) δ :=
      (show Continuous fun u : ℝ => ((z₀, (4 * u - 1) * s) : Z × ℝ) by fun_prop).continuousAt
        ((hVo.prod isOpen_Ioo).mem_nhds ⟨hz₀, by norm_num [hδ]⟩)
    have hmidh : h' (z₀, (4 * (1 / 4) - 1) * s) = 0 := by
      norm_num [h', ← hy, Function.leftInverse_invFun hφ.injective (y₀, 0)]
    have hd : ∀ᶠ u in 𝓝 (1 / 4 : ℝ),
        |l u - (2 * π * k + π * h' (z₀, (4 * u - 1) * s) / ε)| < 2 * π := by
      have hcd : ContinuousAt (fun u : ℝ => l u - (2 * π * k + π * h' (z₀, (4 * u - 1) * s) / ε))
          (1 / 4) := hl.continuousAt.sub (continuousAt_const.add ((continuousAt_const.mul
            ((hcont _ ⟨hz₀, by norm_num [hδ]⟩).comp (by fun_prop))).div_const ε))
      have := hcd.eventually (Metric.ball_mem_nhds _ Real.two_pi_pos)
      filter_upwards [this] with u hu
      rw [Real.dist_eq, hmidh, show l (1 / 4) = k * (2 * π) from hk] at hu
      calc |l u - (2 * π * k + π * h' (z₀, (4 * u - 1) * s) / ε)| = _ := by
            congr 1; ring
        _ < 2 * π := hu
    obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 (hu0.and hd)
    refine ⟨min η (1 / 8), lt_min hη (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      fun u hu => ?_⟩
    obtain ⟨hin, hlt⟩ := hb (show dist u (1 / 4) < η from hu.trans_le (min_le_left _ _))
    refine ⟨hin, ?_⟩
    have hu8 := abs_lt.1 (hu.trans_le (min_le_right _ _))
    have huI : u ∈ I := ⟨by linarith [hu8.1], by linarith [hu8.2]⟩
    obtain ⟨⟨y, h⟩, ⟨hy', hh⟩, he⟩ := hW hin
    have hval : θ ⟨H (1, ⟨u, huI⟩), mem_range_self _⟩ = Circle.exp (π * h / ε) :=
      hθ y h _ hy' (abs_lt.2 hh) (by
        rw [he]
        exact (H.apply_one _).trans (hhalf _ (by show u ≤ 1 / 2; linarith [hu8.2])))
    have hh' : h' (z₀, (4 * u - 1) * s) = h := by
      simp only [h', ← he, Function.leftInverse_invFun hφ.injective (y, h)]
    have hexp : Circle.exp (l u) = Circle.exp (2 * π * k + π * h / ε) := by
      rw [Circle.exp_add, show (2 * π * k : ℝ) = k * (2 * π) by ring,
        Circle.exp_eq_one.2 ⟨k, rfl⟩, one_mul, ← hval]
      show _ = G (1, ⟨u, huI⟩)
      rw [← hL]
      simp [l, projIcc_of_mem _ huI]
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 hexp
    rw [hh'] at hlt ⊢
    rw [hj, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have hj0 : j = 0 := by
      have : |(j : ℝ)| < 1 := by
        by_contra hge
        nlinarith [Real.two_pi_pos, not_lt.1 hge]
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    simpa [hj0] using hj
  set up := 1 / 4 + η / 2
  set un := 1 / 4 - η / 2
  obtain ⟨hpin, hlp⟩ := hnear up (by simp [up, abs_of_pos (half_pos hη), half_lt_self hη])
  obtain ⟨hnin, hln⟩ := hnear un (by simp [un, abs_of_pos (half_pos hη), half_lt_self hη])
  have hlpn : ∀ q ∈ V ×ˢ Ioo (-δ) δ, |h' q| < ε := fun q hq => by
    obtain ⟨⟨y, h⟩, ⟨-, hh⟩, he⟩ := hW hq
    simpa only [h', ← he, Function.leftInverse_invFun hφ.injective (y, h)] using abs_lt.2 hh
  have hsp : 0 < (4 * up - 1) * s := mul_pos (by simp only [up]; linarith) hs
  have hsn : (4 * un - 1) * s < 0 := mul_neg_of_neg_of_pos (by simp only [un]; linarith) hs
  set a₁ := h' (z₀, (4 * up - 1) * s)
  set b₁ := h' (z₀, (4 * un - 1) * s)
  have hint : ∀ x : ℝ, |x| < ε → x ≠ 0 → 2 * π * k + π * x / ε ∈
      Ioo (2 * π * ((if 0 < x then k else k - 1 : ℤ) : ℝ))
        (2 * π * ((if 0 < x then k else k - 1 : ℤ) + 1 : ℝ)) := fun x hx hx0 => by
    have h1 : |π * x / ε| < π := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hε, div_lt_iff₀ hε]
      exact mul_lt_mul_of_pos_left hx Real.pi_pos
    have h2 := abs_lt.1 h1
    split_ifs with h3
    · have : 0 < π * x / ε := by positivity
      constructor <;> linarith [Real.pi_pos]
    · have : π * x / ε < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos
          (lt_of_le_of_ne (not_lt.1 h3) hx0)) hε
      constructor <;> push_cast <;> linarith [Real.pi_pos]
  have hp1 : l 1 ∈ Ioo (2 * π * ((if 0 < a₁ then k else k - 1 : ℤ) : ℝ))
      (2 * π * ((if 0 < a₁ then k else k - 1 : ℤ) + 1 : ℝ)) :=
    mem_Ioo_of_exp_ne_one isPreconnected_Ioc hl.continuousOn hne1
      ⟨by simp [up, half_pos hη], by simp only [up]; linarith⟩ (right_mem_Ioc.2 (by norm_num))
      (hlp ▸ hint a₁ (hlpn _ hpin) (hnz _ hpin hsp.ne'))
  have hn0 : l 0 ∈ Ioo (2 * π * ((if 0 < b₁ then k else k - 1 : ℤ) : ℝ))
      (2 * π * ((if 0 < b₁ then k else k - 1 : ℤ) + 1 : ℝ)) :=
    mem_Ioo_of_exp_ne_one isPreconnected_Ico hl.continuousOn hne0
      ⟨by simp only [un]; linarith, by simp [un, half_pos hη]⟩ (left_mem_Ico.2 (by norm_num))
      (hln ▸ hint b₁ (hlpn _ hnin) (hnz _ hnin hsn.ne))
  have h01 : l 0 = l 1 := by simpa [l] using hends
  have hne := hopp _ ⟨hz₀, hsp, hpin.2.2⟩ _ ⟨hz₀, hnin.2.1, hsn⟩
  rw [h01] at hn0
  change ¬ (0 < a₁ ↔ 0 < b₁) at hne
  by_cases ha₁ : 0 < a₁
  · have hb₁ : ¬ 0 < b₁ := fun h => hne (iff_of_true ha₁ h)
    simp only [if_pos ha₁, if_neg hb₁] at hp1 hn0
    push_cast at hn0
    nlinarith [hp1.1, hn0.2]
  · have hb₁ : 0 < b₁ := by
      by_contra h
      exact hne (iff_of_false ha₁ h)
    simp only [if_neg ha₁, if_pos hb₁] at hp1 hn0
    push_cast at hp1
    nlinarith [hn0.1, hp1.2]

end Canon.DiscSides
