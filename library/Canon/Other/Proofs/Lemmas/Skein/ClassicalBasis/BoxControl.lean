import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxSubdivision

/-!
# Control of the curves close to a diagram

Curves close enough to a diagram in all boxes of a system keep its properties there: they are
monotone in each box, stay in the bands, meet a closed region in the piece of its box or at the
vertex only, and each of their inner points lies in some open region.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S}

/-- The properties of curves in a system of boxes that the diagram itself has. -/
structure BoxSystem.IsControlled (W : BoxSystem A B) (c : Fin B.numCurves → ℝ → S.carrier) :
    Prop where
  shaped : B.IsShapedCurves c
  end_eq : ∀ e ∈ B.ends, c e.1 (endParam e.2) = B.curve e.1 (endParam e.2)
  source : ∀ x, ∀ t ∈ (W.box x).domain, c (W.box x).curve t ∈ (W.box x).region.coords.source
  velocity_ne : ∀ x, ∀ t ∈ (W.box x).domain, (W.box x).velocity c t 0 ≠ 0
  mem_band : ∀ x, ∀ t ∈ (W.box x).domain,
    (W.box x).point c t 0 ∈ Icc (W.box x).region.a (W.box x).region.b →
    ((W.box x).region.lo (W.box x).region.a = (W.box x).region.hi (W.box x).region.a →
      (W.box x).point c t 0 ≠ (W.box x).region.a) →
    (W.box x).point c t 1 ∈ Ioo ((W.box x).region.lo ((W.box x).point c t 0))
      ((W.box x).region.hi ((W.box x).point c t 0))
  only_piece : ∀ x i, ∀ t ∈ paramDomain (B.isArc i), c i t ∈ (W.box x).region.closedCarrier →
    (i = (W.box x).curve ∧ ∃ k : ℤ, IsShift (B.isArc i) k ∧
      t + k ∈ Ioo (W.box x).left (W.box x).right) ∨
    ((W.box x).region.lo (W.box x).region.a = (W.box x).region.hi (W.box x).region.a ∧
      B.isArc i = true ∧ (∃ b, t = endParam b) ∧ c i t = (W.box x).region.vertex)
  end_slope : ∀ e : B.ends,
    0 < (W.endBox e).region.coords.differential (W.endBox e).region.vertex
        (endVelocity S (c e.1.1) e.1.2) 0 ∧
      (W.endBox e).region.coords.differential (W.endBox e).region.vertex
          (endVelocity S (c e.1.1) e.1.2) 1 /
        (W.endBox e).region.coords.differential (W.endBox e).region.vertex
          (endVelocity S (c e.1.1) e.1.2) 0 ∈
        Ioo (derivWithin (W.endBox e).region.lo
            (Icc (W.endBox e).region.a (W.endBox e).region.b) (W.endBox e).region.a)
          (derivWithin (W.endBox e).region.hi
            (Icc (W.endBox e).region.a (W.endBox e).region.b) (W.endBox e).region.a)
  exists_mem_carrier : ∀ i, ∀ t ∈ innerDomain (B.isArc i), ∃ x, (W.box x).curve = i ∧
    ∃ k : ℤ, IsShift (B.isArc i) k ∧ t + k ∈ (W.box x).domain ∧
      c i (t + k) ∈ (W.box x).region.carrier

lemma IsShapedCurves.apply_add {c : Fin B.numCurves → ℝ → S.carrier} (hc : B.IsShapedCurves c)
    {i : Fin B.numCurves} {k : ℤ} (hk : IsShift (B.isArc i) k) (t : ℝ) :
    c i (t + k) = c i t := by
  cases hi : B.isArc i
  · simpa using (hc.periodic i hi).int_mul k t
  · simp [hk hi]

lemma eventually_le_of_pos {η₀ : ℝ} (h : 0 < η₀) : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ η₀ :=
  mem_of_superset (Ioc_mem_nhdsGT h) fun _ hx => hx.2

/-- In a band, closed on the sides, the condition on the second coordinate is open. -/
lemma band_mem_nhds (R : GraphRegion S) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z 0 ∈ Icc R.a R.b → z 1 ∈ Ioo (R.lo (z 0)) (R.hi (z 0))) :
    {w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc R.a R.b → w 1 ∈ Ioo (R.lo (w 0)) (R.hi (w 0))} ∈
      𝓝 z := by
  by_cases h : z 0 ∈ Icc R.a R.b
  · set V : Set (EuclideanSpace ℝ (Fin 2)) := (fun w => w 0) ⁻¹' Icc R.a R.b
    have hl := (R.contDiffOn_lo.continuousOn _ h).comp (s := V)
      (GraphRegion.continuous_apply 0).continuousWithinAt fun w hw => hw
    have hh := (R.contDiffOn_hi.continuousOn _ h).comp (s := V)
      (GraphRegion.continuous_apply 0).continuousWithinAt fun w hw => hw
    have h1 := (GraphRegion.continuous_apply (1 : Fin 2)).continuousWithinAt (s := V) (x := z)
    have := ((hl.sub h1).eventually (gt_mem_nhds (sub_neg.2 (hz h).1))).and
      ((h1.sub hh).eventually (gt_mem_nhds (sub_neg.2 (hz h).2)))
    filter_upwards [eventually_nhdsWithin_iff.1 this] with w hw hw0
    exact ⟨sub_neg.1 (hw hw0).1, sub_neg.1 (hw hw0).2⟩
  · filter_upwards [((isClosed_Icc.preimage (GraphRegion.continuous_apply 0)).isOpen_compl
      ).mem_nhds h] with w hw hw0
    exact absurd hw0 hw

/-- Near a point of the target outside a closed set the points stay outside it. -/
lemma PlaneCoords.notMem_mem_nhds (κ : PlaneCoords S) {K : Set S.carrier} (hK : IsClosed K)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ κ.target) (h : κ.invFun z ∉ K) :
    {w | w ∈ κ.target → κ.invFun w ∉ K} ∈ 𝓝 z :=
  eventually_nhdsWithin_iff.1
    ((κ.contMDiffOn_invFun.continuousOn z hz).eventually_mem (hK.isOpen_compl.mem_nhds h))

namespace BoxSystem

variable (W : BoxSystem A B)

lemma uniqueDiffOn_domain : ∀ x, UniqueDiffOn ℝ (W.box x).domain
  | .inl e => (W.endBox_isAtEnd e).uniqueDiffOn (Finset.mem_filter.1 e.2).2
  | .inr m => by
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 (W.innerBox m).left_lt_right
    exact (W.innerBox m).uniqueDiffOn_domain ht
      ((W.innerBox_isInner m).2 (Ioo_subset_Icc_self ht))

/-- The boxes at one end of an arc are one box. -/
lemma eq_endBox {x : B.ends ⊕ Fin W.numInner} {i : Fin B.numCurves} (hi : B.isArc i = true)
    {b : Bool} (hx : (W.box x).curve = i) (hb : endParam b ∈ Ioo (W.box x).left (W.box x).right) :
    x = .inl ⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩ := by
  rcases x with e | m
  · obtain ⟨⟨j, b'⟩, he⟩ := e
    have hX := W.endBox_isAtEnd ⟨(j, b'), he⟩
    obtain rfl : j = i := hX.curve_eq.symm.trans hx
    congr 2
    by_contra hne
    obtain rfl : b = !b' := by revert hne; cases b <;> cases b' <;> simp
    exact hX.other_end (Ioo_subset_Icc_self hb)
  · have := (W.innerBox_isInner m).2 (Ioo_subset_Icc_self hb)
    rw [show (W.innerBox m).curve = i from hx, hi] at this
    cases b <;> simp [innerDomain, endParam] at this

theorem exists_isControlled : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c →
    W.IsClose η c → W.IsControlled c := by
  have hcl : ∀ {η c}, W.IsClose η c → ∀ x, (W.box x).IsCloseOn η c := fun h x => h.isCloseOn x
  -- velocities
  have hvel : ∀ x, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, (W.box x).IsCloseOn η c →
      ∀ t ∈ (W.box x).domain, (W.box x).velocity c t 0 ≠ 0 := fun x => by
    obtain ⟨σ, hσ, m, hm, hb⟩ := (W.box x).exists_bound_velocity (W.uniqueDiffOn_domain x)
    filter_upwards [eventually_le_of_pos (half_pos hm)] with η hη c hc t ht h0
    have h1 := (PiLp.norm_apply_le ((W.box x).velocity c t - (W.box x).velocity B.curve t) 0).trans
      (hc t ht).2.2
    have h2 := hb t ht
    rw [PiLp.sub_apply, h0, zero_sub, norm_neg, Real.norm_eq_abs] at h1
    rcases hσ with rfl | rfl <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  -- cones at the ends
  have hcone : ∀ e : B.ends, ∃ η > 0, ∃ δ > 0, (∀ c, B.IsShapedCurves c →
      c e.1.1 (endParam e.1.2) = B.curve e.1.1 (endParam e.1.2) →
      (W.endBox e).IsCloseOn η c →
      (0 < (W.endBox e).region.coords.differential (W.endBox e).region.vertex
          (endVelocity S (c e.1.1) e.1.2) 0 ∧
        (W.endBox e).region.coords.differential (W.endBox e).region.vertex
            (endVelocity S (c e.1.1) e.1.2) 1 /
          (W.endBox e).region.coords.differential (W.endBox e).region.vertex
            (endVelocity S (c e.1.1) e.1.2) 0 ∈
          Ioo (derivWithin (W.endBox e).region.lo
              (Icc (W.endBox e).region.a (W.endBox e).region.b) (W.endBox e).region.a)
            (derivWithin (W.endBox e).region.hi
              (Icc (W.endBox e).region.a (W.endBox e).region.b) (W.endBox e).region.a)) ∧
      ∀ t ∈ (W.endBox e).domain, t ≠ endParam e.1.2 → |t - endParam e.1.2| ≤ δ →
          (W.endBox e).point c t ∈ bandRegion (W.endBox e).region.a
          (W.endBox e).region.b (W.endBox e).region.lo (W.endBox e).region.hi) ∧
      Icc (endParam e.1.2 - δ) (endParam e.1.2 + δ) ⊆
        Ioo (W.endBox e).left (W.endBox e).right := fun e => by
    obtain ⟨η, hη, δ, hδ, h⟩ :=
      (W.endBox_isAtEnd e).exists_cone (Finset.mem_filter.1 e.2).2
    obtain ⟨h1, h2⟩ := (W.endBox_isAtEnd e).end_mem
    refine ⟨η, hη, min δ (min (endParam e.1.2 - (W.endBox e).left)
      ((W.endBox e).right - endParam e.1.2) / 2),
      lt_min hδ (half_pos (lt_min (sub_pos.2 h1) (sub_pos.2 h2))),
      fun c a b d => ⟨(h c a b d).1,
        fun t ht hne hle => (h c a b d).2 t ht hne (hle.trans (min_le_left _ _))⟩, fun t ht => ?_⟩
    have := min_le_right δ (min (endParam e.1.2 - (W.endBox e).left)
      ((W.endBox e).right - endParam e.1.2) / 2)
    have := lt_min (sub_pos.2 h1) (sub_pos.2 h2)
    have := min_le_left (endParam e.1.2 - (W.endBox e).left) ((W.endBox e).right - endParam e.1.2)
    have := min_le_right (endParam e.1.2 - (W.endBox e).left) ((W.endBox e).right - endParam e.1.2)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  choose ηc hηc δ hδ hcone hδI using hcone
  -- the band conditions
  have hband : ∀ x, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c → W.IsClose η c →
      ∀ t ∈ (W.box x).domain, (W.box x).point c t 0 ∈ Icc (W.box x).region.a (W.box x).region.b →
      ((W.box x).region.lo (W.box x).region.a = (W.box x).region.hi (W.box x).region.a →
        (W.box x).point c t 0 ≠ (W.box x).region.a) →
      (W.box x).point c t 1 ∈ Ioo ((W.box x).region.lo ((W.box x).point c t 0))
        ((W.box x).region.hi ((W.box x).point c t 0)) := by
    intro x
    set X := W.box x
    rcases x with e | m
    · set T := X.domain \ ball (endParam e.1.2) (δ e)
      have hT : IsCompact T := X.isCompact_domain.diff isOpen_ball
      have hvert : ∀ t ∈ T, X.point B.curve t 0 ≠ X.region.a := fun t ht h0 => by
        obtain ⟨σ, hσ, m, hm, hb⟩ := X.exists_bound_velocity (W.uniqueDiffOn_domain (.inl e))
        have hmono := X.strictMonoOn_point B.isShapedCurves X.source
          fun u hu => hm.trans_le (hb u hu)
        have he := Finset.mem_filter.1 e.2
        have h0' : X.point B.curve (endParam e.1.2) 0 = X.region.a := by
          show (W.endBox e).point B.curve _ 0 = _
          rw [Box.point, (W.endBox_isAtEnd e).curve_eq, (W.endBox_isAtEnd e).vertex_eq,
            (W.endBox_isAtEnd e).apply_vertex]
          simp [planePoint, X, BoxSystem.box]
        have : t = endParam e.1.2 := hmono.injOn ht.1
          ((W.endBox_isAtEnd e).end_mem_domain he.2) (show σ * _ = σ * _ by
            rw [h0']; exact congrArg _ h0)
        exact ht.2 (this ▸ mem_ball_self (hδ e))
      obtain ⟨η₀, hη₀, hmar⟩ := GraphRegion.exists_margin hT
        ((X.continuousOn_point B.isShapedCurves X.source).mono sdiff_subset)
        (G := {w | w 0 ∈ Icc X.region.a X.region.b →
          w 1 ∈ Ioo (X.region.lo (w 0)) (X.region.hi (w 0))}) fun t ht =>
        band_mem_nhds _ fun hu => X.mem_band t ht.1 hu fun _ => hvert t ht
      filter_upwards [eventually_le_of_pos hη₀, eventually_le_of_pos (hηc e)]
        with η h1 h2 c hc hcl' t ht hu hne
      by_cases hball : t ∈ ball (endParam e.1.2) (δ e)
      · rw [mem_ball, Real.dist_eq] at hball
        rcases eq_or_ne t (endParam e.1.2) with rfl | hte
        · refine absurd ?_ (hne (W.endBox_isAtEnd e).closes)
          show (W.endBox e).point c _ 0 = _
          rw [Box.point, (W.endBox_isAtEnd e).curve_eq, hcl'.1 _ e.2,
            (W.endBox_isAtEnd e).vertex_eq, (W.endBox_isAtEnd e).apply_vertex]
          simp [planePoint, X, BoxSystem.box]
        · exact (((hcone e c hc (hcl'.1 _ e.2) ((hcl hcl' (.inl e)).mono h2)).2 t ht hte
              hball.le).2)
      · exact hmar t ⟨ht, hball⟩ _ (((hcl hcl' (.inl e)) t ht).2.1.trans h1) hu
    · obtain ⟨η₀, hη₀, hmar⟩ := GraphRegion.exists_margin X.isCompact_domain
        (X.continuousOn_point B.isShapedCurves X.source)
        (G := {w | w 0 ∈ Icc X.region.a X.region.b →
          w 1 ∈ Ioo (X.region.lo (w 0)) (X.region.hi (w 0))}) fun t ht =>
        band_mem_nhds _ fun hu => X.mem_band t ht hu fun hclose =>
          absurd hclose (W.innerBox_isInner m).1.ne
      filter_upwards [eventually_le_of_pos hη₀] with η h1 c _ hcl' t ht hu _
      exact hmar t ht _ (((hcl hcl' (.inr m)) t ht).2.1.trans h1) hu
  -- subdivisions
  have hsub : ∀ i, ∃ N : ℕ, 8 ≤ N ∧ ∀ z ∈ paramDomain (B.isArc i),
      ∃ y, (W.box y).curve = i ∧ ∃ l : ℤ, IsShift (B.isArc i) l ∧
        ∀ t ∈ Icc (z - 3 / N) (z + 3 / N),
          t + l ∈ Ioo (W.box y).left (W.box y).right ∧
            (t ∈ innerDomain (B.isArc i) → t + l ∈ (W.box y).core) :=
    fun i => W.exists_subdivision i
  choose N hN8 hN using hsub
  let J : (i : Fin B.numCurves) → Fin (N i + 1) → Set ℝ := fun i k =>
    Icc ((k : ℕ) / (N i : ℝ) - 3 / N i) ((k : ℕ) / (N i : ℝ) + 3 / N i) ∩ Icc 0 1
  have hJ : ∀ i, ∀ t ∈ paramDomain (B.isArc i), ∃ k, ∃ k₀ : ℤ, IsShift (B.isArc i) k₀ ∧
      t + k₀ ∈ J i k := by
    intro i t ht
    obtain ⟨k₀, hk₀, h01⟩ : ∃ k₀ : ℤ, IsShift (B.isArc i) k₀ ∧ t + k₀ ∈ Icc (0 : ℝ) 1 := by
      cases hi : B.isArc i
      · exact ⟨-⌊t⌋, isShift_of_eq_false rfl _, by push_cast; linarith [Int.floor_le t],
          by push_cast; linarith [Int.lt_floor_add_one t]⟩
      · exact ⟨0, fun _ => rfl, by simpa [hi, paramDomain] using ht⟩
    have hN0 : (0 : ℝ) < N i := Nat.cast_pos.2 (by have := hN8 i; omega)
    have hle : ⌊(t + k₀) * N i⌋₊ ≤ N i :=
      Nat.floor_le_of_le (by nlinarith [h01.2])
    refine ⟨⟨_, Nat.lt_succ_of_le hle⟩, k₀, hk₀, ⟨?_, ?_⟩, h01⟩
    · rw [← sub_div, div_le_iff₀ hN0]
      linarith [Nat.floor_le (mul_nonneg h01.1 hN0.le)]
    · rw [← add_div, le_div_iff₀ hN0]
      linarith [Nat.lt_floor_add_one ((t + k₀) * N i)]
  have hbox : ∀ i (k : Fin (N i + 1)), ∃ y, (W.box y).curve = i ∧ ∃ l : ℤ, IsShift (B.isArc i) l ∧
      ∀ t ∈ J i k, t + l ∈ Ioo (W.box y).left (W.box y).right ∧ t + l ∈ (W.box y).domain ∧
        (t ∈ innerDomain (B.isArc i) → t + l ∈ (W.box y).core) := by
    intro i k
    have hz : ((k : ℕ) / (N i : ℝ)) ∈ paramDomain (B.isArc i) := B.Icc_subset_paramDomain i
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.1 k.2)
          (Nat.cast_nonneg _)⟩
    obtain ⟨y, hy, l, hl, h⟩ := hN i _ hz
    refine ⟨y, hy, l, hl, fun t ht => ⟨(h t ht.1).1, ⟨Ioo_subset_Icc_self (h t ht.1).1, ?_⟩,
      (h t ht.1).2⟩⟩
    rw [hy]
    exact add_mem_paramDomain hl (B.Icc_subset_paramDomain i ht.2)
  choose y hy l hl hyJ using hbox
  -- the parameters near the ends of a curve, and a curve read in a box
  let V : Fin B.numCurves → Set ℝ := fun i => ⋃ e ∈ {e : B.ends | e.1.1 = i},
    ball (endParam e.1.2) (δ e)
  have hV : ∀ i, IsOpen (V i) := fun i => isOpen_biUnion fun _ _ => isOpen_ball
  have hread : ∀ i k, ∀ c, B.IsShapedCurves c → ∀ t ∈ J i k,
      c (W.box (y i k)).curve (t + l i k) = c i t := fun i k c hc t _ => by
    rw [hy, hc.apply_add (hl i k)]
  have hP : ∀ i k, ContinuousOn (fun t => (W.box (y i k)).point B.curve (t + l i k)) (J i k) :=
    fun i k => ((W.box (y i k)).continuousOn_point B.isShapedCurves (W.box (y i k)).source).comp
      (continuous_add_const _).continuousOn fun t ht => (hyJ i k t ht).2.1
  have hJc : ∀ i k, IsCompact (J i k) := fun i k => isCompact_Icc.inter isCompact_Icc
  -- the closed regions
  have hpiece : ∀ x i k, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c → W.IsClose η c →
      ∀ t ∈ J i k, c i t ∈ (W.box x).region.closedCarrier →
      (i = (W.box x).curve ∧ ∃ k : ℤ, IsShift (B.isArc i) k ∧
        t + k ∈ Ioo (W.box x).left (W.box x).right) ∨
      ((W.box x).region.lo (W.box x).region.a = (W.box x).region.hi (W.box x).region.a ∧
        B.isArc i = true ∧ (∃ b, t = endParam b) ∧ c i t = (W.box x).region.vertex) := by
    intro x i k
    let P : Set ℝ := {t | i = (W.box x).curve ∧ ∃ m : ℤ, IsShift (B.isArc i) m ∧
      t + m ∈ Ioo (W.box x).left (W.box x).right}
    have hPo : IsOpen P := by
      rw [show P = ⋃ m ∈ {m : ℤ | i = (W.box x).curve ∧ IsShift (B.isArc i) m},
          (fun t : ℝ => t + m) ⁻¹' Ioo (W.box x).left (W.box x).right by
        ext t
        simp only [P, mem_iUnion₂]
        exact ⟨fun ⟨a, m, b, c⟩ => ⟨m, ⟨a, b⟩, c⟩, fun ⟨m, ⟨a, b⟩, c⟩ => ⟨a, m, b, c⟩⟩]
      exact isOpen_biUnion fun m _ => isOpen_Ioo.preimage (continuous_add_const _)
    let E : Set ℝ := if x.isLeft then V i else ∅
    have hE : IsOpen E := by
      simp only [E]; split_ifs
      exacts [hV i, isOpen_empty]
    have hT : IsCompact ((J i k \ P) \ E) := ((hJc i k).diff hPo).diff hE
    obtain ⟨η₀, hη₀, hmar⟩ := GraphRegion.exists_margin hT
      ((hP i k).mono (sdiff_subset.trans sdiff_subset))
      (G := {z | z ∈ (W.box (y i k)).region.coords.target →
        (W.box (y i k)).region.coords.invFun z ∉ (W.box x).region.closedCarrier}) fun t ht => by
      have hs := (W.box (y i k)).source _ (hyJ i k t ht.1.1).2.1
      refine PlaneCoords.notMem_mem_nhds _ (W.box x).region.isCompact_closedCarrier.isClosed
        ((W.box (y i k)).region.coords.map_source hs) fun hm => ?_
      rw [show (W.box (y i k)).region.coords.invFun ((W.box (y i k)).point B.curve (t + l i k)) =
        B.curve (W.box (y i k)).curve (t + l i k) from (W.box (y i k)).region.coords.left_inv hs,
        hread i k _ B.isShapedCurves t ht.1.1] at hm
      have htp := B.Icc_subset_paramDomain i ht.1.1.2
      rcases (W.box x).only_piece i t htp hm with ⟨h1, m, h2, h3⟩ | ⟨h1, h2⟩
      · exact ht.1.2 ⟨h1, m, h2, h3⟩
      · rcases x with e' | m
        · refine ht.2 ?_
          rcases mem_innerDomain_or_eq_endParam htp with hi' | ⟨hi, b, rfl⟩
          · have he' := Finset.mem_filter.1 e'.2
            have := (W.endBox_isAtEnd e').vertex_eq ▸ B.isTransverse.end_mem_marked he'.2 e'.1.2
            exact absurd (h2 ▸ this) (B.isTransverse.notMem_marked hi')
          · simp only [E, Sum.isLeft_inl, if_true, V]
            exact mem_iUnion₂.2 ⟨⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl,
              mem_ball_self (hδ _)⟩
        · exact (W.innerBox_isInner m).1.ne h1
    filter_upwards [eventually_le_of_pos hη₀, eventually_all.2 fun e => eventually_le_of_pos
        (hηc e)]
      with η h1 h2 c hc hclose t ht hm
    by_cases htP : t ∈ P
    · exact .inl htP
    by_cases htE : t ∈ E
    · rcases x with e' | m
      · simp only [E, Sum.isLeft_inl, if_true, V] at htE
        obtain ⟨⟨⟨i', b⟩, he⟩, (rfl : i' = i), hb⟩ := mem_iUnion₂.1 htE
        rw [mem_ball, Real.dist_eq] at hb
        have hcur := (W.endBox_isAtEnd ⟨(i', b), he⟩).curve_eq
        have hIoo : t ∈ Ioo (W.endBox ⟨(i', b), he⟩).left (W.endBox ⟨(i', b), he⟩).right :=
          hδI _ ⟨by linarith [(abs_lt.1 hb).1], by linarith [(abs_lt.1 hb).2]⟩
        by_cases hee : (⟨(i', b), he⟩ : B.ends) = e'
        · subst hee
          exact .inl ⟨hcur.symm, 0, fun _ => rfl, by simpa [BoxSystem.box] using hIoo⟩
        rcases eq_or_ne t (endParam b) with rfl | hte
        · rw [hclose.1 _ he] at hm ⊢
          have hi := (Finset.mem_filter.1 he).2
          rcases (W.box (.inl e')).only_piece i' _ (hi ▸ endParam_mem_paramDomain b) hm with
            h | ⟨h3, h4⟩
          · exact .inl h
          · exact .inr ⟨h3, hi, ⟨b, rfl⟩, h4⟩
        · exfalso
          have hd : t ∈ (W.endBox ⟨(i', b), he⟩).domain :=
            ⟨Ioo_subset_Icc_self hIoo, by rw [hcur]; exact B.Icc_subset_paramDomain i' ht.2⟩
          have hcar : c i' t ∈ (W.endBox ⟨(i', b), he⟩).region.carrier := by
            rw [GraphRegion.carrier_eq]
            have := hcone ⟨(i', b), he⟩ c hc (hclose.1 _ he)
              ((hcl hclose (.inl ⟨(i', b), he⟩)).mono (h2 _)) |>.2 t hd hte hb.le
            have hs := ((hcl hclose (.inl ⟨(i', b), he⟩)) t hd).1
            simp only [Box.point, BoxSystem.box, Sum.elim_inl, hcur] at this hs
            exact ⟨hs, this⟩
          exact disjoint_left.1 ((W.disjoint_endBox e' _ (Ne.symm hee)).closure_left
            (W.endBox ⟨(i', b), he⟩).region.isOpen_carrier)
            (GraphRegion.closedCarrier_subset_closure _ hm) hcar
      · simp [E] at htE
    · exfalso
      have hd := (hyJ i k t ht).2.1
      obtain ⟨hs, hd1, -⟩ := (hcl hclose (y i k)) _ hd
      refine hmar t ⟨⟨ht, htP⟩, htE⟩ _ (hd1.trans h1)
        ((W.box (y i k)).region.coords.map_source hs) ?_
      rwa [show (W.box (y i k)).region.coords.invFun ((W.box (y i k)).point c (t + l i k)) =
        c (W.box (y i k)).curve (t + l i k) from (W.box (y i k)).region.coords.left_inv hs,
        hread i k c hc t ht]
  -- every inner point is in an open region
  have hcover : ∀ i k, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c → W.IsClose η c →
      ∀ t ∈ J i k, t ∈ innerDomain (B.isArc i) → ∃ x, (W.box x).curve = i ∧
        ∃ m : ℤ, IsShift (B.isArc i) m ∧ t + m ∈ (W.box x).domain ∧
          c i (t + m) ∈ (W.box x).region.carrier := by
    intro i k
    set X := W.box (y i k)
    obtain ⟨η₀, hη₀, hmar⟩ := GraphRegion.exists_margin ((hJc i k).diff (hV i))
      ((hP i k).mono sdiff_subset)
      (G := bandRegion X.region.a X.region.b X.region.lo X.region.hi) fun t ht => by
      have hti : t ∈ innerDomain (B.isArc i) := by
        refine (mem_innerDomain_or_eq_endParam (B.Icc_subset_paramDomain i ht.1.2)).resolve_right
          fun ⟨hi, b, hb⟩ => ht.2 ?_
        exact mem_iUnion₂.2 ⟨⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl,
          hb ▸ mem_ball_self (hδ _)⟩
      obtain ⟨⟨-, hp⟩, hu⟩ := (hyJ i k t ht.1).2.2 hti
      exact X.region.isOpen_bandRegion.mem_nhds ⟨hu, X.mem_band _ (hyJ i k t ht.1).2.1
        (Ioo_subset_Icc_self hu) fun _ => hu.1.ne'⟩
    filter_upwards [eventually_le_of_pos hη₀, eventually_all.2 fun e => eventually_le_of_pos
        (hηc e)]
      with η h1 h2 c hc hclose t ht hti
    by_cases htV : t ∈ V i
    · obtain ⟨⟨⟨i', b⟩, he⟩, (rfl : i' = i), hb⟩ := mem_iUnion₂.1 htV
      rw [mem_ball, Real.dist_eq] at hb
      set e : B.ends := ⟨(i', b), he⟩
      have hcur : (W.endBox e).curve = i' := (W.endBox_isAtEnd e).curve_eq
      have hd : t ∈ (W.endBox e).domain :=
        ⟨Ioo_subset_Icc_self (hδI e ⟨by linarith [(abs_lt.1 hb).1], by linarith [(abs_lt.1 hb).2]⟩),
          by rw [hcur]; exact B.Icc_subset_paramDomain i' ht.2⟩
      have hte : t ≠ endParam b := fun h => by
        rw [h, (Finset.mem_filter.1 he).2] at hti
        cases b <;> simp [innerDomain, endParam] at hti
      have := (hcone e c hc (hclose.1 _ he) ((hcl hclose (.inl e)).mono (h2 _))).2 t hd hte hb.le
      have hs := ((hcl hclose (.inl e)) t hd).1
      simp only [Box.point, BoxSystem.box, Sum.elim_inl, hcur] at this hs
      refine ⟨.inl e, hcur, 0, fun _ => rfl, by simpa [BoxSystem.box] using hd, ?_⟩
      rw [Int.cast_zero, add_zero, GraphRegion.carrier_eq]
      exact ⟨hs, this⟩
    · have hd := (hyJ i k t ht).2.1
      obtain ⟨hs, hd1, -⟩ := (hcl hclose (y i k)) _ hd
      refine ⟨y i k, hy i k, l i k, hl i k, hd, ?_⟩
      rw [GraphRegion.carrier_eq]
      have e : c i (t + l i k) = c X.curve (t + l i k) := by rw [hy i k]
      refine ⟨e ▸ hs, ?_⟩
      rw [mem_preimage, e]
      exact hmar t ⟨ht, htV⟩ _ (hd1.trans h1)
  filter_upwards [eventually_all.2 hvel, eventually_all.2 hband,
    eventually_all.2 fun x => eventually_all.2 fun i => eventually_all.2 (hpiece x i),
    eventually_all.2 fun i => eventually_all.2 (hcover i),
    eventually_all.2 fun e => eventually_le_of_pos (hηc e)] with η h1 h2 h3 h4 h5 c hc hclose
  refine ⟨hc, hclose.1, fun x t ht => ((hcl hclose x) t ht).1, fun x => h1 x c (hcl hclose x),
    fun x => h2 x c hc hclose, fun x i t ht hm => ?_,
    fun e => (hcone e c hc (hclose.1 _ e.2) ((hcl hclose (.inl e)).mono (h5 e))).1,
    fun i t ht => ?_⟩
  · obtain ⟨k, k₀, hk₀, htk⟩ := hJ i t ht
    rcases h3 x i k c hc hclose _ htk (by rwa [hc.apply_add hk₀]) with
      ⟨e, m, hm1, hm2⟩ | ⟨e1, e2, ⟨b, e3⟩, e4⟩
    · refine .inl ⟨e, k₀ + m, fun hh => by rw [hk₀ hh, hm1 hh, add_zero], ?_⟩
      push_cast
      rwa [← add_assoc]
    · rw [hc.apply_add hk₀] at e4
      rw [hk₀ e2, Int.cast_zero, add_zero] at e3
      exact .inr ⟨e1, e2, ⟨b, e3⟩, e4⟩
  · obtain ⟨k, k₀, hk₀, htk⟩ := hJ i t (innerDomain_subset _ ht)
    obtain ⟨x, hx, m, hm, hd, hcar⟩ := h4 i k c hc hclose _ htk (innerDomain_add hk₀ ht)
    rw [add_assoc, ← Int.cast_add] at hd hcar
    exact ⟨x, hx, k₀ + m, fun hh => by rw [hk₀ hh, hm hh, add_zero], hd, hcar⟩


end BoxSystem

end Canon.MarkedSurface.CurveDiagram

end
