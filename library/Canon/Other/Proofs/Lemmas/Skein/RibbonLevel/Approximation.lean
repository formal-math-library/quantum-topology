import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Fine

/-!
# Polygons approximating a family of ribbon graphs

If a family of curves is a ribbon graph at every time of the unit interval, the polygons with many
pieces inscribed in it form a continuous path of admissible fine layouts, with a tube of such
layouts round it. Hence whatever is unchanged by small moves of regular layouts agrees at the two
ends of the path.

## Main results

* `Canon.Skein.RibbonLevel.Strands.Family.eventually_isAdmissible`
* `Canon.Skein.RibbonLevel.Layout.exists_isRegular_isNear`
* `Canon.Skein.RibbonLevel.Strands.Family.eventually_rel_zero_one`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace Layout

variable {S : Shape κ Coupon} {L L' L'' : Layout S} {η η' : ℝ}

/-- Nearness grows with the distance. -/
lemma IsNear.mono (h : L.IsNear L' η) (hle : η ≤ η') : L.IsNear L' η' :=
  ⟨h.1, h.2.1, fun v => (h.2.2.1 v).trans_le hle, fun c => (h.2.2.2 c).trans_le hle⟩

/-- The distances of near layouts add. -/
lemma IsNear.trans (h : L.IsNear L' η) (h' : L'.IsNear L'' η') : L.IsNear L'' (η + η') := by
  refine ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun v => ?_, fun c => ?_⟩
  · exact (dist_triangle _ _ _).trans_lt (by linarith [h.2.2.1 v, h'.2.2.1 v])
  · exact (dist_triangle _ _ _).trans_lt (by linarith [h.2.2.2 c, h'.2.2.2 c])

/-- Regular layouts are dense: raising the nodes by small amounts separates their heights. -/
lemma exists_isRegular_isNear (L : Layout S) (hη : 0 < η) :
    ∃ L', L'.IsRegular ∧ L.IsNear L' η := by
  let f := Fintype.equivFin (Fin S.numVertices ⊕ Fin S.numCoupons)
  set n := Fintype.card (Fin S.numVertices ⊕ Fin S.numCoupons)
  have hn : (0 : ℝ) < n + 1 := by positivity
  let bad : Set ℝ := range fun p : (Fin S.numVertices ⊕ Fin S.numCoupons) ×
      (Fin S.numVertices ⊕ Fin S.numCoupons) =>
    (L.height p.2 - L.height p.1) / ((f p.1 : ℕ) - (f p.2 : ℕ) : ℝ)
  obtain ⟨c, ⟨hc0, hc1⟩, hcbad⟩ :=
    ((Ioo_infinite (div_pos hη hn)).sdiff (finite_range _ : bad.Finite)).nonempty
  let up : Fin S.numVertices ⊕ Fin S.numCoupons → Point := fun a =>
    EuclideanSpace.single 1 ((f a : ℕ) * c)
  have hup : ∀ a, ‖up a‖ < η := by
    intro a
    have ha : ((f a : ℕ) : ℝ) ≤ n := by exact_mod_cast (f a).isLt.le
    rw [lt_div_iff₀ hn] at hc1
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    nlinarith
  refine ⟨{ L with
      vertex := fun v => ((L.vertex v).1 + up (.inl v), (L.vertex v).2)
      coupon := fun b => L.coupon b + up (.inr b) }, fun a b hab => ?_,
    rfl, rfl, fun v => ?_, fun b => ?_⟩
  · have key : L.height a + (f a : ℕ) * c = L.height b + (f b : ℕ) * c := by
      rcases a with a | a <;> rcases b with b | b <;> simpa [Layout.height, up] using hab
    by_contra hne
    have hf : ((f a : ℕ) : ℝ) - (f b : ℕ) ≠ 0 := by
      rw [sub_ne_zero, Ne, Nat.cast_inj]
      exact fun h => hne (f.injective (Fin.ext h))
    refine hcbad ⟨(a, b), ?_⟩
    rw [div_eq_iff hf]
    linarith
  · rw [Prod.dist_eq]
    exact max_lt (by simpa [dist_eq_norm] using hup (.inl v)) (by simpa using hη)
  · simpa [dist_eq_norm] using hup (.inr b)

end Layout

namespace Strands.Family

variable {K : Strands κ Coupon} (F : K.Family)

/-- The inscribed polygons move continuously, uniformly on the unit interval of time. -/
lemma exists_polygon_isNear (N : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ s' ∈ Icc (0 : ℝ) 1, |s' - s| ≤ ρ → (F.polygon N s).IsNear (F.polygon N s') η := by
  have hq : ∀ q, ContinuousOn (fun s => F.cornerData N s q) (Icc (0 : ℝ) 1) := by
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact ((F.continuous_loop i).comp (continuous_id.prodMk continuous_const)).continuousOn
    · refine (F.continuous_edge i).comp (continuous_id.prodMk continuous_const).continuousOn
        fun s _ => ⟨trivial, by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      have : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
      linarith
  have hv : ContinuousOn (fun s => ((F.polygon N s).vertex, (F.polygon N s).coupon))
      (Icc (0 : ℝ) 1) :=
    (continuousOn_pi.2 fun v => hq _).prodMk
      (continuousOn_pi.2 fun c => (F.continuous_coupon c).continuousOn)
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) (η / 2) (half_pos hη)
  refine ⟨ρ, hρ, fun s hs s' hs' h => ?_⟩
  have hd := hu s' hs' s hs (by rwa [Real.dist_eq])
  rw [Prod.dist_eq, max_le_iff, dist_pi_le_iff (half_pos hη).le, dist_pi_le_iff (half_pos hη).le]
    at hd
  exact ⟨rfl, rfl, fun v => (hd.1 v).trans_lt (half_lt_self hη),
    fun c => (hd.2 c).trans_lt (half_lt_self hη)⟩

variable {F} (hR : ∀ s ∈ Icc (0 : ℝ) 1, F.IsRibbon s)
include hR

/-- A ribbon graph moving through the unit interval has margins independent of the time. -/
lemma exists_bounds : ∃ ε δ r : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧ 0 < r ∧
    (∀ e, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ K.window e, ∀ t' ∈ K.window e, |t' - t| ≤ 6 * δ →
      ‖(F.curve e s t').1 - (F.curve e s t).1 - (t' - t) • F.velocity e s t‖ ≤
          ε / 5 * |t' - t| ∧
        dist (F.velocity e s t') (F.velocity e s t) ≤ ε / 5 ∧
        dist (F.curve e s t').2 (F.curve e s t).2 ≤ ε / 5) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, F.Bounds s ε δ r := by
  obtain ⟨ε₁, ⟨hi, hn, hs, ho, hd⟩, hε₁ : 0 < ε₁⟩ :=
    (((eventually_independent hR).and ((eventually_isNarrow hR).and
      ((eventually_outward_sign hR).and ((eventually_outward_order hR).and
        (eventually_diverge hR))))).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨δ₀, hT, hδ₀, hδ₁⟩ :=
    ((F.eventually_taylor (ε := ε₁ / 2 / 5) (by positivity)).and
      (Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
  have hδ : 0 < δ₀ / 6 := by positivity
  obtain ⟨r, ⟨hm, hns, hc, hb, ht⟩, hr : 0 < r⟩ :=
    (((eventually_meets hR hδ).and ((eventually_nearStop hR hδ).and
      ((eventually_coupon hR).and ((eventually_neg_one_lt hR hδ).and
        (eventually_lt_one hR hδ))))).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨ε₁ / 2, δ₀ / 6, r, half_pos hε₁, hδ, by linarith, hr, ?_, fun s hs' => ?_⟩
  · intro e s hs' t ht' t' ht'' h
    exact hT e s hs' t ht' t' ht'' (by linarith)
  have h2 : 2 * (ε₁ / 2) = ε₁ := by ring
  refine
    { independent := fun e t ht a b => by rw [h2]; exact hi e s hs' t ht a b
      narrow := fun e t ht a b => by rw [h2]; exact hn e s hs' t ht a b
      sign := fun a w hw => hs a s hs' w (hw.trans (by linarith))
      order := fun c => ⟨fun i i' hii w w' hw hw' => (ho c s hs').1 i i' hii w w'
          (hw.trans (by linarith)) (hw'.trans (by linarith)),
        fun j j' hjj w w' hw hw' => (ho c s hs').2 j j' hjj w w'
          (hw.trans (by linarith)) (hw'.trans (by linarith))⟩
      diverge := fun c p p' hpp x y hx hy hxy => lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (by linarith) hxy.le) (hd c s hs' p p' hpp x y hx hy hxy)
      meets := fun e e' => hm e e' s hs'
      nearStop := fun e c => hns e c s hs'
      coupon := fun c => hc c s hs'
      bottom := fun e => hb e s hs'
      top := fun e => ht e s hs' }

/-- For many pieces all layouts near the inscribed polygons are admissible and fine, uniformly
in the time. -/
theorem eventually_isAdmissible : ∀ᶠ N in atTop, ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ L,
    (F.polygon N s).IsNear L η → L.IsAdmissible ∧ L.IsFine := by
  obtain ⟨ε, δ, r, hε, hδ, hδ', hr, hT, hB⟩ := exists_bounds hR
  have hlim := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hlim.eventually_ge_atTop (3 / δ), hlim.eventually_ge_atTop (9 * ε / r)]
    with N hN1 hN2
  rw [div_le_iff₀ hδ] at hN1
  rw [div_le_iff₀ hr] at hN2
  have hM : (0 : ℝ) < N + 1 := by positivity
  refine ⟨min (r / 3) (ε / 5 / (2 * (N + 1))), by positivity, fun s hs L hL => ?_⟩
  have hη : (0 : ℝ) < min (r / 3) (ε / 5 / (2 * (N + 1))) := by positivity
  have hF := follows_of_isNear (d := r / 3) hs (hR s hs) (by positivity : 0 < ε / 5) hT
    (by linarith) hη (by
      have := min_le_right (r / 3) (ε / 5 / (2 * ((N : ℝ) + 1)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith) (by linarith) hL
  rw [mul_div_cancel₀ ε (by norm_num : (5 : ℝ) ≠ 0), show 6 * δ / 2 = 3 * δ by ring] at hF
  exact ⟨hF.isAdmissible (hB s hs) (fun c => ((hL.2.2.2 c).trans_le (min_le_left _ _)).le)
      hL.1 hL.2.1 (hR s hs) hδ hδ' hε.le (by positivity) (by linarith) (by linarith),
    hF.isFine (hB s hs) hδ hδ' hε.le (by linarith) (by linarith) (by linarith)⟩

/-- For many pieces, a transitive relation that holds between regular layouts in one tube of
admissible fine layouts round a layout holds between regular layouts near the polygons of the
times `0` and `1`. -/
theorem eventually_rel_zero_one : ∀ᶠ N in atTop,
    ∀ R : Layout (K.shape N) → Layout (K.shape N) → Prop,
    (∀ L₁ L₂ L₃, R L₁ L₂ → R L₂ L₃ → R L₁ L₃) →
    (∀ (L : Layout (K.shape N)) (η : ℝ), 0 < η →
      (∀ L', L.IsNear L' η → L'.IsAdmissible ∧ L'.IsFine) →
      ∀ L₁ L₂, L.IsNear L₁ η → L.IsNear L₂ η → L₁.IsRegular → L₂.IsRegular → R L₁ L₂) →
    ∃ η > 0, ∀ L₁ L₂, (F.polygon N 0).IsNear L₁ η → (F.polygon N 1).IsNear L₂ η →
      L₁.IsRegular → L₂.IsRegular → R L₁ L₂ := by
  filter_upwards [eventually_isAdmissible hR] with N ⟨η, hη, hgood⟩ R htrans hR'
  obtain ⟨ρ, hρ, hclose⟩ := F.exists_polygon_isNear N (half_pos hη)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  refine ⟨η / 2, half_pos hη, fun L₁ L₂ h₁ h₂ hreg₁ hreg₂ => ?_⟩
  have hgrid : ∀ k ≤ n + 1, ((k : ℕ) : ℝ) / (n + 1) ∈ Icc (0 : ℝ) 1 := fun k hk => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hk
  suffices key : ∀ k ≤ n + 1, ∀ L, (F.polygon N (k / (n + 1))).IsNear L (η / 2) →
      L.IsRegular → R L₁ L from
    key (n + 1) le_rfl L₂ (by
      rwa [show (((n + 1 : ℕ) : ℝ)) / (n + 1) = 1 by push_cast; field_simp]) hreg₂
  intro k
  induction k with
  | zero =>
    intro _ L hL hreg
    have h0 := hgood 0 (left_mem_Icc.2 zero_le_one)
    exact hR' _ η hη h0 L₁ L (h₁.mono (by linarith))
      ((by simpa using hL : (F.polygon N 0).IsNear L (η / 2)).mono (by linarith)) hreg₁ hreg
  | succ k ih =>
    intro hk L hL hreg
    obtain ⟨L', hreg', hL'⟩ := (F.polygon N (k / (n + 1))).exists_isRegular_isNear (half_pos hη)
    refine htrans _ _ _ (ih (by omega) L' hL' hreg')
      (hR' _ η hη (hgood _ (hgrid k (by omega))) L' L (hL'.mono (by linarith)) ?_ hreg' hreg)
    refine ((hclose _ (hgrid k (by omega)) _ (hgrid (k + 1) hk) ?_).trans hL).mono (by linarith)
    rw [← sub_div, Nat.cast_add_one, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact hn.le

end Strands.Family

end Canon.Skein.RibbonLevel

end
