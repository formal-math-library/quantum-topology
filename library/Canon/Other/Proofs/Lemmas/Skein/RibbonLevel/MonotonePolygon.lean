import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.MonotoneWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PolygonPieces

/-!
# Fine polygons of monotone strands

If no coupon and no circle is present and every arc rises or falls strictly from face to face,
framed horizontally, then the regular layouts near a fine polygon have the word of the path of
levels of the arcs.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.IsMonotoneAt.eventually_wordIsotopic`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

lemma norm_planeCoords_le (p : Point) : ‖planeCoords p‖ ≤ ‖p‖ :=
  max_le (PiLp.norm_apply_le p 0) (PiLp.norm_apply_le p 2)

/-- A condition that holds at the start and fails at the end, and stays false, is lost at one
step. -/
lemma existsUnique_step {P : ℕ → Prop} {M : ℕ} (hanti : ∀ n < M, P (n + 1) → P n) (h₀ : P 0)
    (hM : ¬P M) : ∃! j, j < M ∧ P j ∧ ¬P (j + 1) := by
  classical
  have hex : ∃ n, ¬P n := ⟨M, hM⟩
  have hpos : Nat.find hex ≠ 0 := fun e => (e ▸ Nat.find_spec hex) h₀
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hjM : j < M := by have := Nat.find_min' hex hM; omega
  refine ⟨j, ⟨hjM, not_not.1 (Nat.find_min hex (by omega)), ?_⟩, fun i ⟨hi, hPi, hPi'⟩ => ?_⟩
  · have := Nat.find_spec hex
    rwa [hj] at this
  · have h1 := Nat.find_min' hex hPi'
    by_contra hne
    have hlt : j + 1 ≤ i := by omega
    have : ∀ n, j + 1 ≤ n → n ≤ i → P n → False := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        intro _ hP
        exact (hj ▸ Nat.find_spec hex) hP
      | succ n hn ih => exact fun hni hP => ih (by omega) (hanti n (by omega) hP)
    exact this i hlt le_rfl hPi

namespace Strands

variable {K : Strands κ Coupon} [IsEmpty (Fin K.numLoops)] {N : ℕ}

variable (K N) in
/-- The arc of a segment where there are no circles. -/
def arcOf (k : Fin (K.shape N).numSegments) : Fin K.numEdges :=
  Sum.elim isEmptyElim id ((K.pieceEquiv N).symm k).1

lemma arcOf_segment (i : Fin K.numEdges) (j : Fin (N + 1)) :
    K.arcOf N (K.segment N (.inr i) j) = i := by
  simp [arcOf, segment]

lemma exists_segment_arcOf (k : Fin (K.shape N).numSegments) :
    ∃ j, K.segment N (.inr (K.arcOf N k)) j = k := by
  obtain ⟨e | i, j, rfl⟩ := K.exists_segment_eq N k
  · exact isEmptyElim e
  · exact ⟨j, by rw [arcOf_segment]⟩

namespace Family

variable (F : K.Family) (s : ℝ) (e : Fin K.numEdges → TangleEnd κ)
  (Γ : ℝ → Level (Fin K.numEdges))

/-- At the time the arcs rise or fall strictly with the directions `e`, framed horizontally, and
meet every height in the level of `Γ`. -/
structure IsMonotoneAt : Prop where
  place_eq : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, planeCoords (F.curve (.inr i) s t).1 =
    (Γ ((F.curve (.inr i) s t).1 1) i).1
  framing_eq : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, planeCoords (F.curve (.inr i) s t).2 =
    (Γ ((F.curve (.inr i) s t).1 1) i).2
  horizontal : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (F.curve (.inr i) s t).2 1 = 0
  velocity : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    bif (e i).2 then 0 < F.velocity (.inr i) s t 1 else F.velocity (.inr i) s t 1 < 0
  colour_eq : ∀ i, (e i).1 = K.edgeColour i

variable {F s e Γ} (h : F.IsMonotoneAt s e Γ)

include h in
/-- Layouts near fine polygons have their segments monotone and near the levels. -/
lemma IsMonotoneAt.eventually_near (hs : s ∈ Icc (0 : ℝ) 1) (hR : F.IsRibbon s)
    (hΓ : ContinuousOn Γ (Icc (-1) 1)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ N in atTop, ∃ η > 0, ∀ L, (F.polygon N s).IsNear L η → ∀ k,
      (bif (e (K.arcOf N k)).2 then 0 < L.dir k 1 else L.dir k 1 < 0) ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, L.Reaches k y →
        dist (L.levelPoint k y y) (Γ y (K.arcOf N k)) < ε₀ := by
  obtain ⟨ω, hω, hmod⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hΓ) (ε₀ / 2) (half_pos hε₀)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℝ, 0 < m ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, m ≤ |F.velocity (.inr i) s t 1| := by
    have : ∀ i, ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc (0 : ℝ) 1, m ≤ |F.velocity (.inr i) s t 1| := by
      intro i
      obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
        (nonempty_Icc.2 zero_le_one)
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp_continuousOn
          (continuousOn_data F s (.inr i)).snd).abs)
      refine ⟨_, abs_pos.2 ?_, fun t ht => hmin ht⟩
      have := h.velocity i t₀ ht₀
      cases hb : (e i).2 <;> rw [hb] at this
      exacts [this.ne, this.ne']
    choose m hm hm' using this
    obtain ⟨m₀, h₀, hle⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ i, m₀ ≤ m i := by
      have hs0 : 0 ≤ ∑ i, (m i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hm i)).le
      refine ⟨(∑ i, (m i)⁻¹ + 1)⁻¹, by positivity, fun i => inv_le_of_inv_le₀ (hm i) ?_⟩
      linarith [Finset.single_le_sum (f := fun i => (m i)⁻¹)
        (fun i _ => (inv_pos.2 (hm i)).le) (Finset.mem_univ i)]
    exact ⟨m₀, h₀, fun i t ht => (hle i).trans (hm' i t ht)⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖F.velocity (.inr i) s t‖ ≤ B := by
    choose C hC using fun i => isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_data F s (.inr i)).snd
    obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
    exact ⟨B, fun i t ht => (hC i t ht).trans (hB (mem_range_self i))⟩
  obtain ⟨ε, ⟨h₁, h₂, h₃, h₄, h₅⟩, hε : 0 < ε⟩ :
      ∃ ε : ℝ, (5 * ε < ε₀ / 4 ∧ 5 * ε < ω ∧ 5 * ε < m / 2 ∧
        10 * ε * (|B| + 1) < ε₀ / 4 * m ∧ 5 * ε < 1) ∧ 0 < ε := by
    have lim : ∀ {c b : ℝ}, 0 < b → ∀ᶠ x in 𝓝 (0 : ℝ), c * x < b := fun {c} {b} hb =>
      (continuous_const_mul c).tendsto' 0 0 (mul_zero c) |>.eventually (Iio_mem_nhds hb)
    refine ((((lim (c := 5) (by positivity : 0 < ε₀ / 4)).and ((lim (c := 5) hω).and
      ((lim (c := 5) (half_pos hm)).and ((lim (c := 10 * (|B| + 1))
        (by positivity : 0 < ε₀ / 4 * m)).and (lim (c := 5) one_pos))))).filter_mono
        nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists.imp ?_
    exact fun x hx => ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2.1, by linarith [hx.1.2.2.2.1],
      hx.1.2.2.2.2⟩, hx.2⟩
  obtain ⟨δ, hT, hδ : 0 < δ⟩ := ((F.eventually_taylor hε).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / δ)] with N hN
  have hM : (1 : ℝ) ≤ N + 1 := by simp
  have hδN : 2 ≤ δ * (N + 1) := by rw [div_le_iff₀ hδ] at hN; nlinarith
  refine ⟨ε / (2 * (N + 1)), by positivity, fun L hL => ?_⟩
  have hF := follows_of_isNear (d := 5 * ε / (N + 1)) hs hR hε hT hδN (by positivity)
    (le_of_eq (by field_simp)) (le_of_eq (by field_simp)) hL
  intro k
  obtain ⟨j, hj⟩ := K.exists_segment_arcOf k
  revert hj
  generalize K.arcOf N k = i
  rintro rfl
  rw [show K.segment N (.inr i) j = K.pieceAt N (.inr i) (j : ℕ) by rw [pieceAt, wrap_natCast]]
  have hr : InRange N (.inr i : K.Curve) ((j : ℕ) : ℤ) := fun _ =>
    ⟨by omega, by exact_mod_cast Nat.lt_succ_iff.1 j.isLt⟩
  set k' := K.pieceAt N (.inr i) ((j : ℕ) : ℤ)
  set M : ℝ := N + 1
  have hM0 : 0 < M := one_pos.trans_le hM
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, ((j : ℕ) + t) / M ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have hjN : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    refine ⟨by have := ht.1; positivity, (div_le_one hM0).2 ?_⟩
    linarith [ht.2]
  set v := F.velocity (.inr i) s (((j : ℕ) + 0) / M)
  have hd : ‖L.dir k' - M⁻¹ • v‖ ≤ 5 * ε * M⁻¹ := by
    have e0 := path_pieceAt L hr (t := 0) (left_mem_Icc.2 zero_le_one)
    have e1 := path_pieceAt L hr (t := 1) (right_mem_Icc.2 zero_le_one)
    have sub : ((j : ℕ) + 1) / M - ((j : ℕ) + 0) / M = M⁻¹ := by field_simp; ring
    have := hF.chord (.inr i) _ (hu 0 (left_mem_Icc.2 zero_le_one)) _
      (hu 1 (right_mem_Icc.2 zero_le_one))
      (by rw [sub, abs_of_pos (inv_pos.2 hM0), inv_le_iff_one_le_mul₀ hM0]; linarith)
    rw [sub, abs_of_pos (inv_pos.2 hM0)] at this
    push_cast at e0 e1
    rw [e0, e1] at this
    simpa [Layout.point, k', v] using this
  have hd1 : |L.dir k' 1 - M⁻¹ * v 1| ≤ 5 * ε * M⁻¹ := by
    simpa using (PiLp.norm_apply_le (L.dir k' - M⁻¹ • v) 1).trans hd
  have hv : m ≤ |v 1| := hm' i _ (hu 0 (left_mem_Icc.2 zero_le_one))
  have hsign : bif (e i).2 then 0 < L.dir k' 1 else L.dir k' 1 < 0 := by
    have := h.velocity i _ (hu 0 (left_mem_Icc.2 zero_le_one))
    cases hb : (e i).2 <;> simp only [hb, cond_true, cond_false] at this ⊢
    · rw [abs_of_neg this] at hv
      nlinarith [(abs_le.1 hd1).2, inv_pos.2 hM0]
    · rw [abs_of_pos this] at hv
      nlinarith [(abs_le.1 hd1).1, inv_pos.2 hM0]
  refine ⟨hsign, fun y hy hk => ?_⟩
  set t := L.paramAt k' y
  have ht : t ∈ Icc (0 : ℝ) 1 := L.paramAt_mem hk
  set u := ((j : ℕ) + t) / M
  have e := path_pieceAt L hr ht
  push_cast at e
  have p₁ : ‖L.point k' t - (F.curve (.inr i) s u).1‖ ≤ 5 * ε := by
    have := hF.dist_fst_le (.inr i) u (hu t ht)
    rw [e, dist_eq_norm] at this
    exact this.trans (div_le_self (by positivity) hM)
  have p₂ : ‖L.frameAt k' t - (F.curve (.inr i) s u).2‖ ≤ 5 * ε := by
    have := hF.dist_snd_le (.inr i) u (hu t ht)
    rwa [e, dist_eq_norm] at this
  have hyu : |y - (F.curve (.inr i) s u).1 1| ≤ 5 * ε := by
    have hd0 : L.dir k' 1 ≠ 0 := hk.2
    have := (PiLp.norm_apply_le (L.point k' t - (F.curve (.inr i) s u).1) 1).trans p₁
    simpa [t, L.point_paramAt_one hd0] using this
  have hu1 : (F.curve (.inr i) s u).1 1 ∈ Icc (-1 : ℝ) 1 := by
    have stop : ∀ a, (F.stopData s a).1 1 ∈ Icc (-1 : ℝ) 1 := by
      rintro (p | a | a)
      · exact Ioo_subset_Icc_self (hR.coupon_mem p.1)
      all_goals simp [stopData]
    rcases (hu t ht).1.eq_or_lt with h0 | h0
    · simpa [u, ← h0, curve, hR.edge_zero] using stop (K.tail i).1
    rcases (hu t ht).2.eq_or_lt with h1 | h1
    · simpa [u, h1, curve, hR.edge_one] using stop (K.head i).1
    · exact Ioo_subset_Icc_self (hR.edge_mem i u ⟨h0, h1⟩)
  have hΓy : dist (Γ ((F.curve (.inr i) s u).1 1) i) (Γ y i) < ε₀ / 2 :=
    (dist_le_pi_dist _ _ i).trans_lt
      (hmod _ hu1 _ hy (by rw [dist_comm, Real.dist_eq]; linarith))
  have hslope : ‖(L.frameAt k' t 1 / L.dir k' 1) • planeCoords (L.dir k')‖ < ε₀ / 4 := by
    have hf : |L.frameAt k' t 1| ≤ 5 * ε := by
      have := (PiLp.norm_apply_le (L.frameAt k' t - (F.curve (.inr i) s u).2) 1).trans p₂
      simpa [h.horizontal i u (hu t ht)] using this
    have hlo : m / 2 * M⁻¹ ≤ |L.dir k' 1| := by
      have := abs_sub_abs_le_abs_sub (M⁻¹ * v 1) (L.dir k' 1)
      rw [abs_sub_comm (M⁻¹ * v 1), abs_mul, abs_of_pos (inv_pos.2 hM0)] at this
      nlinarith [inv_pos.2 hM0]
    have hhi : ‖planeCoords (L.dir k')‖ ≤ (|B| + 1) * M⁻¹ := by
      refine (norm_planeCoords_le _).trans ?_
      have := norm_le_norm_add_norm_sub' (L.dir k') (M⁻¹ • v)
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hM0).le] at this
      nlinarith [hB i _ (hu 0 (left_mem_Icc.2 zero_le_one)), le_abs_self B, inv_pos.2 hM0]
    rw [norm_smul, Real.norm_eq_abs, abs_div]
    have hpos : 0 < m / 2 * M⁻¹ := by positivity
    calc |L.frameAt k' t 1| / |L.dir k' 1| * ‖planeCoords (L.dir k')‖
        ≤ 5 * ε / (m / 2 * M⁻¹) * ((|B| + 1) * M⁻¹) := by gcongr
      _ = 10 * ε * (|B| + 1) / m := by field_simp; ring
      _ < ε₀ / 4 := (div_lt_iff₀ hm).2 h₄
  rw [Prod.dist_eq, max_lt_iff]
  rw [Prod.dist_eq, max_lt_iff, ← h.place_eq i u (hu t ht), ← h.framing_eq i u (hu t ht)] at hΓy
  have q₁ := (norm_planeCoords_le _).trans p₁
  have q₂ := (norm_planeCoords_le _).trans p₂
  rw [planeCoords_sub, ← dist_eq_norm] at q₁ q₂
  constructor
  · refine (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt q₁ hΓy.1) |>.trans_le ?_
    linarith
  · show dist (planeCoords (L.frameAt k' t) -
      (L.frameAt k' t 1 / L.dir k' 1) • planeCoords (L.dir k')) _ < ε₀
    have q₃ : dist (planeCoords (L.frameAt k' t) -
        (L.frameAt k' t 1 / L.dir k' 1) • planeCoords (L.dir k')) (planeCoords (L.frameAt k' t)) <
          ε₀ / 4 := by
      rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    refine (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add
      (add_lt_add_of_lt_of_le q₃ q₂) hΓy.2).trans_le ?_)
    linarith

section Layouts

variable [IsEmpty (Fin K.numCoupons)] {L : Layout (K.shape N)} {η : ℝ}

omit [IsEmpty (Fin K.numLoops)] in
/-- Off the vertices a node of a near layout is that of the polygon. -/
lemma pos_frame_of_isNear (hR : F.IsRibbon s) (hL : (F.polygon N s).IsNear L η)
    {i : Fin K.numEdges} {j : Fin (N + 1)} {b : Bool}
    (hn : ∀ v, (K.shape N).node (K.segment N (.inr i) j) b ≠ .inl v) :
    (L.pos ((K.shape N).node (K.segment N (.inr i) j) b), L.frame (K.segment N (.inr i) j) b) =
      F.curve (.inr i) s (pieceParam N j b) := by
  rw [← polygon_segment hR]
  obtain ⟨a, ha, hk, hb⟩ := (K.shape N).exists_stop_of_node hn
  rw [← ha]
  have e₁ := Shape.frame_segmentAtStop (L := L) a
  have e₂ := Shape.frame_segmentAtStop (L := F.polygon N s) a
  rw [hk, hb] at e₁ e₂
  rw [e₁, e₂]
  rcases a with p | a
  · exact isEmptyElim (α := Fin K.numCoupons) p.1
  · rcases a with a | a <;> simp [Shape.stopNode, Layout.pos, Layout.stopFrame, hL.1, hL.2.1]

include h

omit [IsEmpty (Fin K.numLoops)] in
/-- An arc that rises starts at the bottom and finishes at the top, one that falls the other way. -/
lemma IsMonotoneAt.ends (hR : F.IsRibbon s) (i : Fin K.numEdges) :
    (F.curve (.inr i) s 0).1 1 = (bif (e i).2 then -1 else 1) ∧
      (F.curve (.inr i) s 1).1 1 = (bif (e i).2 then 1 else -1) := by
  have val : ∀ a, (F.stopData s a).1 1 = -1 ∨ (F.stopData s a).1 1 = 1 := by
    rintro (p | a)
    · exact isEmptyElim (α := Fin K.numCoupons) p.1
    · rcases a with a | a <;> simp [stopData]
  have v0 := val (K.tail i).1
  have v1 := val (K.head i).1
  rw [← hR.edge_zero i] at v0
  rw [← hR.edge_one i] at v1
  change (F.curve (.inr i) s 0).1 1 = -1 ∨ (F.curve (.inr i) s 0).1 1 = 1 at v0
  change (F.curve (.inr i) s 1).1 1 = -1 ∨ (F.curve (.inr i) s 1).1 1 = 1 at v1
  cases hb : (e i).2 <;> simp only [cond_true, cond_false]
  · have := combination_lt (F := F) (s := s) (.inr i) (a := 0) (b := -1) one_pos subset_rfl
      fun t ht => by simpa [hb] using h.velocity i t ht
    simp at this
    rcases v0 with e₀ | e₀ <;> rcases v1 with e₁ | e₁ <;> rw [e₀, e₁] at this ⊢ <;>
      first | linarith | simp
  · have := combination_lt (F := F) (s := s) (.inr i) (a := 0) (b := 1) one_pos subset_rfl
      fun t ht => by simpa [hb] using h.velocity i t ht
    simp at this
    rcases v0 with e₀ | e₀ <;> rcases v1 with e₁ | e₁ <;> rw [e₀, e₁] at this ⊢ <;>
      first | linarith | simp

variable (hR : F.IsRibbon s) (hL : (F.polygon N s).IsNear L η)
  (hsign : ∀ k, bif (e (K.arcOf N k)).2 then 0 < L.dir k 1 else L.dir k 1 < 0)
include hR hL hsign

/-- A near layout with segments of the right directions is monotone. -/
lemma IsMonotoneAt.isMonotone : L.IsMonotone (K.arcOf N) e := by
  have hcol : ∀ k, (K.shape N).colour k = (e (K.arcOf N k)).1 := fun k => by
    obtain ⟨j, hj⟩ := K.exists_segment_arcOf k
    conv_lhs => rw [← hj]
    simp [h.colour_eq, shape, segment]
  refine ⟨fun a => ?_, fun p hp hfree => ?_, fun k => ?_⟩
  · rcases a with v | c
    · obtain ⟨e', l, -, -, -, -, -, h₀, h₁⟩ := K.exists_pieceAt (N := N) v
      rcases e' with c | i
      · exact isEmptyElim c
      have harc : K.arcOf N ((K.shape N).segmentAt v true) =
          K.arcOf N ((K.shape N).segmentAt v false) := by
        rw [h₀, h₁, pieceAt, pieceAt, arcOf_segment, arcOf_segment]
      have s₀ := hsign ((K.shape N).segmentAt v true)
      have s₁ := hsign ((K.shape N).segmentAt v false)
      rw [← harc] at s₁
      cases hb : (e (K.arcOf N ((K.shape N).segmentAt v true))).2 <;>
        simp only [hb, cond_true, cond_false] at s₀ s₁
      · exact ⟨_, _, _, by simp only [Layout.eventAt, if_neg s₀.not_gt, if_neg s₁.not_gt]; rfl,
          harc.symm⟩
      · exact ⟨_, _, _, by simp only [Layout.eventAt, if_pos s₀, if_pos s₁]; rfl, harc⟩
    · exact isEmptyElim (α := Fin K.numCoupons) c
  · -- each arc crosses the height in one piece
    let g : Fin K.numEdges → ℕ → ℝ := fun i n => (K.grid N L (.inr i) n).1 1
    have hseg : ∀ i (j : Fin (N + 1)),
        L.pos ((K.shape N).node (K.segment N (.inr i) j) false) 1 = g i j ∧
          L.pos ((K.shape N).node (K.segment N (.inr i) j) true) 1 = g i (j + 1) := fun i j => by
      simp only [g, Nat.cast_add, Nat.cast_one, grid_tail, grid_head, and_self]
    let P : Fin K.numEdges → ℕ → Prop := fun i n => bif (e i).2 then g i n ≤ p else p < g i n
    have hstep : ∀ i, ∀ n < N + 1, bif (e i).2 then g i n < g i (n + 1)
        else g i (n + 1) < g i n := fun i n hn => by
      have := hsign (K.segment N (.inr i) ⟨n, hn⟩)
      rw [arcOf_segment, Layout.dir_apply_one, (hseg i ⟨n, hn⟩).1, (hseg i ⟨n, hn⟩).2] at this
      cases hb : (e i).2 <;> simp [hb] at this ⊢ <;> linarith
    have hend : ∀ i, g i 0 = (F.curve (.inr i) s 0).1 1 ∧
        g i (N + 1) = (F.curve (.inr i) s 1).1 1 := fun i => by
      constructor
      · have := congrArg (fun x : Point × Point => x.1 1) (pos_frame_of_isNear hR hL (i := i)
          (j := 0) (b := false) fun v => by
            rw [node_segment_tail]; simpa [pieceTail] using stopNode_ne_inl _ v)
        simpa [(hseg i 0).1, pieceParam] using this
      · have := congrArg (fun x : Point × Point => x.1 1) (pos_frame_of_isNear hR hL (i := i)
          (j := Fin.last N) (b := true) fun v => by
            rw [node_segment_head]; simpa [pieceHead] using stopNode_ne_inl _ v)
        have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
        simpa [(hseg i (Fin.last N)).2, pieceParam, hN] using this
    have uniq : ∀ i, ∃! j, j < N + 1 ∧ P i j ∧ ¬P i (j + 1) := fun i => by
      obtain ⟨h0, h1⟩ := h.ends hR i
      refine existsUnique_step (fun n hn hP => ?_) ?_ ?_
      · have := hstep i n hn
        cases hb : (e i).2 <;> simp [P, hb] at this hP ⊢ <;> linarith
      · cases hb : (e i).2 <;> simp [P, hb, (hend i).1, h0] <;> linarith [hp.1, hp.2]
      · cases hb : (e i).2 <;> simp [P, hb, (hend i).2, h1] <;> linarith [hp.1, hp.2]
    have across : ∀ i (j : Fin (N + 1)),
        (L.pos (L.lowNode (K.segment N (.inr i) j)) 1 ≤ p ∧
          p < L.pos (L.highNode (K.segment N (.inr i) j)) 1) ↔ P i j ∧ ¬P i (j + 1) := fun i j => by
      have := hstep i j j.isLt
      rw [Layout.across_iff_mem_Ico, (hseg i j).1, (hseg i j).2]
      cases hb : (e i).2 <;> simp [P, hb] at this ⊢ <;> grind
    refine ⟨fun k k' hkk => Subtype.ext ?_, fun i => ?_⟩
    · simp only at hkk
      obtain ⟨j, hj⟩ := K.exists_segment_arcOf k.1
      obtain ⟨j', hj'⟩ := K.exists_segment_arcOf k'.1
      have a₁ := (across _ j).1 (hj.symm ▸ k.2)
      have a₂ := (across _ j').1 (hj'.symm ▸ k'.2)
      rw [← hkk] at a₂ hj'
      rw [← hj, ← hj', Fin.ext ((uniq _).unique ⟨j.isLt, a₁⟩ ⟨j'.isLt, a₂⟩)]
    · obtain ⟨n, ⟨hn, hP⟩, -⟩ := uniq i
      exact ⟨⟨_, (across i ⟨n, hn⟩).2 hP⟩, arcOf_segment i _⟩
  · refine Prod.ext (hcol k) ?_
    have := hsign k
    cases hb : (e (K.arcOf N k)).2 <;> simp [Layout.segmentEnd, hb] at this ⊢ <;> linarith

omit hsign in
/-- At the faces a near layout has the levels of the path. -/
lemma IsMonotoneAt.levelPoint_face (hA : L.IsAdmissible) {k : Fin (K.shape N).numSegments}
    {y : ℝ} (hy : y = -1 ∨ y = 1) (hk : L.Reaches k y) :
    L.levelPoint k y y = Γ y (K.arcOf N k) := by
  have hd := hk.2
  have hnode : ∀ n, L.pos n 1 ∈ Icc (-1 : ℝ) 1 ∧
      (∀ v, n = .inl v → L.pos n 1 ∈ Ioo (-1 : ℝ) 1) := fun n => by
    rcases n with v | c | j | j
    · exact ⟨Ioo_subset_Icc_self (hA.vertex_mem v), fun _ _ => hA.vertex_mem v⟩
    · exact isEmptyElim (α := Fin K.numCoupons) c
    all_goals simp [Layout.pos]
  obtain ⟨b, hb⟩ : ∃ b, L.pos ((K.shape N).node k b) 1 = y := by
    obtain ⟨h₀, h₁⟩ := (L.reaches_iff hd).1 hk
    rcases hy with rfl | rfl
    · exact ⟨_, le_antisymm h₀ (hnode _).1.1⟩
    · exact ⟨_, le_antisymm (hnode _).1.2 h₁⟩
  obtain ⟨j, hj⟩ := K.exists_segment_arcOf k
  revert hj
  generalize K.arcOf N k = i
  rintro rfl
  have hn : ∀ v, (K.shape N).node (K.segment N (.inr i) j) b ≠ .inl v := fun v hv => by
    have := (hnode _).2 v hv
    rw [hb] at this
    rcases hy with rfl | rfl <;> simp at this
  obtain ⟨hpos, hfr⟩ := Prod.ext_iff.1 (pos_frame_of_isNear hR hL hn)
  simp only at hpos hfr
  have hu := pieceParam_mem N j b
  rw [← hb]
  refine Prod.ext ?_ ?_
  · rw [L.levelPoint_fst_node hd, hpos, h.place_eq i _ hu]
  · rw [L.levelPoint_snd_node hd, hfr, horizontalPart_of_eq_zero (h.horizontal i _ hu),
      h.framing_eq i _ hu, hpos]

end Layouts

/-- The levels near a path of levels over the interval, held at a distance where they stay
levels. -/
lemma _root_.Canon.Skein.RibbonLevel.exists_ball_isLevel {ι : Type*} [Fintype ι] {Γ : ℝ → Level ι}
    (hΓ : ContinuousOn Γ (Icc (-1) 1)) (hl : ∀ y ∈ Icc (-1 : ℝ) 1, IsLevel (Γ y)) :
    ∃ ε > 0, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ c, dist c (Γ y) < ε → IsLevel c := by
  have ho : IsOpen {c : Level ι | IsLevel c} := by
    have e : {c : Level ι | IsLevel c} =
        (⋂ p : {p : ι × ι // p.1 ≠ p.2}, {c | (c p.1.1).1 ≠ (c p.1.2).1}) ∩
          ⋂ i, {c | (c i).2 ≠ 0} := by
      ext c
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, IsLevel]
      exact and_congr_left' ⟨fun h p he => p.2 (h he),
        fun h i j he => by_contra fun hne => h ⟨(i, j), hne⟩ he⟩
    rw [e]
    exact (isOpen_iInter_of_finite fun p => isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
      (isOpen_iInter_of_finite fun i => isOpen_ne_fun (by fun_prop) continuous_const)
  obtain ⟨ε, hε, hsub⟩ := (isCompact_Icc.image_of_continuousOn hΓ).exists_thickening_subset_open
    ho (by rintro _ ⟨y, hy, rfl⟩; exact hl y hy)
  exact ⟨ε, hε, fun y hy c hc =>
    hsub (Metric.mem_thickening_iff.2 ⟨Γ y, mem_image_of_mem Γ hy, hc⟩)⟩

variable [IsEmpty (Fin K.numCoupons)]

include h in
/-- The regular layouts near a fine polygon of monotone arcs have the word of their levels. -/
theorem IsMonotoneAt.eventually_wordIsotopic (hs : s ∈ Icc (0 : ℝ) 1)
    (hR : ∀ u ∈ Icc (0 : ℝ) 1, F.IsRibbon u) (hΓ : ContinuousOn Γ (Icc (-1) 1))
    (hl : ∀ y ∈ Icc (-1 : ℝ) 1, IsLevel (Γ y)) :
    ∀ᶠ N in atTop, ∃ η > 0, ∀ L, (F.polygon N s).IsNear L η → L.IsRegular →
      levelEnds e (Γ (-1)) = levelEnds K.bottom F.bottom ∧
      levelEnds e (Γ 1) = levelEnds K.top F.top ∧
      WordIsotopic (levelEnds K.bottom F.bottom) (levelEnds K.top F.top) L.word
        (levelWord e Γ (-1) 1) := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_isLevel hΓ hl
  filter_upwards [h.eventually_near hs (hR s hs) hΓ hε, eventually_isAdmissible hR]
    with N ⟨η₁, hη₁, hnear⟩ ⟨η₂, hη₂, hadm⟩
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun L hL hreg => ?_⟩
  have hn := hnear L (hL.mono (min_le_left _ _))
  have hA := (hadm s hs L (hL.mono (min_le_right _ _))).1
  set Γ' : ℝ → Level (Fin K.numEdges) := fun y => Γ (projIcc (-1) 1 (by norm_num) y)
  have heq : ∀ y ∈ Icc (-1 : ℝ) 1, Γ' y = Γ y := fun y hy => by simp [Γ', projIcc_of_mem _ hy]
  let R : Reference (Fin K.numEdges) :=
    { level := Γ'
      near := fun y => Metric.ball (Γ' y) ε
      continuous_level := hΓ.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun y => (projIcc (-1 : ℝ) 1 (by norm_num) y).2
      convex_near := fun _ => convex_ball _ _
      isLevel_near := fun y c hc => hball _ (projIcc (-1 : ℝ) 1 (by norm_num) y).2 c hc
      level_mem := fun _ => Metric.mem_ball_self hε }
  have hmem : ∀ {k} {y : ℝ}, L.Reaches k y → y ∈ Icc (-1 : ℝ) 1 := fun {k y} hk => by
    have hnode : ∀ n, L.pos n 1 ∈ Icc (-1 : ℝ) 1 := by
      rintro (v | c | j | j)
      · exact Ioo_subset_Icc_self (hA.vertex_mem v)
      · exact isEmptyElim (α := Fin K.numCoupons) c
      all_goals simp [Layout.pos]
    obtain ⟨h₀, h₁⟩ := (L.reaches_iff hk.2).1 hk
    exact ⟨(hnode _).1.trans h₀, h₁.trans (hnode _).2⟩
  have hF : Layout.IsFollowingLevels (L := L) (K.arcOf N) R := fun y f hf hr => by
    refine (dist_pi_lt_iff hε).2 fun i => ?_
    show dist (L.levelPoint (f i) y y) (Γ' y i) < ε
    rw [heq y (hmem (hr i))]
    have := (hn (f i)).2 y (hmem (hr i)) (hr i)
    rwa [hf] at this
  have hslopes : L.HasSlopes := fun k => by
    have := (hn k).1
    cases hb : (e (K.arcOf N k)).2 <;> rw [hb] at this
    exacts [this.ne, this.ne']
  have hface : ∀ k y, y = -1 ∨ y = 1 → L.Reaches k y →
      L.levelPoint k y y = R.level y (K.arcOf N k) := fun k y hy hk => by
    show _ = Γ' y _
    rw [heq y (hmem hk), h.levelPoint_face (hR s hs) hL hA hy hk]
  have w := (h.isMonotone (hR s hs) hL fun k => (hn k).1).wordIsotopic_word hF hA hslopes hreg
    (fun k => hface k _ (.inl rfl)) fun k => hface k _ (.inr rfl)
  change levelEnds e (Γ' (-1)) = levelEnds K.bottom L.bottom ∧
    levelEnds e (Γ' 1) = levelEnds K.top L.top ∧
    WordIsotopic (levelEnds K.bottom L.bottom) (levelEnds K.top L.top) L.word
      (levelWord e Γ' (-1) 1) at w
  rw [hL.1, hL.2.1, heq _ (left_mem_Icc.2 (by norm_num)), heq _ (right_mem_Icc.2 (by norm_num)),
    levelWord_congr (γ' := Γ) heq] at w
  exact w

end Family

end Strands

end Canon.Skein.RibbonLevel

end
