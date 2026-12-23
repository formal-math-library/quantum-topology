import Canon.Other.Proofs.Lemmas.Manifold.BallPush
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ColumnPush
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumCollar

/-!
# The balls of a self-sum pushed into the column

The piece of a self-sum shows only rays in the collars of its balls. So there are motions of the
two balls that carry what it shows there into two separate parts of the column across the sphere,
the first a high part and, followed by a change of the heights, a low one.

## Main definitions

* `Canon.ColouredTriple.ColumnPushes`: such motions, with a diffeomorphism of the piece that
  applies the low one and the upper one.

## Main results

* `Canon.ColouredTriple.IsSelfSum.exists_ray₁`, `Canon.ColouredTriple.IsSelfSum.exists_ray₂`
* `Canon.ColouredTriple.IsSelfSum.nonempty_columnPushes`
* `Canon.ColouredTriple.ColumnPushes.low_mem`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace CircleSurgery

/-- A point on the ray at a place, with a radius of the column between two heights, is the point
of the line at the lane at one of these heights. -/
theorem exists_column_of_ray {f : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j, f (Skein.Encircled.lane n j) = x j) (j : Fin n) {k : ℝ} (hk : 0 < k) {a b : ℝ}
    (hab : a ≤ b)
    (hv : ‖k • (!₂[x j, -1, 0] : EuclideanSpace ℝ (Fin 3))‖ ∈
      Icc (columnRadius b) (columnRadius a)) :
    ∃ y ∈ Icc a b,
      k • (!₂[x j, -1, 0] : EuclideanSpace ℝ (Fin 3)) =
        boxShell (windowColumn f !₂[Skein.Encircled.lane n j, y, 0]) := by
  obtain ⟨y, hy, hye⟩ := intermediate_value_Icc' hab continuous_columnRadius.continuousOn hv
  obtain ⟨s, hs, he⟩ := exists_boxShell_windowColumn_lane hx j y
  refine ⟨y, hy, ?_⟩
  have hn := norm_boxShell_windowColumn f !₂[Skein.Encircled.lane n j, y, 0]
  rw [he, show (!₂[Skein.Encircled.lane n j, y, 0] : E3) 1 = y by simp, hye, norm_smul, norm_smul,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hk.le] at hn
  have hne : ‖(!₂[x j, -1, 0] : E3)‖ ≠ 0 := norm_ne_zero_iff.2 fun e => by
    simpa using congrArg (fun q : E3 => q 1) e
  rw [he, mul_right_cancel₀ hne hn]

end CircleSurgery

/-- A motion at rest beyond a radius keeps the ball of each larger radius. -/
theorem AmbientIsotopy.norm_le_iff {A : AmbientIsotopy} {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ s v, a ≤ ‖v‖ → A.toFun s v = v) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖A.toFun 1 v‖ ≤ b ↔ ‖v‖ ≤ b := by
  refine ⟨fun h => by_contra fun hv => ?_, fun h => by_contra fun hv => ?_⟩
  · rw [hA 1 v (hab.trans (not_le.1 hv).le)] at h
    exact hv h
  · rw [A.injective_at 1 (hA 1 _ (hab.trans (not_le.1 hv).le))] at hv
    exact hv h

namespace ColouredTriple

open CircleSurgery Skein Skein.RibbonTangle UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

/-- In the collar of the first ball the graph lies on the rays at the places. -/
theorem IsSelfSum.exists_ray₁ (h : X.IsSelfSum Y φ₁ φ₂ e t x) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ collarShell) (hm : φ₁ v ∈ Y.graph.image) :
    ∃ (j : Fin t.length) (k : ℝ), 0 < k ∧ v = k • !₂[x j, -1, 0] := by
  obtain ⟨P, hP, hPe⟩ := h.row
  have hp := RibbonPicture.mem_points_restrict
    ((RibbonPicture.points_ofGraph Y.graph).symm ▸ hm) (mem_image_of_mem φ₁ hv)
  rw [hPe, RibbonPicture.points_map, h.chart₁.injective.mem_set_image] at hp
  rcases hp with ⟨d, hd, rfl⟩ | hp
  · obtain ⟨-, j, k, -, hk, he, -⟩ := hP.straight d hd
    exact ⟨j, k, hk, he⟩
  · simp [hP.coupons] at hp

/-- In the collar of the second ball the graph lies on the turned rays. -/
theorem IsSelfSum.exists_ray₂ (h : X.IsSelfSum Y φ₁ φ₂ e t x) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ collarShell) (hm : φ₂ w ∈ Y.graph.image) :
    ∃ (j : Fin t.length) (k : ℝ), 0 < k ∧ w = k • !₂[x j, 1, 0] := by
  have hv := sphereTurn_mem_collarShell hw
  have hne : φ₂ w ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := by
    rintro (⟨u, hu, e'⟩ | ⟨u, hu, e'⟩)
    · exact disjoint_left.1 h.disjoint ⟨u, closedBall_subset_closedBall (by norm_num) hu, rfl⟩
        (e' ▸ image_collarShell_subset φ₂ ⟨w, hw, rfl⟩)
    · exact absurd (mem_closedBall_zero_iff.1 (h.chart₂.injective e' ▸ hu)) hw.1.not_ge
  have hX := (h.exterior.mem_image_iff hne).2 hm
  rw [← sphereTurn_sphereTurn w, ← h.turn _ hv, h.exterior.mem_image_iff (h.collar₁ hv)] at hX
  obtain ⟨j, k, hk, he⟩ := h.exists_ray₁ hv hX
  have hz : (!₂[x j, -1, 0] : E3) ≠ 0 := fun e => by simpa using congrArg (fun q : E3 => q 1) e
  refine ⟨j, 4 / ‖k • (!₂[x j, -1, 0] : E3)‖ ^ 2 * k,
    mul_pos (div_pos four_pos (pow_pos (norm_pos_iff.2 (smul_ne_zero hk.ne' hz)) 2)) hk, ?_⟩
  rw [← sphereTurn_sphereTurn w, he, sphereTurn, map_smul, smul_smul]
  congr 1
  ext i
  fin_cases i <;> simp [ModifiedStrand.mirror_apply_o]

variable (Y φ₁ φ₂) in
/-- Motions that carry what the piece shows in the two balls into the column: the first ball
into a high part and, after a change of the heights, into a low one, the second ball, seen through
the turn, into the part between; and a diffeomorphism of the piece that applies the low and the
middle one. -/
structure ColumnPushes (f : ℝ → ℝ) where
  /-- The motion of the first ball into the high part. -/
  high : AmbientIsotopy
  /-- The motion of the first ball into the low part. -/
  low : AmbientIsotopy
  /-- The change of the heights. -/
  height : ℝ → ℝ
  /-- The motion of the second ball. -/
  upper : AmbientIsotopy
  /-- The diffeomorphism of the piece. -/
  push : Y.manifold.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.manifold.carrier
  high_rest : ∀ s v, columnRadius (43 / 10) ≤ ‖v‖ → high.toFun s v = v
  low_rest : ∀ s v, columnRadius (203 / 100) ≤ ‖v‖ → low.toFun s v = v
  upper_rest : ∀ s w, 4 / columnRadius (37 / 10) ≤ ‖w‖ → upper.toFun s w = w
  contDiff_height : ContDiff ℝ ∞ height
  deriv_height : ∀ y, 0 < deriv height y
  height_eq_self : ∀ y ≤ 203 / 100, height y = y
  height_eq_sub : ∀ y, 83 / 20 ≤ y → height y = y - 2
  low_eq : ∀ v z, z 1 ∈ Icc (3 / 2) 5 → high.toFun 1 v = boxShell (windowColumn f z) →
    low.toFun 1 v = boxShell (windowColumn f !₂[z 0, height (z 1), z 2])
  high_mem : ∀ v, ‖v‖ ≤ columnRadius (43 / 10) → φ₁ v ∈ Y.graph.image →
    high.toFun 1 v ∈ openColumnImage f (17 / 4) (24 / 5)
  upper_mem : ∀ w, ‖w‖ ≤ 4 / columnRadius (37 / 10) → φ₂ w ∈ Y.graph.image →
    sphereTurn (upper.toFun 1 w) ∈ openColumnImage f (16 / 5) (15 / 4)
  push_left : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4,
    push ∘ φ₁ =ᶠ[𝓝 v] φ₁ ∘ low.toFun 1
  push_right : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4,
    push ∘ φ₂ =ᶠ[𝓝 w] φ₂ ∘ upper.toFun 1
  push_rest : ∀ y, y ∉ φ₁ '' closedBall 0 (columnRadius (203 / 100)) →
    y ∉ φ₂ '' closedBall 0 (4 / columnRadius (37 / 10)) → push =ᶠ[𝓝 y] id
  push_positive : IsOrientationPreserving Y.manifold.orientation Y.manifold.orientation push

/-- Such motions exist for every self-sum crossed by at least one end. -/
theorem IsSelfSum.nonempty_columnPushes (h : X.IsSelfSum Y φ₁ φ₂ e t x) [NeZero t.length]
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ s, 0 < deriv f s)
    (hfx : ∀ j, f (Encircled.lane t.length j) = x j) : Nonempty (ColumnPushes Y φ₁ φ₂ f) := by
  obtain ⟨A, A', φ, hA, hAb, hAr, hA', ⟨hφ, hφ', hφid, hφsub⟩, hrel⟩ := exists_lowPush hf hf' hfx
  obtain ⟨A₂, hA₂, hA₂b, hA₂r⟩ := exists_upperPush hf hf' hfx
  have hρ := fun y => columnRadius_mem y
  have hb : columnRadius (203 / 100) < columnRadius (201 / 100) :=
    strictAnti_columnRadius (by norm_num)
  have hb₂ : 4 / columnRadius (37 / 10) < 4 / columnRadius (15 / 4) :=
    div_lt_div_of_pos_left four_pos (by linarith [(hρ (15 / 4)).1])
      (strictAnti_columnRadius (by norm_num))
  have hb4 : columnRadius (201 / 100) ≤ 4 := by linarith [(hρ (201 / 100)).2]
  have hb₂4 : 4 / columnRadius (15 / 4) ≤ 4 :=
    div_le_self (by norm_num) (by linarith [(hρ (15 / 4)).1])
  obtain ⟨H₁, hH₁, hH₁e⟩ :=
    AmbientIsotopy.exists_ballPush h.chart₁.isLocalDiffeomorph h.chart₁.injective A' hb hA'
  obtain ⟨H₂, hH₂, hH₂e⟩ :=
    AmbientIsotopy.exists_ballPush h.chart₂.isLocalDiffeomorph h.chart₂.injective A₂ hb₂ hA₂
  have hsub₁ : φ₁ '' ball 0 (columnRadius (201 / 100)) ⊆ φ₁ '' closedBall 0 4 :=
    image_mono ((ball_subset_ball hb4).trans ball_subset_closedBall)
  have hsub₂ : φ₂ '' ball 0 (4 / columnRadius (15 / 4)) ⊆ φ₂ '' closedBall 0 4 :=
    image_mono ((ball_subset_ball hb₂4).trans ball_subset_closedBall)
  have hcl : ∀ {φ : E3 → Y.manifold.carrier}, Y.IsBallChart φ → ∀ a : ℝ,
      IsClosed (φ '' closedBall 0 a) := fun hφ a =>
    ((isCompact_closedBall _ _).image hφ.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have hfix₁ := fun y hy => hH₁.apply_of_notMem (x := y) hy
  have hfix₂ := fun y hy => hH₂.apply_of_notMem (x := y) hy
  have hpos₁ := (hH₁.isCompactlyIsotopicToId).isOrientationPreserving
    (o := Y.manifold.orientation)
  have hpos₂ := (hH₂.isCompactlyIsotopicToId).isOrientationPreserving
    (o := Y.manifold.orientation)
  obtain ⟨Φ₁, -, -, -, rfl, -⟩ := hH₁
  obtain ⟨Φ₂, -, -, -, rfl, -⟩ := hH₂
  refine ⟨⟨A, A', φ, A₂, (Φ₁ 1).trans (Φ₂ 1), hA, hA', hA₂, hφ, hφ', hφid, hφsub, hrel,
    fun v hv hm => ?_, fun w hw hm => ?_, fun v hv => ?_, fun w hw => ?_, fun y hy₁ hy₂ => ?_,
    hpos₂.comp hpos₁ ((Φ₂ 1).contMDiff.mdifferentiable (by simp))
      ((Φ₁ 1).contMDiff.mdifferentiable (by simp))⟩⟩
  · rcases le_or_gt ‖v‖ 1 with h1 | h1
    · exact hAb v h1
    obtain ⟨j, k, hk, rfl⟩ :=
      h.exists_ray₁ ⟨h1, by linarith [(hρ (43 / 10)).2]⟩ hm
    exact hAr j k hk ⟨h1.le, hv⟩
  · rcases le_or_gt ‖w‖ 1 with h1 | h1
    · exact hA₂b w h1
    obtain ⟨j, k, hk, rfl⟩ := h.exists_ray₂ ⟨h1, hw.trans_lt <|
      (div_lt_iff₀ (by linarith [(hρ (37 / 10)).1])).2 (by linarith [(hρ (37 / 10)).1])⟩ hm
    exact hA₂r j k hk ⟨h1.le, hw⟩
  · have hlow : φ₁ (A'.toFun 1 v) ∈ φ₁ '' closedBall 0 4 :=
      mem_image_of_mem _ (mem_closedBall_zero_iff.2
        ((AmbientIsotopy.norm_le_iff (hb.le.trans hb4) hA' v).2 (mem_closedBall_zero_iff.1 hv)))
    have hev := ((h.chart₁.isLocalDiffeomorph.contMDiff.continuous.comp
      (A'.smooth_at 1).continuous).continuousAt (x := v)).eventually
        ((hcl h.chart₂ 4).isOpen_compl.mem_nhds (disjoint_left.1 h.disjoint hlow))
    filter_upwards [hev] with u hu
    show Φ₂ 1 (Φ₁ 1 (φ₁ u)) = φ₁ (A'.toFun 1 u)
    rw [hH₁e]
    exact hfix₂ _ fun hm => hu (hsub₂ hm)
  · have hev := (h.chart₂.isLocalDiffeomorph.contMDiff.continuous.continuousAt (x := w)).eventually
      ((hcl h.chart₁ 4).isOpen_compl.mem_nhds
        (disjoint_right.1 h.disjoint (mem_image_of_mem _ hw)))
    filter_upwards [hev] with u hu
    show Φ₂ 1 (Φ₁ 1 (φ₂ u)) = φ₂ (A₂.toFun 1 u)
    rw [hfix₁ _ fun hm => hu (hsub₁ hm), hH₂e]
  · filter_upwards [(hcl h.chart₁ _).isOpen_compl.mem_nhds hy₁,
      (hcl h.chart₂ _).isOpen_compl.mem_nhds hy₂] with z hz₁ hz₂
    show Φ₂ 1 (Φ₁ 1 z) = z
    have e₁ : Φ₁ 1 z = z := by
      by_cases hm : z ∈ range φ₁
      · obtain ⟨v, rfl⟩ := hm
        rw [hH₁e, hA' 1 v (not_lt.1 fun hlt =>
          hz₁ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hlt.le)))]
      · exact hfix₁ z fun ⟨v, _, e⟩ => hm ⟨v, e⟩
    rw [e₁]
    by_cases hm : z ∈ range φ₂
    · obtain ⟨w, rfl⟩ := hm
      rw [hH₂e, hA₂ 1 w (not_lt.1 fun hlt =>
        hz₂ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hlt.le)))]
    · exact hfix₂ z fun ⟨v, _, e⟩ => hm ⟨v, e⟩

/-- What the first ball shows near its centre goes to the low part of the column. -/
theorem ColumnPushes.low_mem {f : ℝ → ℝ} (C : ColumnPushes Y φ₁ φ₂ f)
    (h : X.IsSelfSum Y φ₁ φ₂ e t x) (hfx : ∀ j, f (Encircled.lane t.length j) = x j)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ columnRadius (203 / 100))
    (hm : φ₁ v ∈ Y.graph.image) :
    C.low.toFun 1 v ∈ openColumnImage f 2 (14 / 5) := by
  have hmono := strictMono_of_deriv_pos C.deriv_height
  rcases le_or_gt ‖v‖ (columnRadius (43 / 10)) with h1 | h1
  · obtain ⟨z, ⟨z0, z2, z1⟩, hz⟩ := C.high_mem v h1 hm
    rw [C.low_eq v z ⟨by linarith [z1.1], by linarith [z1.2]⟩ hz.symm]
    refine ⟨_, ⟨by simpa using z0, by simpa using z2, ?_, ?_⟩, rfl⟩ <;>
      simp [C.height_eq_sub _ (show 83 / 20 ≤ z 1 by linarith [z1.1])] <;> linarith [z1.1, z1.2]
  · have hs : v ∈ collarShell :=
      ⟨by linarith [(columnRadius_mem (43 / 10)).1], by linarith [(columnRadius_mem (203 / 100)).2]⟩
    obtain ⟨j, k, hk, rfl⟩ := h.exists_ray₁ hs hm
    obtain ⟨y, hy, he⟩ := exists_column_of_ray hfx j hk (by norm_num) ⟨h1.le, hv⟩
    rw [C.low_eq _ !₂[Encircled.lane t.length j, y, 0] ⟨by simp; linarith [hy.1],
      by simp; linarith [hy.2]⟩ ((C.high_rest 1 _ h1.le).trans he)]
    refine ⟨_, ⟨?_, by simp, ?_, ?_⟩, rfl⟩
    · simp [Encircled.lane, abs_mul]
      linarith [abs_lanePlace_lt t.length j]
    all_goals simp
    · linarith [hmono.monotone hy.1, C.height_eq_self (203 / 100) le_rfl]
    · linarith [hmono.monotone hy.2, C.height_eq_sub (43 / 10) (by norm_num)]

end ColouredTriple

end Canon

end
