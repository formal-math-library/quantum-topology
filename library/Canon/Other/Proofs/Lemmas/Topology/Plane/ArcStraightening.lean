import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Canon.Other.Proofs.Lemmas.Topology.Plane.Separation
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Arcs in the plane are flat

An arc does not separate the plane, and from points of it as near as wished to a given one an arc
leads to infinity which meets it only there. So an inner subarc extends to an arc across a large
disc, and by the Jordan–Schoenflies theorem a homeomorphism of the plane carries a segment onto
it. In particular an inner subarc has a thin disc around it which meets the arc only there.

## Main results

* `Canon.exists_homeomorph_subarc`: the homeomorphism.
* `Canon.exists_disc_subarc`: the thin disc.
* `Canon.exists_arc_out`: an arc beyond an accessible end.
* `Canon.exists_arc_join`: an arc inside the union of two that share an end.
-/

open Set Metric Function Filter Topology Bornology
open scoped Real

noncomputable section

namespace Canon

/-- An arc of the plane: a continuous injective map of the unit interval. -/
private def IsUnitArc (u : ℝ → ℂ) : Prop :=
  ContinuousOn u (Icc 0 1) ∧ InjOn u (Icc 0 1)

/-- A piece of an arc, run affinely, is an arc. -/
private theorem IsUnitArc.comp_affine {u : ℝ → ℂ} (hu : IsUnitArc u) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≠ b) :
    IsUnitArc (fun x => u (a + x * (b - a))) ∧
      (fun x => u (a + x * (b - a))) '' Icc 0 1 ⊆ u '' uIcc a b := by
  have hm : MapsTo (fun x : ℝ => a + x * (b - a)) (Icc 0 1) (uIcc a b) := fun x hx => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]
      constructor <;> nlinarith [hx.1, hx.2]
    · rw [uIcc_of_ge h]
      constructor <;> nlinarith [hx.1, hx.2]
  have hm' : MapsTo (fun x : ℝ => a + x * (b - a)) (Icc 0 1) (Icc 0 1) :=
    fun x hx => uIcc_subset_Icc ha hb (hm hx)
  refine ⟨⟨hu.1.comp (by fun_prop) hm', fun x hx y hy e => ?_⟩, ?_⟩
  · have := hu.2 (hm' hx) (hm' hy) e
    simp only [add_right_inj, mul_eq_mul_right_iff, sub_eq_zero] at this
    exact this.resolve_right hab.symm
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem u (hm hx)

/-- A segment between two points is an arc. -/
private theorem isUnitArc_segment {a b : ℂ} (hab : a ≠ b) :
    IsUnitArc (fun t : ℝ => a + (t : ℂ) * (b - a)) := by
  refine ⟨by fun_prop, fun x _ y _ e => ?_⟩
  simp only [add_right_inj, mul_eq_mul_right_iff, Complex.ofReal_inj, sub_eq_zero] at e
  exact e.resolve_right hab.symm

/-- Two arcs of which the second starts where the first ends, without meeting it elsewhere, give
one arc. -/
private theorem exists_concat {u v : ℝ → ℂ} (hu : IsUnitArc u) (hv : IsUnitArc v) (huv : u 1 = v 0)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, u s = v t → s = 1) :
    ∃ w : ℝ → ℂ, IsUnitArc w ∧ (∀ x ≤ (1 / 2 : ℝ), w x = u (2 * x)) ∧
      (∀ x, 1 / 2 ≤ x → w x = v (2 * x - 1)) ∧
      w '' Icc 0 1 ⊆ u '' Icc 0 1 ∪ v '' Icc 0 1 := by
  let w : ℝ → ℂ := fun x => if x ≤ 1 / 2 then u (2 * x) else v (2 * x - 1)
  have h1 : ∀ x ≤ (1 / 2 : ℝ), w x = u (2 * x) := fun x hx => if_pos hx
  have h2 : ∀ x, 1 / 2 ≤ x → w x = v (2 * x - 1) := fun x hx => by
    rcases hx.eq_or_lt with rfl | hx
    · rw [h1 _ le_rfl]
      norm_num [huv]
    · exact if_neg (not_le.2 hx)
  refine ⟨w, ⟨?_, ?_⟩, h1, h2, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hu.1.comp (by fun_prop) fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).congr
        fun x hx => h1 x hx.2
    · exact (hv.1.comp (by fun_prop) fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).congr
        fun x hx => h2 x hx.1
  · have key : ∀ x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ 1 / 2 → 1 / 2 ≤ y →
        w x = w y → x = y := fun x y hx hy hx2 hy2 e => by
      rw [h1 x hx2, h2 y hy2] at e
      have hs : (2 * x : ℝ) = 1 := hd _ ⟨by linarith [hx.1], by linarith⟩ _
        ⟨by linarith, by linarith [hy.2]⟩ e
      rw [hs, huv] at e
      have := hv.2 (left_mem_Icc.2 zero_le_one) ⟨by linarith, by linarith [hy.2]⟩ e
      linarith
    intro x hx y hy e
    rcases le_total x (1 / 2) with hx2 | hx2 <;> rcases le_total y (1 / 2) with hy2 | hy2
    · rw [h1 x hx2, h1 y hy2] at e
      have := hu.2 ⟨by linarith [hx.1], by linarith⟩ ⟨by linarith [hy.1], by linarith⟩ e
      linarith
    · exact key x y hx hy hx2 hy2 e
    · exact (key y x hy hx hy2 hx2 e.symm).symm
    · rw [h2 x hx2, h2 y hy2] at e
      have := hv.2 ⟨by linarith, by linarith [hx.2]⟩ ⟨by linarith, by linarith [hy.2]⟩ e
      linarith
  · rintro _ ⟨x, hx, rfl⟩
    rcases le_total x (1 / 2) with hx2 | hx2
    · exact Or.inl ⟨_, ⟨by linarith [hx.1], by linarith⟩, (h1 x hx2).symm⟩
    · exact Or.inr ⟨_, ⟨by linarith, by linarith [hx.2]⟩, (h2 x hx2).symm⟩

/-- Two arcs of which the second starts where the first ends give an arc inside their union with
the same far ends, if the first does not start on the second. -/
private theorem exists_join {u v : ℝ → ℂ} (hu : IsUnitArc u) (hv : IsUnitArc v) (huv : u 1 = v 0)
    (h0 : u 0 ∉ v '' Icc 0 1) :
    ∃ w : ℝ → ℂ, IsUnitArc w ∧ w 0 = u 0 ∧ w 1 = v 1 ∧
      w '' Icc 0 1 ⊆ u '' Icc 0 1 ∪ v '' Icc 0 1 := by
  have hcl : IsClosed (v '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hv.1).isClosed
  obtain ⟨t, ⟨ht, htv⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset
    (hu.1.preimage_isClosed_of_isClosed isClosed_Icc hcl) inter_subset_left).exists_isLeast
    ⟨1, right_mem_Icc.2 zero_le_one, 0, left_mem_Icc.2 zero_le_one, huv.symm⟩
  have ht0 : (0 : ℝ) ≠ t := fun h => h0 (h ▸ htv)
  obtain ⟨s, hs, hst⟩ := htv
  obtain ⟨ha, hsub⟩ := hu.comp_affine (left_mem_Icc.2 zero_le_one) ht ht0
  rcases hs.2.eq_or_lt with rfl | hs1
  · exact ⟨_, ha, by simp, by simp [hst], fun y hy =>
      Or.inl (image_mono (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) ht) (hsub hy))⟩
  obtain ⟨hb, hsub'⟩ := hv.comp_affine hs (right_mem_Icc.2 zero_le_one) hs1.ne
  obtain ⟨w, hw, hw1, hw2, hwi⟩ := exists_concat ha hb (by simp [hst]) fun x hx y hy e => by
    have hvmem : u (0 + x * (t - 0)) ∈ v '' Icc 0 1 :=
      image_mono (uIcc_subset_Icc hs (right_mem_Icc.2 zero_le_one)) (hsub' ⟨y, hy, e.symm⟩)
    have : t ≤ 0 + x * (t - 0) := hmin ⟨⟨by nlinarith [hx.1, ht.1],
      by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩, hvmem⟩
    nlinarith [hx.2, (lt_of_le_of_ne ht.1 ht0)]
  refine ⟨w, hw, ?_, ?_, hwi.trans (union_subset_union
    (hsub.trans (image_mono (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) ht)))
    (hsub'.trans (image_mono (uIcc_subset_Icc hs (right_mem_Icc.2 zero_le_one)))))⟩
  · rw [hw1 0 (by norm_num)]
    simp
  · rw [hw2 1 (by norm_num)]
    norm_num

/-- In a connected open set of the plane two points are joined by an arc. -/
private theorem exists_arc_joining {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {a b : ℂ}
    (ha : a ∈ Ω) (hb : b ∈ Ω) (hab : a ≠ b) :
    ∃ w : ℝ → ℂ, IsUnitArc w ∧ w 0 = a ∧ w 1 = b ∧ w '' Icc 0 1 ⊆ Ω := by
  let A : Set ℂ := {y | y = a ∨ ∃ w : ℝ → ℂ, IsUnitArc w ∧ w 0 = a ∧ w 1 = y ∧ w '' Icc 0 1 ⊆ Ω}
  have step : ∀ x r, 0 < r → ball x r ⊆ Ω → ∀ y ∈ ball x r, ∀ z ∈ ball x r, y ∈ A → z ∈ A := by
    intro x r hr hsub y hy z hz hyA
    by_cases hza : z = a
    · exact Or.inl hza
    have hseg : ∀ p ∈ ball x r, (fun t : ℝ => p + (t : ℂ) * (z - p)) '' Icc 0 1 ⊆ ball x r := by
      rintro p hp _ ⟨t, ht, rfl⟩
      have := (convex_ball x r).add_smul_sub_mem hp hz ht
      rwa [Complex.real_smul] at this
    by_cases haS : a ∈ ball x r
    · exact Or.inr ⟨_, isUnitArc_segment (Ne.symm hza), by simp, by simp, (hseg a haS).trans hsub⟩
    rcases hyA with rfl | ⟨w, hw, hw0, hw1, hwΩ⟩
    · exact absurd hy haS
    by_cases hyz : y = z
    · exact hyz ▸ Or.inr ⟨w, hw, hw0, hw1, hwΩ⟩
    obtain ⟨w', hw', h0, h1, hsub'⟩ := exists_join hw (isUnitArc_segment hyz) (by simp [hw1])
      (fun h => haS (hseg y hy (hw0 ▸ h)))
    refine Or.inr ⟨w', hw', h0.trans hw0, by simpa using h1, fun p hp => ?_⟩
    exact (hsub' hp).elim (fun h => hwΩ h) fun h => hsub (hseg y hy h)
  have hAo : IsOpen (Ω ∩ A) := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hΩ x hx.1
    exact Filter.mem_of_superset (ball_mem_nhds x hr) fun z hz =>
      ⟨hsub hz, step x r hr hsub x (mem_ball_self hr) z hz hx.2⟩
  have hBo : IsOpen (Ω \ A) := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hΩ x hx.1
    exact Filter.mem_of_superset (ball_mem_nhds x hr) fun z hz =>
      ⟨hsub hz, fun h => hx.2 (step x r hr hsub z hz x (mem_ball_self hr) h)⟩
  by_contra hcon
  obtain ⟨p, -, hp1, hp2⟩ := hc _ _ hAo hBo
    (fun p hp => (em (p ∈ A)).imp (fun h => ⟨hp, h⟩) fun h => ⟨hp, h⟩)
    ⟨a, ha, ha, Or.inl rfl⟩
    ⟨b, hb, hb, fun h => hcon (h.resolve_left hab.symm)⟩
  exact hp2.2 hp1.2

/-- An arc does not separate the plane. -/
theorem isPreconnected_compl_image_Icc {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (hi : InjOn c (Icc 0 1)) : IsPreconnected (c '' Icc 0 1)ᶜ := by
  set K := c '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hc
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  obtain ⟨θ, hθ, e⟩ := hasLogOn_of_convex (convex_Icc (0 : ℝ) 1)
    ((hc.sub continuousOn_const).div (hc.sub continuousOn_const)
      fun t ht => sub_ne_zero.2 fun h => hb ⟨t, ht, h⟩)
    fun t ht => div_ne_zero (sub_ne_zero.2 fun h => ha ⟨t, ht, h⟩)
      (sub_ne_zero.2 fun h => hb ⟨t, ht, h⟩)
  have heq := connectedComponentIn_eq_of_hasLogOn hK ha hb
    ⟨θ ∘ invFunOn c (Icc 0 1), hθ.comp (continuousOn_invFunOn isCompact_Icc hc hi)
      fun z hz => invFunOn_mem hz, fun z hz => by
      rw [comp_apply, e _ (invFunOn_mem hz)]
      simp only [Pi.div_apply, Pi.sub_apply, invFunOn_eq hz]⟩
  exact ⟨_, connectedComponentIn_subset _ _, mem_connectedComponentIn ha,
    heq ▸ mem_connectedComponentIn hb, isPreconnected_connectedComponentIn⟩

/-- From a point of an arc as near as wished to a given one, an arc leads out of any disc without
meeting it again. -/
private theorem exists_escape {A : ℝ → ℂ} (hA : IsUnitArc A) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ σ ∈ Icc (0 : ℝ) 1, |σ - τ| < ε ∧ ∃ γ : ℝ → ℂ, IsUnitArc γ ∧ γ 0 = A σ ∧ R ≤ ‖γ 1‖ ∧
      ∀ x ∈ Icc (0 : ℝ) 1, γ x ∈ A '' Icc 0 1 → x = 0 := by
  set K := A '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hA.1
  have hmem : A τ ∈ K := mem_image_of_mem A hτ
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.1
    (continuousOn_invFunOn isCompact_Icc hA.1 hA.2 (A τ) hmem) ε hε
  obtain ⟨w, hw, hwd⟩ : ∃ w, w ∉ K ∧ dist w (A τ) < δ / 2 := by
    by_contra! hcon
    have hsub : ball (A τ) (δ / 2) ⊆ K := fun z hz => by_contra fun h =>
      (hcon z h).not_gt (mem_ball.1 hz)
    let f : ℂ → ℂ := fun z => ((invFunOn A (Icc 0 1) z : ℝ) : ℂ)
    have hopen : IsOpen (f '' ball (A τ) (δ / 2)) :=
      isOpen_image_of_continuousOn_injOn isOpen_ball (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_invFunOn isCompact_Icc hA.1 hA.2).mono hsub)) fun a ha b hb e => by
      rw [← invFunOn_eq (hsub ha), ← invFunOn_eq (hsub hb), Complex.ofReal_inj.1 e]
    have hin := interior_maximal (show f '' ball (A τ) (δ / 2) ⊆ Complex.im ⁻¹' {0} by
      rintro _ ⟨z, -, rfl⟩
      simp [f]) hopen (mem_image_of_mem f (mem_ball_self (half_pos hδ)))
    rw [Complex.interior_preimage_im, interior_singleton] at hin
    exact hin
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨_, hmem⟩
    (continuous_const.dist continuous_id : Continuous fun z => dist w z).continuousOn
  have hxw : x ≠ w := fun h => hw (h ▸ hx)
  have hxτ : dist x (A τ) < δ := by
    have h1 : dist w x ≤ dist w (A τ) := hmin hmem
    linarith [dist_triangle x w (A τ), dist_comm x w]
  obtain ⟨σ, hσ, rfl⟩ := hx
  have hστ : |σ - τ| < ε := by
    have := hnear (mem_image_of_mem A hσ) hxτ
    rwa [hA.2.leftInvOn_invFunOn hσ, hA.2.leftInvOn_invFunOn hτ, Real.dist_eq] at this
  refine ⟨σ, hσ, hστ, ?_⟩
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  let F : ℂ := ((max (max R M) ‖w‖ + 1 : ℝ) : ℂ)
  have hFn : max (max R M) ‖w‖ + 1 = ‖F‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg
      (by linarith [le_max_right (max R M) ‖w‖, norm_nonneg w])]
  have hFK : F ∉ K := fun h => by
    linarith [mem_closedBall_zero_iff.1 (hM h), le_max_left (max R M) ‖w‖, le_max_right R M]
  have hwF : w ≠ F := fun h => by
    have := congrArg norm h
    linarith [le_max_right (max R M) ‖w‖]
  obtain ⟨π₁, hπ, hπ0, hπ1, hπK⟩ := exists_arc_joining hK.isClosed.isOpen_compl
    (isPreconnected_compl_image_Icc hA.1 hA.2) hw hFK hwF
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, A σ + (t : ℂ) * (w - A σ) ∈ K → t = 0 := fun t ht hK' => by
    by_contra h0
    have h1 : dist w (A σ) ≤ dist w (A σ + (t : ℂ) * (w - A σ)) := hmin hK'
    rw [dist_eq_norm, dist_eq_norm, show w - (A σ + (t : ℂ) * (w - A σ)) =
      ((1 - t : ℝ) : ℂ) * (w - A σ) by push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 ht.2)] at h1
    nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hxw.symm), (lt_of_le_of_ne ht.1 (Ne.symm h0))]
  obtain ⟨γ, hγ, hγ0, hγ1, hγi⟩ := exists_join (isUnitArc_segment hxw) hπ (by simp [hπ0])
    (fun h => hπK h (by simp [K, mem_image_of_mem A hσ]))
  refine ⟨γ, hγ, by simpa using hγ0, ?_, fun y hy hyK => ?_⟩
  · rw [hγ1, hπ1, ← hFn]
    linarith [le_max_left (max R M) ‖w‖, le_max_left R M]
  · rcases hγi (mem_image_of_mem γ hy) with ⟨t, ht, hty⟩ | h
    · have ht0 : t = 0 := hseg t ht (by
        rw [show A σ + (t : ℂ) * (w - A σ) = γ y from hty]
        exact hyK)
      refine hγ.2 hy (left_mem_Icc.2 zero_le_one) ?_
      rw [← hty, ht0, hγ0]
    · exact absurd hyK (hπK h)

/-- An arc that reaches out of a disc at both ends is straightened along any subarc inside it. -/
private theorem exists_homeomorph_of_reaching {W : ℝ → ℂ} (hW : IsUnitArc W) {R : ℝ} (hR : 0 < R)
    (hW0 : R ≤ ‖W 0‖) (hW1 : R ≤ ‖W 1‖) {P Q : ℝ} (hP : 0 ≤ P) (hPQ : P < Q) (hQ : Q ≤ 1)
    (hmid : ∀ t ∈ Icc P Q, ‖W t‖ < R) :
    ∃ h : ℂ ≃ₜ ℂ, ∀ x ∈ Icc (-1 : ℝ) 1, h x = W (((1 - x) * P + (1 + x) * Q) / 2) := by
  have hWn : ContinuousOn (fun x => ‖W x‖) (Icc 0 1) := hW.1.norm
  obtain ⟨a, ⟨ha, haR⟩, hamax⟩ := (isCompact_Icc.of_isClosed_subset
    ((hWn.mono (Icc_subset_Icc_right (hPQ.le.trans hQ))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) inter_subset_left :
      IsCompact (Icc 0 P ∩ (fun x => ‖W x‖) ⁻¹' Ici R)).exists_isGreatest
    ⟨0, left_mem_Icc.2 hP, hW0⟩
  obtain ⟨b, ⟨hb, hbR⟩, hbmin⟩ := (isCompact_Icc.of_isClosed_subset
    ((hWn.mono (Icc_subset_Icc_left (hP.trans hPQ.le))).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici) inter_subset_left :
      IsCompact (Icc Q 1 ∩ (fun x => ‖W x‖) ⁻¹' Ici R)).exists_isLeast
    ⟨1, right_mem_Icc.2 hQ, hW1⟩
  have haP : a < P := ha.2.lt_of_ne fun h =>
    (hmid P ⟨le_rfl, hPQ.le⟩).not_ge (h ▸ haR)
  have hbQ : Q < b := hb.1.lt_of_ne fun h =>
    (hmid Q ⟨hPQ.le, le_rfl⟩).not_ge (h ▸ hbR)
  have hab : a < b := by linarith
  have hI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hin : ∀ t ∈ Ioo a b, ‖W t‖ < R := fun t ht => by
    by_contra hcon
    rcases le_total t P with h | h
    · exact ht.1.not_ge (hamax ⟨⟨ha.1.trans ht.1.le, h⟩, not_lt.1 hcon⟩)
    rcases le_total t Q with h' | h'
    · exact hcon (hmid t ⟨h, h'⟩)
    · exact ht.2.not_ge (hbmin ⟨⟨h', ht.2.le.trans hb.2⟩, not_lt.1 hcon⟩)
  have hle : ∀ t ∈ Icc a b, ‖W t‖ ≤ R := fun t ht =>
    closure_minimal (image_subset_iff.2 fun y hy => (hin y hy).le :
        (fun x => ‖W x‖) '' Ioo a b ⊆ Iic R) isClosed_Iic
      (((hWn t (hI ht)).mono (Ioo_subset_Icc_self.trans hI)).mem_closure_image
        (by rwa [closure_Ioo hab.ne]))
  let u : ℝ → ℂ := fun s => (R : ℂ)⁻¹ * W (a + s * (b - a))
  have hm : MapsTo (fun s : ℝ => a + s * (b - a)) (Icc 0 1) (Icc a b) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hun : ∀ s, ‖u s‖ = R⁻¹ * ‖W (a + s * (b - a))‖ := fun s => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hua : ‖u 0‖ = 1 := by
    rw [hun, show a + 0 * (b - a) = a by ring, (hle a (left_mem_Icc.2 hab.le)).antisymm haR,
      inv_mul_cancel₀ hR.ne']
  have hub : ‖u 1‖ = 1 := by
    rw [hun, show a + 1 * (b - a) = b by ring, (hle b (right_mem_Icc.2 hab.le)).antisymm hbR,
      inv_mul_cancel₀ hR.ne']
  have hu : IsDiscArc u := by
    refine ⟨continuousOn_const.mul (hW.1.comp (by fun_prop) fun s hs => hI (hm hs)),
      fun s hs t ht e => ?_, hua, hub, fun s hs => mem_ball_zero_iff.2 ?_⟩
    · have := hW.2 (hI (hm hs)) (hI (hm ht)) (mul_left_cancel₀ (inv_ne_zero hR') e)
      simp only [add_right_inj, mul_eq_mul_right_iff, sub_eq_zero] at this
      exact this.resolve_right hab.ne'
    · rw [hun, inv_mul_lt_one₀ hR]
      exact hin _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hne : u 0 ≠ u 1 := fun e => zero_ne_one (α := ℝ)
    (hu.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e)
  let v : ℝ → ℂ := fun s => u 0 + (s : ℂ) * (u 1 - u 0)
  have hv : IsDiscArc v := by
    refine ⟨by fun_prop, (isUnitArc_segment hne).2, by simp [v, hua], by simp [v, hub],
      fun s hs => mem_ball_zero_iff.2 ?_⟩
    have h : v s = (1 - s) • u 0 + s • u 1 := by simp [v, Complex.real_smul]; ring
    rw [h]
    exact norm_combo_lt_of_ne hua.le hub.le hne (by linarith [hs.2]) hs.1 (by ring)
  obtain ⟨g, -, hg⟩ := exists_homeomorph_discArc hu hv (by simp [v]) (by simp [v])
  have hba : (b - a : ℝ) ≠ 0 := sub_ne_zero.2 hab.ne'
  let κ : ℝ := (Q - P) / 2 / (b - a)
  let μ : ℝ := ((P + Q) / 2 - a) / (b - a)
  have hκ : (κ : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (by linarith) (by linarith) : 0 < κ).ne'
  have hm₀ : (u 1 - u 0) * κ ≠ 0 := mul_ne_zero (sub_ne_zero.2 hne.symm) hκ
  refine ⟨((Homeomorph.mulLeft₀ _ hm₀).trans (Homeomorph.addLeft (u 0 + μ * (u 1 - u 0)))).trans
    (g.symm.trans (Homeomorph.mulLeft₀ (R : ℂ) hR')), fun x hx => ?_⟩
  set t := ((1 - x) * P + (1 + x) * Q) / 2 with ht_def
  have hst : a + (κ * x + μ) * (b - a) = t := by
    simp only [κ, μ, ht_def]
    field_simp
    ring
  have ht : t ∈ Icc P Q := by
    constructor <;> simp only [ht_def] <;> nlinarith [hx.1, hx.2]
  have hs : κ * x + μ ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [ht.1, ht.2, hst]
  show (R : ℂ) * g.symm (u 0 + μ * (u 1 - u 0) + (u 1 - u 0) * κ * x) = W t
  rw [show u 0 + μ * (u 1 - u 0) + (u 1 - u 0) * κ * x = v (κ * x + μ) by simp [v]; ring,
    ← hg _ hs, g.symm_apply_apply]
  simp only [u, hst, mul_inv_cancel_left₀ hR']

/-- An inner subarc of an arc extends to an arc which reaches out of a given disc at both ends,
the change of parameter being affine. -/
private theorem exists_reaching {c : ℝ → ℂ} (hc : IsUnitArc c) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hq : q < 1) (R : ℝ) :
    ∃ (W : ℝ → ℂ) (α β : ℝ), IsUnitArc W ∧ R ≤ ‖W 0‖ ∧ R ≤ ‖W 1‖ ∧ 0 < α ∧ 0 ≤ α * p + β ∧
      α * q + β ≤ 1 ∧ ∀ t ∈ Icc p q, W (α * t + β) = c t := by
  -- out at a point before `p`
  obtain ⟨σ, hσ, hσp, γ, hγ, hγ0, hγR, hγA⟩ := exists_escape hc
    (τ := p / 2) ⟨by linarith, by linarith⟩ (half_pos hp) R
  obtain ⟨hσp1, hσp2⟩ := abs_lt.1 hσp
  have hσ1 : σ < 1 := by linarith
  obtain ⟨hu, -⟩ := hγ.comp_affine (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    one_ne_zero
  obtain ⟨hv, hvsub⟩ := hc.comp_affine hσ (right_mem_Icc.2 zero_le_one) hσ1.ne
  obtain ⟨A, hA, hA1, hA2, -⟩ := exists_concat hu hv (by simp [hγ0]) fun x hx y hy e => by
    obtain ⟨z, hz, hzy⟩ := hvsub (mem_image_of_mem _ hy)
    have := hγA (1 + x * (0 - 1)) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      ⟨z, uIcc_subset_Icc hσ (right_mem_Icc.2 zero_le_one) hz, hzy.trans e.symm⟩
    linarith
  -- the parameter of the arc in `A`
  let ξ : ℝ → ℝ := fun t => (1 + (t - σ) / (1 - σ)) / 2
  have h1σ : 0 < 1 - σ := by linarith
  have hAc : ∀ t, σ ≤ t → A (ξ t) = c t := fun t ht => by
    have : 0 ≤ (t - σ) / (1 - σ) := div_nonneg (by linarith) h1σ.le
    rw [hA2 _ (by simp only [ξ]; linarith)]
    congr 1
    simp only [ξ]
    field_simp
    ring
  have hξ : StrictMono ξ := fun a b hab => by
    simp only [ξ]
    have := (div_lt_div_iff_of_pos_right h1σ).2 (sub_lt_sub_right hab σ)
    linarith
  have hξσ : ξ σ = 1 / 2 := by simp [ξ]
  have hξ1 : ξ 1 = 1 := by simp [ξ, div_self h1σ.ne']
  -- out at a point after `q`
  obtain ⟨x₂, hx₂, hx₂q, γ₂, hγ₂, hγ₂0, hγ₂R, hγ₂A⟩ := exists_escape hA
    (τ := (ξ q + 1) / 2) ⟨by linarith [hξ (show σ < q by linarith)], by linarith [hξ hq]⟩
    (ε := (1 - ξ q) / 2) (by linarith [hξ hq]) R
  obtain ⟨hx₂a, hx₂b⟩ := abs_lt.1 hx₂q
  have hσq : ξ σ < ξ q := hξ (by linarith)
  have hx₂0 : 0 < x₂ := by linarith
  obtain ⟨hu', husub'⟩ := hA.comp_affine (left_mem_Icc.2 zero_le_one) hx₂ hx₂0.ne
  obtain ⟨W, hW, hW1, hW2, -⟩ := exists_concat hu' hγ₂ (by simp [hγ₂0]) fun x hx y hy e => by
    obtain ⟨z, hz, hzy⟩ := husub' (mem_image_of_mem _ hx)
    have hy0 := hγ₂A y hy ⟨z, uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) hx₂ hz, hzy.trans e⟩
    rw [hy0, hγ₂0] at e
    have := hA.2 ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2, hx₂.2]⟩ hx₂ e
    nlinarith [this]
  have heq : ∀ t, 1 / (2 * (1 - σ)) / (2 * x₂) * t +
      (1 - σ / (1 - σ)) / 2 / (2 * x₂) = ξ t / (2 * x₂) := fun t => by
    simp only [ξ]
    field_simp
    ring
  refine ⟨W, 1 / (2 * (1 - σ)) / (2 * x₂), (1 - σ / (1 - σ)) / 2 / (2 * x₂), hW, ?_, ?_,
    div_pos (one_div_pos.2 (by linarith)) (by linarith), ?_, ?_, fun t ht => ?_⟩
  · rw [hW1 0 (by norm_num), show (0 : ℝ) + 2 * 0 * (x₂ - 0) = 0 by ring, hA1 0 (by norm_num)]
    norm_num [hγR]
  · rw [hW2 1 (by norm_num)]
    norm_num [hγ₂R]
  · rw [heq]
    exact div_nonneg (by linarith [hξ (show σ < p by linarith)]) (by linarith)
  · rw [heq, div_le_one (by linarith)]
    linarith
  · have h1 : ξ t ≤ ξ q := hξ.monotone ht.2
    rw [heq, hW1 _ (by rw [div_le_iff₀ (by linarith)]; linarith), ← hAc t (by linarith [ht.1])]
    congr 1
    field_simp
    ring

/-- A homeomorphism of the plane carries the segment from `-1` to `1` affinely onto a given inner
subarc of an arc. -/
theorem exists_homeomorph_subarc {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (hi : InjOn c (Icc 0 1)) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    ∃ h : ℂ ≃ₜ ℂ, ∀ x ∈ Icc (-1 : ℝ) 1, h x = c (((1 - x) * p + (1 + x) * q) / 2) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.subset_closedBall 0
  have hcM : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ < max M 0 + 1 := fun t ht => by
    linarith [mem_closedBall_zero_iff.1 (hM (mem_image_of_mem c ht)), le_max_left M 0]
  obtain ⟨W, α, β, hW, hW0, hW1, hα, hp0, hq1, hWc⟩ :=
    exists_reaching ⟨hc, hi⟩ hp hpq hq (max M 0 + 1)
  obtain ⟨h, hh⟩ := exists_homeomorph_of_reaching hW (by linarith [le_max_right M 0]) hW0 hW1
    hp0 (by nlinarith : α * p + β < α * q + β) hq1 fun y hy => by
      have hy' : (y - β) / α ∈ Icc p q :=
        ⟨by rw [le_div_iff₀ hα]; linarith [hy.1], by rw [div_le_iff₀ hα]; linarith [hy.2]⟩
      rw [show y = α * ((y - β) / α) + β by field_simp; ring, hWc _ hy']
      exact hcM _ ⟨hp.le.trans hy'.1, hy'.2.trans hq.le⟩
  refine ⟨h, fun x hx => ?_⟩
  rw [hh x hx, ← hWc (((1 - x) * p + (1 + x) * q) / 2)
    ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩]
  congr 1
  ring

/-- An inner subarc of an arc has a disc around it that misses a given closed set off it and meets
the arc only along its diameter, on the subarc. -/
theorem exists_disc_subarc {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1))
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) {K : Set ℂ} (hK : IsClosed K)
    (hdK : Disjoint K (c '' Icc p q)) :
    ∃ e : ℂ → ℂ, ContinuousOn e (closedBall 0 1) ∧ InjOn e (closedBall 0 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, e x = c (((1 - x) * p + (1 + x) * q) / 2)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, e z ∉ K ∧ (e z ∈ c '' Icc 0 1 → z.im = 0) := by
  obtain ⟨h, hh⟩ := exists_homeomorph_subarc hc hi hp hpq hq
  let φ : ℝ → ℝ := fun x => ((1 - x) * p + (1 + x) * q) / 2
  let L : Set ℂ := h ⁻¹' (K ∪ c '' (Icc 0 p ∪ Icc q 1))
  have hI : Icc (0 : ℝ) p ∪ Icc q 1 ⊆ Icc 0 1 :=
    union_subset (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_left (by linarith))
  have hL : IsClosed L := (hK.union ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
    (hc.mono hI)).isClosed).preimage h.continuous
  have hφ : ∀ x ∈ Icc (-1 : ℝ) 1, φ x ∈ Icc p q := fun x hx => by
    constructor <;> simp only [φ] <;> nlinarith [hx.1, hx.2]
  have hLne : L.Nonempty := ⟨h.symm (c p), Or.inr ⟨p, Or.inl ⟨hp.le, le_rfl⟩,
    (h.apply_symm_apply _).symm⟩⟩
  have hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, (x : ℂ) ∉ L := fun x hx => by
    have hx' := Ioo_subset_Icc_self hx
    rintro (hm | ⟨t, ht, htx⟩)
    · exact disjoint_left.1 hdK hm ⟨φ x, hφ x hx', (hh x hx').symm⟩
    · rw [hh x hx'] at htx
      have := hi (hI ht) ⟨hp.le.trans (hφ x hx').1, (hφ x hx').2.trans hq.le⟩ htx
      simp only [φ] at this
      rcases ht with ht | ht
      · nlinarith [ht.2, this, hx.1]
      · nlinarith [ht.1, this, hx.2]
  have hend : ∀ x : ℝ, x = -1 ∨ x = 1 → infDist (x : ℂ) L = 0 := fun x hx => by
    refine infDist_zero_of_mem (Or.inr ⟨φ x, ?_, (hh x ?_).symm⟩)
    · rcases hx with rfl | rfl
      · exact Or.inl ⟨by simp [φ]; linarith, by simp only [φ]; linarith⟩
      · exact Or.inr ⟨by simp only [φ]; linarith, by simp [φ]; linarith⟩
    · rcases hx with rfl | rfl <;> norm_num
  let d : ℝ → ℝ := fun x => infDist (x : ℂ) L / 2
  have hd : Continuous d := ((continuous_infDist_pt L).comp Complex.continuous_ofReal).div_const 2
  have hdp : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < d x := fun x hx =>
    half_pos ((hL.notMem_iff_infDist_pos hLne).1 (hpos x hx))
  let f : ℂ → ℂ := fun z => (z.re : ℂ) + ((z.im * d z.re : ℝ) : ℂ) * Complex.I
  have hfre : ∀ z, (f z).re = z.re := fun z => by simp [f]
  have hfim : ∀ z, (f z).im = z.im * d z.re := fun z => by simp [f]
  have hre : ∀ z ∈ closedBall (0 : ℂ) 1, z.re ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
  have hside : ∀ z ∈ closedBall (0 : ℂ) 1, z.re ∈ Ioo (-1 : ℝ) 1 ∨ z.im = 0 := fun z hz => by
    by_contra! hcon
    have h1 := mem_closedBall_zero_iff.1 hz
    have h2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg z) |>.2 h1
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    have h3 : z.re ^ 2 = 1 := by
      rcases lt_trichotomy z.re (-1) with h | h | h
      · linarith [(hre z hz).1]
      · rw [h]; norm_num
      · rcases lt_trichotomy z.re 1 with h' | h' | h'
        · exact absurd ⟨h, h'⟩ hcon.1
        · rw [h']; norm_num
        · linarith [(hre z hz).2]
    exact hcon.2 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg z.im)))
  have hfinj : InjOn f (closedBall 0 1) := fun a ha b hb e => by
    have h1 : a.re = b.re := by rw [← hfre a, e, hfre]
    have h2 : a.im * d a.re = b.im * d b.re := by rw [← hfim a, e, hfim]
    refine Complex.ext h1 ?_
    rw [← h1] at h2
    rcases hside a ha with h | h
    · exact mul_right_cancel₀ (hdp _ h).ne' h2
    rcases hside b hb with h' | h'
    · exact mul_right_cancel₀ (hdp _ (h1 ▸ h')).ne' h2
    · rw [h, h']
  refine ⟨h ∘ f, h.continuous.comp_continuousOn (by fun_prop), h.injective.comp_injOn hfinj,
    fun x hx => ?_, fun z hz => ?_⟩
  · simp [f, hh x hx]
  have hnot : f z ∈ L → z.re = -1 ∨ z.re = 1 := fun hm => by
    by_contra! hcon
    have hx : z.re ∈ Ioo (-1 : ℝ) 1 :=
      ⟨(hre z hz).1.lt_of_ne (Ne.symm hcon.1), (hre z hz).2.lt_of_ne hcon.2⟩
    have h1 : infDist (z.re : ℂ) L ≤ dist (z.re : ℂ) (f z) := infDist_le_dist_of_mem hm
    have h2 : dist (z.re : ℂ) (f z) ≤ d z.re := by
      rw [dist_eq_norm]
      simp only [f, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hdp _ hx)]
      exact mul_le_of_le_one_left (hdp _ hx).le
        ((Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
    linarith [hdp _ hx, show infDist (z.re : ℂ) L = 2 * d z.re by simp [d]; ring]
  refine ⟨fun hm => ?_, fun ⟨t, ht, htz⟩ => ?_⟩
  · have hzr := hnot (Or.inl hm)
    have h0 : f z = (z.re : ℂ) := by simp [f, d, hend _ hzr]
    exact disjoint_left.1 hdK hm ⟨φ z.re, hφ _ (hre z hz), by rw [comp_apply, h0, hh _ (hre z hz)]⟩
  · rcases hside z hz with hin | h0
    · by_cases htpq : t ∈ Icc p q
      · set x := (2 * t - p - q) / (q - p)
        have hqp : q - p ≠ 0 := by linarith
        have hx : x ∈ Icc (-1 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · rw [le_div_iff₀ (by linarith)]; linarith [htpq.1]
          · rw [div_le_one (by linarith)]; linarith [htpq.2]
        have hxt : φ x = t := by
          simp only [φ, x]
          field_simp
          ring
        have hfz : f z = (x : ℂ) := h.injective (by
          rw [hh x hx]
          exact htz.symm.trans (congrArg c hxt.symm))
        have := congrArg Complex.im hfz
        rw [hfim, Complex.ofReal_im] at this
        exact (mul_eq_zero.1 this).resolve_right (hdp _ hin).ne'
      · exfalso
        have hm : f z ∈ L := Or.inr ⟨t, ?_, htz⟩
        · rcases hnot hm with h' | h' <;> linarith [hin.1, hin.2]
        · rcases lt_or_ge t p with h1 | h1
          · exact Or.inl ⟨ht.1, h1.le⟩
          · exact Or.inr ⟨le_of_not_ge fun h2 => htpq ⟨h1, h2⟩, ht.2⟩
    · exact h0

/-- An arc which starts at the end of another one and does not meet it again leads on, without
meeting it, to points as far out as wished. -/
theorem exists_arc_out {c A : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1))
    (hA : ContinuousOn A (Icc 0 1)) (hAi : InjOn A (Icc 0 1)) (h0 : A 0 = c 1)
    (hoff : ∀ t ∈ Ioc (0 : ℝ) 1, A t ∉ c '' Icc 0 1) (R : ℝ) :
    ∃ w : ℝ → ℂ, ContinuousOn w (Icc 0 1) ∧ InjOn w (Icc 0 1) ∧ w 0 = c 1 ∧ R ≤ ‖w 1‖ ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, w t ∉ c '' Icc 0 1 := by
  set K := c '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  set F : ℂ := ((max (max R M) ‖A 1‖ + 1 : ℝ) : ℂ)
  have hF : ‖F‖ = max (max R M) ‖A 1‖ + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg
      (by linarith [le_max_right (max R M) ‖A 1‖, norm_nonneg (A 1)])]
  have hFK : F ∉ K := fun h => by
    linarith [mem_closedBall_zero_iff.1 (hM h), le_max_left (max R M) ‖A 1‖, le_max_right R M]
  have hne : A 1 ≠ F := fun h => by
    have := congrArg norm h
    linarith [le_max_right (max R M) ‖A 1‖]
  obtain ⟨v, hv, hv0, hv1, hvK⟩ := exists_arc_joining hK.isClosed.isOpen_compl
    (isPreconnected_compl_image_Icc hc hi) (hoff 1 (right_mem_Ioc.2 one_pos)) hFK hne
  obtain ⟨w, hw, hw0, hw1, hwi⟩ := exists_join ⟨hA, hAi⟩ hv hv0.symm
    fun h => hvK h (h0 ▸ mem_image_of_mem c (right_mem_Icc.2 zero_le_one))
  refine ⟨w, hw.1, hw.2, hw0.trans h0, ?_, fun t ht htK => ?_⟩
  · rw [hw1, hv1, hF]
    linarith [le_max_left (max R M) ‖A 1‖, le_max_left R M]
  · rcases hwi (mem_image_of_mem w (Ioc_subset_Icc_self ht)) with ⟨s, hs, hst⟩ | h
    · rcases hs.1.eq_or_lt with rfl | hs0
      · exact ht.1.ne' (hw.2 (Ioc_subset_Icc_self ht) (left_mem_Icc.2 zero_le_one)
          (hst.symm.trans hw0.symm))
      · exact hoff s ⟨hs0, hs.2⟩ (hst ▸ htK)
    · exact hvK h htK

/-- Two arcs of which the second starts where the first ends give an arc inside their union with
the same far ends, if the first does not start on the second. -/
theorem exists_arc_join {u v : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) (hu' : InjOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hv' : InjOn v (Icc 0 1)) (huv : u 1 = v 0)
    (h0 : u 0 ∉ v '' Icc 0 1) :
    ∃ w : ℝ → ℂ, ContinuousOn w (Icc 0 1) ∧ InjOn w (Icc 0 1) ∧ w 0 = u 0 ∧ w 1 = v 1 ∧
      w '' Icc 0 1 ⊆ u '' Icc 0 1 ∪ v '' Icc 0 1 :=
  let ⟨w, hw, h⟩ := exists_join ⟨hu, hu'⟩ ⟨hv, hv'⟩ huv h0
  ⟨w, hw.1, hw.2, h⟩

end Canon
