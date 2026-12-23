import Canon.Other.Proofs.Lemmas.Topology.Plane.CircleHomeomorphism
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscImage
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanAnnulus

/-!
# Straightening an embedded band of the plane

An embedded closed ring of the plane extends, possibly after exchanging its two edges, to an
embedded closed disc. A homeomorphism of the plane which is the identity outside that disc carries
all but an outer part of it onto a round disc, by a real-affine map of the coordinates. So the
band becomes round without moving anything outside it.

## Main results

* `Canon.image_ball_eq_of_image_sphere`: two embedded discs with the same edge have the same
  interior.
* `Canon.exists_homeomorph_of_eqOn_sphere`: two embedded discs that agree on the edge differ by a
  homeomorphism of the plane supported in them.
* `Canon.exists_disc_of_ring`: a ring bounds a disc on one of its sides.
* `Canon.exists_homeomorph_straighten_disc`: the straightening.
-/

noncomputable section

open Complex Set Metric Function Bornology
open scoped Topology

namespace Canon

/-- Two embedded closed discs with the same edge have the same interior. -/
theorem image_ball_eq_of_image_sphere {F G : ℂ → ℂ} {R : ℝ}
    (hF : ContinuousOn F (closedBall 0 R)) (hFi : InjOn F (closedBall 0 R))
    (hG : ContinuousOn G (closedBall 0 R)) (hGi : InjOn G (closedBall 0 R))
    (hs : F '' sphere 0 R = G '' sphere 0 R) : F '' ball 0 R = G '' ball 0 R := by
  suffices key : ∀ {F G : ℂ → ℂ}, ContinuousOn F (closedBall 0 R) → InjOn F (closedBall 0 R) →
      ContinuousOn G (closedBall 0 R) → InjOn G (closedBall 0 R) →
      F '' sphere 0 R = G '' sphere 0 R → F '' ball 0 R ⊆ G '' ball 0 R from
    (key hF hFi hG hGi hs).antisymm (key hG hGi hF hFi hs.symm)
  intro F G hF hFi hG hGi hs
  rintro _ ⟨x, hx, rfl⟩
  set C := G '' sphere 0 R
  have hdisj : ∀ y ∈ ball (0 : ℂ) R, F y ∉ C := fun y hy h ↦ by
    obtain ⟨z, hz, hzy⟩ := hs.symm.subset h
    rw [hFi (sphere_subset_closedBall hz) (ball_subset_closedBall hy) hzy] at hz
    exact (mem_ball_zero_iff.1 hy).ne (mem_sphere_zero_iff_norm.1 hz)
  by_contra hxG
  have hxK : F x ∉ G '' closedBall 0 R := by
    rw [← ball_union_sphere, image_union]
    exact not_or.2 ⟨hxG, hdisj x hx⟩
  have hK := (isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hG
  have hL := (isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hF
  obtain ⟨M, hM⟩ := (hK.union hL).isBounded.subset_closedBall 0
  obtain ⟨b, hb⟩ : ∃ b : ℂ, M < ‖b‖ :=
    ⟨((|M| + 1 : ℝ) : ℂ), by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [le_abs_self M]⟩
  have hbK : b ∉ G '' closedBall 0 R ∪ F '' closedBall 0 R := fun h ↦
    (mem_closedBall_zero_iff.1 (hM h)).not_gt hb
  obtain ⟨θ, hθ, he⟩ := hasLogOn_of_convex (f := fun y ↦ (G y - F x) / (G y - b))
    (convex_closedBall (0 : ℂ) R)
    ((hG.sub continuousOn_const).div (hG.sub continuousOn_const) fun y hy ↦
      sub_ne_zero.2 fun h ↦ hbK (Or.inl ⟨y, hy, h⟩))
    fun y hy ↦ div_ne_zero (sub_ne_zero.2 fun h ↦ hxK ⟨y, hy, h⟩)
      (sub_ne_zero.2 fun h ↦ hbK (Or.inl ⟨y, hy, h⟩))
  have hlog : HasLogOn (fun z ↦ (z - F x) / (z - b)) C :=
    HasLogOn.mono ⟨θ ∘ invFunOn G (closedBall 0 R),
      hθ.comp (continuousOn_invFunOn (isCompact_closedBall _ _) hG hGi)
        (fun z hz ↦ invFunOn_mem hz), fun z hz ↦ by
        rw [comp_apply, he _ (invFunOn_mem hz)]
        simp only [invFunOn_eq hz]⟩ (image_mono sphere_subset_closedBall)
  have hbC : b ∈ Cᶜ := fun h ↦ hbK (Or.inl (image_mono sphere_subset_closedBall h))
  have heq := connectedComponentIn_eq_of_hasLogOn
    ((isCompact_sphere (0 : ℂ) R).image_of_continuousOn (hG.mono sphere_subset_closedBall))
    (hdisj x hx) hbC hlog
  have hsub : connectedComponentIn Cᶜ (F x) ⊆ F '' ball 0 R :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_image_of_continuousOn_injOn isOpen_ball (hF.mono ball_subset_closedBall)
        (hFi.mono ball_subset_closedBall))
      hL.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun y hy ↦ (em (y ∈ F '' closedBall 0 R)).imp (fun h ↦ by
        rw [← ball_union_sphere, image_union, hs] at h
        exact h.resolve_right (connectedComponentIn_subset _ _ hy)) id)
      ⟨F x, mem_connectedComponentIn (hdisj x hx), mem_image_of_mem F hx⟩
  exact hbK (Or.inr (image_mono ball_subset_closedBall
    (hsub (heq ▸ mem_connectedComponentIn hbC))))

open Classical in
/-- The map that carries the points of the first disc to those of the second and fixes all
others. -/
def discTransfer (G F : ℂ → ℂ) (R : ℝ) (x : ℂ) : ℂ :=
  if x ∈ G '' closedBall 0 R then F (invFunOn G (closedBall 0 R) x) else x

theorem discTransfer_apply {G F : ℂ → ℂ} {R : ℝ} (hGi : InjOn G (closedBall 0 R)) {z : ℂ}
    (hz : z ∈ closedBall 0 R) : discTransfer G F R (G z) = F z := by
  rw [discTransfer, if_pos (mem_image_of_mem G hz), hGi.leftInvOn_invFunOn hz]

theorem discTransfer_of_notMem_ball {G F : ℂ → ℂ} {R : ℝ} (hGi : InjOn G (closedBall 0 R))
    (hFG : EqOn F G (sphere 0 R)) {x : ℂ} (hx : x ∉ G '' ball 0 R) : discTransfer G F R x = x := by
  by_cases h : x ∈ G '' closedBall 0 R
  · rw [← ball_union_sphere, image_union] at h
    obtain ⟨z, hz, rfl⟩ := h.resolve_left hx
    rw [discTransfer_apply hGi (sphere_subset_closedBall hz), hFG hz]
  · exact if_neg h

theorem continuous_discTransfer {G F : ℂ → ℂ} {R : ℝ} (hG : ContinuousOn G (closedBall 0 R))
    (hGi : InjOn G (closedBall 0 R)) (hF : ContinuousOn F (closedBall 0 R))
    (hFG : EqOn F G (sphere 0 R)) : Continuous (discTransfer G F R) := by
  have hK : IsClosed (G '' closedBall 0 R) :=
    ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hG).isClosed
  have hO : IsOpen (G '' ball 0 R) := isOpen_image_of_continuousOn_injOn isOpen_ball
    (hG.mono ball_subset_closedBall) (hGi.mono ball_subset_closedBall)
  rw [← continuousOn_univ, show (univ : Set ℂ) = G '' closedBall 0 R ∪ (G '' ball 0 R)ᶜ from
    (eq_univ_of_forall fun x ↦ (em (x ∈ G '' ball 0 R)).imp
      (fun h ↦ image_mono ball_subset_closedBall h) id).symm]
  exact ((hF.comp (continuousOn_invFunOn (isCompact_closedBall _ _) hG hGi)
      fun x hx ↦ invFunOn_mem hx).congr fun x hx ↦ if_pos hx).union_of_isClosed
    (continuousOn_id.congr fun x hx ↦ discTransfer_of_notMem_ball hGi hFG hx) hK hO.isClosed_compl

/-- Two embedded closed discs that agree on the edge differ by a homeomorphism of the plane which
is the identity outside them. -/
theorem exists_homeomorph_of_eqOn_sphere {F G : ℂ → ℂ} {R : ℝ}
    (hF : ContinuousOn F (closedBall 0 R)) (hFi : InjOn F (closedBall 0 R))
    (hG : ContinuousOn G (closedBall 0 R)) (hGi : InjOn G (closedBall 0 R))
    (hFG : EqOn F G (sphere 0 R)) :
    ∃ P : ℂ ≃ₜ ℂ, (∀ z ∈ closedBall 0 R, P (G z) = F z) ∧ ∀ x, x ∉ G '' ball 0 R → P x = x := by
  have hball : F '' ball 0 R = G '' ball 0 R :=
    image_ball_eq_of_image_sphere hF hFi hG hGi (image_congr hFG)
  have key : ∀ {F G : ℂ → ℂ}, InjOn G (closedBall 0 R) → InjOn F (closedBall 0 R) →
      EqOn F G (sphere 0 R) → F '' ball 0 R = G '' ball 0 R →
      LeftInverse (discTransfer F G R) (discTransfer G F R) := fun {F G} hGi hFi hFG hb x ↦ by
    by_cases hx : x ∈ G '' ball 0 R
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [discTransfer_apply hGi (ball_subset_closedBall hz),
        discTransfer_apply hFi (ball_subset_closedBall hz)]
    · rw [discTransfer_of_notMem_ball hGi hFG hx,
        discTransfer_of_notMem_ball hFi hFG.symm (hb ▸ hx)]
  exact ⟨{
      toFun := discTransfer G F R
      invFun := discTransfer F G R
      left_inv := key hGi hFi hFG hball
      right_inv := key hFi hGi hFG.symm hball.symm
      continuous_toFun := continuous_discTransfer hG hGi hF hFG
      continuous_invFun := continuous_discTransfer hF hFi hG hFG.symm },
    fun z hz ↦ discTransfer_apply hGi hz, fun x hx ↦ discTransfer_of_notMem_ball hGi hFG hx⟩

/-- The closed ring between the circles of radius one and two. -/
def closedRing : Set ℂ := closedBall 0 2 ∩ {z | 1 ≤ ‖z‖}

/-- The exchange of the two edges of the ring. -/
def ringFlip (z : ℂ) : ℂ := (2 / ‖z‖ ^ 2 : ℝ) • z

theorem norm_ringFlip {z : ℂ} (hz : z ≠ 0) : ‖ringFlip z‖ = 2 / ‖z‖ := by
  have := norm_pos_iff.2 hz
  rw [ringFlip, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem ringFlip_ringFlip {z : ℂ} (hz : z ≠ 0) : ringFlip (ringFlip z) = z := by
  have := norm_pos_iff.2 hz
  rw [ringFlip, norm_ringFlip hz, ringFlip, smul_smul]
  convert one_smul ℝ z using 2
  field_simp

theorem ne_zero_of_mem_closedRing {z : ℂ} (hz : z ∈ closedRing) : z ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le one_pos hz.2)

theorem mapsTo_ringFlip : MapsTo ringFlip closedRing closedRing := fun z hz ↦ by
  have hz0 := ne_zero_of_mem_closedRing hz
  have := norm_pos_iff.2 hz0
  refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩ <;> simp only [mem_ofPred_eq, norm_ringFlip hz0]
  · exact div_le_self zero_le_two hz.2
  · exact (one_le_div this).2 (mem_closedBall_zero_iff.1 hz.1)

theorem isPreconnected_outerRing : IsPreconnected (closedBall (0 : ℂ) 2 ∩ {z | 1 < ‖z‖}) := by
  have : closedBall (0 : ℂ) 2 ∩ {z | 1 < ‖z‖} =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp (p.2 * I)) '' Ioc 1 2 ×ˢ univ := by
    ext z
    constructor
    · rintro ⟨h2, h1⟩
      exact ⟨(‖z‖, arg z), ⟨⟨h1, mem_closedBall_zero_iff.1 h2⟩, trivial⟩,
        norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, x⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq, norm_mul,
        norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ r)]
      exact ⟨h2, h1⟩
  rw [this]
  exact (isPreconnected_Ioc.prod isPreconnected_univ).image _
    (by fun_prop : Continuous _).continuousOn

/-- An embedded closed ring bounds an embedded disc on one of its two sides. -/
theorem exists_disc_of_ring {β : ℂ → ℂ} (hβ : ContinuousOn β closedRing)
    (hi : InjOn β closedRing) :
    ∃ G : ℂ → ℂ, ContinuousOn G (closedBall 0 2) ∧ InjOn G (closedBall 0 2) ∧
      (EqOn G β closedRing ∨ EqOn G (β ∘ ringFlip) closedRing) := by
  classical
  have hflipc : ContinuousOn ringFlip closedRing := fun z hz ↦ by
    have := norm_pos_iff.2 (ne_zero_of_mem_closedRing hz)
    unfold ringFlip
    exact ((continuousAt_const.div (continuous_norm.continuousAt.pow 2)
      (pow_ne_zero 2 this.ne')).smul continuousAt_id).continuousWithinAt
  have hβ' : ContinuousOn (β ∘ ringFlip) closedRing := hβ.comp hflipc mapsTo_ringFlip
  have hi' : InjOn (β ∘ ringFlip) closedRing := fun z hz w hw h ↦ by
    rw [← ringFlip_ringFlip (ne_zero_of_mem_closedRing hz),
      ← ringFlip_ringFlip (ne_zero_of_mem_closedRing hw),
      hi (mapsTo_ringFlip hz) (mapsTo_ringFlip hw) h]
  have hsub : sphere (0 : ℂ) 1 ⊆ closedRing := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_closedBall_zero_iff.2 (by linarith), hz.ge⟩
  have hout : closedBall (0 : ℂ) 2 ∩ {z | 1 < ‖z‖} ⊆ closedRing := fun z hz ↦
    ⟨hz.1, show 1 ≤ ‖z‖ from (show 1 < ‖z‖ from hz.2).le⟩
  -- a map of the ring either leaves the disc of its inner edge or stays in it
  have side : ∀ {β : ℂ → ℂ}, ContinuousOn β closedRing → InjOn β closedRing →
      ∃ Ω : Set ℂ, IsOpen Ω ∧ IsBounded Ω ∧ IsPreconnected Ωᶜ ∧ frontier Ω = β '' sphere 0 1 ∧
        (β '' (closedBall 0 2 ∩ {z | 1 < ‖z‖}) ⊆ Ω ∨
          ∃ G : ℂ → ℂ, ContinuousOn G (closedBall 0 2) ∧ InjOn G (closedBall 0 2) ∧
            EqOn G β closedRing) := by
    intro β hβ hi
    have hfr : frontier (closedBall (0 : ℂ) 1) = sphere 0 1 := frontier_closedBall _ one_ne_zero
    obtain ⟨G₀, hG₀c, hG₀i, hG₀β, hΩo, -, hΩb, hΩc, hΩf⟩ := exists_extension_of_frontier
      (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall _ _)
      ⟨0, by simp [interior_closedBall (0 : ℂ) one_ne_zero]⟩ (b := β)
      (hfr ▸ hβ.mono hsub) (hfr ▸ hi.mono hsub)
    rw [hfr] at hΩf hG₀β
    rw [interior_closedBall (0 : ℂ) one_ne_zero] at hΩo hΩb hΩc hΩf
    refine ⟨_, hΩo, hΩb, hΩc, hΩf, ?_⟩
    by_contra! h
    obtain ⟨hne, hG⟩ := h
    have hedge : ∀ z ∈ closedBall (0 : ℂ) 2 ∩ {z | 1 < ‖z‖},
        β z ∈ G₀ '' ball 0 1 ∨ β z ∈ (closure (G₀ '' ball 0 1))ᶜ := fun z hz ↦ by
      by_contra h'
      simp only [mem_compl_iff, not_or, not_not] at h'
      obtain ⟨w, hw, hwz⟩ := hΩf.subset (show β z ∈ frontier (G₀ '' ball 0 1) by
        rw [hΩo.frontier_eq]; exact ⟨h'.2, h'.1⟩)
      have h1 : 1 < ‖z‖ := hz.2
      rw [← hi (hsub hw) (hout hz) hwz, mem_sphere_zero_iff_norm.1 hw] at h1
      exact lt_irrefl _ h1
    have hdisj : Disjoint (β '' (closedBall 0 2 ∩ {z | 1 < ‖z‖})) (G₀ '' ball 0 1) := by
      obtain ⟨x, ⟨z, hz, rfl⟩, hx⟩ := not_subset.1 hne
      have hsub' := (isPreconnected_outerRing.image _ (hβ.mono hout)).subset_right_of_subset_union
        hΩo isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (by rintro _ ⟨w, hw, rfl⟩; exact hedge w hw)
        ⟨β z, mem_image_of_mem β hz, (hedge z hz).resolve_left hx⟩
      exact (disjoint_compl_left.mono_right subset_closure).mono_left hsub'
    set G : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 1 then G₀ z else β z
    have hGβ : EqOn G β closedRing := fun z hz ↦ by
      by_cases hz1 : ‖z‖ ≤ 1
      · exact (if_pos hz1).trans (hG₀β (mem_sphere_zero_iff_norm.2 (le_antisymm hz1 hz.2)))
      · exact if_neg hz1
    have hG₀' : EqOn G G₀ (closedBall 0 1) := fun z hz ↦ if_pos (mem_closedBall_zero_iff.1 hz)
    have hsplit : closedBall (0 : ℂ) 2 = closedBall 0 1 ∪ closedRing := by
      refine Subset.antisymm (fun z hz ↦ (le_total ‖z‖ 1).imp mem_closedBall_zero_iff.2
        fun h ↦ ⟨hz, h⟩) (union_subset (closedBall_subset_closedBall one_le_two) inter_subset_left)
    refine hG G ?_ ?_ hGβ
    · rw [hsplit]
      exact (hG₀c.congr hG₀').union_of_isClosed (hβ.congr hGβ) isClosed_closedBall
        (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    · intro z hz w hw hzw
      have hne' : ∀ {p q : ℂ}, q ∈ closedBall (0 : ℂ) 2 → ‖p‖ ≤ 1 → 1 < ‖q‖ → G p ≠ G q := by
        intro p q hq hp hq1 h
        simp only [G, if_pos hp, if_neg (not_le.2 hq1)] at h
        rcases hp.lt_or_eq with hp | hp
        · exact disjoint_left.1 hdisj (mem_image_of_mem β ⟨hq, hq1⟩)
            (h ▸ mem_image_of_mem G₀ (mem_ball_zero_iff.2 hp))
        · rw [hG₀β (mem_sphere_zero_iff_norm.2 hp)] at h
          rw [hi (hsub (mem_sphere_zero_iff_norm.2 hp)) (hout ⟨hq, hq1⟩) h] at hp
          exact hq1.ne' hp
      rcases le_or_gt ‖z‖ 1 with hz1 | hz1 <;> rcases le_or_gt ‖w‖ 1 with hw1 | hw1
      · rw [hG₀' (mem_closedBall_zero_iff.2 hz1), hG₀' (mem_closedBall_zero_iff.2 hw1)] at hzw
        exact hG₀i (mem_closedBall_zero_iff.2 hz1) (mem_closedBall_zero_iff.2 hw1) hzw
      · exact absurd hzw (hne' hw hz1 hw1)
      · exact absurd hzw.symm (hne' hz hw1 hz1)
      · rw [hGβ (hout ⟨hz, hz1⟩), hGβ (hout ⟨hw, hw1⟩)] at hzw
        exact hi (hout ⟨hz, hz1⟩) (hout ⟨hw, hw1⟩) hzw
  obtain ⟨Ω, -, hΩb, hΩc, hΩf, h | ⟨G, hG⟩⟩ := side hβ hi
  swap
  · exact ⟨G, hG.1, hG.2.1, Or.inl hG.2.2⟩
  obtain ⟨Ω', hΩo', hΩb', -, hΩf', h' | ⟨G, hG⟩⟩ := side hβ' hi'
  swap
  · exact ⟨G, hG.1, hG.2.1, Or.inr hG.2.2⟩
  exfalso
  have hsub' : closure Ω' ⊆ Ω := by
    refine closure_subset_of_frontier_subset hΩb hΩc hΩo' hΩb' ?_
    rw [hΩf']
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    refine h (mem_image_of_mem β ⟨(mapsTo_ringFlip (hsub (mem_sphere_zero_iff_norm.2 hz))).1, ?_⟩)
    rw [mem_ofPred_eq, norm_ringFlip (fun e ↦ by simp [e] at hz), hz]
    norm_num
  have h1 : β 1 ∈ Ω' := by
    refine h' ⟨ringFlip 1, ⟨(mapsTo_ringFlip (hsub (by simp))).1, ?_⟩, ?_⟩
    · simp [norm_ringFlip one_ne_zero]
    · rw [comp_apply, ringFlip_ringFlip one_ne_zero]
  have h1' : β 1 ∈ frontier Ω := hΩf ▸ mem_image_of_mem β (by simp)
  have hΩ1 : β 1 ∈ Ω := hsub' (subset_closure h1)
  obtain ⟨Ω₀, hΩ₀⟩ : ∃ O : Set ℂ, IsOpen O ∧ β 1 ∈ O ∧ O ⊆ Ω :=
    ⟨Ω', hΩo', h1, subset_closure.trans hsub'⟩
  exact h1'.2 (mem_interior.2 ⟨Ω₀, hΩ₀.2.2, hΩ₀.1, hΩ₀.2.1⟩)

/-- **Straightening**: a homeomorphism of the plane that is the identity outside an embedded closed
disc is, in the coordinates of the disc, real affine but for an outer part, and fixes the centre
of the disc. -/
theorem exists_homeomorph_straighten_disc {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 2))
    (hGi : InjOn G (closedBall 0 2)) :
    ∃ (P : ℂ ≃ₜ ℂ) (L : ℂ ≃L[ℝ] ℂ),
      (∀ x, x ∉ G '' ball 0 2 → P x = x) ∧
      ∀ z ∈ closedBall (0 : ℂ) (3 / 2), P (G z) = G 0 + L z := by
  classical
  set c := G 0
  have hΩo : IsOpen (G '' ball 0 2) := isOpen_image_of_continuousOn_injOn isOpen_ball
    (hG.mono ball_subset_closedBall) (hGi.mono ball_subset_closedBall)
  obtain ⟨ρ, hρ, hρsub⟩ := nhds_basis_closedBall.mem_iff.1
    (hΩo.mem_nhds (mem_image_of_mem G (mem_ball_self two_pos)))
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have h2 : ∀ u : Circle, (2 * u : ℂ) ∈ sphere (0 : ℂ) 2 := fun u ↦ by simp [Circle.norm_coe]
  set γ : Circle → ℂ := fun u ↦ (G (2 * u) - c) / ρ
  have hγc : Continuous γ := ((hG.comp_continuous (by fun_prop) fun u ↦
    sphere_subset_closedBall (h2 u)).sub continuous_const).div_const _
  have hγi : Injective γ := fun u v h ↦ by
    simp only [γ, div_left_inj' hρ0, sub_left_inj] at h
    exact Subtype.ext (mul_left_cancel₀ two_ne_zero
      (hGi (sphere_subset_closedBall (h2 u)) (sphere_subset_closedBall (h2 v)) h))
  have hγ1 : ∀ u, 1 < ‖γ u‖ := fun u ↦ by
    by_contra! h
    obtain ⟨z, hz, hze⟩ : G (2 * u) ∈ G '' ball 0 2 := hρsub <| by
      rw [mem_closedBall_iff_norm]
      simpa [γ, norm_real, abs_of_pos hρ, div_le_one hρ] using h
    rw [hGi (ball_subset_closedBall hz) (sphere_subset_closedBall (h2 u)) hze] at hz
    simp [Circle.norm_coe] at hz
  obtain ⟨R, hR⟩ : ∃ R, ∀ u, 1 < ‖γ u‖ ∧ ‖γ u‖ < R := by
    obtain ⟨R, hR⟩ := (isCompact_range hγc).isBounded.subset_closedBall 0
    exact ⟨R + 1, fun u ↦ ⟨hγ1 u, by linarith [mem_closedBall_zero_iff.1 (hR (mem_range_self u))]⟩⟩
  obtain ⟨F, hFc, hFi, hFs, hF1⟩ | ⟨A, hAc, hAi, hA0, hA1, hAn⟩ :=
    exists_jordan_disc_or_annulus hγc hγi hR
  · -- the curve goes round the centre
    exfalso
    have hhalf : MapsTo (fun z : ℂ ↦ z / 2) (closedBall 0 2) (closedBall 0 1) := fun z hz ↦ by
      rw [mem_closedBall_zero_iff] at hz ⊢
      simp
      linarith
    have himage := image_ball_eq_of_image_sphere (F := fun z ↦ c + ρ * F (z / 2)) (G := G) (R := 2)
      (continuousOn_const.add (continuousOn_const.mul (hFc.comp (by fun_prop) hhalf)))
      (fun z hz w hw h ↦ by
        simpa using hFi (hhalf hz) (hhalf hw) (mul_left_cancel₀ hρ0 (add_left_cancel h)))
      hG hGi (by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hu : z / 2 ∈ sphere (0 : ℂ) 1 := by
            rw [mem_sphere_zero_iff_norm] at hz ⊢
            simp [hz]
          obtain ⟨u, hu⟩ := hFs.subset (mem_image_of_mem F hu)
          exact ⟨2 * u, h2 u, by
            show _ = c + ρ * F (z / 2)
            rw [← hu]
            simp [γ, mul_div_cancel₀ _ hρ0]⟩
        · rintro ⟨z, hz, rfl⟩
          have hu : ‖z / 2‖ = 1 := by
            rw [mem_sphere_zero_iff_norm] at hz
            simp [hz]
          obtain ⟨y, hy, hye⟩ := hFs.symm.subset (mem_range_self
            (⟨z / 2, mem_sphere_zero_iff_norm.2 hu⟩ : Circle))
          refine ⟨2 * y, ?_, ?_⟩
          · rw [mem_sphere_zero_iff_norm] at hy ⊢
            simp [hy]
          · simp only [γ] at hye
            show c + ρ * F (2 * y / 2) = G z
            rw [show 2 * y / 2 = y by simp, hye, mul_div_cancel₀ _ hρ0]
            simp [show (2 : ℂ) * (z / 2) = z by ring])
    obtain ⟨z, hz, hze⟩ := himage.symm.subset (mem_image_of_mem G (mem_ball_self two_pos))
    have := (hF1 (z / 2) (hhalf (ball_subset_closedBall hz))).1
    rw [show F (z / 2) = 0 by simpa [c, hρ0] using hze] at this
    simp at this
    linarith
  -- the two edges of the annulus differ by a homeomorphism of the circle
  set a₁ : Circle → ℂ := fun u ↦ A (u, 1)
  have ha₁c : Continuous a₁ := hAc.comp (by fun_prop)
  have ha₁i : Injective a₁ := fun u v h ↦ congrArg Prod.fst (hAi h)
  let φ : Circle ≃ₜ Circle := ((hγc.isClosedEmbedding hγi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hA1.symm)).trans
      (ha₁c.isClosedEmbedding ha₁i).isEmbedding.toHomeomorph.symm
  have hφ : ∀ u, A (φ u, 1) = γ u := fun u ↦ congrArg Subtype.val
    ((ha₁c.isClosedEmbedding ha₁i).isEmbedding.toHomeomorph.apply_symm_apply _)
  obtain ⟨κ, hκ, Φ, hΦc, hΦb, hΦn, hΦ0, hΦ1⟩ := exists_circle_isotopy φ
  have hκn : ∀ z, ‖κ z‖ = ‖z‖ := fun z ↦ hΦ1 z ▸ hΦn 1 z
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℂ ≃L[ℝ] ℂ, ∀ z, L₀ z = κ z := by
    rcases hκ with rfl | rfl
    exacts [⟨ContinuousLinearEquiv.refl ℝ ℂ, fun z ↦ rfl⟩, ⟨conjCLE, fun z ↦ rfl⟩]
  let L : ℂ ≃L[ℝ] ℂ := L₀.trans (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (ρ * (2 / 3)) (by positivity) : ℝˣ))
  have hL : ∀ z, L z = ρ * (2 / 3 * κ z) := fun z ↦ by
    show (ρ * (2 / 3) : ℝ) • L₀ z = _
    rw [hL₀, Complex.real_smul]
    push_cast
    ring
  let s : ℂ → unitInterval := fun z ↦ projIcc 0 1 zero_le_one (2 * (‖z‖ - 3 / 2))
  let ω : ℂ → Circle := fun z ↦ circleDir (Φ (unitInterval.symm (s z)) (circleDir z : ℂ))
  set K : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 3 / 2 then c + L z else c + ρ * A (ω z, s z)
  have hΦu : ∀ t (u : Circle), (Φ t u : ℂ) ≠ 0 := fun t u h ↦ by
    simpa [h, Circle.norm_coe] using hΦn t u
  have hωne : ∀ z, (ω z : ℂ) = Φ (unitInterval.symm (s z)) (circleDir z : ℂ) := fun z ↦ by
    rw [circleDir_coe (hΦu _ _), hΦn, Circle.norm_coe]
    simp
  have hdir : ∀ {z : ℂ}, 0 < ‖z‖ → (‖z‖ : ℂ) * circleDir z = z := fun {z} h ↦ by
    rw [circleDir_coe (norm_pos_iff.1 h), ← mul_assoc,
      mul_inv_cancel₀ (ofReal_ne_zero.2 h.ne'), one_mul]
  set ring : Set ℂ := closedBall 0 2 ∩ {z | 3 / 2 ≤ ‖z‖}
  have hring0 : ∀ {z : ℂ}, z ∈ ring → 0 < ‖z‖ := fun {z} hz ↦
    lt_of_lt_of_le (by norm_num) hz.2
  have hscont : Continuous s := continuous_projIcc.comp (by fun_prop)
  have hωc : ∀ z ∈ ring, ContinuousAt ω z := fun z hz ↦ by
    have h1 : ContinuousAt (fun z ↦ (unitInterval.symm (s z), (circleDir z : ℂ))) z :=
      (unitInterval.continuous_symm.comp hscont).continuousAt.prodMk
        (continuous_subtype_val.continuousAt.comp
          (continuousAt_circleDir (norm_pos_iff.1 (hring0 hz))))
    have h2 : ContinuousAt (fun z ↦ Φ (unitInterval.symm (s z)) (circleDir z : ℂ)) z :=
      hΦc.continuousAt.comp (x := z) h1
    exact (continuousAt_circleDir (hΦu _ _)).comp (x := z) h2
  have hsval : ∀ {z : ℂ}, z ∈ ring → (s z : ℝ) = 2 * (‖z‖ - 3 / 2) := fun {z} hz ↦ by
    have h2 := mem_closedBall_zero_iff.1 hz.1
    have h1 : 3 / 2 ≤ ‖z‖ := hz.2
    simp [s, projIcc_of_mem _ (⟨by linarith, by linarith⟩ : 2 * (‖z‖ - 3 / 2) ∈ Icc (0 : ℝ) 1)]
  have hKring : EqOn K (fun z ↦ c + ρ * A (ω z, s z)) ring := fun z hz ↦ by
    simp only [K]
    split_ifs with h
    · have hz32 : ‖z‖ = 3 / 2 := le_antisymm h hz.2
      have hs0 : s z = 0 := Subtype.ext (by rw [hsval hz, hz32]; simp)
      have hw : (ω z : ℂ) = κ (circleDir z) := by
        rw [hωne, hs0, unitInterval.symm_zero, hΦ1]
      rw [hs0, hA0, hw, hL]
      congr 2
      conv_lhs => rw [← hdir (hring0 hz), hz32, ← hL₀, ← Complex.real_smul, map_smul, hL₀,
        Complex.real_smul]
      push_cast
      ring
    · rfl
  have hKin : EqOn K (fun z ↦ c + L z) (closedBall 0 (3 / 2)) := fun z hz ↦
    if_pos (mem_closedBall_zero_iff.1 hz)
  have hKG : EqOn K G (sphere 0 2) := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    have hzr : z ∈ ring := ⟨mem_closedBall_zero_iff.2 hz.le, show 3 / 2 ≤ ‖z‖ by rw [hz]; norm_num⟩
    have hs1 : s z = 1 := Subtype.ext (by rw [hsval hzr, hz]; norm_num)
    have hw : ω z = φ (circleDir z) := Subtype.ext (by
      rw [hωne, hs1, unitInterval.symm_one]
      simpa using hΦ0 1 (circleDir z) zero_le_one)
    rw [hKring hzr]
    show c + ρ * A (ω z, s z) = G z
    rw [hs1, hw, hφ]
    simp only [γ]
    rw [mul_div_cancel₀ _ hρ0, add_sub_cancel, show (2 : ℂ) * circleDir z = z by
      conv_rhs => rw [← hdir (hring0 hzr), hz]
      norm_num]
  have hKc : ContinuousOn K (closedBall 0 2) := by
    have : closedBall (0 : ℂ) 2 = closedBall 0 (3 / 2) ∪ ring :=
      Subset.antisymm (fun z hz ↦ (le_total ‖z‖ (3 / 2)).imp mem_closedBall_zero_iff.2
        fun h ↦ ⟨hz, h⟩)
        (union_subset (closedBall_subset_closedBall (by norm_num)) inter_subset_left)
    rw [this]
    refine ((continuous_const.add L.continuous).continuousOn.congr hKin).union_of_isClosed
      (ContinuousOn.congr (fun z hz ↦ ?_) hKring) isClosed_closedBall
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    exact (continuousAt_const.add (continuousAt_const.mul (hAc.continuousAt.comp
      ((hωc z hz).prodMk hscont.continuousAt)))).continuousWithinAt
  have hKi : InjOn K (closedBall 0 2) := by
    have hne : ∀ {p q : ℂ}, q ∈ closedBall (0 : ℂ) 2 → ‖p‖ ≤ 3 / 2 → 3 / 2 < ‖q‖ → K p ≠ K q := by
      intro p q hq hp hq1 h
      simp only [K, if_pos hp, if_neg (not_le.2 hq1), hL] at h
      have h' := mul_left_cancel₀ hρ0 (add_left_cancel h)
      have hn : ‖(2 / 3 : ℂ) * κ p‖ ≤ 1 := by simp [hκn]; linarith
      rw [h'] at hn
      have hA : A (ω q, s q) = (⟨A (ω q, s q), mem_sphere_zero_iff_norm.2
          (le_antisymm hn (hAn _).1)⟩ : Circle) := rfl
      have := congrArg (fun x : Circle × unitInterval ↦ (x.2 : ℝ))
        (hAi (hA.trans (hA0 _).symm))
      rw [hsval ⟨hq, hq1.le⟩] at this
      simp at this
      linarith
    intro z hz w hw h
    rcases le_or_gt ‖z‖ (3 / 2) with hz1 | hz1 <;> rcases le_or_gt ‖w‖ (3 / 2) with hw1 | hw1
    · rw [hKin (mem_closedBall_zero_iff.2 hz1), hKin (mem_closedBall_zero_iff.2 hw1)] at h
      exact L.injective (add_left_cancel h)
    · exact absurd h (hne hw hz1 hw1)
    · exact absurd h.symm (hne hz hw1 hz1)
    · rw [hKring ⟨hz, hz1.le⟩, hKring ⟨hw, hw1.le⟩] at h
      have h' := hAi (mul_left_cancel₀ hρ0 (add_left_cancel h))
      have hs' : s z = s w := congrArg Prod.snd h'
      have hn : ‖z‖ = ‖w‖ := by
        have := congrArg Subtype.val hs'
        rw [hsval ⟨hz, hz1.le⟩, hsval ⟨hw, hw1.le⟩] at this
        linarith
      have hω := congrArg Subtype.val (congrArg Prod.fst h' : ω z = ω w)
      rw [hωne, hωne, hs'] at hω
      have hd := (hΦb _).1 hω
      rw [← hdir (hring0 ⟨hz, hz1.le⟩), ← hdir (hring0 ⟨hw, hw1.le⟩), hn, hd]
  obtain ⟨P, hP, hPid⟩ := exists_homeomorph_of_eqOn_sphere hKc hKi hG hGi hKG
  exact ⟨P, L, hPid, fun z hz ↦
    (hP z (closedBall_subset_closedBall (by norm_num) hz)).trans (hKin hz)⟩

end Canon

end
