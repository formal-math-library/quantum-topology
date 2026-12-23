import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.FlatDisc
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs

/-!
# An arc beside a disc in the sphere

An arc outside a disc of the sphere between two points of its rim makes, with either arc of the
rim between them, a circle. A point outside the disc and off the arc lies on the other side than
the disc of one of these two circles.

## Main results

* `Canon.exists_circle_beside_disc`
-/

noncomputable section

open Set Metric Function Topology
open scoped Real unitInterval

namespace Canon

/-- An arc outside a disc of the sphere between points of its rim cuts the rim into two arcs, one
of which makes with it a circle that parts a given further point from the disc. -/
theorem exists_circle_beside_disc {S : Type*} [TopologicalSpace S] (χ : S ≃ₜ Sphere2)
    {f : planeDisc → S} (hf : IsEmbedding f) {u v : planeDisc} (hu : ‖u.1‖ = 1) (hv : ‖v.1‖ = 1)
    {β : Path (f u) (f v)} (hβ : Injective β)
    (hoff : ∀ t, t ≠ 0 → t ≠ 1 → β t ∉ range f) {x : S} (hxf : x ∉ range f)
    (hxβ : x ∉ range β) :
    ∃ A B : Set planeDisc, IsPreconnected A ∧ IsPreconnected B ∧ IsClosed B ∧
      A ∪ B = {p | ‖p.1‖ = 1} ∧ A ∩ B = {u, v} ∧
      ∃ γ : sphere (0 : ℂ) 1 → S, Continuous γ ∧ Injective γ ∧ range γ = range β ∪ f '' A ∧
        ∃ R : Set S, IsOpen R ∧ closure R ⊆ R ∪ range γ ∧ x ∈ R ∧
          ∀ p : planeDisc, ‖p.1‖ < 1 → f p ∉ R := by
  have := χ.symm.compactSpace
  have := χ.symm.t2Space
  obtain ⟨g, hg, hrim, hmeet, hcov⟩ := exists_complementary_disc (χ.isEmbedding.comp hf)
  -- the complementary disc in the coordinate of the plane
  let ι := Complex.orthonormalBasisOneI.repr
  let G : ℂ → S := fun z => if hz : ‖z‖ ≤ 1 then
    χ.symm (g ⟨ι z, mem_closedBall_zero_iff.2 (by simpa using hz)⟩) else f u
  have hG : ∀ {z : ℂ} (hz : ‖z‖ ≤ 1),
      χ (G z) = g ⟨ι z, mem_closedBall_zero_iff.2 (by simpa using hz)⟩ := fun {z} hz => by
    simp only [G, dif_pos hz, Homeomorph.apply_symm_apply]
  have hGc : ContinuousOn G (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (χ.symm.continuous.comp (hg.continuous.comp ((ι.continuous.comp
      continuous_subtype_val).subtype_mk fun z => mem_closedBall_zero_iff.2
        ((ι.norm_map _).trans_le (mem_closedBall_zero_iff.1 z.2))))).congr fun z => ?_
    simp only [Set.domRestrict_apply, G, dif_pos (mem_closedBall_zero_iff.1 z.2)]
    rfl
  have hGi : InjOn G (closedBall 0 1) := fun z hz w hw e => by
    have h := congrArg χ e
    rw [hG (mem_closedBall_zero_iff.1 hz), hG (mem_closedBall_zero_iff.1 hw)] at h
    exact ι.injective (congrArg Subtype.val (hg.injective h))
  have hback : ∀ {y : S}, χ y ∈ range g → ∃ z ∈ closedBall (0 : ℂ) 1, G z = y := fun {y} hy => by
    obtain ⟨p, hp⟩ := hy
    have hz : ‖ι.symm p.1‖ ≤ 1 := (ι.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 p.2)
    refine ⟨ι.symm p.1, mem_closedBall_zero_iff.2 hz, χ.injective ?_⟩
    rw [hG hz, ← hp]
    exact congrArg g (Subtype.ext (ι.apply_symm_apply _))
  have houter : ∀ {y : S}, y ∉ range f → ∃ z ∈ closedBall (0 : ℂ) 1, G z = y := fun {y} hy =>
    hback ((hcov.ge (mem_univ _)).resolve_left fun ⟨p, hp⟩ => hy ⟨p, χ.injective hp⟩)
  -- the rim is shared
  have hrimG : G '' sphere 0 1 = f '' {p | ‖p.1‖ = 1} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := mem_sphere_zero_iff_norm.1 hz
      obtain ⟨p, hp, hpg⟩ := hrim.ge ⟨⟨ι z, mem_closedBall_zero_iff.2 (by simp [hz'])⟩,
        (ι.norm_map z).trans hz', (hG hz'.le).symm⟩
      exact ⟨p, hp, χ.injective hpg⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hqp⟩ := hrim.le ⟨p, hp, rfl⟩
      obtain ⟨z, hz, hz'⟩ := hback (y := f p) ⟨q, hqp⟩
      refine ⟨z, mem_sphere_zero_iff_norm.2 ?_, hz'⟩
      have h := hG (mem_closedBall_zero_iff.1 hz)
      rw [hz', show χ (f p) = g q from hqp.symm] at h
      exact (ι.norm_map z).symm.trans ((congrArg (fun r : planeDisc => ‖r.1‖)
        (hg.injective h)).symm.trans hq)
  have hnotball : ∀ {z : ℂ}, ‖z‖ < 1 → G z ∉ range f := fun {z} hz ⟨p, hp⟩ => by
    obtain ⟨q, hq, hqp⟩ := hrimG.ge
      (hmeet ⟨⟨p, rfl⟩, ⟨_, (hG hz.le).symm.trans (congrArg χ hp).symm⟩⟩ |>.elim fun r hr =>
        ⟨r, hr.1, (χ.injective hr.2).trans hp⟩)
    rw [hGi (ball_subset_closedBall (mem_ball_zero_iff.2 hz)) (sphere_subset_closedBall hq)
      hqp.symm, mem_sphere_zero_iff_norm.1 hq] at hz
    exact lt_irrefl _ hz
  -- the arc in the coordinate
  have hmem : ∀ t : I, ∃ z ∈ closedBall (0 : ℂ) 1, G z = β t := fun t => by
    by_cases ht : t = 0 ∨ t = 1
    · obtain ⟨p, hp, hpt⟩ : β t ∈ f '' {p | ‖p.1‖ = 1} := by
        rcases ht with rfl | rfl
        exacts [⟨u, hu, β.source.symm⟩, ⟨v, hv, β.target.symm⟩]
      obtain ⟨z, hz, hzt⟩ := hrimG.ge ⟨p, hp, hpt⟩
      exact ⟨z, sphere_subset_closedBall hz, hzt⟩
    · exact houter (hoff t (fun h => ht (.inl h)) fun h => ht (.inr h))
  choose c hc hcβ using hmem
  let w : ℝ → ℂ := IccExtend zero_le_one c
  have hw : ∀ t : I, w t = c t := fun t => IccExtend_val _ _ t
  have hcc : Continuous c := by
    have hGe : IsEmbedding ((closedBall (0 : ℂ) 1).domRestrict G) :=
      (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 hGc)
        hGi.injective).isEmbedding
    have : Continuous fun t => (⟨c t, hc t⟩ : closedBall (0 : ℂ) 1) :=
      hGe.isInducing.continuous_iff.2 (β.continuous.congr fun t => (hcβ t).symm)
    exact continuous_subtype_val.comp this
  have hci : Injective c := fun s t h => hβ ((hcβ s).symm.trans ((congrArg G h).trans (hcβ t)))
  have hend : ∀ {t : I} {p : planeDisc}, ‖p.1‖ = 1 → β t = f p → ‖c t‖ = 1 := fun {t p} hp ht => by
    obtain ⟨z, hz, hzt⟩ := hrimG.ge ⟨p, hp, ht.symm⟩
    rw [hGi (hc t) (sphere_subset_closedBall hz) ((hcβ t).trans hzt.symm)]
    exact mem_sphere_zero_iff_norm.1 hz
  have hw0 : w 0 = c 0 := hw 0
  have hw1 : w 1 = c 1 := hw 1
  have hwa : IsDiscArc w := by
    refine ⟨hcc.Icc_extend'.continuousOn, fun s hs t ht h => ?_, ?_, ?_, fun s hs => ?_⟩
    · rw [hw ⟨s, hs⟩, hw ⟨t, ht⟩] at h
      exact congrArg Subtype.val (hci h)
    · rw [hw0]
      exact hend hu β.source
    · rw [hw1]
      exact hend hv β.target
    · rw [hw ⟨s, Ioo_subset_Icc_self hs⟩, mem_ball_zero_iff]
      refine (mem_closedBall_zero_iff.1 (hc _)).lt_of_ne fun h1 => hoff ⟨s, Ioo_subset_Icc_self hs⟩
        (fun e => hs.1.ne' (congrArg Subtype.val e)) (fun e => hs.2.ne (congrArg Subtype.val e)) ?_
      obtain ⟨p, -, hp⟩ := hrimG.le ⟨_, mem_sphere_zero_iff_norm.2 h1, rfl⟩
      exact ⟨p, hp.trans (hcβ _)⟩
  have hw01 : (w 0 : ℂ) ≠ w 1 := fun h =>
    zero_ne_one (hwa.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  obtain ⟨α, -, hα⟩ := exists_exp_pi_mul_eq ⟨w 0, mem_sphere_zero_iff_norm.2 hwa.norm_zero⟩
  obtain ⟨β₀, -, hβ₀⟩ := exists_exp_pi_mul_eq ⟨w 1, mem_sphere_zero_iff_norm.2 hwa.norm_one⟩
  set θ := toIcoMod Real.two_pi_pos (π * α) (π * β₀)
  have hθ : Circle.exp θ = Circle.exp (π * β₀) :=
    Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos (π * α) (π * β₀), by
      simp only [θ, toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
  have hθI := toIcoMod_mem_Ico Real.two_pi_pos (π * α) (π * β₀)
  have hθne : π * α < θ := hθI.1.lt_of_ne fun h => hw01 <| by
    rw [show w 0 = ((Circle.exp (π * α) : Circle) : ℂ) from (congrArg Subtype.val hα).symm,
      show w 1 = ((Circle.exp θ : Circle) : ℂ) from
        ((congrArg Subtype.val hθ).trans (congrArg Subtype.val hβ₀)).symm, h]
  obtain ⟨P₁, P₂, ⟨hc₁, hi₁, hS₁⟩, ⟨hc₂, hi₂, hS₂⟩, hcup, hcap, hb₁, hb₂⟩ :=
    exists_sides hwa hθne hθI.2 (congrArg Subtype.val hα)
      ((congrArg Subtype.val hθ).trans (congrArg Subtype.val hβ₀))
  have hwI : w '' Icc (0 : ℝ) 1 = range c := by
    ext z
    exact ⟨fun ⟨s, hs, e⟩ => ⟨⟨s, hs⟩, (hw _).symm.trans e⟩,
      fun ⟨t, e⟩ => ⟨t, t.2, (hw t).trans e⟩⟩
  have hGc' : G '' range c = range β := by
    rw [← range_comp]
    exact congrArg range (funext hcβ)
  -- the part of the rim on a circular arc
  let T : Set ℂ → Set planeDisc := fun Z => {p | ‖p.1‖ = 1 ∧ f p ∈ G '' Z}
  have hT : ∀ {Z : Set ℂ}, Z ⊆ sphere 0 1 → f '' T Z = G '' Z := fun {Z} hZ =>
    Subset.antisymm (fun _ ⟨p, hp, e⟩ => e ▸ hp.2) fun y hy => by
      obtain ⟨p, hp, rfl⟩ := hrimG.le (image_mono hZ hy)
      exact ⟨p, ⟨hp, hy⟩, rfl⟩
  set Z₁ := circularArc θ (π * α) '' Icc 0 1
  set Z₂ := circularArc θ (π * α + 2 * π) '' Icc 0 1
  have hZ : ∀ a b : ℝ, circularArc a b '' Icc 0 1 ⊆ sphere (0 : ℂ) 1 := fun a b => by
    rintro _ ⟨s, -, rfl⟩
    exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have hTc : ∀ a b : ℝ, IsPreconnected (T (circularArc a b '' Icc 0 1)) := fun a b => by
    refine hf.isInducing.isPreconnected_image.1 ?_
    rw [hT (hZ a b)]
    exact ((isPreconnected_Icc.image _ (Continuous.continuousOn (by unfold circularArc; fun_prop)))
      ).image G (hGc.mono ((hZ a b).trans sphere_subset_closedBall))
  have hTcl : ∀ a b : ℝ, IsClosed (T (circularArc a b '' Icc 0 1)) := fun a b =>
    (isClosed_eq (f := fun p : planeDisc => ‖p.1‖) (by fun_prop) continuous_const).inter
      ((((isCompact_Icc.image_of_continuousOn (Continuous.continuousOn
        (by unfold circularArc; fun_prop))).image_of_continuousOn
          (hGc.mono ((hZ a b).trans sphere_subset_closedBall))).isClosed).preimage hf.continuous)
  have h0 : circularArc θ (π * α) 1 = w 0 := by
    simpa [circularArc] using congrArg Subtype.val hα
  have h1 : circularArc θ (π * α) 0 = w 1 := by
    simpa [circularArc] using (congrArg Subtype.val hθ).trans (congrArg Subtype.val hβ₀)
  have h0' : circularArc θ (π * α + 2 * π) 1 = w 0 := by
    simpa [circularArc, Circle.exp_add] using congrArg Subtype.val hα
  have h1' : circularArc θ (π * α + 2 * π) 0 = w 1 := by
    simpa [circularArc] using (congrArg Subtype.val hθ).trans (congrArg Subtype.val hβ₀)
  have hPsphere : ∀ {P : ℂ → ℂ} {a b : ℝ}, (∀ z : Circle, P z = joinCurve w (circularArc a b) z) →
      w 1 = circularArc a b 0 → circularArc a b 1 = w 0 →
      P '' sphere 0 1 = range c ∪ circularArc a b '' Icc 0 1 := fun {P a b} hP e₁ e₀ => by
    rw [← hwI, ← range_joinCurve e₁ e₀]
    exact Subset.antisymm (fun _ ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, (hP ⟨z, hz⟩).symm.trans e⟩)
      fun _ ⟨z, e⟩ => ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), (hP z).trans e⟩
  have hs₁ := hPsphere hS₁ h1.symm h0
  have hs₂ := hPsphere hS₂ h1'.symm h0'
  have hon : ∀ {P : ℂ → ℂ} {z : ℂ}, MapsTo P (ball 0 1) (ball 0 1) →
      z ∈ P '' closedBall 0 1 → ‖z‖ = 1 → z ∈ P '' sphere 0 1 := fun {P z} hb hz hn => by
    obtain ⟨q, hq, rfl⟩ := hz
    refine ⟨q, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hq).antisymm ?_), rfl⟩
    exact not_lt.1 fun h => (mem_ball_zero_iff.1 (hb (mem_ball_zero_iff.2 h))).ne hn
  have hcirc : ∀ {z : ℂ}, z ∈ range c → ‖z‖ = 1 → z = w 0 ∨ z = w 1 := fun {z} hz hn => by
    obtain ⟨s, hs, rfl⟩ := hwI.ge hz
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd hn (mem_ball_zero_iff.1 (hwa.mapsTo hs')).ne
  have hcov₁₂ : T Z₁ ∪ T Z₂ = {p | ‖p.1‖ = 1} := by
    refine Subset.antisymm (union_subset (fun p hp => hp.1) fun p hp => hp.1) fun p hp => ?_
    obtain ⟨z, hz, hzp⟩ := hrimG.ge ⟨p, hp, rfl⟩
    have hz' := mem_sphere_zero_iff_norm.1 hz
    have hmemZ : z ∈ range c ∪ Z₁ ∨ z ∈ range c ∪ Z₂ :=
      (hcup.ge (sphere_subset_closedBall hz)).imp (fun h => hs₁ ▸ hon hb₁ h hz')
        fun h => hs₂ ▸ hon hb₂ h hz'
    rcases hmemZ with (h | h) | (h | h)
    · refine .inl ⟨hp, z, ?_, hzp⟩
      rcases hcirc h hz' with e | e
      exacts [⟨1, by norm_num, h0.trans e.symm⟩, ⟨0, by norm_num, h1.trans e.symm⟩]
    · exact .inl ⟨hp, z, h, hzp⟩
    · refine .inl ⟨hp, z, ?_, hzp⟩
      rcases hcirc h hz' with e | e
      exacts [⟨1, by norm_num, h0.trans e.symm⟩, ⟨0, by norm_num, h1.trans e.symm⟩]
    · exact .inr ⟨hp, z, h, hzp⟩
  have hGw : G (w 0) = f u ∧ G (w 1) = f v :=
    ⟨by rw [hw0]; exact (hcβ 0).trans β.source, by rw [hw1]; exact (hcβ 1).trans β.target⟩
  have hmeet₁₂ : T Z₁ ∩ T Z₂ = {u, v} := by
    refine Subset.antisymm (fun p ⟨⟨hp, z, hz, hzp⟩, _, z', hz', hzp'⟩ => ?_) ?_
    · obtain rfl : z = z' := hGi (sphere_subset_closedBall (hZ _ _ hz))
        (sphere_subset_closedBall (hZ _ _ hz')) (hzp.trans hzp'.symm)
      have hin : z ∈ P₁ '' closedBall 0 1 ∩ P₂ '' closedBall 0 1 :=
        ⟨image_mono sphere_subset_closedBall (hs₁.ge (.inr hz)),
          image_mono sphere_subset_closedBall (hs₂.ge (.inr hz'))⟩
      rcases hcirc (hwI ▸ hcap hin) (mem_sphere_zero_iff_norm.1 (hZ _ _ hz)) with rfl | rfl
      exacts [.inl (hf.injective (hzp.symm.trans hGw.1)),
        .inr (hf.injective (hzp.symm.trans hGw.2))]
    · rintro p (rfl | rfl)
      exacts [⟨⟨hu, _, ⟨1, by norm_num, h0⟩, hGw.1⟩, hu, _, ⟨1, by norm_num, h0'⟩, hGw.1⟩,
        ⟨⟨hv, _, ⟨0, by norm_num, h1⟩, hGw.2⟩, hv, _, ⟨0, by norm_num, h1'⟩, hGw.2⟩]
  -- the side of the further point
  obtain ⟨z, hz, hzx⟩ := houter hxf
  have key : ∀ {P : ℂ → ℂ} {a b : ℝ}, ContinuousOn P (closedBall 0 1) →
      InjOn P (closedBall 0 1) → MapsTo P (ball 0 1) (ball 0 1) →
      P '' closedBall 0 1 ⊆ closedBall 0 1 →
      P '' sphere 0 1 = range c ∪ circularArc a b '' Icc 0 1 → z ∈ P '' closedBall 0 1 →
      ∃ γ : sphere (0 : ℂ) 1 → S, Continuous γ ∧ Injective γ ∧
        range γ = range β ∪ f '' T (circularArc a b '' Icc 0 1) ∧
        ∃ R : Set S, IsOpen R ∧ closure R ⊆ R ∪ range γ ∧ x ∈ R ∧
          ∀ p : planeDisc, ‖p.1‖ < 1 → f p ∉ R := by
    intro P a b hPc hPi hPb hPD hPs hzP
    have hmaps : MapsTo P (closedBall 0 1) (closedBall 0 1) := mapsTo_iff_image_subset.2 hPD
    let γ : sphere (0 : ℂ) 1 → S := fun q => G (P q)
    have hγr : range γ = G '' (P '' sphere 0 1) := by
      rw [image_image]
      ext y
      exact ⟨fun ⟨q, e⟩ => ⟨q, q.2, e⟩, fun ⟨q, hq, e⟩ => ⟨⟨q, hq⟩, e⟩⟩
    refine ⟨γ, ?_, fun q q' h => Subtype.ext ?_, ?_, G '' (P '' ball 0 1), ?_, ?_, ?_, ?_⟩
    · exact (hGc.comp hPc hmaps).comp_continuous continuous_subtype_val fun q =>
        sphere_subset_closedBall q.2
    · exact hPi (sphere_subset_closedBall q.2) (sphere_subset_closedBall q'.2)
        (hGi (hmaps (sphere_subset_closedBall q.2)) (hmaps (sphere_subset_closedBall q'.2)) h)
    · rw [hγr, hPs, image_union, hGc', hT (hZ a b)]
    · have hopen : IsOpen (P '' ball 0 1) := isOpen_image_of_continuousOn_injOn isOpen_ball
        (hPc.mono ball_subset_closedBall) (hPi.mono ball_subset_closedBall)
      have heq : G '' (P '' ball 0 1) =
          (range f)ᶜ \ G '' (closedBall 0 1 \ P '' ball 0 1) := by
        ext y
        constructor
        · rintro ⟨q, hq, rfl⟩
          have hqb : ‖q‖ < 1 := mem_ball_zero_iff.1 (hPb.image_subset hq)
          refine ⟨hnotball hqb, fun ⟨q', hq', e⟩ => hq'.2 ?_⟩
          rwa [hGi hq'.1 (mem_closedBall_zero_iff.2 hqb.le) e]
        · rintro ⟨hy, hy'⟩
          obtain ⟨q, hq, rfl⟩ := houter hy
          exact ⟨q, by_contra fun hn => hy' ⟨q, ⟨hq, hn⟩, rfl⟩, rfl⟩
      rw [heq]
      exact (isCompact_range hf.continuous).isClosed.isOpen_compl.sdiff
        (((isCompact_closedBall (0 : ℂ) 1).diff hopen).image_of_continuousOn
          (hGc.mono sdiff_subset)).isClosed
    · have hKc : IsCompact (G '' (P '' closedBall 0 1)) :=
        (((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hPc).image_of_continuousOn
          (hGc.mono hPD))
      refine (closure_minimal (image_mono (image_mono ball_subset_closedBall)) hKc.isClosed).trans
        (fun y hy => ?_)
      rw [hγr, ← image_union, ← image_union, ball_union_sphere]
      exact hy
    · obtain ⟨q, hq, hqz⟩ := hzP
      refine ⟨z, ⟨q, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hq).lt_of_ne fun h => ?_),
        hqz⟩, hzx⟩
      rcases hPs.le ⟨q, mem_sphere_zero_iff_norm.2 h, hqz⟩ with h' | h'
      · exact hxβ (hGc'.le ⟨z, h', hzx⟩)
      · obtain ⟨p, -, hp⟩ := hrimG.le ⟨z, hZ a b h', hzx⟩
        exact hxf ⟨p, hp⟩
    · rintro p - ⟨q, hq, hqp⟩
      exact hnotball (mem_ball_zero_iff.1 (hPb.image_subset hq)) ⟨p, hqp.symm⟩
  rcases hcup.ge hz with h | h
  · exact ⟨T Z₁, T Z₂, hTc _ _, hTc _ _, hTcl _ _, hcov₁₂, hmeet₁₂,
      key hc₁ hi₁ hb₁ (fun _ hq => hcup.le (.inl hq)) hs₁ h⟩
  · exact ⟨T Z₂, T Z₁, hTc _ _, hTc _ _, hTcl _ _, (union_comm _ _).trans hcov₁₂,
      (inter_comm _ _).trans hmeet₁₂, key hc₂ hi₂ hb₂ (fun _ hq => hcup.le (.inr hq)) hs₂ h⟩

end Canon

end
