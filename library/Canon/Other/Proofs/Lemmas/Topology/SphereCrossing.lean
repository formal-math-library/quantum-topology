import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.TwoSided
import Canon.Other.Proofs.Lemmas.Topology.SphereHeight
import Mathlib.Analysis.Convex.Contractible

/-!
# The sides at a crossing are joined

At a crossing of a simple height on the sphere the two sides above lie in one part above the
level or the two below in one part below it: else the component of the level through one of the
four arms would separate the sphere less the crossing, and the other arms lead round it.

## Main statements

* `Canon.Sphere2.joined_of_cross`: the converse of `Canon.Sphere2.not_joined_of_cross`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace Canon.Sphere2

/-- Points of one level off the crossing are next to one part above it, as their neighbours on
the level. -/
private lemma eventually_mem_closure_iff {h : Sphere2 → ℝ} {C : Set Sphere2}
    (hh : IsSimpleHeight h C) {z : Sphere2} (hz : z ∉ C) (x : Sphere2) :
    ∀ᶠ y in 𝓝 z, h y = h z →
      (y ∈ closure (upper h (h z) x) ↔ z ∈ closure (upper h (h z) x)) := by
  obtain ⟨N, hN, hlev, hside⟩ := hh.above.nhds z (hh.above.mem_closure z hz)
  have hone : ∀ u ∈ N, h z < h u → ∀ v ∈ N, h z < h v → upper h (h z) u = upper h (h z) v :=
    fun u hu hu' v hv hv' => hh.above.unique z hz u v hu' hv' (hside u hu hu') (hside v hv hv')
  have key : ∀ y ∈ interior N, h y = h z → ∀ W, (W = upper h (h z) x) → y ∈ closure W →
      ∀ y' ∈ interior N, h y' = h z → y' ∈ closure W := by
    rintro y hy - W rfl hyW y' hy' hy'z
    obtain ⟨u, huN, hu⟩ := mem_closure_iff.1 hyW _ isOpen_interior hy
    have huz : h z < h u := connectedComponentIn_subset {w | h z < h w} x hu
    refine closure_mono ?_
      (isOpen_interior.inter_closure ⟨hy', hlev y' (interior_subset hy') hy'z⟩)
    rintro v ⟨-, hvN, hv⟩
    rw [upper, connectedComponentIn_eq hu, ← upper, hone u (interior_subset huN) huz v hvN hv]
    exact mem_connectedComponentIn hv
  filter_upwards [interior_mem_nhds.2 hN] with y hy hyz
  exact ⟨fun h' => key y hy hyz _ rfl h' z (mem_interior_iff_mem_nhds.2 hN) rfl,
    fun h' => key z (mem_interior_iff_mem_nhds.2 hN) rfl _ rfl h' y hy hyz⟩

/-- A point of the level off the crossing is in the closure of one part above it at most. -/
private lemma upper_eq_of_mem_closure {h : Sphere2 → ℝ} {C : Set Sphere2}
    (hh : IsSimpleHeight h C) {z u v : Sphere2} (hz : z ∉ C) (hu : h z < h u) (hv : h z < h v)
    (hzu : z ∈ closure (upper h (h z) u)) (hzv : z ∈ closure (upper h (h z) v)) :
    v ∈ upper h (h z) u := by
  rw [hh.above.unique z hz u v hu hv hzu hzv]
  exact mem_connectedComponentIn hv

/-- At a crossing, the height rising from it along one segment and falling along the other, the
ends of one of the segments are joined off the level of the crossing. -/
theorem joined_of_cross {h : Sphere2 → ℝ} {C : Set Sphere2} (hh : IsSimpleHeight h C)
    {σ : Sphere2} (hσC : σ ∈ C)
    (hloc : ∀ x, h x = h σ → x ≠ σ →
      ∃ N ∈ 𝓝 x, σ ∉ N ∧ IsPreconnected (N ∩ {y | h y = h σ}))
    (e : OpenPartialHomeomorph Sphere2 (ℝ × ℝ)) (hσ : σ ∈ e.source) (he : e σ = 0) {r : ℝ}
    (hr : 0 < r) (hball : closedBall (0 : ℝ × ℝ) r ⊆ e.target)
    (hQ : ∀ p ∈ closedBall (0 : ℝ × ℝ) r, h (e.symm p) = h σ + (p.1 ^ 2 - p.2 ^ 2)) :
    e.symm (-r, 0) ∈ connectedComponentIn {x | h σ < h x} (e.symm (r, 0)) ∨
      e.symm (0, -r) ∈ connectedComponentIn {x | h x < h σ} (e.symm (0, r)) := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hA, hD⟩ := hne
  have hσ0 : e.symm 0 = σ := by rw [← he, e.left_inv hσ]
  have hmem : ∀ x y : ℝ, |x| ≤ r → |y| ≤ r → ((x, y) : ℝ × ℝ) ∈ closedBall (0 : ℝ × ℝ) r :=
    fun x y hx hy => mem_closedBall_zero_iff.2 (max_le hx hy)
  -- the arm in the quadrant of two signs is next to a side above and one below
  have harm : ∀ a b : ℝ, |a| = 1 → |b| = 1 →
      e.symm (a * (r / 2), b * (r / 2)) ∈ closure (upper h (h σ) (e.symm (a * r, 0))) ∧
      e.symm (a * (r / 2), b * (r / 2)) ∈ closure (upper (-h) ((-h) σ) (e.symm (0, b * r))) ∧
      h (e.symm (a * (r / 2), b * (r / 2))) = h σ ∧ h σ < h (e.symm (a * r, 0)) ∧
      h (e.symm (0, b * r)) < h σ ∧ e.symm (a * (r / 2), b * (r / 2)) ≠ σ := by
    intro a b ha hb
    have ha2 : a ^ 2 = 1 := by rw [← sq_abs, ha, one_pow]
    have hb2 : b ^ 2 = 1 := by rw [← sq_abs, hb, one_pow]
    have habs : ∀ t : ℝ, |a * t| = |t| ∧ |b * t| = |t| := fun t => by
      simp [abs_mul, ha, hb]
    have hin : ∀ s ∈ Icc (0 : ℝ) 1,
        ((a * (r - s * (r / 2)), b * (s * (r / 2))) : ℝ × ℝ) ∈ closedBall (0 : ℝ × ℝ) r ∧
        ((a * (s * (r / 2)), b * (r - s * (r / 2))) : ℝ × ℝ) ∈ closedBall (0 : ℝ × ℝ) r := by
      intro s hs
      have h1 : |s * (r / 2)| ≤ r := by
        rw [abs_of_nonneg (by nlinarith [hs.1])]
        nlinarith [hs.2]
      have h2 : |r - s * (r / 2)| ≤ r := abs_le.2 ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
      exact ⟨hmem _ _ (by rw [(habs _).1]; exact h2) (by rw [(habs _).2]; exact h1),
        hmem _ _ (by rw [(habs _).1]; exact h1) (by rw [(habs _).2]; exact h2)⟩
    have hside : ∀ (u : Sphere2 → ℝ) (γ : ℝ → ℝ × ℝ), Continuous γ →
        (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ closedBall (0 : ℝ × ℝ) r) →
        (∀ s ∈ Ico (0 : ℝ) 1, u σ < u (e.symm (γ s))) →
        e.symm (γ 1) ∈ closure (upper u (u σ) (e.symm (γ 0))) := by
      intro u γ hγ hγr hu
      have hc : ContinuousOn (fun s => e.symm (γ s)) (Icc 0 1) :=
        e.continuousOn_symm.comp hγ.continuousOn fun s hs => hball (hγr s hs)
      refine closure_mono ((isPreconnected_Ico.image _ (hc.mono Ico_subset_Icc_self)
        ).subset_connectedComponentIn ⟨0, left_mem_Ico.2 one_pos, rfl⟩ ?_) ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact hu s hs
      · exact ((hc 1 (right_mem_Icc.2 zero_le_one)).mono Ico_subset_Icc_self).mem_closure_image
          (by simp [closure_Ico])
    have hone := hQ _ (hin 1 (right_mem_Icc.2 zero_le_one)).1
    have hz : ((a * (r / 2), b * (r / 2)) : ℝ × ℝ) =
        (a * (r - 1 * (r / 2)), b * (1 * (r / 2))) := by
      ext <;> ring
    refine ⟨?_, ?_, ?_, ?_, ?_, fun heq => ?_⟩
    · have := hside h (fun s => (a * (r - s * (r / 2)), b * (s * (r / 2)))) (by fun_prop)
        (fun s hs => (hin s hs).1) fun s hs => by
          rw [hQ _ (hin s (Ico_subset_Icc_self hs)).1]
          simp only [mul_pow, ha2, hb2, one_mul]
          nlinarith [mul_pos (mul_pos hr hr) (sub_pos.2 hs.2)]
      rw [hz]
      simpa using this
    · have := hside (-h) (fun s => (a * (s * (r / 2)), b * (r - s * (r / 2)))) (by fun_prop)
        (fun s hs => (hin s hs).2) fun s hs => by
          simp only [Pi.neg_apply, neg_lt_neg_iff]
          rw [hQ _ (hin s (Ico_subset_Icc_self hs)).2]
          simp only [mul_pow, ha2, hb2, one_mul]
          nlinarith [mul_pos (mul_pos hr hr) (sub_pos.2 hs.2)]
      have hz' : ((a * (r / 2), b * (r / 2)) : ℝ × ℝ) =
          (a * (1 * (r / 2)), b * (r - 1 * (r / 2))) := by
        ext <;> ring
      rw [hz']
      simpa using this
    · rw [hz, hone]
      simp [mul_pow, ha2, hb2]
      ring
    · rw [hQ _ (hmem _ _ ((habs r).1.trans_le (abs_of_pos hr).le) (by simpa using hr.le))]
      simp only [mul_pow, ha2, one_mul]
      linarith [pow_pos hr 2]
    · rw [hQ _ (hmem _ _ (by simpa using hr.le) ((habs r).2.trans_le (abs_of_pos hr).le))]
      simp only [mul_pow, hb2, one_mul]
      linarith [pow_pos hr 2]
    · have h1 : ((a * (r / 2), b * (r / 2)) : ℝ × ℝ) ∈ closedBall (0 : ℝ × ℝ) r :=
        hz ▸ (hin 1 (right_mem_Icc.2 zero_le_one)).1
      have := e.symm.injOn (hball h1) (hball (mem_closedBall_self hr.le)) (heq.trans hσ0.symm)
      have h0 : a * (r / 2) = 0 := congrArg Prod.fst this
      rcases mul_eq_zero.1 h0 with h' | h'
      · simp [h'] at ha
      · linarith
  obtain ⟨h₁, h₁', hl₁, hup, hlo, hn₁⟩ := harm 1 1 abs_one abs_one
  obtain ⟨h₂, h₂', hl₂, -, hlo', hn₂⟩ := harm 1 (-1) abs_one (by simp)
  obtain ⟨h₃, h₃', hl₃, hup', -, hn₃⟩ := harm (-1) 1 (by simp) abs_one
  obtain ⟨h₄, h₄', hl₄, -, -, hn₄⟩ := harm (-1) (-1) (by simp) (by simp)
  simp only [one_mul, neg_one_mul] at *
  set z₁ := e.symm (r / 2, r / 2)
  set z₂ := e.symm (r / 2, -(r / 2))
  set z₃ := e.symm (-(r / 2), r / 2)
  set z₄ := e.symm (-(r / 2), -(r / 2))
  set W := upper h (h σ) (e.symm (r, 0))
  set W' := upper h (h σ) (e.symm (-r, 0))
  set Ł := upper (-h) ((-h) σ) (e.symm (0, r))
  set Ł' := upper (-h) ((-h) σ) (e.symm (0, -r))
  have hoff : ∀ {z}, h z = h σ → z ≠ σ → z ∉ C := fun hz hne hzC => hne (hh.injOn hzC hσC hz)
  have hW : ∀ {z}, h z = h σ → z ≠ σ → z ∈ closure W → z ∉ closure W' := by
    intro z hz hne hzW hzW'
    refine hA ?_
    have := upper_eq_of_mem_closure hh (u := e.symm (r, 0)) (v := e.symm (-r, 0)) (hoff hz hne)
      (hz ▸ hup) (hz ▸ hup') (hz ▸ hzW) (hz ▸ hzW')
    rwa [hz] at this
  have hŁ : ∀ {z}, h z = h σ → z ≠ σ → z ∈ closure Ł → z ∉ closure Ł' := by
    intro z hz hne hzW hzW'
    refine hD ?_
    have hz' : (-h) z = (-h) σ := by simp [hz]
    have := upper_eq_of_mem_closure hh.neg (u := e.symm (0, r)) (v := e.symm (0, -r)) (hoff hz hne)
      (hz' ▸ neg_lt_neg hlo) (hz' ▸ neg_lt_neg hlo') (hz' ▸ hzW) (hz' ▸ hzW')
    simpa [upper, hz] using this
  -- the level off the crossing, seen in the plane
  set c := complexChart σ
  have hsrc : ∀ {z}, z ≠ σ → z ∈ c.source := fun hz => by rw [complexChart_source]; exact hz
  have htgt : ∀ w, w ∈ c.target := fun w => by rw [complexChart_target]; trivial
  have hcs : Continuous c.symm :=
    continuousOn_univ.1 (complexChart_target σ ▸ c.continuousOn_symm)
  have hne : ∀ w, c.symm w ≠ σ := fun w => by
    have := c.map_target (htgt w)
    rwa [complexChart_source] at this
  set f : ℂ → ℝ := fun w => h (c.symm w) - h σ
  have hf : Continuous f := (hh.continuous.comp hcs).sub continuous_const
  set D : Set ℂ := connectedComponentIn {w | f w = 0} (c z₁)
  have hwz : ∀ {z}, z ≠ σ → c.symm (c z) = z := fun hz => c.left_inv (hsrc hz)
  have hz₁D : c z₁ ∈ D := mem_connectedComponentIn (by simp [f, hwz hn₁, hl₁])
  have hDz : ∀ w ∈ D, f w = 0 := fun w hw => connectedComponentIn_subset {w | f w = 0} _ hw
  have hD' : IsClosed D := closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure hz₁D)
      (show closure D ⊆ {w | f w = 0} from closure_minimal hDz (isClosed_eq hf continuous_const)))
  -- the component is open in the level
  have hDo : ∀ w ∈ D, ∀ᶠ w' in 𝓝 w, f w' = 0 → w' ∈ D := by
    intro w hw
    obtain ⟨N, hN, hσN, hNc⟩ := hloc (c.symm w) (sub_eq_zero.1 (hDz w hw)) (hne w)
    obtain ⟨N', hN', hN'N, hwN'⟩ : ∃ N' ∈ 𝓝 w, c.symm '' (N' ∩ {w | f w = 0}) ⊆ N ∧ w ∈ N' :=
      ⟨c.symm ⁻¹' N, hcs.continuousAt.preimage_mem_nhds hN,
        fun _ ⟨_, hv, e⟩ => e ▸ hv.1, mem_of_mem_nhds (hcs.continuousAt.preimage_mem_nhds hN)⟩
    filter_upwards [hN'] with w' hw' hw'0
    have hP : IsPreconnected (c '' (N ∩ {y | h y = h σ})) :=
      hNc.image _ (c.continuousOn.mono fun y hy => hsrc fun e => hσN (e ▸ hy.1))
    rw [show D = connectedComponentIn {w | f w = 0} w from connectedComponentIn_eq hw]
    refine hP.subset_connectedComponentIn ⟨c.symm w, ⟨mem_of_mem_nhds hN,
      sub_eq_zero.1 (hDz w hw)⟩, c.right_inv (htgt w)⟩ ?_ ⟨c.symm w',
        ⟨hN'N ⟨w', ⟨hw', hw'0⟩, rfl⟩, sub_eq_zero.1 hw'0⟩, c.right_inv (htgt w')⟩
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    change h (c.symm (c y)) - h σ = 0
    rw [c.left_inv (hsrc fun e => hσN (e ▸ hy)), sub_eq_zero]
    exact hy'
  set V : Set ℂ := interior {w | f w = 0 → w ∈ D}
  obtain ⟨Θ, O, hΘ, hΘ0, hO, hDO, -, hsign⟩ := exists_sign_of_twoSided hD'
    isPreconnected_connectedComponentIn ⟨_, hz₁D⟩ isOpen_interior
    (show D ⊆ V from fun w hw => mem_interior_iff_mem_nhds.2 (hDo w hw)) hf.continuousOn
    fun w hw => ⟨fun h0 => interior_subset hw h0, hDz w⟩
  -- the component is next to the first side above and the first below
  have hDW : ∀ w ∈ D, c.symm w ∈ closure W ∧ c.symm w ∈ closure Ł := by
    have hcl : ∀ {u : Sphere2 → ℝ} {x : Sphere2}, IsSimpleHeight u C →
        (∀ z, h z = h σ → u z = u σ) → z₁ ∈ closure (upper u (u σ) x) →
        ∀ w ∈ D, c.symm w ∈ closure (upper u (u σ) x) := by
      intro u x hu hlev hz w hw
      by_contra hcon
      have hopen : ∀ v ∈ D, ∀ᶠ v' in 𝓝 v, v' ∈ D →
          (c.symm v' ∈ closure (upper u (u σ) x) ↔ c.symm v ∈ closure (upper u (u σ) x)) := by
        intro v hv
        have hlv := hlev _ (sub_eq_zero.1 (hDz v hv))
        filter_upwards [hcs.continuousAt.eventually
          (eventually_mem_closure_iff hu (hoff (sub_eq_zero.1 (hDz v hv)) (hne v)) x)]
          with v' hv' hv'D
        simpa [hlv] using hv' (by rw [hlev _ (sub_eq_zero.1 (hDz v' hv'D)), hlv])
      set S := c.symm ⁻¹' closure (upper u (u σ) x)
      obtain ⟨v, hv, hv1, hv2⟩ := isPreconnected_connectedComponentIn
        (interior (S ∪ Dᶜ)) Sᶜ isOpen_interior
        (isClosed_closure.preimage hcs).isOpen_compl
        (fun v hv => (em (v ∈ S)).imp (fun hS => mem_interior_iff_mem_nhds.2 (by
          filter_upwards [hopen v hv] with v' hv'
          exact (em (v' ∈ D)).imp (fun hD => (hv' hD).2 hS) id)) id)
        ⟨c z₁, hz₁D, mem_interior_iff_mem_nhds.2 (by
          filter_upwards [hopen _ hz₁D] with v' hv'
          exact (em (v' ∈ D)).imp (fun hD => (hv' hD).2 (by rwa [hwz hn₁])) id)⟩
        ⟨w, hw, hcon⟩
      exact hv2 ((interior_subset hv1).resolve_right fun h' => h' hv)
    exact fun w hw => ⟨hcl hh (fun z hz => hz) h₁ w hw,
      hcl hh.neg (fun z hz => by simp [hz]) h₁' w hw⟩
  have hnotD : ∀ {z}, h z = h σ → z ≠ σ → (z ∈ closure W' ∨ z ∈ closure Ł') → Θ (c z) ≠ 0 := by
    intro z hz hzσ hor h0
    obtain ⟨ha, hb⟩ := hDW _ ((hΘ0 _).1 h0)
    rw [hwz hzσ] at ha hb
    exact hor.elim (hW hz hzσ ha) (hŁ hz hzσ hb)
  -- signs are constant on the sides with their arms
  have hkeep : ∀ {u : Sphere2 → ℝ} {x : Sphere2} {z z' : Sphere2},
      (∀ y, u σ < u y → h y ≠ h σ) → z ≠ σ → z' ≠ σ →
      (Θ (c z) ≠ 0) → (Θ (c z') ≠ 0) → z ∈ closure (upper u (u σ) x) →
      z' ∈ closure (upper u (u σ) x) → (0 < Θ (c z) ↔ 0 < Θ (c z')) := by
    intro u x z z' hu hzσ hz'σ hz0 hz'0 hzc hz'c
    set P := insert z (insert z' (upper u (u σ) x))
    have hP : IsPreconnected P := isPreconnected_connectedComponentIn.subset_closure
      ((subset_insert _ _).trans (subset_insert _ _))
      (insert_subset hzc (insert_subset hz'c subset_closure))
    have hPσ : ∀ y ∈ P, y ∈ c.source ∧ Θ (c y) ≠ 0 := by
      rintro y (rfl | rfl | hy)
      · exact ⟨hsrc hzσ, hz0⟩
      · exact ⟨hsrc hz'σ, hz'0⟩
      · have hyu : u σ < u y := connectedComponentIn_subset {w | u σ < u w} x hy
        refine ⟨hsrc fun e => (e ▸ hyu).false, fun h0 => hu y hyu ?_⟩
        have := hDz _ ((hΘ0 _).1 h0)
        simpa [f, c.left_inv (hsrc fun e => (e ▸ hyu).false), sub_eq_zero] using this
    have hc' : ContinuousOn (fun y => Θ (c y)) P :=
      hΘ.comp_continuousOn (c.continuousOn.mono fun y hy => (hPσ y hy).1)
    have hpos : ∀ {a b}, a ∈ P → b ∈ P → 0 < Θ (c a) → 0 < Θ (c b) := fun {a b} ha hb h' => by
      by_contra hn
      obtain ⟨y, hy, hy0⟩ := hP.intermediate_value hb ha hc' ⟨not_lt.1 hn, h'.le⟩
      exact (hPσ y hy).2 hy0
    exact ⟨hpos (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _)),
      hpos (mem_insert_of_mem _ (mem_insert _ _)) (mem_insert _ _)⟩
  have hnear : ∀ {u : Sphere2 → ℝ} {x : Sphere2} {z : Sphere2} (s : ℝ), s ^ 2 = 1 →
      (∀ y, u σ < u y → 0 < s * (h y - h σ)) → z ≠ σ → Θ (c z) ≠ 0 →
      z₁ ∈ closure (upper u (u σ) x) → z ∈ closure (upper u (u σ) x) → 0 < s * Θ (c z) := by
    intro u x z s hs hu hzσ hz0 h1 hzc
    have hm : c.symm ⁻¹' interior (c ⁻¹' O ∩ c.source) ∈ 𝓝 (c z₁) := by
      refine hcs.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
      rw [hwz hn₁, mem_interior_iff_mem_nhds]
      exact inter_mem ((c.continuousAt (hsrc hn₁)).preimage_mem_nhds (hO.mem_nhds (hDO hz₁D)))
        (c.open_source.mem_nhds (hsrc hn₁))
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 h1 _ isOpen_interior (show z₁ ∈ _ by
      have := mem_of_mem_nhds hm
      rwa [mem_preimage, hwz hn₁] at this)
    obtain ⟨hyO, hys⟩ := interior_subset hyO
    have hyu : u σ < u y := connectedComponentIn_subset {w | u σ < u w} x hy
    have hfy : f (c y) = h y - h σ := by simp [f, c.left_inv hys]
    have hs' := hu y hyu
    obtain ⟨hp, hn⟩ := hsign _ hyO
    have hΘy : 0 < s * Θ (c y) := by
      rcases sq_eq_one_iff.1 hs with rfl | rfl
      · rw [one_mul] at hs' ⊢; exact hp.2 (hfy ▸ hs')
      · rw [neg_one_mul, neg_pos] at hs' ⊢; exact hn.2 (hfy ▸ hs')
    have hyσ : y ≠ σ := fun e => (e ▸ hyu).false
    have := hkeep (u := u) (x := x) (fun w hw e => by simpa [e] using hu w hw) hzσ hyσ hz0
      (fun h0 => by simp [h0] at hΘy) hzc (subset_closure hy)
    rcases sq_eq_one_iff.1 hs with rfl | rfl
    · simpa using this.2 (by simpa using hΘy)
    · simp only [neg_one_mul, neg_pos] at hΘy ⊢
      exact lt_of_le_of_ne (not_lt.1 fun h' => hΘy.not_gt (this.1 h')) hz0
  have hneg : ∀ y, (-h) σ < (-h) y → 0 < (-1 : ℝ) * (h y - h σ) := fun y hy => by
    simp at hy ⊢; linarith
  have h0₂ := hnotD hl₂ hn₂ (Or.inr h₂')
  have h0₃ := hnotD hl₃ hn₃ (Or.inl h₃)
  have h0₄ := hnotD hl₄ hn₄ (Or.inl h₄)
  have s₂ : 0 < Θ (c z₂) := by
    simpa using hnear (u := h) 1 (one_pow 2) (fun y hy => by simpa using hy) hn₂ h0₂ h₁ h₂
  have s₃ : 0 < -1 * Θ (c z₃) := hnear (u := -h) (-1) (by norm_num) hneg hn₃ h0₃ h₁' h₃'
  have h24 : 0 < Θ (c z₂) ↔ 0 < Θ (c z₄) :=
    hkeep (u := -h) (fun y hy e => by simp [e] at hy) hn₂ hn₄ h0₂ h0₄ h₂' h₄'
  have h34 : 0 < Θ (c z₃) ↔ 0 < Θ (c z₄) :=
    hkeep (u := h) (fun y hy e => by simp [e] at hy) hn₃ hn₄ h0₃ h0₄ h₃ h₄
  linarith [h34.2 (h24.1 s₂)]

end Canon.Sphere2

end
