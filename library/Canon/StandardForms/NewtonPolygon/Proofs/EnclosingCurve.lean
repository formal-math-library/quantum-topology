/-
A Jordan curve around a continuum inside the intersection of a Jordan domain and a round disc.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.ChordDisc
import Canon.Lemmas.Jordan.CurveIsotopy

/-!
# A Jordan curve around a continuum in a plane domain without holes

A connected compact subset of a bounded open subset of the plane with connected complement is
enclosed by a Jordan curve whose closed cell still lies in the open set: the image of a large
circle under a Riemann map of the component containing the compact set.  In particular this
applies to the intersection of the inside of a Jordan curve with a round disc.

## Main results

* `StandardForms.NewtonPolygon.exists_isJordanCurve_enclosing`.
* `StandardForms.NewtonPolygon.exists_isJordanCurve_enclosing_inter_ball`.
-/

open Set Metric Jordan

namespace StandardForms.NewtonPolygon

/-- A connected compact set in a bounded open set of the plane with connected complement lies
inside a Jordan curve whose closed cell lies in that open set. -/
theorem exists_isJordanCurve_enclosing {K Ω : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ωᶜ) (hKΩ : K ⊆ Ω) :
    ∃ J : Set ℂ, IsJordanCurve J ∧ K ⊆ inside J ∧ cell J ⊆ Ω := by
  classical
  obtain ⟨a, ha⟩ := hKc.nonempty
  set V := connectedComponentIn Ω a
  have hVΩ : V ⊆ Ω := connectedComponentIn_subset _ _
  have hKV : K ⊆ V := hKc.isPreconnected.subset_connectedComponentIn ha hKΩ
  have hV : IsOpen V := hΩ.connectedComponentIn
  have hVc : IsConnected V := ⟨⟨a, hKV ha⟩, isPreconnected_connectedComponentIn⟩
  -- logarithms on the component, from those on the whole open set
  have hlog : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V → (∀ z ∈ V, f z ≠ 0) →
      Canon.HasLogOn f V := by
    intro f hf h0
    have hne : ∀ x ∈ Ω, V.piecewise f 1 x ≠ 0 := fun x _ => by
      by_cases hx : x ∈ V
      · rw [piecewise_eq_of_mem _ _ _ hx]
        exact h0 x hx
      · rw [piecewise_eq_of_notMem _ _ _ hx]
        exact one_ne_zero
    have hcont : ContinuousOn (V.piecewise f 1) Ω := by
      intro x hx
      by_cases hxV : x ∈ V
      · refine ((hf.continuousOn.continuousAt (hV.mem_nhds hxV)).congr ?_).continuousWithinAt
        filter_upwards [hV.mem_nhds hxV] with y hy
        exact (piecewise_eq_of_mem V f 1 hy).symm
      · refine ((continuousAt_const (y := (1 : ℂ))).congr ?_).continuousWithinAt
        filter_upwards [hΩ.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)] with y hy
        refine (piecewise_eq_of_notMem V f 1 fun hyV => hxV ?_).symm
        show x ∈ connectedComponentIn Ω a
        rw [connectedComponentIn_eq hyV, ← connectedComponentIn_eq hy]
        exact mem_connectedComponentIn hx
    refine ((Canon.hasLogOn_of_isPreconnected_compl hΩ hΩb hΩc hcont hne).mono hVΩ).congr
      fun z hz => ?_
    exact piecewise_eq_of_mem _ _ _ hz
  obtain ⟨f, g, hf, hfm, hg, hgm, hgf, hfg⟩ :=
    Canon.exists_invOn_ball_of_hasLogOn hV hVc (hΩb.subset hVΩ) hlog
  -- a circle around the image of the compact set
  have hgK : IsCompact (g '' K) := hK.image_of_continuousOn (hg.continuousOn.mono hKV)
  obtain ⟨z₀, hz₀, hmax⟩ := hgK.exists_isMaxOn (hKc.nonempty.image g) continuous_norm.continuousOn
  have hz₀1 : ‖z₀‖ < 1 := by
    obtain ⟨x, hx, rfl⟩ := hz₀
    exact mem_ball_zero_iff.1 (hgm (hKV hx))
  obtain ⟨r, hr₀, hr₁⟩ := exists_between hz₀1
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr₀
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr₁
  have hfc : ContinuousOn f (closedBall 0 r) := hf.continuousOn.mono hsub
  have hfi : InjOn f (closedBall 0 r) := hgf.injOn.mono hsub
  let γ : Circle → ℂ := fun ζ => f ((r : ℂ) * ζ)
  have hmem : ∀ ζ : Circle, (r : ℂ) * ζ ∈ closedBall (0 : ℂ) r := fun ζ => by
    rw [mem_closedBall_zero_iff, norm_ofReal_mul_circle hr.le]
  have hJ : IsJordanCurve (f '' sphere 0 r) := by
    refine ⟨γ, hfc.comp_continuous (by fun_prop) hmem, fun ζ ζ' h => ?_, ?_⟩
    · exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
        (hfi (hmem ζ) (hmem ζ') h))
    · rw [← range_ofReal_mul_circle hr, ← range_comp]
      rfl
  have hU : f '' ball 0 r = V ∩ g ⁻¹' ball 0 r := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hz' := hsub (ball_subset_closedBall hz)
      exact ⟨hfm hz', show g (f z) ∈ ball 0 r by rw [hgf hz']; exact hz⟩
    · rintro x ⟨hxV, hx⟩
      exact ⟨g x, hx, hfg hxV⟩
  have hUo : IsOpen (f '' ball 0 r) := by
    rw [hU]
    exact hg.continuousOn.isOpen_inter_preimage hV isOpen_ball
  have hUc : IsConnected (f '' ball 0 r) :=
    ⟨⟨f 0, mem_image_of_mem f (mem_ball_self hr)⟩, (convex_ball _ _).isPreconnected.image _
      (hfc.mono ball_subset_closedBall)⟩
  have hcb : IsCompact (f '' closedBall 0 r) :=
    (isCompact_closedBall _ _).image_of_continuousOn hfc
  have hfr : frontier (f '' ball 0 r) ⊆ f '' sphere 0 r := by
    rintro y ⟨hy, hyi⟩
    rw [hUo.interior_eq] at hyi
    obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hcb.isClosed hy
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact absurd ⟨z, mem_ball_zero_iff.2 h, rfl⟩ hyi
    · exact ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
  have hdisj : Disjoint (f '' ball 0 r) (f '' sphere 0 r) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    rw [hfi (sphere_subset_closedBall hw) (ball_subset_closedBall hz) hwz] at hw
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
  have hin : inside (f '' sphere 0 r) = f '' ball 0 r :=
    hJ.inside_eq_of_frontier_subset hUo hUc
      (hcb.isBounded.subset (image_mono ball_subset_closedBall))
      hfr hdisj
  refine ⟨f '' sphere 0 r, hJ, ?_, ?_⟩
  · rw [hin]
    intro x hx
    exact ⟨g x, mem_ball_zero_iff.2 ((hmax (mem_image_of_mem g hx)).trans_lt hr₀), hfg (hKV hx)⟩
  · rw [cell, hin, ← image_union, ball_union_sphere]
    exact (image_mono hsub).trans (hfm.image_subset.trans hVΩ)

/-- The complement of the intersection of the inside of a Jordan curve with a round disc about
the origin is connected. -/
theorem isPreconnected_compl_inside_inter_ball {J : Set ℂ} (hJ : IsJordanCurve J) {R : ℝ}
    (hR : 0 < R) : IsPreconnected (inside J ∩ ball 0 R)ᶜ := by
  rw [compl_inter]
  have h1 : (inside J)ᶜ = closure (outside J) := by
    rw [hJ.closure_outside]
    ext x
    constructor
    · intro hx
      by_cases hxJ : x ∈ J
      · exact Or.inr hxJ
      · exact Or.inl ((mem_inside_or_mem_outside hxJ).resolve_left hx)
    · rintro (hx | hx) hxi
      · exact disjoint_left.1 (disjoint_inside_outside J) hxi hx
      · exact disjoint_left.1 (disjoint_inside J) hxi hx
  have h2 : (ball (0 : ℂ) R)ᶜ =
      (fun p : ℝ × Circle => (p.1 : ℂ) * p.2) '' (Ici R ×ˢ univ) := by
    ext z
    simp only [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_image, mem_prod, mem_Ici, mem_univ,
      and_true, Prod.exists]
    constructor
    · intro hz
      exact ⟨‖z‖, dir z, hz, norm_mul_dir (norm_pos_iff.1 (hR.trans_le hz))⟩
    · rintro ⟨t, ζ, ht, rfl⟩
      rwa [norm_ofReal_mul_circle (hR.le.trans ht)]
  have hb : IsPreconnected (ball (0 : ℂ) R)ᶜ := by
    rw [h2]
    have : ConnectedSpace Circle :=
      Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact (isPreconnected_Ici.prod isPreconnected_univ).image _ (by fun_prop)
  have ho : IsPreconnected (inside J)ᶜ := by
    rw [h1]
    exact hJ.isConnected_outside.isPreconnected.closure
  refine IsPreconnected.union' ?_ ho hb
  by_contra hne
  apply not_isBounded_outside hJ.isCompact
  refine isBounded_ball.subset fun x hx => by_contra fun hxb => hne ⟨x, ?_, hxb⟩
  rw [h1]
  exact subset_closure hx

/-- A connected compact set inside a Jordan curve and in a round disc about the origin lies inside
a Jordan curve whose closed cell is inside the first curve and in the disc. -/
theorem exists_isJordanCurve_enclosing_inter_ball {K J : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected K) (hJ : IsJordanCurve J) (hKJ : K ⊆ inside J) {R : ℝ}
    (hKR : K ⊆ ball 0 R) :
    ∃ J' : Set ℂ, IsJordanCurve J' ∧ K ⊆ inside J' ∧ cell J' ⊆ inside J ∩ ball 0 R := by
  obtain ⟨a, ha⟩ := hKc.nonempty
  exact exists_isJordanCurve_enclosing hK hKc (hJ.isOpen_inside.inter isOpen_ball)
    (isBounded_ball.subset inter_subset_right)
    (isPreconnected_compl_inside_inter_ball hJ
      (lt_of_le_of_lt (norm_nonneg _) (mem_ball_zero_iff.1 (hKR ha))))
    (subset_inter hKJ hKR)

end StandardForms.NewtonPolygon
