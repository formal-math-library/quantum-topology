import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension
import Canon.Other.Proofs.Lemmas.Topology.Plane.Separation

/-!
# A Jordan curve bounds only one disc

Two embedded closed discs in the plane with the same boundary curve have the same image, when one of
them is cut out by a homeomorphism of the plane. For the unit circle this is Eilenberg's criterion:
a point of the open disc missed by the embedded disc would be joined to a point far away outside
the circle. By the same criterion no complementary domain of an embedded disc is bounded.
-/

noncomputable section

open Complex Set Metric Function

namespace Canon

/-- An embedded closed disc whose boundary is the unit circle is the closed unit disc. -/
theorem image_closedBall_of_image_sphere {k : ℂ → ℂ} (hc : ContinuousOn k (closedBall 0 1))
    (hi : InjOn k (closedBall 0 1)) (hs : k '' sphere 0 1 = sphere 0 1) :
    k '' closedBall 0 1 = closedBall 0 1 := by
  have hK : IsCompact (k '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn hc
  have hsK : sphere (0 : ℂ) 1 ⊆ k '' closedBall 0 1 :=
    hs ▸ image_mono sphere_subset_closedBall
  have hball : ball (0 : ℂ) 1 ⊆ k '' closedBall 0 1 := by
    intro a ha
    by_contra haK
    obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨b, hb⟩ : ∃ b : ℂ, max C 1 < ‖b‖ := by
      refine ⟨((max C 1 + 1 : ℝ) : ℂ), ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [le_max_right C (1 : ℝ)])]
      linarith
    have hbK : b ∉ k '' closedBall 0 1 := fun h ↦
      (mem_closedBall_zero_iff.1 (hC h)).not_gt ((le_max_left _ _).trans_lt hb)
    obtain ⟨θ, hθ, he⟩ := hasLogOn_of_convex (f := fun x ↦ (k x - a) / (k x - b))
      (convex_closedBall (0 : ℂ) 1)
      ((hc.sub continuousOn_const).div (hc.sub continuousOn_const) fun x hx ↦
        sub_ne_zero.2 fun h ↦ hbK ⟨x, hx, h⟩)
      fun x hx ↦ div_ne_zero (sub_ne_zero.2 fun h ↦ haK ⟨x, hx, h⟩)
        (sub_ne_zero.2 fun h ↦ hbK ⟨x, hx, h⟩)
    have hlog : HasLogOn (fun z ↦ (z - a) / (z - b)) (sphere (0 : ℂ) 1) :=
      HasLogOn.mono ⟨θ ∘ invFunOn k (closedBall 0 1),
        hθ.comp (continuousOn_invFunOn (isCompact_closedBall _ _) hc hi)
          (fun z hz ↦ invFunOn_mem hz), fun z hz ↦ by
          rw [comp_apply, he _ (invFunOn_mem hz)]
          simp only [invFunOn_eq hz]⟩ hsK
    have hbS : b ∈ (sphere (0 : ℂ) 1)ᶜ := fun h ↦ hbK (hsK h)
    have heq := connectedComponentIn_eq_of_hasLogOn (isCompact_sphere _ _)
      (fun h ↦ haK (hsK h)) hbS hlog
    have hsub : connectedComponentIn (sphere (0 : ℂ) 1)ᶜ a ⊆ ball 0 1 :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
        isClosed_closedBall.isOpen_compl (disjoint_compl_right.mono_left ball_subset_closedBall)
        (fun x hx ↦ (lt_or_ge ‖x‖ 1).imp mem_ball_zero_iff.2 fun h ↦ fun h' ↦
          connectedComponentIn_subset _ _ hx
            (mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 h').antisymm h)))
        ⟨a, mem_connectedComponentIn fun h ↦ haK (hsK h), ha⟩
    exact (mem_ball_zero_iff.1 (hsub (heq ▸ mem_connectedComponentIn hbS))).not_ge
      ((le_max_right _ _).trans hb.le)
  have hdisj : ∀ x ∈ ball (0 : ℂ) 1, ‖k x‖ ≠ 1 := fun x hx h ↦ by
    obtain ⟨y, hy, hyx⟩ := hs.symm ▸ mem_sphere_zero_iff_norm.2 h
    rw [hi (sphere_subset_closedBall hy) (ball_subset_closedBall hx) hyx] at hy
    exact (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 hy)
  have hin : k '' ball 0 1 ⊆ ball 0 1 := by
    refine ((convex_ball (0 : ℂ) 1).isPreconnected.image _
      (hc.mono ball_subset_closedBall)).subset_left_of_subset_union isOpen_ball
      isClosed_closedBall.isOpen_compl (disjoint_compl_right.mono_left ball_subset_closedBall) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases (hdisj x hx).lt_or_gt with h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · exact Or.inr fun h' ↦ (mem_closedBall_zero_iff.1 h').not_gt h
    · obtain ⟨x, hx, hx0⟩ := hball (mem_ball_self one_pos)
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
      · exact ⟨0, ⟨x, mem_ball_zero_iff.2 h, hx0⟩, mem_ball_self one_pos⟩
      · have : k x ∈ sphere (0 : ℂ) 1 := hs ▸ mem_image_of_mem k (mem_sphere_zero_iff_norm.2 h)
        simp [hx0] at this
  refine Subset.antisymm ?_ fun a ha ↦ ?_
  · rw [← ball_union_sphere, image_union, hs]
    exact union_subset_union_left _ hin
  · rcases (mem_closedBall_zero_iff.1 ha).lt_or_eq with h | h
    · exact hball (mem_ball_zero_iff.2 h)
    · exact hsK (mem_sphere_zero_iff_norm.2 h)

/-- An embedded closed disc with the same boundary curve as the image of the unit disc under a
homeomorphism of the plane is that image. -/
theorem image_closedBall_eq_of_image_sphere (g : ℂ ≃ₜ ℂ) {F : ℂ → ℂ}
    (hc : ContinuousOn F (closedBall 0 1)) (hi : InjOn F (closedBall 0 1))
    (hs : F '' sphere 0 1 = g '' sphere 0 1) : F '' closedBall 0 1 = g '' closedBall 0 1 := by
  have h : (g.symm ∘ F) '' closedBall 0 1 = closedBall 0 1 :=
    image_closedBall_of_image_sphere (g.symm.continuous.comp_continuousOn hc)
      (g.symm.injective.comp_injOn hi) (by rw [image_comp, hs, ← image_comp]; simp)
  conv_rhs => rw [← h]
  simp [image_image]

/-- An embedded closed disc has no bounded complementary domain. -/
theorem not_isBounded_connectedComponentIn_compl_image_closedBall {P : ℂ → ℂ}
    (hc : ContinuousOn P (closedBall 0 1)) (hi : InjOn P (closedBall 0 1)) {a : ℂ}
    (ha : a ∉ P '' closedBall 0 1) :
    ¬ Bornology.IsBounded (connectedComponentIn (P '' closedBall 0 1)ᶜ a) := by
  intro hbd
  have hK : IsCompact (P '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn hc
  obtain ⟨b, hb⟩ := nonempty_compl.2 fun h ↦
    NormedSpace.unbounded_univ ℝ ℂ (h ▸ hbd.union hK.isBounded)
  rw [mem_compl_iff, mem_union, not_or] at hb
  obtain ⟨θ, hθ, he⟩ := hasLogOn_of_convex (f := fun x ↦ (P x - a) / (P x - b))
    (convex_closedBall (0 : ℂ) 1)
    ((hc.sub continuousOn_const).div (hc.sub continuousOn_const) fun x hx ↦
      sub_ne_zero.2 fun h ↦ hb.2 ⟨x, hx, h⟩)
    fun x hx ↦ div_ne_zero (sub_ne_zero.2 fun h ↦ ha ⟨x, hx, h⟩)
      (sub_ne_zero.2 fun h ↦ hb.2 ⟨x, hx, h⟩)
  have hlog : HasLogOn (fun z ↦ (z - a) / (z - b)) (P '' closedBall 0 1) :=
    ⟨θ ∘ invFunOn P (closedBall 0 1),
      hθ.comp (continuousOn_invFunOn (isCompact_closedBall _ _) hc hi)
        (fun z hz ↦ invFunOn_mem hz), fun z hz ↦ by
        rw [comp_apply, he _ (invFunOn_mem hz)]
        simp only [invFunOn_eq hz]⟩
  exact hb.1 ((connectedComponentIn_eq_of_hasLogOn hK ha hb.2 hlog).symm ▸
    mem_connectedComponentIn hb.2)

end Canon

end
