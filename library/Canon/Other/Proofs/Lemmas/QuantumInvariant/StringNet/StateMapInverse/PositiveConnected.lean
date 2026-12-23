import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart

/-!
# Positivity along connected sets

An injective continuous map of a connected open part of the plane into an oriented surface which
is positive at one point is positive at every point.
-/

open Filter Topology Set

noncomputable section

namespace Canon

/-- A continuous injection of a connected open set of the plane which preserves orientation at one
point preserves it at every point. -/
theorem IsPlaneOrientationPreservingAt.of_isPreconnected {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hV' : IsPreconnected V) (hc : ContinuousOn f V) (hi : InjOn f V) {p q : ℂ} (hp : p ∈ V)
    (hq : q ∈ V) (h : IsPlaneOrientationPreservingAt f p) :
    IsPlaneOrientationPreservingAt f q := by
  let c := (Complex.orthonormalBasisOneI.repr).toHomeomorph
  refine (hasLocalClass_iff_of_isPreconnected (U := c '' V) (c.isOpenMap _ hV)
    (hV'.image _ c.continuous.continuousOn) ?_ ?_ (mem_image_of_mem c hp)
    (mem_image_of_mem c hq)).1 h
  · refine c.continuous.comp_continuousOn (hc.comp c.symm.continuous.continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩
    show c.symm (c x) ∈ V
    rwa [c.symm_apply_apply]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    replace e : f (c.symm (c x)) = f (c.symm (c y)) := c.injective e
    rw [c.symm_apply_apply, c.symm_apply_apply] at e
    exact congrArg c (hi hx hy e)

namespace SurfaceOrientation

variable {S : Type*} [TopologicalSpace S] {o : SurfaceOrientation S}

/-- The inverse of a chart of the orientation is positive. -/
theorem isPositiveAt_symm_chart {e : OpenPartialHomeomorph S ℂ} (he : e ∈ o.charts) {x : S}
    (hx : x ∈ e.source) (hint : x ∈ manifoldInterior 2 S) : o.IsPositiveAt e.symm (e x) :=
  ⟨by rwa [e.left_inv hx], e.continuousAt_symm (e.map_source hx), fun e' he' hx' =>
    o.compatible e he e' he' x ⟨hx, by rwa [e.left_inv hx] at hx'⟩⟩

/-- A continuous injection of a connected open set of the plane into a surface without boundary
which is positive at one point is positive at every point. -/
theorem IsPositiveAt.of_isPreconnected {h : ℂ → S} {V : Set ℂ} (hV : IsOpen V)
    (hV' : IsPreconnected V) (hc : ContinuousOn h V) (hi : InjOn h V)
    (hint : ∀ z ∈ V, h z ∈ manifoldInterior 2 S) {p q : ℂ} (hp : p ∈ V) (hq : q ∈ V)
    (hh : o.IsPositiveAt h p) : o.IsPositiveAt h q := by
  refine (hV'.induction₂ (fun a b => o.IsPositiveAt h a ↔ o.IsPositiveAt h b) (fun a ha => ?_)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) hp hq).1 hh
  obtain ⟨e, he, hea⟩ := o.exists_chart _ (hint a ha)
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.1
    ((hc.isOpen_inter_preimage hV e.open_source).mem_nhds ⟨ha, hea⟩)
  have hc' : ContinuousOn (e ∘ h) (Metric.ball a R) :=
    e.continuousOn.comp (hc.mono fun z hz => (hsub hz).1) fun z hz => (hsub hz).2
  have hi' : InjOn (e ∘ h) (Metric.ball a R) := fun x hx y hy exy =>
    hi (hsub hx).1 (hsub hy).1 (e.injOn (hsub hx).2 (hsub hy).2 exy)
  have key : ∀ x ∈ Metric.ball a R, ∀ y ∈ Metric.ball a R, o.IsPositiveAt h x →
      o.IsPositiveAt h y := by
    intro x hx y hy hpos
    have hy' := (hsub hy).2
    have hpres := IsPlaneOrientationPreservingAt.of_isPreconnected Metric.isOpen_ball
      (convex_ball a R).isPreconnected hc' hi' hx hy (hpos.2.2 e he (hsub hx).2)
    refine ((isPositiveAt_symm_chart (o := o) he hy' (hint y (hsub hy).1)).comp hpres
      (hc'.continuousAt (Metric.isOpen_ball.mem_nhds hy))
      (e.open_target.mem_nhds (e.map_source hy')) e.continuousOn_symm e.symm.injOn).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact e.left_inv (hsub hz).2
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hR)] with b hb
  exact ⟨key a (Metric.mem_ball_self hR) b hb, key b hb a (Metric.mem_ball_self hR)⟩

end SurfaceOrientation

end Canon
