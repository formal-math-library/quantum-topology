/-
Tests of the orientation of a gluing.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Published2.Bordism.GlueOrientation

/-!
# Tests of `Canon.Published2.Bordism.GlueOrientation`

Away from the common boundary the maps of both pieces into the gluing preserve orientation, and
no other orientation has this property.  It is the orientation of the glued bordism.  The order of
source and target matters: if the common boundary has a point, no orientation extends that of the
first piece and the opposite of that of the second.  Two discs with opposite orientations have a
glued orientation, which is that of a sphere.
-/

namespace Published2.BordismGlueOrientationSanity

open BordismB Set
open scoped Manifold ContDiff

variable {m : ℕ} {M N P : ClosedOrientedManifold m} (W₁ : BordismB M N) (W₂ : BordismB N P)

/-- It is the orientation of the glued bordism. -/
theorem glueOrientation_eq : Bordism.glueOrientation W₁ W₂ = (glue W₁ W₂).orientation :=
  rfl

/-- It extends the orientation of the first piece. -/
theorem preservesAt_glueInl (w : W₁.carrier) (hw : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0}) :
    W₁.orientation.PreservesAt (Bordism.glueOrientation W₁ W₂) (glueInl W₁ W₂) w :=
  BordismB.preservesAt_glueInl W₁ W₂ w hw

/-- It extends the orientation of the second piece. -/
theorem preservesAt_glueInr (w : W₂.carrier) (hw : w ∉ W₂.inCollar '' {p | p.1.1 0 = 0}) :
    W₂.orientation.PreservesAt (Bordism.glueOrientation W₁ W₂) (glueInr W₁ W₂) w :=
  BordismB.preservesAt_glueInr W₁ W₂ w hw

/-- No other orientation extends those of the two pieces. -/
theorem eq_glueOrientation {o : Manifold.Orientation (𝓡∂ (m + 1)) (GlueCarrier W₁ W₂)}
    (h₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      W₁.orientation.PreservesAt o (glueInl W₁ W₂) w)
    (h₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      W₂.orientation.PreservesAt o (glueInr W₁ W₂) w) : o = Bordism.glueOrientation W₁ W₂ :=
  BordismB.eq_glueOrientation W₁ W₂ h₁ h₂

/-- If the common boundary has a point, no orientation extends that of the first piece and the
opposite of that of the second. -/
theorem not_exists_opposite [hN : Nonempty N.carrier] :
    ¬ ∃ o : Manifold.Orientation (𝓡∂ (m + 1)) (GlueCarrier W₁ W₂),
      (∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
        W₁.orientation.PreservesAt o (glueInl W₁ W₂) w) ∧
      ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
        W₂.orientation.PreservesAt (-o) (glueInr W₁ W₂) w := by
  rintro ⟨o, h₁, h₂⟩
  obtain ⟨y⟩ := hN
  have hbij (x : GlueCarrier W₁ W₂) : Function.Bijective
      (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (id : GlueCarrier W₁ W₂ → _) x) := by
    rw [mfderiv_id]
    exact Function.bijective_id
  have hpos : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact self_mem_Ici
  have hcol : Continuous fun t : ℝ => (Manifold.halfLineMk t, y) :=
    Manifold.continuous_halfLineMk.prodMk continuous_const
  have hmk {t : ℝ} (ht : 0 < t) : (Manifold.halfLineMk t).1 0 ≠ 0 := by
    simpa [Manifold.halfLineMk] using ht
  have hl : (Bordism.glueOrientation W₁ W₂).PreservesAt o id
      (glueInl W₁ W₂ (W₁.outCollar (Manifold.halfLineMk 0, y))) := by
    refine Manifold.Orientation.preservesAt_of_mem_closure contMDiffAt_id (hbij _) ?_
    refine map_mem_closure (f := fun t => glueInl W₁ W₂ (W₁.outCollar (Manifold.halfLineMk t, y)))
      ((continuous_glueInl W₁ W₂).comp (W₁.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        hcol)) hpos fun t ht => ?_
    have hw : W₁.outCollar (Manifold.halfLineMk t, y) ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp, h⟩
      rw [W₁.injective_outCollar h] at hp
      exact hmk ht hp
    exact (preservesAt_glueInl W₁ W₂ _ hw).of_comp_right (h₁ _ hw) mdifferentiableAt_id
      ((isLocalDiffeomorphAt_glueInl W₁ W₂ _ hw).mdifferentiableAt (by simp))
  have hr : (Bordism.glueOrientation W₁ W₂).PreservesAt (-o) id
      (glueInr W₁ W₂ (W₂.inCollar (Manifold.halfLineMk 0, y))) := by
    refine Manifold.Orientation.preservesAt_of_mem_closure contMDiffAt_id (hbij _) ?_
    refine map_mem_closure (f := fun t => glueInr W₁ W₂ (W₂.inCollar (Manifold.halfLineMk t, y)))
      ((continuous_glueInr W₁ W₂).comp (W₂.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
        hcol)) hpos fun t ht => ?_
    have hw : W₂.inCollar (Manifold.halfLineMk t, y) ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp, h⟩
      rw [W₂.injective_inCollar h] at hp
      exact hmk ht hp
    exact (preservesAt_glueInr W₁ W₂ _ hw).of_comp_right (h₂ _ hw) mdifferentiableAt_id
      ((isLocalDiffeomorphAt_glueInr W₁ W₂ _ hw).mdifferentiableAt (by simp))
  rw [← (glueInl_eq_glueInr_iff W₁ W₂ _ _).2 ⟨y, rfl, rfl⟩] at hr
  exact hl.not_neg hr

/-- Two discs with opposite orientations, glued along the circle, have an orientation which extends
both. -/
theorem preservesAt_disc (w : disc.carrier) (hw : w ∉ disc.outCollar '' {p | p.1.1 0 = 0}) :
    disc.orientation.PreservesAt (Bordism.glueOrientation disc disc.reverse)
      (glueInl disc disc.reverse) w :=
  preservesAt_glueInl disc disc.reverse w hw

end Published2.BordismGlueOrientationSanity
