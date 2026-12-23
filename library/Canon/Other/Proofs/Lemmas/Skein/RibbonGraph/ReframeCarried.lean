import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Reframe

/-!
# A deformation of framings is carrying by the identity

A smooth family of framing fields of a ribbon graph in a vector space, from its own, carries the
graph by the identity onto the graph with the last fields.

## Main results

* `Canon.EmbeddedRibbonGraph.isCarriedBy_id_reframe`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth family of framing fields, from the framing, carries the graph by the identity onto
the graph with the last fields. -/
theorem isCarriedBy_id_reframe (T : EmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E)
    {W : ℝ → T.Strand → ℝ → E} (hW : ∀ u, T.IsFramingField (W u))
    (hs : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => W p.1 a p.2) (univ ×ˢ T.domain a))
    (h0 : ∀ a, ∀ t ∈ T.domain a, W 0 a t = (T.band a t).2) :
    IsCarriedBy id T (T.reframe (hW 1)) := by
  have hbs : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E).tangent ∞
      (fun p : ℝ × ℝ => (⟨T.curve a p.2, W p.1 a p.2⟩ : TangentBundle 𝓘(ℝ, E) E))
      (univ ×ˢ T.domain a) := fun a p hp => by
    have hb : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞ (T.band a) (T.domain a) := by
      rcases a with i | i
      exacts [(T.isFramedLinkBand.smooth i).contMDiffOn, T.smooth_edge i]
    exact contMDiffWithinAt_framedPoint ((hb p.2 hp.2).comp p
      contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt fun _ hq => hq.2) (hs a p hp)
  have hd0 : ∀ x w : E, (differential 𝓘(ℝ, E) 𝓘(ℝ, E) id x w : E) = w := fun x w => by
    rw [differential, mfderiv_id]
    rfl
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun c => ⟨id, contDiff_id, bijOn_id _, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun i => ⟨CircleReparam.id, fun p => ⟨T.curve (.inl i) p.2, W p.1 (.inl i) p.2⟩,
      ⟨fun _ _ => rfl, (hbs (.inl i)).mono (prod_mono (subset_univ _) subset_rfl),
        fun u _ t ht => ⟨rfl, (hW u).independent (.inl i) t ht⟩,
        fun t ht => ⟨(h0 (.inl i) t ht).trans (hd0 _ _).symm, rfl⟩, fun _ _ _ h => h.elim⟩,
      fun u t => ?_⟩,
    fun i => ⟨IntervalReparam.id, fun p => ⟨T.curve (.inr i) p.2, W p.1 (.inr i) p.2⟩,
      fun _ _ => rfl, (hbs (.inr i)).mono (prod_mono (subset_univ _) subset_rfl),
      fun u _ t ht => ⟨rfl, (hW u).independent (.inr i) t ht⟩,
      fun t ht => ⟨(h0 (.inr i) t ht).trans (hd0 _ _).symm, rfl⟩,
      fun u _ t ht => ⟨1, one_pos, ?_⟩⟩⟩
  · show (⟨(T.loop i (t + 1)).proj, W u (.inl i) (t + 1)⟩ : TangentBundle 𝓘(ℝ, E) E) = _
    rw [(hW u).periodic i t, T.isFramedLinkBand.periodic i t]
    rfl
  · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
      rcases ht with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
    refine Eq.trans ?_ (one_smul ℝ _).symm
    exact ((hW u).ends i b).trans ((hW 0).ends i b).symm

end Canon.EmbeddedRibbonGraph

end
