import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Removing components of a stated tangle

If a closed set meets a tangle in a set that is also open in the tangle, every component lies
inside it or avoids it, and the components that avoid it form a stated tangle.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Loops and arcs numbered by injective maps form a band. -/
lemma IsTangleBand.select {n m n' m' : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc) {g : Fin n' → Fin n}
    (hg : Injective g) {f : Fin m' → Fin m} (hf : Injective f) :
    IsTangleBand (fun i => loop (g i)) fun i => arc (f i) :=
  { loops :=
      { smooth := fun i => h.loops.smooth (g i)
        periodic := fun i => h.loops.periodic (g i)
        injective := fun _ _ s t e => (h.loops.injective _ _ s t e).imp (fun e => hg e) id
        independent := fun i => h.loops.independent (g i) }
    smooth := fun i => h.smooth (f i)
    injective := fun _ _ s hs t ht e => (h.injective _ _ s hs t ht e).imp (fun e => hf e) id
    disjoint := fun i j => h.disjoint (g i) (f j)
    loop_height := fun i => h.loop_height (g i)
    arc_height := fun i => h.arc_height (f i)
    loop_interior := fun i => h.loop_interior (g i)
    arc_interior := fun i => h.arc_interior (f i)
    end_boundary := fun i => h.end_boundary (f i)
    transverse := fun i => h.transverse (f i)
    independent := fun i => h.independent (f i)
    vertical := fun i => h.vertical (f i)
    heights_ne := fun p q hpq => h.heights_ne (f p.1, p.2) (f q.1, q.2)
      fun e => hpq (Prod.ext (hf (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2) }

/-- The components of a tangle that avoid a closed set form a tangle, if near the tangle the set
is open. -/
theorem StatedTangle.exists_removal (T : StatedTangle F) {C U : Set (F × ℝ)} (hC : IsClosed C)
    (hU : IsOpen U) (h : ∀ p ∈ T.support, p.proj ∈ U ↔ p.proj ∈ C) :
    ∃ T' : StatedTangle F, T'.support = {p ∈ T.support | p.proj ∉ C} ∧
      T'.statedEnds = {e ∈ T.statedEnds | e.1 ∉ C} := by
  classical
  have hsplit : ∀ (γ : ℝ → FramedPoint F) (J : Set ℝ), IsPreconnected J →
      ContinuousOn (fun t => (γ t).proj) J → MapsTo γ J T.support →
      ∀ s ∈ J, ∀ t ∈ J, (γ s).proj ∉ C → (γ t).proj ∉ C := by
    intro γ J hJ hc hm s hs t ht hns hCt
    have hpre := hJ.image _ hc
    obtain ⟨x, ⟨u, hu, rfl⟩, hxU, hxC⟩ := hpre U Cᶜ hU hC.isOpen_compl (by
        rintro _ ⟨u, hu, rfl⟩
        exact (em ((γ u).proj ∈ C)).imp (h _ (hm hu)).2 id)
      ⟨_, mem_image_of_mem _ ht, (h _ (hm ht)).2 hCt⟩ ⟨_, mem_image_of_mem _ hs, hns⟩
    exact hxC ((h _ (hm hu)).1 hxU)
  have hproj : ∀ {γ : ℝ → FramedPoint F} {J : Set ℝ},
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ J → ContinuousOn (fun t => (γ t).proj) J :=
    fun hγ => (FiberBundle.continuous_proj _ _).comp_continuousOn hγ.continuousOn
  have hl : ∀ i t, ((T.loop i t).proj ∈ C ↔ (T.loop i 0).proj ∈ C) := fun i t => by
    have key := hsplit (T.loop i) univ isPreconnected_univ
      (hproj (T.isTangleBand.loops.smooth i).contMDiffOn)
      fun u _ => .inl (mem_iUnion.2 ⟨i, mem_range_self u⟩)
    exact not_iff_not.1 ⟨key t trivial 0 trivial, key 0 trivial t trivial⟩
  have ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((T.arc i t).proj ∈ C ↔ (T.arc i 0).proj ∈ C) :=
    fun i t ht => by
    have key := hsplit (T.arc i) (Icc 0 1) isPreconnected_Icc (hproj (T.isTangleBand.smooth i))
      fun u hu => .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hu⟩)
    exact not_iff_not.1 ⟨key t ht 0 (left_mem_Icc.2 zero_le_one),
      key 0 (left_mem_Icc.2 zero_le_one) t ht⟩
  let g := (Fintype.equivFin {i : Fin T.numLoops // (T.loop i 0).proj ∉ C}).symm
  let f := (Fintype.equivFin {i : Fin T.numArcs // (T.arc i 0).proj ∉ C}).symm
  refine ⟨{ numLoops := _, numArcs := _
            loop := fun i => T.loop (g i).1
            arc := fun i => T.arc (f i).1
            isTangleBand := T.isTangleBand.select (Subtype.val_injective.comp g.injective)
              (Subtype.val_injective.comp f.injective)
            state := fun p => T.state ((f p.1).1, p.2) }, ?_, ?_⟩
  · ext p
    simp only [Tangle.support, mem_union, mem_iUnion, mem_range, mem_image, mem_ofPred_eq]
    constructor
    · rintro (⟨i, t, rfl⟩ | ⟨i, t, ht, rfl⟩)
      · exact ⟨.inl ⟨_, t, rfl⟩, fun hp => (g i).2 ((hl _ t).1 hp)⟩
      · exact ⟨.inr ⟨_, t, ht, rfl⟩, fun hp => (f i).2 ((ha _ t ht).1 hp)⟩
    · rintro ⟨⟨i, t, rfl⟩ | ⟨i, t, ht, rfl⟩, hp⟩
      · exact .inl ⟨g.symm ⟨i, fun h0 => hp ((hl i t).2 h0)⟩, t,
          by rw [Equiv.apply_symm_apply]⟩
      · exact .inr ⟨f.symm ⟨i, fun h0 => hp ((ha i t ht).2 h0)⟩, t, ht,
          by rw [Equiv.apply_symm_apply]⟩
  · ext e
    simp only [StatedTangle.statedEnds, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, b⟩, rfl⟩
      exact ⟨⟨((f i).1, b), rfl⟩, fun hp => (f i).2 ((ha _ _ (endTime_mem b)).1 hp)⟩
    · rintro ⟨⟨⟨i, b⟩, rfl⟩, hp⟩
      refine ⟨(f.symm ⟨i, fun h0 => hp ((ha i _ (endTime_mem b)).2 h0)⟩, b), ?_⟩
      simp [Tangle.endPoint]

end Canon.Skein

end
