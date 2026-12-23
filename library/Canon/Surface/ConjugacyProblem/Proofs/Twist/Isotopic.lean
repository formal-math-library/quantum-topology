/-
Lines over homotopic curves and lifted homeomorphisms.
-/
import Canon.Lemmas.Surface.FlatCover.LiftStretch
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Crossing
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible.CurveMotion

/-!
# Lines over homotopic curves

A lift of an isotopy starting at the identity commutes with deck transformations.  So each line
has beside it a line over any homotopic curve with the same transformation up to inversion, which
no ends tell apart from it.

## Main results

* `NormalSurfaces.Conjugacy.exists_commuting_homeomorph`: lifted isotopies.
* `NormalSurfaces.Conjugacy.Line.exists_line_of_isHomotopicTo`: the line over a homotopic curve.
* `NormalSurfaces.Conjugacy.Line.exists_line_map`: images of lines.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Pointwise unitInterval

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] {E : Type} [TopologicalSpace E] {p : E → F}
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

/-- The end of a lifted isotopy is a homeomorphism which commutes with deck transformations. -/
theorem exists_commuting_homeomorph (hp : IsCoveringMap p) (hps : Surjective p)
    (h : I → F ≃ₜ F) (hc : Continuous fun q : I × F => h q.1 q.2)
    (h0 : h 0 = Homeomorph.refl F) :
    ∃ Ψ : E ≃ₜ E, (∀ u, p (Ψ u) = h 1 (p u)) ∧
      ∀ (g : deckTransformations p) u, Ψ (g • u) = g • Ψ u := by
  have hpc := hp.continuous
  let H : C(I × E, F) :=
    ⟨fun q => h q.1 (p q.2), hc.comp (continuous_fst.prodMk (hpc.comp continuous_snd))⟩
  let L := hp.liftHomotopy H (ContinuousMap.id E) fun u => by simp [H, h0]
  have hL : ∀ t u, p (L (t, u)) = h t (p u) := fun t u =>
    congrFun (hp.liftHomotopy_lifts H (ContinuousMap.id E) _) (t, u)
  have hL0 : ∀ u, L (0, u) = u := fun u => hp.liftHomotopy_zero H (ContinuousMap.id E) _ u
  obtain ⟨Φ, θ, hΦ, hθ⟩ :=
    (isQuotientCoveringMap_deckTransformations hp hps).exists_lift_homeomorph (h 1)
  obtain ⟨a⟩ := (inferInstance : Nonempty E)
  obtain ⟨d, hd⟩ := (isQuotientCoveringMap_deckTransformations hp hps).apply_eq_iff_mem_orbit.1
    (show p (L (1, a)) = p (Φ a) by rw [hL, hΦ])
  have heq : ∀ u, L (1, u) = d • Φ u := congrFun (hp.eq_of_comp_eq
    (g₁ := fun u => L (1, u)) (g₂ := fun u => d • Φ u) (by fun_prop)
    (d.1.continuous.comp Φ.continuous) (funext fun u => by
      show p (L (1, u)) = p (d • Φ u)
      rw [hL, show p (d • Φ u) = p (Φ u) from d.2 _, hΦ]) a hd.symm)
  refine ⟨Φ.trans d.1, fun u => ?_, fun g u => ?_⟩
  · show p (d • Φ u) = _
    rw [← heq, hL]
  · show d • Φ (g • u) = g • d • Φ u
    rw [← heq, ← heq]
    exact congrFun (hp.eq_of_comp_eq (g₁ := fun t => L (t, g • u))
      (g₂ := fun t => g • L (t, u)) (by fun_prop) (g.1.continuous.comp (by fun_prop))
      (funext fun t => by
        show p (L (t, g • u)) = p (g • L (t, u))
        rw [hL, show p (g • u) = p u from g.2 u,
          show p (g • L (t, u)) = p (L (t, u)) from g.2 _, hL]) 0 (by simp [hL0])) 1

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- An intertwining homeomorphism over a map carries a line to one over the image of its curve. -/
theorem Line.exists_line_map (L : Line p) (Ψ : E ≃ₜ E)
    (θ : deckTransformations p → deckTransformations p)
    (hθ : ∀ g u, Ψ (g • u) = θ g • Ψ u) {f : F → F} (hΨ : ∀ u, p (Ψ u) = f (p u))
    {a : SimpleClosedCurve (𝓡 2) F} (ha : ∀ t, a t = f (L.curve t)) :
    ∃ L' : Line p, L'.curve = a ∧ L'.range = Ψ '' L.range ∧ L'.elt = θ L.elt :=
  ⟨⟨a, ⟨fun t => Ψ (L.lift t), by fun_prop⟩, θ L.elt,
    fun t => by rw [ContinuousMap.coe_mk, hΨ, L.proj, ha],
    fun t => by show Ψ (L.lift (t + 1)) = _; rw [L.add_one, hθ]; rfl⟩,
    rfl, range_comp Ψ L.lift, rfl⟩

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F]

/-- **A line over a homotopic curve** with the same ends and the same transformation up to
inversion. -/
theorem Line.exists_line_of_isHomotopicTo (o : ManifoldOrientation (𝓡 2) F)
    (hp : IsCoveringMap p) (hps : Surjective p) (X : Line p)
    (hX : ∀ z, ¬ LoopHomotopic X.curve.toFun fun _ => z) {a : SimpleClosedCurve (𝓡 2) F}
    (ha : a.IsHomotopicTo X.curve) :
    ∃ X' : Line p, X'.curve = a ∧ (X'.elt = X.elt ∨ X'.elt = X.elt⁻¹) ∧
      ∀ g k : deckTransformations p, SameEnds X'.range g k ↔ SameEnds X.range g k := by
  obtain ⟨h, hc, h0, h1⟩ := SimpleClosedCurve.ambientIsotopic_iUnion_of_isHomotopicTo o
    (x := fun _ : Fin 1 => X.curve) (y := fun _ => a)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hX)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => ha.symm
  simp only [iUnion_const] at h1
  obtain ⟨Ψ, hΨ, hcomm⟩ := exists_commuting_homeomorph hp hps h hc h0
  obtain ⟨t₀, ht₀⟩ : h 1 (X.curve 0) ∈ a.range := h1 ▸ mem_image_of_mem _ (mem_range_self 0)
  obtain ⟨A, ⟨hA0, hA⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨a.toFun, a.contMDiff_toFun.continuous⟩ t₀ (Ψ (X.lift 0))
    (by rw [hΨ, X.proj]; exact ht₀.symm)
  have hAp : ∀ t, p (A t) = a t := congrFun hA
  obtain ⟨g', hg'⟩ := (isQuotientCoveringMap_deckTransformations hp hps).apply_eq_iff_mem_orbit.1
    (show p (A (t₀ + 1)) = p (A t₀) by rw [hAp, hAp, a.periodic t₀])
  let X' : Line p := ⟨a, A, g', hAp, congrFun (hp.eq_of_comp_eq (g₁ := fun t => A (t + 1))
    (g₂ := fun t => g' • A t) (by fun_prop) (g'.1.continuous.comp A.continuous)
    (funext fun t => by
      show p (A (t + 1)) = p (g' • A t)
      rw [show p (g' • A t) = p (A t) from g'.2 _, hAp, hAp, a.periodic t]) t₀ hg'.symm)⟩
  -- the two ranges correspond
  have hrange : X'.range = Ψ '' X.range := by
    refine Subset.antisymm ?_ ?_
    · have hsub : Ψ.symm '' X'.range ⊆ p ⁻¹' X.curve.range := by
        rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
        have : p (A t) ∈ h 1 '' X.curve.range := h1.symm ▸ hAp t ▸ mem_range_self t
        obtain ⟨z, hz, e⟩ := this
        rw [← Ψ.apply_symm_apply (A t), hΨ] at e
        rw [mem_preimage, ← (h 1).injective e]
        exact hz
      have := ((isPreconnected_range A.continuous).image _
        Ψ.symm.continuous.continuousOn).subset_connectedComponentIn
        ⟨_, ⟨t₀, rfl⟩, show Ψ.symm (A t₀) = X.lift 0 by rw [hA0, Ψ.symm_apply_apply]⟩ hsub
      rw [X.component_eq hp] at this
      exact fun u hu => ⟨Ψ.symm u, this (mem_image_of_mem _ hu), Ψ.apply_symm_apply u⟩
    · refine (((isPreconnected_range X.lift.continuous).image _
        Ψ.continuous.continuousOn).subset_connectedComponentIn (F := p ⁻¹' a.range)
          ⟨_, ⟨0, rfl⟩, rfl⟩ ?_).trans_eq ?_
      · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
        rw [mem_preimage, hΨ, X.proj, ← h1]
        exact mem_image_of_mem _ (mem_range_self t)
      · rw [← hA0]
        exact X'.component_eq hp t₀
  have hX' : ∀ z, ¬ LoopHomotopic X'.curve.toFun fun _ => z := ha.not_null hX
  refine ⟨X', rfl, ?_, fun g k => by
    rw [hrange]; exact sameEnds_map Ψ (MonoidHom.id _) hcomm⟩
  -- each transformation is a power of the other
  have hpow : ∀ (Y : Line p) (g : deckTransformations p), g • Y.range = Y.range →
      ∃ n : ℤ, g = Y.elt ^ n := fun Y g hg => by
    obtain ⟨t, ht⟩ := hg.subset (smul_mem_smul_set (mem_range_self (0 : ℝ)))
    obtain ⟨n, hn⟩ := Y.curve.injective_mod 0 t
      (by rw [← Y.proj, ← Y.proj, ht, show p (g • Y.lift 0) = p (Y.lift 0) from g.2 _])
    refine ⟨n, Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq g.1.continuous
      (Y.elt ^ n).1.continuous (funext fun y => (g.2 y).trans ((Y.elt ^ n).2 y).symm)
      (Y.lift 0) ?_)))⟩
    show g • Y.lift 0 = Y.elt ^ n • Y.lift 0
    rw [← Y.lift_add_int, ← ht, ← hn]
  have hkeep : ∀ g : deckTransformations p, g • Ψ '' X.range = Ψ '' (g • X.range) := fun g => by
    simp only [← Set.image_smul, Set.image_image, hcomm]
  obtain ⟨n, hn⟩ := hpow X' X.elt (by
    rw [hrange, hkeep, ← zpow_one X.elt, X.zpow_smul_range])
  obtain ⟨m, hm⟩ := hpow X X'.elt (Ψ.injective.image_injective (by
    rw [← hkeep, ← hrange, ← zpow_one X'.elt, X'.zpow_smul_range]))
  have hmn : n * m - 1 = 0 := SimpleClosedCurve.eq_zero_of_lift_periodic o hp hps hX' X'.lift
    X'.proj (x := 0) (by
      rw [X'.lift_add_int, zpow_sub, zpow_mul, ← hn, ← hm, zpow_one, mul_inv_cancel, one_smul])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (show n * m = 1 by omega) with rfl | rfl
  · exact .inl (by rw [hn, zpow_one])
  · exact .inr (by rw [hn, zpow_neg_one, inv_inv])

end NormalSurfaces.Conjugacy

end
