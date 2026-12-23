/-
The push of a loop frame as the end of an isotopy.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.IsotopyChain
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.LoopTurnIsotopy
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SupportLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TorusFrames

/-!
# The push of a loop frame

Let the cut surface of a cut be a surface glued to a four-pointed sphere, the first new point
lying at the point `0` of the sphere and the second on the other surface.  The double half turn of
the sphere is isotopic to the identity off the points `0` and `3`, so it gives mapping classes of
the cut surface and of the glued surface, and the latter is isotopic to the identity when the
marked points are forgotten.  On a connected surface of genus at most one it therefore carries
every non-separating cut to one chained with it by linked cuts.

## Main results

* `FarTopology.ConformalBlocks.isIsotopicToIdIn_glued`: the support of a lifted isotopy.
* `FarTopology.ConformalBlocks.exists_loopPush`: the push and the chain.
-/

open Set Function Filter Topology
open BordismB BordismB.MarkedSurface
open Port (IsIsotopicToIdIn)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **The support of a lifted isotopy**: a map of the glued surface lying over the end of an
isotopy in an open set which misses the two glued points is isotopic to the identity in the part
of the glued surface off the seam over that set. -/
theorem isIsotopicToIdIn_glued (G : S.Glueing p q c S') {g : S.surface.carrier → S.surface.carrier}
    {V : Set S.surface.carrier} (hV : IsOpen V)
    (hVpq : V ⊆ {(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ)
    (hg : IsIsotopicToIdIn (𝓡 2) V g) {h : S'.surface.carrier → S'.surface.carrier}
    (hc : Continuous h) (hh : ∀ y ∉ range G.seam, G.collapse (h y) = g (G.collapse y)) :
    IsIsotopicToIdIn (𝓡 2) ((range G.seam)ᶜ ∩ G.collapse ⁻¹' V) h := by
  classical
  have : Nonempty S'.surface.carrier := ⟨G.seam (S.ray p)⟩
  have hp : g p = p := hg.apply_of_notMem fun h => hVpq h (.inl rfl)
  have hbij := hg.bijective
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, K, hK, hKV, hΦK⟩ := hg
  set W : Set S'.surface.carrier := (range G.seam)ᶜ ∩ G.collapse ⁻¹' V
  have hWo : IsOpen W := G.contMDiffOn_collapse.continuousOn.isOpen_inter_preimage
    G.isClosed_range_seam.isOpen_compl hV
  have hinj : InjOn G.collapse W := G.bijOn_collapse.injOn.mono inter_subset_left
  set v := invFunOn G.collapse W
  have hv : ∀ {z}, z ∈ V → v z ∈ W ∧ G.collapse (v z) = z := fun {z} hz => by
    obtain ⟨a, ha, rfl⟩ := G.bijOn_collapse.surjOn (hVpq hz)
    exact ⟨invFunOn_mem ⟨a, ⟨ha, hz⟩, rfl⟩, invFunOn_eq ⟨a, ⟨ha, hz⟩, rfl⟩⟩
  have hvl : ∀ {z}, z ∈ V → ContMDiffAt (𝓡 2) (𝓡 2) ∞ v z := fun {z} hz => by
    obtain ⟨hm, he⟩ := hv hz
    rw [← he]
    exact (Manifold.isLocalDiffeomorphAt_invFunOn hWo hinj hm
      (isLocalDiffeomorphAt_collapse G hm.1)).contMDiffAt
  set K' := v '' K
  have hK' : IsCompact K' :=
    hK.image_of_continuousOn fun z hz => (hvl (hKV hz)).continuousAt.continuousWithinAt
  have hK'W : K' ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hv (hKV hz)).1
  let F : (S.surface.carrier → S.surface.carrier) → S'.surface.carrier → S'.surface.carrier :=
    fun f y => if y ∈ W then v (f (G.collapse y)) else y
  have hmaps : ∀ f : S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier, (∀ x ∉ K, f x = x) →
      ∀ {x}, x ∈ V → f x ∈ V := fun f hf {x} hx => by
    by_contra hn
    exact hn ((f.injective (hf _ fun h => hn (hKV h))).symm ▸ hx)
  have hFK : ∀ f : S.surface.carrier → S.surface.carrier, (∀ x ∉ K, f x = x) →
      ∀ y ∉ K', F f y = y := fun f hf y hy => by
    by_cases hW : y ∈ W
    · refine (if_pos hW).trans ?_
      have hl : v (G.collapse y) = y := hinj.leftInvOn_invFunOn hW
      rw [hf _ fun hk => hy ⟨_, hk, hl⟩, hl]
    · exact if_neg hW
  have hFW : ∀ f : S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier, (∀ x ∉ K, f x = x) →
      ∀ {y}, y ∈ W → F f y ∈ W ∧ G.collapse (F f y) = f (G.collapse y) := fun f hf {y} hy => by
    rw [show F f y = _ from if_pos hy]
    exact hv (hmaps f hf hy.2)
  have hinv : ∀ f f' : S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier, (∀ x ∉ K, f x = x) →
      (∀ x ∉ K, f' x = x) → (∀ x, f' (f x) = x) → ∀ y, F f' (F f y) = y := by
    intro f f' hf hf' hff y
    by_cases hy : y ∈ W
    · obtain ⟨h1, h2⟩ := hFW f hf hy
      obtain ⟨h3, h4⟩ := hFW f' hf' h1
      exact hinj h3 hy (by rw [h4, h2, hff])
    · rw [show F f y = y from if_neg hy, show F f' y = y from if_neg hy]
  have hsm : ∀ Θ : ℝ → S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × S.surface.carrier => Θ z.1 z.2) →
      (∀ t, ∀ x ∉ K, Θ t x = x) →
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
          fun z : ℝ × S'.surface.carrier => F (Θ z.1) z.2 := by
    intro Θ hΘ hΘK z
    by_cases hy : z.2 ∈ W
    · have hcl : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
          (fun z : ℝ × S'.surface.carrier => (z.1, G.collapse z.2)) z :=
        contMDiffAt_fst.prodMk ((G.contMDiffAt_collapse hy.1).comp z contMDiffAt_snd)
      have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun z : ℝ × S'.surface.carrier => v (Θ z.1 (G.collapse z.2))) z :=
        (hvl (hmaps _ (hΘK _) hy.2)).comp z (hΘ.contMDiffAt.comp z hcl)
      exact h1.congr_of_eventuallyEq (eventually_of_mem
        ((hWo.preimage continuous_snd).mem_nhds hy) fun w hw => if_pos hw)
    · exact contMDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem
        ((hK'.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hy (hK'W h))
          fun w hw => hFK _ (hΘK _) _ hw)
  have hΦK' : ∀ t, ∀ x ∉ K, (Φ t).symm x = x := fun t x hx => by
    conv_lhs => rw [← hΦK t x hx]
    exact (Φ t).symm_apply_apply x
  have h₁ := hsm Φ hΦ hΦK
  have h₂ := hsm (fun t => (Φ t).symm) hΦ' hΦK'
  refine ⟨fun t => ⟨⟨F (Φ t), F (Φ t).symm, hinv _ _ (hΦK t) (hΦK' t) (Φ t).symm_apply_apply,
      hinv _ _ (hΦK' t) (hΦK t) (Φ t).apply_symm_apply⟩,
      h₁.comp (contMDiff_const.prodMk contMDiff_id), h₂.comp (contMDiff_const.prodMk contMDiff_id)⟩,
    h₁, h₂, fun y => ?_, ?_, K', hK', hK'W, fun t => hFK _ (hΦK t)⟩
  · show F (Φ 0) y = y
    by_cases hy : y ∈ W
    · rw [show F (Φ 0) y = _ from if_pos hy, hΦ0]
      exact hinj.leftInvOn_invFunOn hy
    · exact if_neg hy
  · show F (Φ 1) = _
    refine Continuous.ext_on G.dense_compl_range_seam
      ((h₁.comp (contMDiff_const.prodMk contMDiff_id)).continuous) hc fun y hy => ?_
    have hys : h y ∉ range G.seam := fun hs => by
      have e := hh y hy
      rw [(G.mem_range_seam_iff _).1 hs, ← hp] at e
      exact G.bijOn_collapse.mapsTo hy (.inl (hbij.1 e).symm)
    by_cases hyW : y ∈ W
    · obtain ⟨h3, h4⟩ := hFW _ (hΦK 1) hyW
      exact G.bijOn_collapse.injOn h3.1 hys (by rw [hh y hy, h4])
    · refine (if_neg hyW).trans (G.bijOn_collapse.injOn hy hys ?_)
      rw [hh y hy, hΦK 1 _ fun hk => hyW ⟨hy, hKV hk⟩]

/-- An isotopy carried over by a diffeomorphism of surfaces. -/
theorem isIsotopicToIdIn_transport {Y T : MarkedSurface}
    (e : Y.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) {U : Set T.surface.carrier}
    {h : T.surface.carrier → T.surface.carrier} (hh : IsIsotopicToIdIn (𝓡 2) U h) :
    IsIsotopicToIdIn (𝓡 2) (e ⁻¹' U) (e.symm ∘ h ∘ e) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, K, hK, hKU, hΦK⟩ := hh
  refine ⟨fun t => (e.trans (Φ t)).trans e.symm,
    e.symm.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd))),
    e.symm.contMDiff.comp (hΦ'.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd))),
    fun x => ?_, rfl, e.symm '' K, hK.image e.symm.contMDiff.continuous, ?_, fun t x hx => ?_⟩
  · show e.symm (Φ 0 (e x)) = x
    rw [hΦ0, e.symm_apply_apply]
  · rintro _ ⟨x, hx, rfl⟩
    show e (e.symm x) ∈ U
    rw [e.apply_symm_apply]
    exact hKU hx
  · show e.symm (Φ t (e x)) = x
    rw [hΦK t (e x) fun h => hx ⟨_, h, e.symm_apply_apply x⟩, e.symm_apply_apply]

/-- **The push of two points round a cut, and the chain it gives.**  When the cut surface of `D` is
glued from a surface and the four-pointed sphere, with the first new point of `D` at the point `0`
and the second on the other surface, the double half turn of the sphere gives mapping classes of
the cut surface and of the glued surface, and on a connected surface of genus at most one it
carries every non-separating cut to one chained with it by linked cuts. -/
theorem exists_loopPush {U : MarkedSurface} [ConnectedSpace U.surface.carrier]
    (hU : HasRankLE 1 U) (D E : SurfaceCut U) [ConnectedSpace E.source.surface.carrier]
    {rest : MarkedSurface} (restPoint : rest.points)
    {o : Module.RaySpace (TangentSpace (𝓡 2)
        (rest.sumInl (standardSphere 4) restPoint :
          (rest.union (standardSphere 4)).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (rest.sumInr (standardSphere 4) (standardNumbering 4 3) :
          (rest.union (standardSphere 4)).surface.carrier))}
    (outer : (rest.union (standardSphere 4)).Glueing (rest.sumInl (standardSphere 4) restPoint)
      (rest.sumInr (standardSphere 4) (standardNumbering 4 3)) o D.source)
    (hfst : outer.collapse D.fst = Sum.inr (standardPoint 4 0))
    (hsnd : outer.collapse D.snd ∈ range Sum.inl) :
    ∃ (upper : Morphism.MarkedDiffeo D.target D.target)
      (lower : Morphism.MarkedDiffeo D.source D.source),
      D.glueing.IsGluedMorphism D.glueing ⟨Quot.mk _ lower, 0⟩ ⟨Quot.mk _ upper, 0⟩ ∧
      outer.IsGluedMorphism outer ⟨Quot.mk _ ((idDiffeo rest).sum loopTurn), 0⟩
        ⟨Quot.mk _ lower, 0⟩ ∧
      Relation.ReflTransGen IsLinked E (E.pullback (conjDiffeo D.diffeo upper)) := by
  set V : Set (rest.union (standardSphere 4)).surface.carrier :=
    Sum.inr '' ({standardPoint 4 0, standardPoint 4 3}ᶜ :
      Set (ClosedOrientedManifold.sphere 2).carrier)
  have hVo : IsOpen V :=
    isOpenMap_inr _ (Set.toFinite {standardPoint 4 0, standardPoint 4 3}).isClosed.isOpen_compl
  have hg : IsIsotopicToIdIn (𝓡 2) V ((idDiffeo rest).sum loopTurn).1 :=
    isIsotopicToIdIn_sum_right (A := rest.surface) isIsotopicToIdIn_loopTurn
  have hVpq : V ⊆ {((rest.sumInl (standardSphere 4) restPoint) :
      (rest.union (standardSphere 4)).surface.carrier),
      ((rest.sumInr (standardSphere 4) (standardNumbering 4 3)) :
        (rest.union (standardSphere 4)).surface.carrier)}ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ (h | h)
    · exact Sum.inr_ne_inl h
    · exact hx (.inr (Sum.inr_injective h))
  obtain ⟨lower, hlower, -, hl⟩ := exists_isotopic_lift outer _ (hg.mono hVpq)
  have hlI := isIsotopicToIdIn_glued outer hVo hVpq hg lower.1.continuous hl
  obtain ⟨upper, hupper, huI, -⟩ := exists_isotopic_lift D.glueing lower <| hlI.mono <| by
    rintro y ⟨-, x, hx, hxy⟩ (rfl | rfl)
    · exact hx (.inl (Sum.inr_injective (hxy.trans hfst)))
    · obtain ⟨z, hz⟩ := hsnd
      exact Sum.inr_ne_inl (hxy.trans hz.symm)
  refine ⟨upper, lower, hupper, hlower, ?_⟩
  have hc : IsIsotopicToIdIn (𝓡 2) univ (conjDiffeo D.diffeo upper).1 :=
    (isIsotopicToIdIn_transport D.diffeo.1 huI).mono (subset_univ _)
  obtain ⟨k, hk, -, hkr⟩ := hc.exists_inverse
  refine reflTransGen_isLinked_of_isotopic hU hk ?_
  show (fun y => (conjDiffeo D.diffeo upper).1.symm (E.diffeo.1.symm y)) ''
    range E.glueing.seam = _
  rw [← image_image (conjDiffeo D.diffeo upper).1.symm,
    show E.diffeo.1.symm '' range E.glueing.seam = E.curve from rfl]
  exact image_congr fun x _ => (conjDiffeo D.diffeo upper).1.injective
    (((conjDiffeo D.diffeo upper).1.apply_symm_apply x).trans (hkr x).symm)

end FarTopology.ConformalBlocks

end
