/-
The homeomorphism between the spaces of two handle cobordisms over compatible homeomorphisms.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Basic
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.DiscDiffeomorph

/-!
# Handle spaces are natural

Compatible homeomorphisms of a surface to be glued and of the glued surface, read in smooth models,
give a homeomorphism of the spaces of two handle cobordisms which commutes with the maps from the
cylinders.  It is regular where those maps are, and respects the collars near the marked points.

## Main results

* `BordismPresentation.ModularFunctor.exists_homeomorph_of_eq_iff`.
* `BordismPresentation.ModularFunctor.IsHandleMap.exists_homeomorph`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Metric Set Filter Function Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Surjections of compact spaces onto Hausdorff spaces with the same identifications up to a
homeomorphism of their sources have homeomorphic targets. -/
theorem exists_homeomorph_of_eq_iff {K K' W W' : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace K'] [CompactSpace K'] [TopologicalSpace W] [T2Space W] [TopologicalSpace W']
    [T2Space W'] {p : K → W} {p' : K' → W'} (hp : Continuous p) (hp' : Continuous p')
    (hs : Surjective p) (hs' : Surjective p') (h : K ≃ₜ K')
    (hiff : ∀ x y, p x = p y ↔ p' (h x) = p' (h y)) :
    ∃ F : W ≃ₜ W', ∀ x, F (p x) = p' (h x) := by
  have hq : IsQuotientMap p := hp.isClosedMap.isQuotientMap hp hs
  have : CompactSpace W := hs.compactSpace hp
  let f : W → W' := fun w => p' (h (surjInv hs w))
  have hf : ∀ x, f (p x) = p' (h x) := fun x => (hiff _ _).1 (surjInv_eq hs (p x))
  have hfc : Continuous f := hq.continuous_iff.2 <| by
    rw [show f ∘ p = p' ∘ h from funext hf]
    exact hp'.comp h.continuous
  have hfb : Bijective f := by
    refine ⟨fun u v e => ?_, fun w' => ?_⟩
    · obtain ⟨x, rfl⟩ := hs u
      obtain ⟨y, rfl⟩ := hs v
      rw [hf, hf] at e
      exact (hiff x y).2 e
    · obtain ⟨k, rfl⟩ := hs' w'
      exact ⟨p (h.symm k), by rw [hf, h.apply_symm_apply]⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc, hf⟩

/-- A homeomorphism respecting the discs takes the surface into the surface. -/
theorem mapsTo_body {S T : ParametrizedSurface} {σ : S.index ≃ T.index} (h : DiscHomeo σ) :
    MapsTo h.1 S.body T.body := by
  intro x hx hmem
  obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 hmem
  obtain ⟨i, rfl⟩ := σ.surjective j
  rw [← h.2.2 i z (ball_subset_closedBall hz)] at he
  exact hx (mem_iUnion.2 ⟨i, z, hz, h.1.injective he⟩)

variable {S S' T T' : ParametrizedSurface} {a b : S.index} {a' b' : S'.index}
  {G : Gluing S a b T} {G' : Gluing S' a' b' T'} {X : SmoothModel S} {X' : SmoothModel S'}
  {Y : SmoothModel T} {Y' : SmoothModel T'} {B : BordismB X.surface Y.surface}
  {B' : BordismB X'.surface Y'.surface} {q : X.surface.carrier × ℝ → B.carrier}
  {q' : X'.surface.carrier × ℝ → B'.carrier} {r r' : ℝ}

variable (X X') in
/-- A homeomorphism of extended surfaces read in two models. -/
def readHomeo {σ : S.index ≃ S'.index} (h : DiscHomeo σ) :
    X.surface.carrier ≃ₜ X'.surface.carrier :=
  (X.homeo.symm.trans h.1).trans X'.homeo

/-- Read in the models it takes disc to disc. -/
theorem readHomeo_disc {σ : S.index ≃ S'.index} (h : DiscHomeo σ) (i : S.index) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : readHomeo X X' h (X.disc i z) = X'.disc (σ i) z :=
  X.read_disc X' h i hz

/-- Read in the models it keeps the corresponding points of two discs corresponding. -/
theorem capPair_readHomeo_iff {σ : S.index ≃ S'.index} (h : DiscHomeo σ) (ha : σ a = a')
    (hb : σ b = b') (x y : X.surface.carrier) :
    CapPair X' a' b' (readHomeo X X' h x) (readHomeo X X' h y) ↔ CapPair X a b x y := by
  have hr : ∀ z ∈ closedBall (0 : ℂ) 1, seamReflection z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    simpa [seamReflection] using hz
  constructor
  · rintro ⟨z, hz, hx, hy⟩
    rw [← ha, ← readHomeo_disc h a hz] at hx
    rw [← hb, ← readHomeo_disc h b (hr z hz)] at hy
    exact ⟨z, hz, (readHomeo X X' h).injective hx, (readHomeo X X' h).injective hy⟩
  · rintro ⟨z, hz, rfl, rfl⟩
    exact ⟨z, hz, ha ▸ readHomeo_disc h a hz, hb ▸ readHomeo_disc h b (hr z hz)⟩

/-- **Handle spaces are natural.**  Compatible homeomorphisms give a homeomorphism of the spaces
which commutes with the maps from the cylinders. -/
theorem IsHandleMap.exists_homeomorph (hq : IsHandleMap G X Y B q r)
    (hq' : IsHandleMap G' X' Y' B' q' r') {σ : S.index ≃ S'.index} (h : DiscHomeo σ)
    (ha : σ a = a') (hb : σ b = b') :
    ∃ F : B.carrier ≃ₜ B'.carrier,
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, F (q (x, t)) = q' (readHomeo X X' h x, t) := by
  have hc : ∀ {S : ParametrizedSurface} {X : SmoothModel S} {Z : Type} [TopologicalSpace Z]
      {q : X.surface.carrier × ℝ → Z}, ContinuousOn q (univ ×ˢ Icc 0 1) →
      Continuous fun p : X.surface.carrier × Icc (0 : ℝ) 1 => q (p.1, p.2) :=
    fun hq => hq.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p => ⟨trivial, p.2.2⟩
  obtain ⟨F, hF⟩ := exists_homeomorph_of_eq_iff
    (p := fun p : X.surface.carrier × Icc (0 : ℝ) 1 => q (p.1, p.2))
    (p' := fun p : X'.surface.carrier × Icc (0 : ℝ) 1 => q' (p.1, p.2))
    (hc hq.continuousOn) (hc hq'.continuousOn)
    (fun w => by
      obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hq.surjOn (mem_univ w)
      exact ⟨(x, ⟨t, ht⟩), rfl⟩)
    (fun w => by
      obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hq'.surjOn (mem_univ w)
      exact ⟨(x, ⟨t, ht⟩), rfl⟩)
    ((readHomeo X X' h).prodCongr (Homeomorph.refl _))
    (fun u v => by
      rw [hq.eq_iff _ ⟨trivial, u.2.2⟩ _ ⟨trivial, v.2.2⟩,
        hq'.eq_iff _ ⟨trivial, u.2.2⟩ _ ⟨trivial, v.2.2⟩]
      simp only [Homeomorph.coe_prodCongr, Prod.map, Prod.ext_iff, Homeomorph.refl_apply,
        (readHomeo X X' h).injective.eq_iff, capPair_readHomeo_iff h ha hb]
      rfl)
  exact ⟨F, fun x t ht => hF (x, ⟨t, ht⟩)⟩

/-- The bottom of a handle space is carried by the homeomorphism read in the models. -/
theorem IsHandleMap.apply_inEnd (hq : IsHandleMap G X Y B q r)
    (hq' : IsHandleMap G' X' Y' B' q' r') {σ : S.index ≃ S'.index} {h : DiscHomeo σ}
    {F : B.carrier → B'.carrier}
    (hF : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, F (q (x, t)) = q' (readHomeo X X' h x, t))
    (x : X.surface.carrier) : F (B.inEnd x) = B'.inEnd (readHomeo X X' h x) := by
  rw [← hq.bottom, hF x 0 ⟨le_rfl, zero_le_one⟩, hq'.bottom]

/-- The top of a handle space is carried by the homeomorphism of the glued surfaces. -/
theorem IsHandleMap.apply_outEnd (hq : IsHandleMap G X Y B q r)
    (hq' : IsHandleMap G' X' Y' B' q' r') {σ : S.index ≃ S'.index} {h : DiscHomeo σ}
    {τ : T.index ≃ T'.index} {k : DiscHomeo τ}
    (hk : ∀ x ∈ S.body, k.1 (G.toFun x) = G'.toFun (h.1 x))
    (hkeep : ∀ j, σ (G.keep j) = G'.keep (τ j)) {F : B.carrier → B'.carrier}
    (hF : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, F (q (x, t)) = q' (readHomeo X X' h x, t))
    (y : Y.surface.carrier) : F (B.outEnd y) = B'.outEnd (readHomeo Y Y' k y) := by
  obtain ⟨y₀, rfl⟩ := Y.homeo.surjective y
  by_cases hy : y₀ ∈ T.body
  · rw [← G.image_body] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have e : readHomeo X X' h (X.homeo x) = X'.homeo (h.1 x) := by simp [readHomeo]
    rw [← hq.top_body x hx, hF _ 1 ⟨zero_le_one, le_rfl⟩, e,
      hq'.top_body _ (mapsTo_body h hx), ← hk x hx]
    simp [readHomeo]
  · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
    have hz' := ball_subset_closedBall hz
    show F (B.outEnd (Y.disc j z)) = B'.outEnd (readHomeo Y Y' k (Y.disc j z))
    rw [readHomeo_disc k j hz', ← hq.top_disc j z hz', hF _ 1 ⟨zero_le_one, le_rfl⟩,
      readHomeo_disc h _ hz', hkeep, hq'.top_disc _ z hz']

/-- Every component of a handle space meets the incoming end. -/
theorem IsHandleMap.exists_inEnd_mem_connectedComponent (hq : IsHandleMap G X Y B q r)
    (w : B.carrier) : ∃ x, B.inEnd x ∈ connectedComponent w := by
  obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hq.surjOn (mem_univ w)
  refine ⟨x, ?_⟩
  have hpre : IsPreconnected ((fun s => q (x, s)) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (hq.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs => ⟨trivial, hs⟩)
  exact hpre.subset_connectedComponent ⟨t, ht, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, hq.bottom x⟩

end BordismPresentation.ModularFunctor

end
