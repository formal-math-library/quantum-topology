/-
Isotopies of surfaces with a differentiable structure of class one preserve orientation.
-/
import Canon.Lemmas.Topology.PlanarSignFamily
import Canon.Surface.Homeotopy
import Canon.Surface.Wajnryb.Proofs.ChainsSign

/-!
# Isotopies and orientation

On a connected oriented surface of class one an isotopy from the identity runs through
orientation-preserving homeomorphisms: the sign of a chart composed with the stages is locally
constant in time.  So a homeomorphism isotopic to a member of the group of orientation-preserving
homeomorphisms is a member, of the same mapping class.

## Main results

* `Surface.homeomorphPreserves_of_family_one`: the stages preserve orientation.
* `Surface.exists_mem_homeoGroup_of_isotopic`: membership and equality of classes.
-/

open Set Filter Manifold Metric Topology
open scoped Manifold unitInterval

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S}

/-- The sign of a chart followed by the stages of a family of homeomorphisms is locally constant
in time. -/
theorem eventually_planeSign_family_eq {F : I → S ≃ₜ S}
    (hF : Continuous fun q : I × S => F q.1 q.2) (x : S) (t₀ : I) :
    ∀ᶠ t in 𝓝 t₀,
      planeSign o (F t ∘ (planarChart (𝓡 2) x).symm) (planarChart (𝓡 2) x x) =
        planeSign o (F t₀ ∘ (planarChart (𝓡 2) x).symm) (planarChart (𝓡 2) x x) := by
  set Φ := planarChart (𝓡 2) x
  set p := Φ x
  set Ψ := planarChart (𝓡 2) (F t₀ x)
  have hp : p ∈ Φ.target := Φ.map_source (mem_planarChart_self x)
  have hpx : Φ.symm p = x := Φ.left_inv (mem_planarChart_self x)
  have hFc : ContinuousOn (fun q : I × ℂ => F q.1 (Φ.symm q.2)) (univ ×ˢ Φ.target) :=
    hF.comp_continuousOn (continuousOn_fst.prodMk
      (Φ.continuousOn_symm.comp continuousOn_snd fun q hq => hq.2))
  have hW : (univ ×ˢ Φ.target) ∩ (fun q : I × ℂ => F q.1 (Φ.symm q.2)) ⁻¹' Ψ.source ∈
      𝓝 (t₀, p) :=
    (hFc.isOpen_inter_preimage (isOpen_univ.prod Φ.open_target) Ψ.open_source).mem_nhds
      ⟨⟨mem_univ _, hp⟩, by simpa [hpx] using mem_planarChart_self (F t₀ x)⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.1 hV
  have hin : ∀ s ∈ ball t₀ δ, ∀ w ∈ ball p R, w ∈ Φ.target ∧ F s (Φ.symm w) ∈ Ψ.source := by
    intro s hs w hw
    have h : (s, w) ∈ (univ ×ˢ Φ.target) ∩
        (fun q : I × ℂ => F q.1 (Φ.symm q.2)) ⁻¹' Ψ.source :=
      hUV (show (s, w) ∈ U ×ˢ V from Set.mk_mem_prod (hδU hs) (hRV hw))
    exact ⟨(Set.mem_prod.1 h.1).2, Set.mem_preimage.1 h.2⟩
  let K : I → ℂ → ℂ := fun s w => Ψ (F s (Φ.symm w))
  have hKc : ∀ s ∈ ball t₀ δ, ContinuousOn (K s) (ball p R) := fun s hs =>
    Ψ.continuousOn.comp ((F s).continuous.comp_continuousOn
      (Φ.continuousOn_symm.mono fun w hw => (hin s hs w hw).1)) fun w hw => (hin s hs w hw).2
  have hKi : ∀ s ∈ ball t₀ δ, InjOn (K s) (ball p R) := fun s hs a ha b hb hab =>
    Φ.symm.injOn (hin s hs a ha).1 (hin s hs b hb).1
      ((F s).injective (Ψ.injOn (hin s hs a ha).2 (hin s hs b hb).2 hab))
  -- the sign of the composite factors through the chart at the image
  have hfac : ∀ s ∈ ball t₀ δ, planeSign o (F s ∘ Φ.symm) p =
      planeSign o Ψ.symm (K s p) * Complex.localSign (K s) p := fun s hs => by
    have hev : (F s ∘ Φ.symm : ℂ → S) =ᶠ[𝓝 p] (Ψ.symm ∘ K s) := by
      filter_upwards [ball_mem_nhds p hR] with w hw
      exact (Ψ.left_inv (hin s hs w hw).2).symm
    rw [planeSign_congr hev]
    exact planeSign_comp isOpen_ball (hKc s hs) (hKi s hs) (mem_ball_self hR) Ψ.open_target
      Ψ.continuousOn_symm Ψ.symm.injOn (Ψ.map_source (hin s hs p (mem_ball_self hR)).2)
  -- the local sign is constant near the time
  have hloc : ∀ s ∈ ball t₀ δ, Complex.localSign (K s) p = Complex.localSign (K t₀) p :=
    fun s hs => Complex.localSign_eq_of_mem_ball hR hs
      (Ψ.continuousOn.comp (hFc.mono fun q hq => ⟨mem_univ _, (hin _ hq.1 _ hq.2).1⟩)
        fun q hq => (hin _ hq.1 _ hq.2).2) hKi
  -- so is the sign of the chart at the image
  have hKt : ContinuousAt (fun s => K s p) t₀ := by
    have h1 : ContinuousAt (fun s => F s (Φ.symm p)) t₀ :=
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact ContinuousAt.comp (f := fun s => F s (Φ.symm p)) (g := Ψ)
      (Ψ.continuousAt (hin t₀ (mem_ball_self hδ) p (mem_ball_self hR)).2) h1
  have hz : K t₀ p ∈ Ψ.target :=
    Ψ.map_source (hin t₀ (mem_ball_self hδ) p (mem_ball_self hR)).2
  have hsgn : ∀ᶠ y in 𝓝 (K t₀ p), planeSign o Ψ.symm y = planeSign o Ψ.symm (K t₀ p) :=
    eventually_planeSign_eq (G := Ψ.symm) (z := K t₀ p) Ψ.open_target Ψ.continuousOn_symm
      Ψ.symm.injOn hz
  have hsgn' : ∀ᶠ s in 𝓝 t₀, planeSign o Ψ.symm (K s p) = planeSign o Ψ.symm (K t₀ p) :=
    hKt.eventually hsgn
  filter_upwards [ball_mem_nhds t₀ hδ, hsgn'] with s hs hs'
  rw [hfac s hs, hfac t₀ (mem_ball_self hδ), hloc s hs, hs']

/-- On a connected surface of class one the stages of an isotopy from the identity preserve
orientation. -/
theorem homeomorphPreserves_of_family_one [ConnectedSpace S] {F : I → S ≃ₜ S}
    (hF : Continuous fun q : I × S => F q.1 q.2) (h0 : F 0 = 1) (t : I) :
    o.HomeomorphPreserves o (F t) := by
  obtain ⟨x⟩ : Nonempty S := ConnectedSpace.toNonempty
  set Φ := planarChart (𝓡 2) x
  refine homeomorphPreserves_of_planeSign_eq (o := o) (o' := o) (h := F t) Φ.open_target
    Φ.continuousOn_symm Φ.symm.injOn (Φ.map_source (mem_planarChart_self x)) ?_
  have hconst : IsLocallyConstant fun s : I => planeSign o (F s ∘ Φ.symm) (Φ x) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s => eventually_planeSign_family_eq hF x s
  rw [hconst.apply_eq_of_preconnectedSpace t 0, h0]
  rfl

/-- A homeomorphism isotopic through all homeomorphisms to an orientation-preserving one
preserves orientation and has its mapping class. -/
theorem exists_mem_homeoGroup_of_isotopic [ConnectedSpace S] (φ : homeoGroup o (∅ : Set S))
    {ψ : S ≃ₜ S} (h : Homeomorph.IsotopicThrough ⊤ (φ : S ≃ₜ S) ψ) :
    ∃ hψ : ψ ∈ homeoGroup o (∅ : Set S),
      (QuotientGroup.mk ⟨ψ, hψ⟩ : HomeoMod o (∅ : Set S)) = QuotientGroup.mk φ := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose F _ hF using hK
  have hc : Continuous fun q : I × S => F q.1 q.2 := by simpa only [hF] using K.continuous
  have hF0 : F 0 = (φ : S ≃ₜ S) := Homeomorph.ext fun y => (hF 0 y).trans (hK0 y)
  have hF1 : F 1 = ψ := Homeomorph.ext fun y => (hF 1 y).trans (hK1 y)
  have hpres : ∀ t, F t * (φ : S ≃ₜ S)⁻¹ ∈ homeoGroup o (∅ : Set S) := fun t =>
    ⟨homeomorphPreserves_of_family_one (F := fun s => F s * (φ : S ≃ₜ S)⁻¹)
      (hc.comp (continuous_fst.prodMk ((φ : S ≃ₜ S)⁻¹.continuous.comp continuous_snd)))
      (by rw [hF0, mul_inv_cancel]) t,
      fun _ hx => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
        exact hx.elim, image_empty _⟩
  have hmem : ∀ t, F t ∈ homeoGroup o (∅ : Set S) := fun t => by
    simpa using mul_mem (hpres t) φ.2
  refine ⟨hF1 ▸ hmem 1, ?_⟩
  refine (HomeoMod.mk_eq_mk_iff.2 ?_).symm
  exact Homeomorph.isotopicThrough_iff.2 ⟨K, hK0, hK1, fun t => ⟨F t, hmem t, hF t⟩⟩

end Surface

end
