/-
Presentations follow homeomorphisms that are regular near the loops.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Value

/-!
# Presentations and homeomorphisms

A homeomorphism of closed oriented three-manifolds which preserves the orientations topologically
and is smooth with bijective differential near framed loops carries a presentation of the loops to
one of their images: an isotopy away from the loops makes it a diffeomorphism.

## Main results

* `HandleCalculus.IsPairPresentation.isCompact_loops`: the loops of a presentation are compact.
* `HandleCalculus.IsPairPresentation.of_homeomorph`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold toSphereThree differential
  IsTopologicallyOrientationPreserving IsIsotopicToIdRel)
open Canon.Smoothing (regularSet)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y Y' : ClosedOrientedManifold 3} {m : ℕ}
  {T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier} {F K : SpatialFramedLink}
  {e : Fin m ≃ Fin K.numComponents}

/-- The loops of a presentation form a compact set. -/
theorem IsPairPresentation.isCompact_loops (h : IsPairPresentation Y T F K e) :
    IsCompact (⋃ i, range fun t => (T i t).proj) := by
  obtain ⟨hd, τ, ψ, σ, hτ, g, hK⟩ := h
  have hcont : ContinuousOn (ψ ∘ toSphereThree) F.toLink.imageᶜ := fun x hx =>
    (g.isLocalDiffeomorphAt_comp_toSphereThree hx).contMDiffAt.continuousAt.continuousWithinAt
  have e' : (⋃ i, range fun t => (T i t).proj) = ψ ∘ toSphereThree '' K.toLink.image := by
    refine Subset.antisymm (iUnion_subset fun i => range_subset_iff.2 fun t =>
      ⟨_, mem_iUnion.2 ⟨e i, t, rfl⟩, congrArg (fun b => b.proj) (hK i t)⟩) ?_
    rintro _ ⟨_, hx, rfl⟩
    obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i, rfl⟩ := e.surjective l
    exact mem_iUnion.2 ⟨i, t, (congrArg (fun b => b.proj) (hK i t)).symm⟩
  rw [e']
  exact K.toLink.isCompact_image.image_of_continuousOn (hcont.mono fun x hx hx' =>
    disjoint_left.1 hd (image_toFramedLink K ▸ hx) (image_toFramedLink F ▸ hx'))

/-- A homeomorphism fixed near a point of a connected manifold keeps the orientation. -/
private theorem isTopologicallyOrientationPreserving_of_fixed [ConnectedSpace Y.carrier]
    {φ : Y.carrier ≃ₜ Y.carrier} {x : Y.carrier} {U : Set Y.carrier} (hU : U ∈ 𝓝 x)
    (hφ : EqOn φ id U) : IsTopologicallyOrientationPreserving Y.orientation Y.orientation φ :=
  Canon.isTopologicallyOrientationPreserving_of_at φ.continuous φ.injective (x := x)
    (((Canon.isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
      (Canon.isOrientationPreserving_id Y.orientation)).at x).congr
        (eventually_of_mem hU fun _ hy => (hφ hy).symm))

/-- A homeomorphism regular near a closed set is made a diffeomorphism by changes away from it,
each of which keeps the orientation. -/
private theorem exists_diffeomorph_eqOn [ConnectedSpace Y.carrier] (f : Y.carrier ≃ₜ Y'.carrier)
    (hf : IsTopologicallyOrientationPreserving Y.orientation Y'.orientation f)
    {K : Set Y.carrier} (hK : IsClosed K) (hKf : K ⊆ regularSet f) :
    ∃ Φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier,
      (Manifold.Orientation.ofOther Y.orientation).Preserves
        (Manifold.Orientation.ofOther Y'.orientation) Φ ∧ EqOn Φ f K := by
  obtain ⟨i, hi, -, -⟩ := Canon.exists_disc_subset Y.orientation isOpen_univ
    (mem_univ (Classical.arbitrary Y.carrier))
  have hball : ∀ r, IsOpen (i '' ball 0 r) := fun r => hi.isOpenMap _ isOpen_ball
  have hclosed : ∀ r, IsClosed (i '' closedBall 0 r) := fun r =>
    ((isCompact_closedBall _ _).image hi.continuous).isClosed
  -- off a disc
  obtain ⟨φ₁, hφ₁, -, hreg₁⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f
    (C := (i '' ball 0 2)ᶜ) (U := (i '' closedBall 0 1)ᶜ) (hball 2).isClosed_compl.isCompact hK hKf
    (hclosed 1).isOpen_compl
    (compl_subset_compl.2 (image_mono (closedBall_subset_ball (by norm_num))))
  obtain ⟨F₁, hF₁, -, hF₁', hFA₁⟩ := hφ₁
  have hid₁ : ∀ x ∈ ((i '' closedBall 0 1)ᶜ)ᶜ ∪ K, φ₁ x = x := fun x hx =>
    (congrArg Prod.snd ((hF₁' x).symm.trans (hFA₁ 1 x hx)) :)
  have ho₁ := isTopologicallyOrientationPreserving_of_fixed
    ((hball 1).mem_nhds ⟨0, mem_ball_self one_pos, rfl⟩)
    (fun x hx => hid₁ x (.inl (not_not.2 (image_mono ball_subset_closedBall hx))))
  -- on the disc
  obtain ⟨φ₂, hφ₂, -, hreg₂⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular (φ₁.trans f)
    (C := i '' closedBall 0 2) (U := i '' ball 0 3) (K := (i '' ball 0 2)ᶜ ∪ K)
    ((isCompact_closedBall _ _).image hi.continuous) ((hball 2).isClosed_compl.union hK) hreg₁
    (hball 3) (image_mono (closedBall_subset_ball (by norm_num)))
  obtain ⟨F₂, hF₂, -, hF₂', hFA₂⟩ := hφ₂
  have hid₂ : ∀ x ∈ (i '' ball 0 3)ᶜ ∪ ((i '' ball 0 2)ᶜ ∪ K), φ₂ x = x := fun x hx =>
    (congrArg Prod.snd ((hF₂' x).symm.trans (hFA₂ 1 x hx)) :)
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3))).2
    (show (0 : ℝ) ≤ 4 by norm_num)
  rw [mem_sphere_zero_iff_norm] at hv
  have hv3 : i v ∉ i '' closedBall 0 3 := fun ⟨w, hw, e⟩ => by
    rw [hi.injective e, mem_closedBall_zero_iff, hv] at hw
    norm_num at hw
  have ho₂ := isTopologicallyOrientationPreserving_of_fixed ((hclosed 3).isOpen_compl.mem_nhds hv3)
    (fun x hx => hid₂ x (.inl fun h => hx (image_mono ball_subset_closedBall h)))
  set g := φ₂.trans (φ₁.trans f)
  have hall : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := fun x => hreg₂ (by
    by_cases hx : x ∈ i '' closedBall 0 2
    · exact .inl hx
    · exact .inr (.inl fun h => hx (image_mono ball_subset_closedBall h)))
  have hgo : IsTopologicallyOrientationPreserving Y.orientation Y'.orientation g :=
    (hf.homeomorph_trans ho₁).homeomorph_trans ho₂
  let Φ := hall.diffeomorphOfBijective g.bijective
  have hΦ : (Φ : Y.carrier → Y'.carrier) = g := rfl
  refine ⟨Φ, fun x => ?_, fun x hx => ?_⟩
  · rw [hΦ]
    exact (Manifold.Orientation.preservesAt_iff_other _ _ _ x).2
      (hgo.preservesOrientation ((hall x).mdifferentiableAt (by simp))
        (Canon.bijective_differential (hall x) (by simp)))
  · show f (φ₁ (φ₂ x)) = f x
    rw [hid₂ x (.inr (.inr hx)), hid₁ x (.inr hx)]

/-- **Transfer.**  A homeomorphism that preserves the orientations and is regular near the loops
carries a presentation of them to one of the image loops. -/
theorem IsPairPresentation.of_homeomorph {T' : Fin m → ℝ → TangentBundle (𝓡 3) Y'.carrier}
    (hP : IsPairPresentation Y T F K e) (f : Y.carrier ≃ₜ Y'.carrier)
    (hf : IsTopologicallyOrientationPreserving Y.orientation Y'.orientation f)
    (hreg : ∀ i t, (T i t).proj ∈ regularSet f)
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 3) f (T i t) = T' i t) : IsPairPresentation Y' T' F K e := by
  have : ConnectedSpace Y.carrier := by
    obtain ⟨-, τ, ψ, σ, -, g, -⟩ := id hP
    exact g.connectedSpace
  have := ChartedSpace.locallyCompactSpace E3 Y.carrier
  obtain ⟨A, hA, hLA, hAf⟩ := exists_compact_between hP.isCompact_loops
    (Canon.Smoothing.isOpen_regularSet f)
    (iUnion_subset fun i => range_subset_iff.2 (hreg i))
  obtain ⟨Φ, hΦ, hΦf⟩ := exists_diffeomorph_eqOn f hf hA.isClosed hAf
  refine hP.map Φ hΦ fun i t => ?_
  have hev : Φ =ᶠ[𝓝 (T i t).proj] f := eventually_of_mem (isOpen_interior.mem_nhds
    (hLA (mem_iUnion.2 ⟨i, t, rfl⟩))) fun x hx => hΦf (interior_subset hx)
  rw [← hT i t]
  exact Bundle.TotalSpace.ext hev.self_of_nhds
    (heq_of_eq (DFunLike.congr_fun hev.mfderiv_eq _))

end HandleCalculus

end
