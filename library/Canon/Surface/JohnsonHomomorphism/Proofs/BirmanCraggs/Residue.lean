/-
The residue of a Torelli class for a splitting of the sphere and an embedded surface.
-/
import Canon.Bridge.Proofs.Heegaard.Existence
import Canon.Casson.Proofs.Additive
import Canon.Casson.Proofs.Existence
import Canon.Casson.Proofs.Reversal
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.StableMappingClass.BirmanCraggs.HomologySphere
import Canon.Lemmas.StableMappingClass.BirmanCraggs.Isotopy
import Canon.Surface.BirmanCraggs
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs.Isotopy

/-!
# The Rokhlin residue of a regluing

For every Heegaard splitting of the 3-sphere and every embedding of a surface with one boundary
circle in its surface, the regluing by a Torelli class is a homology sphere with exactly one
Rokhlin residue, whatever the representative, the smooth structure and the orientation.

The smooth structure is Moise's and is unique by Munkres and Whitehead.  The residue is the Casson
invariant modulo two, which does not see the orientation.

## Main results

* `StableMappingClass.isRokhlinInvariantMod2_iff_of_homeomorph`: the residue of a homology sphere
  depends only on its homeomorphism type.
* `StableMappingClass.existsUnique_isBirmanCraggsValue`: a Torelli class has exactly one residue.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace StableMappingClass

open Surface

/-- The Rokhlin residue of a homology sphere depends only on the underlying space: homeomorphic
homology spheres have the same residue, for all smooth structures and orientations. -/
theorem isRokhlinInvariantMod2_iff_of_homeomorph {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (oM : Manifold.Orientation (𝓡 3) M) (oN : Manifold.Orientation (𝓡 3) N)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N) (e : M ≃ₜ N) (c : ZMod 2) :
    Manifold3.IsRokhlinInvariantMod2 oM c ↔ Manifold3.IsRokhlinInvariantMod2 oN c := by
  have := hM.2.1
  have := hN.2.1
  have := hM.2.2.1
  have := hN.2.2.1
  have := hM.2.2.2.2.1
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨Φ, -⟩ := Manifold3.munkresWhitehead_exists_isotopic_diffeomorph_proved e
  obtain ⟨lam, hlam, -⟩ := Casson.existsUnique_invariant_proved
  rw [(Casson.invariant_additive_and_rokhlin_proved lam hlam).2 M oM hM c,
    (Casson.invariant_additive_and_rokhlin_proved lam hlam).2 N oN hN c]
  let o' : Manifold.Orientation (𝓡 3) M := oN.comap Φ (Φ.contMDiff.of_le (by simp))
    fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hval : lam M o' hM = lam N oN hN :=
    hlam.1 M o' hM N oN hN Φ (Manifold.Orientation.preserves_comap oN _ _ _)
  rcases Manifold.Orientation.eq_or_eq_neg oM o' with h | h
  · rw [h, hval]
  · have hrev : oM.Reverses o' id := by
      rw [h]
      exact fun x => (-o').preservesAt_id x
    rw [← hval, (Casson.invariant_neg_orientation_proved).2 lam hlam M oM o' hM hrev,
      Int.cast_neg, ZMod.neg_eq_self_mod_two]

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g g' : ℕ}
  {H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

open StableMappingClass.BirmanCraggs in
/-- A regluing by an extension of a Torelli class is an integral homology sphere, in every atlas
modelled on space. -/
theorem isIntegralHomologySphere_of_isRegluing (hS : IsOfType S g 1 0)
    (h : Manifold3.IsHeegaardSplitting g' H₁ H₂) (he : IsEmbedding e)
    (hr : range e ⊆ H₁ ∩ H₂) {f : diffeoGroup o (∅ : Set S)}
    (hf : (QuotientGroup.mk f : Mod o (∅ : Set S)) ∈ torelliGroup o)
    {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)}
    (hψe : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = e x →
      (ψ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = e ((f : S ≃ₜ S) x))
    (hψo : ∀ y : ↥(H₁ ∩ H₂),
      (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ range e → ψ y = y)
    {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (hN : Manifold3.IsRegluing H₁ H₂ ψ N) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N ∧ Nonempty (Manifold.Orientation (𝓡 3) N) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨y₀, hy₀, hψ⟩ := exists_fixed_forall_hom_eq o hS h he hr hf hψe hψo
  obtain ⟨n₀, hpc, hone⟩ := exists_forall_hom_eq_one h hN hy₀ hψ
  have hsub : Subsingleton (Abelianization (FundamentalGroup N n₀)) :=
    ⟨fun a b => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      exact (DFunLike.congr_fun (hone _ Abelianization.of) a).trans
        (DFunLike.congr_fun (hone _ Abelianization.of) b).symm⟩
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  exact ⟨⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance, inferInstance,
      (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv n₀).2 hsub⟩,
    nonempty_orientation_of_forall_hom_eq_one fun χ => hone _ χ⟩

open StableMappingClass.BirmanCraggs in
/-- A Torelli class has exactly one residue for each splitting of the 3-sphere and each embedding
of the surface in its surface. -/
theorem existsUnique_isBirmanCraggsValue (hS : IsOfType S g 1 0)
    (h : Manifold3.IsHeegaardSplitting g' H₁ H₂) (he : IsEmbedding e)
    (hr : range e ⊆ H₁ ∩ H₂) (φ : torelliGroup o) :
    ∃! c, IsBirmanCraggsValue o H₁ H₂ e φ c := by
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod o (∅ : Set S))
  have hfT : (QuotientGroup.mk f : Mod o (∅ : Set S)) ∈ torelliGroup o := hf.symm ▸ φ.2
  obtain ⟨ψ, hψe, hψo⟩ := exists_extension o hS h he hr f
  obtain ⟨N, tN, hT2, hcpt, hN⟩ := exists_isRegluing h.isClosed_fst h.isClosed_snd ψ
  obtain ⟨cs, hman⟩ := Bridge.exists_smoothStructure (Y := N) <| by
    obtain ⟨j₁, j₂, h₁, h₂, hcov, hmeet, hglue⟩ :=
      hN.exists_isClosedEmbedding h.isCompact_fst.isClosed h.isCompact_snd.isClosed
    exact (isHeegaardSplitting_of_isRegluing h h₁ h₂ hcov hmeet hglue).exists_chart
  obtain ⟨hsph, ⟨oN⟩⟩ := isIntegralHomologySphere_of_isRegluing o hS h he hr hfT hψe hψo hN
  obtain ⟨lam, hlam, -⟩ := Casson.existsUnique_invariant_proved
  have hR := (Casson.invariant_additive_and_rokhlin_proved lam hlam).2 N oN hsph
  refine ⟨(lam N oN hsph : ZMod 2),
    ⟨f, ψ, N, tN, cs, hman, oN, hf, hψe, hψo, hN, (hR _).2 rfl⟩, ?_⟩
  rintro c ⟨f', ψ', N', tN', cs', hman', oN', hf', hψe', hψo', hN', hc⟩
  obtain ⟨Φ⟩ := exists_homeomorph_of_mk_eq o hS h he hr (hf'.trans hf.symm) hψe' hψo' hψe hψo
    hN' hN
  exact (hR c).1 ((isRokhlinInvariantMod2_iff_of_homeomorph oN' oN hc.1 hsph Φ c).1 hc)

end StableMappingClass
