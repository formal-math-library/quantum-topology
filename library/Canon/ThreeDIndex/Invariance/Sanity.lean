/-
Tests for cusped hyperbolic 3-manifolds.
-/
import Canon.ThreeDIndex.Invariance
import Canon.Hyperbolic.CuspBasis.Sanity
import Canon.Knot.HyperbolicKnot.Sanity
import Canon.Lemmas.Hyperbolic.GaussianQuaternionOrder
import Canon.Lemmas.Hyperbolic.NonorientableCusps
import Canon.Lemmas.Hyperbolic.Orientation.Manifold
import Canon.Manifold3.BoundaryTori
import Canon.Published2.Cusp.Manifold

/-!
# Tests for cusped hyperbolic 3-manifolds

* Examples: the complements of the figure-eight knot and of the Borromean rings.
* Link: a link of the 3-sphere is hyperbolic exactly when its complement is a cusped hyperbolic
  3-manifold.
* Properties: an oriented hyperbolic 3-manifold with `k` cusps is cusped exactly when `k ≠ 0`; the
  interior of a compact manifold bounded by `r` tori exactly when `0 < r`; the property depends on
  the manifold only, among the structures of finite volume.
* Non-examples: a closed manifold, a manifold that is not orientable, and hyperbolic space, each of
  which fails one condition and meets the others.
-/

namespace Hyperbolic.CompleteStructure

open Set
open scoped Manifold Real

variable {X : Type*} [TopologicalSpace X]

/-! ### Links in the 3-sphere -/

/-- Property. The complement of a link in the 3-sphere with a hyperbolic structure of finite volume
is not compact. -/
theorem not_compactSpace_complement_of_volume_lt_top {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (S : CompleteStructure ↥K.complement) (hS : S.volume < ⊤) : ¬ CompactSpace ↥K.complement := by
  intro h
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hc : IsClopen (K.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨(isCompact_iff_compactSpace.2 h).isClosed, K.complement.isOpen⟩
  have hu : (K.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = univ :=
    hc.eq_univ ⟨_, (S.proj (UpperHalfSpace.mk 0 1 one_pos)).2⟩
  let e : ↥K.complement ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _)
  have : SimplyConnectedSpace ↥K.complement := e.toHomotopyEquiv.simplyConnectedSpace
  exact hS.ne (S.volume_eq_top_of_Γ_eq_bot S.Γ_eq_bot_of_simplyConnectedSpace)

/-- Link. A link of the 3-sphere is hyperbolic exactly when its complement is a cusped hyperbolic
3-manifold. -/
theorem isHyperbolicKnot_iff_exists_isCuspedManifold {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.IsHyperbolicKnot ↔ ∃ S : CompleteStructure ↥K.complement, S.IsCuspedManifold :=
  ⟨fun ⟨S, hΓ, hS⟩ => ⟨S, hΓ, hS, S.not_compactSpace_complement_of_volume_lt_top hS⟩,
    fun ⟨S, h⟩ => ⟨S, h.1, h.2⟩⟩

/-- Example. The complement of the figure-eight knot is a cusped hyperbolic 3-manifold of volume
`6 Λ(π/3) = 2.0298…`. -/
theorem exists_isCuspedManifold_figureEight :
    ∃ S : CompleteStructure ↥Knot.figureEight.toSphere.complement,
      S.IsCuspedManifold ∧ S.volume = ENNReal.ofReal (6 * lobachevsky (π / 3)) := by
  obtain ⟨S, hS, hv⟩ := FurtherTheorems.FigureEight.exists_completeStructure (.refl _)
  have hv' : S.volume < ⊤ := hv ▸ ENNReal.ofReal_lt_top
  refine ⟨S, ⟨?_, hv', S.not_compactSpace_complement_of_volume_lt_top hv'⟩, hv⟩
  rw [IsOriented, hS]
  exact FurtherTheorems.FigureEight.group_le

/-- Example. The complement of the Borromean rings is a cusped hyperbolic 3-manifold. -/
theorem exists_isCuspedManifold_borromeanRings :
    ∃ S : CompleteStructure ↥Knot.borromeanRings.complement, S.IsCuspedManifold :=
  (isHyperbolicKnot_iff_exists_isCuspedManifold _).1 Knot.Link.isHyperbolicKnot_borromeanRings

/-- Non-example. No hyperbolic structure makes the complement of the unknot a cusped hyperbolic
3-manifold. -/
theorem not_isCuspedManifold_unknot
    (S : CompleteStructure ↥Knot.unknot.toSphere.complement) : ¬ S.IsCuspedManifold := fun h =>
  Knot.Link.not_isHyperbolicKnot_unknot ((isHyperbolicKnot_iff_exists_isCuspedManifold _).2 ⟨S, h⟩)

/-! ### Properties -/

/-- Property. An oriented hyperbolic 3-manifold with `k` cusps, each a torus times a half-line, and
a compact rest is a cusped hyperbolic 3-manifold exactly when `k ≠ 0`. -/
theorem CuspBasis.isCuspedManifold_iff {S : CompleteStructure X} {k : ℕ} (c : S.CuspBasis k)
    (hS : S.IsOriented) : S.IsCuspedManifold ↔ k ≠ 0 :=
  ⟨fun h hk => h.not_compactSpace (c.compactSpace_iff.2 hk),
    fun hk => ⟨hS, c.volume_lt_top, fun h => hk (c.compactSpace_iff.1 h)⟩⟩

/-- Property. The interior of a connected compact 3-manifold whose boundary consists of `r` tori,
with an oriented hyperbolic structure of finite volume, is a cusped hyperbolic 3-manifold exactly
when `0 < r`. -/
theorem isCuspedManifold_interior_iff {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ}
    (B : Manifold3.BoundaryTori M r) {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
    (hS : S.IsOriented) (hv : S.volume < ⊤) : S.IsCuspedManifold ↔ 0 < r := by
  refine ⟨fun h => Nat.pos_of_ne_zero fun hr => h.not_compactSpace ?_,
    fun hr => ⟨hS, hv, fun h => ?_⟩⟩
  · subst hr
    have hb : (𝓡∂ 3).boundary M = ∅ := by rw [← B.iUnion_range, iUnion_of_empty]
    rw [← isCompact_iff_compactSpace, ← compl_compl ((𝓡∂ 3).interior M),
      ModelWithCorners.compl_interior, hb, compl_empty]
    exact isCompact_univ
  · have hb : IsClosed ((𝓡∂ 3).boundary M) := by
      rw [← B.iUnion_range]
      exact (isCompact_iUnion fun i => isCompact_range (B.isEmbedding i).continuous).isClosed
    have hc : IsClopen ((𝓡∂ 3).interior M) := by
      refine ⟨(isCompact_iff_compactSpace.2 h).isClosed, ?_⟩
      rw [← compl_compl ((𝓡∂ 3).interior M), ModelWithCorners.compl_interior]
      exact hb.isOpen_compl
    have hu := hc.eq_univ ⟨_, (S.proj (UpperHalfSpace.mk 0 1 one_pos)).2⟩
    have hx : B.torus ⟨0, hr⟩ 1 ∈ (𝓡∂ 3).boundary M := by
      rw [← B.iUnion_range]
      exact mem_iUnion.2 ⟨_, mem_range_self _⟩
    rw [← ModelWithCorners.compl_interior, hu, compl_univ] at hx
    exact hx

/-- Link. A space is a cusped hyperbolic 3-manifold for some structure exactly when it carries a
complete hyperbolic structure of finite volume and is not compact. -/
theorem exists_isCuspedManifold_iff_carriesFiniteVolumeStructure :
    (∃ S : CompleteStructure X, S.IsCuspedManifold) ↔
      CarriesFiniteVolumeStructure X ∧ ¬ CompactSpace X := by
  rw [carriesFiniteVolumeStructure_iff]
  exact ⟨fun ⟨S, h⟩ => ⟨⟨S, h.1, h.2⟩, h.3⟩, fun ⟨⟨S, h₁, h₂⟩, h₃⟩ => ⟨S, h₁, h₂, h₃⟩⟩

/-- Link. The interior of a connected manifold with torus cusps at `k` tori is a cusped hyperbolic
3-manifold if it is orientable and `0 < k`. -/
theorem exists_isCuspedManifold_of_hasTorusCusps {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ} (hk : 0 < k) {t : Fin k → Circle × Circle → M}
    (ht : Published2.Cusp.HasTorusCusps t)
    (ho : Nonempty (TopManifold.Orientation 3 ↥((𝓡∂ 3).interior M))) :
    ∃ S : CompleteStructure ↥((𝓡∂ 3).interior M), S.IsCuspedManifold := by
  have := ht.t2Space
  have := ht.compactSpace
  obtain ⟨B, -⟩ := ht.exists_boundaryTori
  obtain ⟨S, hS⟩ := ht.exists_completeStructure
  exact ⟨S, (isCuspedManifold_interior_iff B (S.isOriented_iff_nonempty_orientation.2 ho) hS).2 hk⟩

/-- Property. Homeomorphic spaces carry the same cusped hyperbolic structures. -/
theorem isCuspedManifold_transport_iff {Y : Type*} [TopologicalSpace Y] (S : CompleteStructure X)
    (e : Y ≃ₜ X) : (S.transport e).IsCuspedManifold ↔ S.IsCuspedManifold :=
  ⟨fun h => ⟨h.1, transport_volume S e ▸ h.2, fun _ => h.3 e.symm.compactSpace⟩,
    fun h => ⟨h.1, (transport_volume S e).symm ▸ h.2, fun _ => h.3 e.compactSpace⟩⟩

/-- Property. It depends on the manifold only whether a structure of finite volume is that of a
cusped hyperbolic 3-manifold. -/
theorem IsCuspedManifold.of_volume_lt_top {Y : Type} [TopologicalSpace Y] {S : CompleteStructure Y}
    (h : S.IsCuspedManifold) {T : CompleteStructure Y} (hT : T.volume < ⊤) : T.IsCuspedManifold :=
  ⟨T.isOriented_iff_nonempty_orientation.2 (S.isOriented_iff_nonempty_orientation.1 h.1), hT, h.3⟩

/-! ### Non-examples -/

/-- Non-example. **Closed manifolds.** The orbit space of a cocompact arithmetic group is a closed
oriented hyperbolic 3-manifold; it has finite volume, but no cusp. -/
theorem exists_compactSpace_not_isCuspedManifold :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X), CompactSpace X ∧
      S.IsOriented ∧ S.volume < ⊤ ∧ ¬ S.IsCuspedManifold := by
  have := GaussianQuaternion.discreteTopology_gamma
  obtain ⟨S, hS, -⟩ := exists_Γ_eq_map_moebius GaussianQuaternion.gamma
    fun _ => GaussianQuaternion.not_elliptic_of_mem_gamma
  obtain ⟨R, hR⟩ := GaussianQuaternion.exists_forall_exists_mem_gamma_dist_le
  have hc := S.compactSpace_of_forall_exists_mem (isCompact_closedBall UpperHalfSpace.basePoint R)
    fun p => by
      obtain ⟨g, hg, h⟩ := hR p
      exact ⟨moebius g, by rw [hS]; exact Subgroup.mem_map_of_mem _ hg, h⟩
  exact ⟨_, _, S, hc, hS.trans_le (Subgroup.map_le_range _ _), S.volume_lt_top_of_compactSpace,
    fun h => h.not_compactSpace hc⟩

/-- Non-example. **Manifolds that are not orientable.** The orbit space of a group that contains the
glide reflection `(z, t) ↦ (conj z + 1, t)` is a hyperbolic 3-manifold of finite volume that is
neither compact nor orientable. -/
theorem exists_not_isOriented_not_isCuspedManifold :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X), ¬ S.IsOriented ∧
      S.volume < ⊤ ∧ ¬ CompactSpace X ∧ ¬ S.IsCuspedManifold := by
  obtain ⟨S, hS, -⟩ := exists_Γ_eq GlideGroup.isomGroup GlideGroup.eq_one_of_mem_of_fixed
    GlideGroup.finite_closedBall_inter
  obtain ⟨F, hF, hv, hcov⟩ := GlideGroup.exists_measurableSet_volume_lt_top
  have hg : glide ∈ S.Γ := hS.ge GlideGroup.glide_mem
  have ho : ¬ S.IsOriented := fun h => glide_notMem_orientationPreserving (h hg)
  refine ⟨_, _, S, ho, (S.volume_le_of_forall_exists_mem hF fun p => ?_).trans_lt hv,
    GlideGroup.not_compactSpace S hg, fun h => ho h.isOriented⟩
  obtain ⟨f, hf, hp⟩ := hcov p
  exact ⟨f, hS.ge hf, hp⟩

/-- Non-example. **Manifolds of infinite volume.** Hyperbolic space is an oriented hyperbolic
3-manifold that is not compact. -/
theorem exists_volume_eq_top_not_isCuspedManifold :
    ∃ S : CompleteStructure UpperHalfSpace, S.IsOriented ∧ ¬ CompactSpace UpperHalfSpace ∧
      S.volume = ⊤ ∧ ¬ S.IsCuspedManifold := by
  obtain ⟨S⟩ := nonempty_upperHalfSpace
  have hv := volume_upperHalfSpace S
  refine ⟨S, ?_, fun _ => hv.not_lt S.volume_lt_top_of_compactSpace, hv,
    fun h => h.volume_lt_top.ne hv⟩
  have : SimplyConnectedSpace UpperHalfSpace := inferInstance
  rw [IsOriented, S.Γ_eq_bot_of_simplyConnectedSpace]
  exact bot_le

end Hyperbolic.CompleteStructure
