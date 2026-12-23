import Canon.Other.Proofs.Lemmas.Knot.Concordance.SlicePair
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.HalfSpaceLocal
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalCoefficients

/-!
# Local classes of a manifold with boundary

At every point of a manifold with boundary, inner or on the boundary, the classes modulo the
boundary vanish outside the dimension, with any coefficients, and near every point one chain is a
local generator at all points.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.isRelNull_zero`
* `Canon.IsTopologicalManifoldWithBoundary.isRelAcyclicAbove_singleton`
* `Canon.IsTopologicalManifoldWithBoundary.exists_nhds_isLocalGenerator`
-/

noncomputable section

open Finsupp Set Metric Filter Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {m k : ℕ}

namespace IsTopologicalManifoldWithBoundary

variable (hX : IsTopologicalManifoldWithBoundary (m + 2) X)
include hX

/-- No point of a manifold of positive dimension is open. -/
theorem not_isOpen_singleton (x : X) : ¬IsOpen ({x} : Set X) := fun h ↦ by
  obtain ⟨e, hx⟩ := hX.exists_chart x
  have ho : IsOpen ({e x} : Set (EuclideanHalfSpace (m + 2))) := by
    rw [← image_singleton]
    exact e.isOpen_image_of_subset_source h (singleton_subset_iff.2 hx)
  let γ : ℝ → EuclideanHalfSpace (m + 2) := fun u ↦
    ⟨(e x).1 + |u| • EuclideanSpace.single 0 1, by
      simpa using add_nonneg (e x).2 (abs_nonneg u)⟩
  have hγ : γ ⁻¹' {e x} = {0} := by
    refine Set.ext fun u ↦ ⟨fun h ↦ ?_, ?_⟩
    · simpa [γ] using congrArg (fun z : EuclideanHalfSpace (m + 2) ↦ z.1 0) (mem_singleton_iff.1 h)
    · rintro rfl
      exact Subtype.ext (by simp [γ])
  exact _root_.not_isOpen_singleton (0 : ℝ)
    (hγ ▸ ho.preimage (Continuous.subtype_mk (by fun_prop) _))

/-- The chains of degree zero are null at every point. -/
theorem isRelNull_zero {B : Set X} (x : X) (c : TwistedChains X R 0) : IsRelNull B {x} c := by
  obtain ⟨V, -, hV, hxV, hconv⟩ := hX.hasConvexNhds x univ univ_mem
  obtain ⟨q, hq, hqx⟩ : ∃ q ∈ V, q ≠ x := by
    by_contra h
    push Not at h
    exact hX.not_isOpen_singleton x (by
      rwa [← (Set.eq_singleton_iff_unique_mem.2 ⟨hxV, h⟩ : V = {x})])
  have := hconv.contractibleSpace ⟨x, hxV⟩
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb => exact ha.add hb
  | single σ r =>
    by_cases hσ : range σ ⊆ V
    · obtain ⟨d, hd⟩ := exists_pushTwisted_eq (A := V)
        (single_mem_supported R r hσ : single σ r ∈ twistedWithin R V 0)
      have hq' : (⟨q, hq⟩ : V) ≠ ⟨x, hxV⟩ := fun h ↦ hqx (congrArg Subtype.val h)
      have h := (isRelNull_zero_of_contractible (R := R) (B := (Subtype.val ⁻¹' B : Set V))
        hq' d).pushTwisted (subtypeInclusion V) (B' := B) (L := {x}) (fun _ h ↦ h)
        (fun z hz h ↦ hz (mem_singleton_iff.2 (Subtype.ext (mem_singleton_iff.1 h))))
      rwa [hd] at h
    · refine isRelNull_of_mem (Submodule.mem_sup_left (single_mem_supported R _ ?_))
      rintro _ ⟨t, rfl⟩ h
      refine hσ ?_
      rintro _ ⟨t', rfl⟩
      rw [Subsingleton.elim t' t, mem_singleton_iff.1 h]
      exact hxV

/-- Over the integers the classes at a point vanish outside the dimension. -/
theorem isRelAcyclicAbove_int (x : X) (hk : k ≠ m + 1) :
    IsRelAcyclicAbove ℤ (manifoldBoundary (m + 2) X) {x} k := by
  have := hX.t2Space
  obtain ⟨e, hx⟩ := hX.exists_chart x
  let f : C(e.source, EuclideanHalfSpace (m + 2)) :=
    ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩
  have hB : subtypeInclusion e.source ⁻¹' manifoldBoundary (m + 2) X =
      f ⁻¹' manifoldBoundary (m + 2) (EuclideanHalfSpace (m + 2)) := Set.ext fun p : e.source ↦
    OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := m + 2) e p.2
  refine IsRelAcyclicAbove.of_isOpenEmbedding (subtypeInclusion e.source)
    e.open_source.isOpenEmbedding_subtypeVal f ?_ hB (p := ⟨x, hx⟩)
    (isRelAcyclicAbove_halfSpace _ hk)
  exact e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding

/-- Near each point one integral chain is a local generator at every point. -/
theorem exists_nhds_isLocalGenerator (x : X) :
    ∃ N ∈ 𝓝 x, ∃ g : TwistedChains X ℤ (m + 2), IsRelCycle (manifoldBoundary (m + 2) X) N g ∧
      ∀ y ∈ N, IsLocalGenerator (manifoldBoundary (m + 2) X) y g := by
  have := hX.t2Space
  obtain ⟨e, hx⟩ := hX.exists_chart x
  let f : C(e.source, EuclideanHalfSpace (m + 2)) :=
    ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩
  have hf : IsOpenEmbedding f :=
    e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding
  have hB : f ⁻¹' manifoldBoundary (m + 2) (EuclideanHalfSpace (m + 2)) =
      subtypeInclusion e.source ⁻¹' manifoldBoundary (m + 2) X :=
    (Set.ext fun p : e.source ↦
      OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := m + 2) e p.2).symm
  obtain ⟨g₀, hg₀, hgen⟩ := exists_forall_isLocalGenerator_halfSpace (m := m)
    (r := ‖(e x).1‖ + 1) (by positivity)
  have hK₀ : e.target ∩ {z | ‖z.1‖ < ‖(e x).1‖ + 1} ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((isOpen_lt continuous_subtype_val.norm continuous_const).mem_nhds (lt_add_one ‖(e x).1‖))
  obtain ⟨U, hU, hUe⟩ := (mem_nhds_induced Subtype.val (e x) _).1 hK₀
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  set K₀ : Set (EuclideanHalfSpace (m + 2)) := Subtype.val ⁻¹' closedBall (e x).1 ε
  have hK₀cl : IsClosed K₀ := isClosed_closedBall.preimage continuous_subtype_val
  have hK₀sub : K₀ ⊆ e.target ∩ {z | ‖z.1‖ < ‖(e x).1‖ + 1} := fun z hz ↦ hUe (hεU hz)
  have hK₀f : f '' (f ⁻¹' K₀) = K₀ := image_preimage_eq_iff.2 fun z hz ↦
    ⟨⟨e.symm z, e.map_target (hK₀sub hz).1⟩, e.right_inv (hK₀sub hz).1⟩
  obtain ⟨c, hc, hgc⟩ := exists_pushTwisted_isRelNull_sub f hf (K := f ⁻¹' K₀) (by rwa [hK₀f])
    (by
      rw [hK₀f]
      exact hg₀.mono (show K₀ ⊆ {z | ‖z.1‖ ≤ ‖(e x).1‖ + 1} from fun z hz ↦
        (le_of_lt (show ‖z.1‖ < ‖(e x).1‖ + 1 from (hK₀sub hz).2))))
  rw [hK₀f] at hgc
  rw [hB] at hc
  refine ⟨subtypeInclusion e.source '' (f ⁻¹' K₀), ?_, pushTwisted ℤ (subtypeInclusion e.source)
    (m + 2) c, hc.pushTwisted _ (B' := manifoldBoundary (m + 2) X)
      (L := subtypeInclusion e.source '' (f ⁻¹' K₀)) (fun _ h ↦ h) ?_, ?_⟩
  rotate_left
  · rintro z hz ⟨z', hz', h⟩
    exact hz ((Subtype.ext h : z' = z) ▸ hz')
  rotate_left
  · refine mem_of_superset (inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx).preimage_mem_nhds
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hε))))
      fun z hz ↦ ⟨⟨z, hz.1⟩, hz.2, rfl⟩
  rintro _ ⟨p, hp, rfl⟩
  have hp' : IsRelCycle (subtypeInclusion e.source ⁻¹' manifoldBoundary (m + 2) X) {p} c :=
    hc.mono (singleton_subset_iff.2 hp)
  refine (isLocalGenerator_pushTwisted_iff (subtypeInclusion e.source)
    e.open_source.isOpenEmbedding_subtypeVal hp').2 ?_
  rw [← hB] at hp' ⊢
  exact (isLocalGenerator_pushTwisted_iff f hf hp').1
    ((hgen (f p) (hK₀sub hp).2).of_isRelNull_sub (hgc.mono
      (singleton_subset_iff.2 (show f p ∈ K₀ from hp))))

/-- The classes at a point vanish outside the dimension, with any coefficients. -/
theorem isRelAcyclicAbove_singleton (x : X) (hk : k ≠ m + 1) :
    IsRelAcyclicAbove R (manifoldBoundary (m + 2) X) {x} k := by
  obtain ⟨N, hN, g, -, hg⟩ := hX.exists_nhds_isLocalGenerator x
  exact isRelAcyclicAbove_of_int (hX.isRelNull_zero x) (fun _ ↦ hX.isRelAcyclicAbove_int x)
    (hg x (mem_of_mem_nhds hN)) hk

/-- An integral local generator of a manifold is one with any coefficients. -/
theorem mapCoeffs_isLocalGenerator {x : X} {g : TwistedChains X ℤ (m + 2)}
    (hg : IsLocalGenerator (manifoldBoundary (m + 2) X) x g) :
    IsLocalGenerator (manifoldBoundary (m + 2) X) x
      (mapCoeffs (Int.castRingHom R) (m + 2) g) :=
  hg.mapCoeffs_int (hX.isRelNull_zero x) fun _ ↦ hX.isRelAcyclicAbove_int x

/-- Above the dimension the classes vanish on every compact set, with any coefficients. -/
theorem isRelAcyclicAbove_compact {K : Set X} (hK : IsCompact K) (hk : m + 2 ≤ k) :
    IsRelAcyclicAbove R (manifoldBoundary (m + 2) X) K k := by
  have := hX.t2Space
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact isRelAcyclicAbove_of_forall_singleton hK
    (fun x _ i ↦ hX.isRelAcyclicAbove_singleton x (by omega))
    (fun x _ ↦ hX.exists_local_coordinates x) j

end IsTopologicalManifoldWithBoundary

end Canon
