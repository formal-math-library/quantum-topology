/-
Tests for capping off with orientations.
-/
import Canon.Lemmas.Links2.SphereSystem.Capping
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.TopManifold.Closed
import Canon.Published2.SphereSystem.Basic
import Canon.Published2.SphereSystem.OrientedCapping
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests for capping off with orientations
-/

namespace Published2.SphereSystem.OrientedCappingSanity

open Set Topology
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  {oM : Manifold.Orientation (𝓡 n) M} {oN : Manifold.Orientation (𝓡 n) N} {U : Set M}

/-- A closed manifold with finitely many points removed is, capped off, the manifold itself. -/
theorem isCapping_compl [T2Space M] [CompactSpace M] {F : Set M} (hF : F.Finite) :
    IsCapping oM Fᶜ oM :=
  ⟨.of_chartedSpace, hF.isClosed.isOpen_compl, id,
    (Diffeomorph.refl (𝓡 n) M ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _, injOn_id _,
    fun x _ => Manifold.Orientation.Preserves.id oM x, by rwa [image_id, compl_compl]⟩

/-- The result is a closed manifold; so an open piece of positive dimension, such as the space, is
not its own capping. -/
theorem not_isCapping_euclidean [NeZero n]
    (o o' : Manifold.Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n))) : ¬ IsCapping o univ o' :=
  fun h => TopManifold.not_isClosedManifold_euclideanSpace h.1

/-- The piece `U` is homeomorphic to the manifold `N` with finitely many points removed. -/
theorem exists_homeomorph_of_isCapping (h : IsCapping oM U oN) :
    ∃ F : Set N, F.Finite ∧ Nonempty (U ≃ₜ (Fᶜ : Set N)) := by
  obtain ⟨-, hU, j, hj, hjU, -, hF⟩ := h
  have h1 : IsOpenEmbedding fun x : U => j x := by
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective ?_ fun x y h =>
      Subtype.ext (hjU x.2 y.2 h)
    exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (hj.isLocalHomeomorphOn.comp
      hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn fun x _ => x.2)
  refine ⟨_, hF, ⟨h1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩⟩
  rw [compl_compl, image_eq_range]

/-- In the topological sense, too, the 3-manifold `N` is the piece `U` capped off. -/
theorem isPunctured_of_isCapping {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oM : Manifold.Orientation (𝓡 3) M} {U : Set M} {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsCapping oM U oN) : IsPunctured N U :=
  ⟨h.1, exists_homeomorph_of_isCapping h⟩

/-- The capped manifold is unique up to homeomorphism. -/
theorem nonempty_homeomorph_of_isCapping {M N N' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {oM : Manifold.Orientation (𝓡 3) M} {U : Set M}
    {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}
    (h : IsCapping oM U oN) (h' : IsCapping oM U oN') : Nonempty (N ≃ₜ N') := by
  have := h.1.compactSpace
  have := h.1.t2Space
  have := h'.1.compactSpace
  have := h'.1.t2Space
  obtain ⟨F, hF, ⟨k⟩⟩ := exists_homeomorph_of_isCapping h
  obtain ⟨G, hG, ⟨k'⟩⟩ := exists_homeomorph_of_isCapping h'
  exact nonempty_homeomorph_of_compl hF hG (fun x _ => exists_isConnected_diff_singleton x)
    (fun x _ => exists_isConnected_diff_singleton x) (k.symm.trans k')

/-- Both orientations may be reversed. -/
theorem isCapping_neg_neg : IsCapping (-oM) U (-oN) ↔ IsCapping oM U oN := by
  simp only [IsCapping, Manifold.Orientation.preservesAt_neg_neg_iff]

/-- A single orientation may not: a positive point is not a negative point capped off. -/
theorem not_isCapping_neg (o : Manifold.Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0))) :
    ¬ IsCapping o univ (-o) := by
  rintro ⟨-, -, j, -, -, hj, -⟩
  obtain rfl : j = id := funext fun x => Subsingleton.elim _ _
  exact (Manifold.Orientation.Preserves.id o 0).not_neg (hj 0 trivial)

end Published2.SphereSystem.OrientedCappingSanity
