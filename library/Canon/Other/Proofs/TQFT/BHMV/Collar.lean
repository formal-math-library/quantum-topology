import Canon.Other.Proofs.Lemmas.Skein.Heights
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Collars of the boundary of an open handlebody

A handlebody is used through its interior `U`, so its boundary surface is seen through a collar: a
thickened surface embedded in `U` whose upper end runs out to the boundary. Skeins of the
thickened surface act on skeins of `U` through such a collar.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}

/-- An embedding of the thickened surface `F × (0, 1)` as a collar of the boundary of the open
set `U` of space: it is a diffeomorphism onto an open subset of `U` (a smooth open embedding
whose differential at every point is a linear isomorphism, so `F` is a surface) carrying the
orientation, what lies outside each upper part `F × (t, 1)` is compact, and the upper parts
eventually leave every compact subset.

-/
structure IsBoundaryCollar (oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (oU : ManifoldOrientation (𝓡 3) U) (c : F × openUnitInterval → U) : Prop where
  contMDiff : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ c
  bijective_mfderiv : ∀ p, Function.Bijective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) c p)
  isOpenEmbedding : Topology.IsOpenEmbedding c
  isOrientationPreserving : IsOrientationPreserving oP oU c
  isCompact_compl : ∀ t : openUnitInterval, IsCompact (c '' (univ ×ˢ Ioi t))ᶜ
  exists_disjoint : ∀ K : Set U, IsCompact K →
    ∃ t : openUnitInterval, Disjoint K (c '' (univ ×ˢ Ioi t))

namespace IsBoundaryCollar

variable {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}

lemma injective (h : IsBoundaryCollar oP oU c) : Function.Injective c :=
  h.isOpenEmbedding.injective

lemma injective_mfderiv
    (h : IsBoundaryCollar oP oU c) (p : F × openUnitInterval) :
    Function.Injective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) c p) :=
  (h.bijective_mfderiv p).1

end IsBoundaryCollar

end Canon
