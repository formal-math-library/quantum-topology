import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Standard orientations

A vector space with an orientation is an oriented manifold, Euclidean space is oriented by its
standard frame, and an open subset of an oriented manifold inherits the orientation.

## Main definitions

* `Canon.ManifoldOrientation.ofVectorSpace o`: the constant orientation of a vector space;
* `Canon.euclideanOrientation n`, `Canon.realOrientation`: the standard orientations of the vector
  spaces `ℝ ^ n` and `ℝ`;
* `Canon.standardOrientation n`: the orientation of `ℝ ^ n` by the standard frame;
* `Canon.ManifoldOrientation.real`, `.halfSpace`, `.Icc`: the line, half-spaces and intervals;
* `Canon.ManifoldOrientation.restrict o U`: the orientation of an open subset.
-/

noncomputable section

open Module Set
open scoped Manifold Topology ContDiff

namespace Canon

/-- The standard orientation of the vector space `ℝ`, the class of its basis `1`: the linear
orientation from which `ManifoldOrientation.real` orients the line and its intervals.

-/
def realOrientation : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) :=
  ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation

/-- The standard orientation of `ℝⁿ`: the standard basis in its usual order is positive.
-/
def euclideanOrientation (n : ℕ) :
    Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation

namespace ManifoldOrientation

/-- A vector space with an orientation, as an oriented manifold.
-/
def ofVectorSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (o : Orientation ℝ E (Fin (finrank ℝ E))) : ManifoldOrientation 𝓘(ℝ, E) E where
  orient _ := o
  eventually_preserves x := .of_forall fun y => by
    have : (tangentCoordChange 𝓘(ℝ, E) y x y).toLinearMap = LinearMap.id := by
      ext v
      simp
    rw [this]
    exact preservesOrientation_id _

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem bijective_differential_val (U : TopologicalSpace.Opens M) (x : U) :
    Function.Bijective (differential I I (Subtype.val : U → M) x) :=
  ((U.isLocalDiffeomorph_val (I := I) (n := 1) x).mfderivToContinuousLinearEquiv
    one_ne_zero).bijective

/-- The orientation of an open subset of an oriented manifold: the inclusion preserves it.
-/
def restrict (o : ManifoldOrientation I M) (U : TopologicalSpace.Opens M) :
    ManifoldOrientation I U :=
  o.comap Subtype.val contMDiff_subtype_val (bijective_differential_val U)

theorem isOrientationPreserving_restrict (o : ManifoldOrientation I M)
    (U : TopologicalSpace.Opens M) :
    IsOrientationPreserving (o.restrict U) o (Subtype.val : U → M) :=
  o.isOrientationPreserving_comap _ _ _

end Restrict

end ManifoldOrientation

/-- The standard orientation of `ℝ ^ n`: the frame of unit coordinate vectors is positive.

-/
def standardOrientation (n : ℕ) : ManifoldOrientation (𝓡 n) (EuclideanSpace ℝ (Fin n)) :=
  .ofVectorSpace (euclideanOrientation n)

namespace ManifoldOrientation

/-- The standard orientation of the line as a manifold.
-/
def real : ManifoldOrientation 𝓘(ℝ) ℝ := .ofVectorSpace realOrientation

/-- The standard orientation of the half-space `x₀ ≥ 0` in `ℝⁿ`, that of `ℝⁿ` at every point.

-/
def halfSpace (n : ℕ) [NeZero n] : ManifoldOrientation (𝓡∂ n) (EuclideanHalfSpace n) where
  orient _ := euclideanOrientation n
  eventually_preserves x := .of_forall fun y => by
    rw [tangentCoordChange, tangentBundleCore_coordChange_model_space]
    exact preservesOrientation_id _

theorem bijective_differential_Icc_val {a b : ℝ} [Fact (a < b)] (z : Icc a b) :
    Function.Bijective (differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) z) := by
  have hs : Function.Surjective
      (differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) z).toLinearMap := by
    intro t
    set L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
      (differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) z).toLinearMap
    obtain ⟨u, hu⟩ : ∃ u, L u = 1 := ⟨oneTangentSpaceIcc z, mfderiv_subtypeVal_Icc_one z⟩
    exact ⟨t • u, by rw [map_smul, hu, smul_eq_mul, mul_one]⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).2 hs, hs⟩

/-- The orientation of a closed interval in the direction of increasing parameter.
-/
def Icc (a b : ℝ) [Fact (a < b)] : ManifoldOrientation (𝓡∂ 1) (Set.Icc a b) :=
  real.comap Subtype.val isSmoothEmbedding_subtypeVal_Icc.contMDiff bijective_differential_Icc_val

end ManifoldOrientation

end Canon
