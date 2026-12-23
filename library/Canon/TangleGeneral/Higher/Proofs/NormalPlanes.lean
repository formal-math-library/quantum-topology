import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceFibre
import Canon.TangleGeneral.Continuous.Proofs.Path
import Canon.TangleGeneral.Labels.Proofs.Labelled

/-!
# The normal planes of a family of members

A family of bordisms in the times alone has a normal plane at each of its points, the complement
of the value of its Gauss map; it moves continuously with the point.

## Main definitions

* `TangleGeneral.Higher.normalPlanes σ`: the normal planes.

## Main results

* `TangleGeneral.Higher.toSubmodule_normalPlanes`: they are those of the members.
-/

open HigherBord HigherTangle
open TangleGeneral.Continuous (Plane)
open TangleGeneral.Labels (points)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + n) → ℕ} (σ : PBordSimplex 0 n (k + n) K l)

/-- A point of a fibre as a point of the family. -/
def familyPoint (q : points σ.M) : σ.M :=
  ⟨(fun i ↦ q.1.1 (Sum.inl i), fun i ↦ q.1.1 (Sum.inr i), q.1.2), q.2⟩

/-- The complement of a plane is a plane of the complementary dimension. -/
theorem isStarProjection_one_sub_gauss (x : σ.M) :
    IsStarProjection (1 - (σ.gauss x).1) ∧
      Module.finrank ℝ (1 - (σ.gauss x).1).range = 0 + k := by
  obtain ⟨A, hA, hPA⟩ := isStarProjection_iff_eq_starProjection.1 (σ.gauss x).2.1
  refine ⟨(σ.gauss x).2.1.one_sub, ?_⟩
  have hd := (σ.gauss x).2.2
  rw [hPA, Submodule.range_starProjection] at hd
  rw [hPA, ← Submodule.starProjection_orthogonal', Submodule.range_starProjection]
  have := A.finrank_add_finrank_orthogonal
  simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- **The normal planes of a family.** -/
def normalPlanes : C(points σ.M, Plane k n) :=
  ⟨fun q ↦ ⟨1 - (σ.gauss (familyPoint σ q)).1, isStarProjection_one_sub_gauss σ _⟩,
    (continuous_const.sub (continuous_subtype_val.comp (σ.continuous_gauss.comp (by
      refine Continuous.subtype_mk ?_ _
      fun_prop)))).subtype_mk _⟩

/-- **They are the normal planes of the members.** -/
theorem toSubmodule_normalPlanes (q : points σ.M) :
    (normalPlanes σ q).toSubmodule =
      (StableFraming.self _).gaussPlane (fibre σ.M q.1.2) q.1.1 := by
  have e : euclid 0 (k + n) (fun i ↦ q.1.1 (Sum.inl i), fun i ↦ q.1.1 (Sum.inr i)) = q.1.1 := by
    ext (i | i) <;> rfl
  have ht := Bridge.tangentSpace_fibre_bord σ (familyPoint σ q).2
  simp only [familyPoint, e] at ht
  rw [StableFraming.gaussPlane_self, ht]
  obtain ⟨A, hA, hPA⟩ := isStarProjection_iff_eq_starProjection.1 (σ.gauss (familyPoint σ q)).2.1
  have hAv := σ.toSubmodule_gauss (familyPoint σ q)
  rw [RealGrassmannian.toSubmodule, hPA, Submodule.range_starProjection] at hAv
  show LinearMap.range (1 - (σ.gauss (familyPoint σ q)).1).toLinearMap = _
  rw [hPA, ← Submodule.starProjection_orthogonal', Submodule.range_starProjection, hAv]
  rfl

end TangleGeneral.Higher
