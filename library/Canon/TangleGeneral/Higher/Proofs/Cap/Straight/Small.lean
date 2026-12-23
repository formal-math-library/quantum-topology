import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.TangleGeneral.Higher.Proofs.Cap.Lowest
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Frames

/-!
# Small bowls

Let each member of a family have one lowest horizontal point, its centre.  The members are small
bowls when they project injectively and transversally onto the horizontal plane at their centres,
the last coordinate increases away from the centres along the rays of these planes, and the feet
of their points lie in the gaps of the points.  Small bowls are joined by straight lines to
paraboloids over their planes.

## Main definitions

* `TangleGeneral.Higher.centreProj`: the projections onto the planes at the centres.
* `TangleGeneral.Higher.centreFoot`: the feet of the points.
* `TangleGeneral.Higher.IsSmallBowl σ c`: small bowls.

## Main results

* `TangleGeneral.Higher.centreProj_centreProj`: they are projections.
* `TangleGeneral.Higher.centreProj_of_mem`: they fix the tangent vectors at the centres.
* `TangleGeneral.Higher.centreProj_apply_last`: their values are horizontal.
-/

open Set HigherBord Module
open scoped Topology

noncomputable section

namespace TangleGeneral.Higher

variable {n d l : ℕ} {K : Fin (d + 1) → ℕ}

/-- The tangent plane of a member at its centre, in Euclidean coordinates. -/
def centrePlane (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (s : ExtSimplex l) : Submodule ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (d + 1))) :=
  (verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s)).map
    ((euclidVectorL (d + 1)).comp
      (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (d + 1) → ℝ))).toLinearMap

/-- The orthogonal projection onto the tangent plane at the centre, in box coordinates. -/
def centreProj (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (s : ExtSimplex l) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  (boxCoords (d + 1)).comp
    ((centrePlane σ c s).starProjection.comp (euclidVectorL (d + 1)))

/-- The foot of a point on the plane at the centre of its member. -/
def centreFoot (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (x : Total 0 (d + 1) l) : Fin (d + 1) → ℝ :=
  c x.2.2 + centreProj σ c x.2.2 (x.2.1 - c x.2.2)

variable {σ : PBordSimplex 0 n (d + 1) K l} {c : ExtSimplex l → Fin (d + 1) → ℝ}

/-- The Euclidean vector of a projection is the orthogonal projection of the vector. -/
theorem euclidVectorL_centreProj (s : ExtSimplex l) (v : Fin (d + 1) → ℝ) :
    euclidVectorL (d + 1) (centreProj σ c s v) =
      (centrePlane σ c s).starProjection (euclidVectorL (d + 1) v) :=
  euclidVectorL_boxCoords _

/-- **They are projections.** -/
theorem centreProj_centreProj (s : ExtSimplex l) (v : Fin (d + 1) → ℝ) :
    centreProj σ c s (centreProj σ c s v) = centreProj σ c s v := by
  refine euclidVectorL_injective _ ?_
  rw [euclidVectorL_centreProj, euclidVectorL_centreProj]
  exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)

/-- **They fix the tangent vectors at the centres.** -/
theorem centreProj_of_mem {s : ExtSimplex l} {v : (Fin 0 → ℝ) × (Fin (d + 1) → ℝ)}
    (hv : v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s)) : centreProj σ c s v.2 = v.2 := by
  refine euclidVectorL_injective _ ?_
  rw [euclidVectorL_centreProj]
  exact Submodule.starProjection_eq_self_iff.2 ⟨v, hv, rfl⟩

/-- The values are tangent vectors at the centres. -/
theorem centreProj_mem (s : ExtSimplex l) (v : Fin (d + 1) → ℝ) :
    ((0 : Fin 0 → ℝ), centreProj σ c s v) ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s) := by
  obtain ⟨w, hw, hwv⟩ : euclidVectorL (d + 1) (centreProj σ c s v) ∈ centrePlane σ c s := by
    rw [euclidVectorL_centreProj]
    exact Submodule.starProjection_apply_mem _ _
  rwa [show ((0 : Fin 0 → ℝ), centreProj σ c s v) = w from
    Prod.ext (Subsingleton.elim _ _) (euclidVectorL_injective _ hwv.symm)]

/-- **At horizontal centres the values are horizontal.** -/
theorem centreProj_apply_last {s : ExtSimplex l}
    (hh : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s), v.2 (Fin.last d) = 0)
    (v : Fin (d + 1) → ℝ) : centreProj σ c s v (Fin.last d) = 0 :=
  hh _ (centreProj_mem s v)

/-- The feet of the centres are the centres. -/
@[simp]
theorem centreFoot_centre (s : ExtSimplex l) :
    centreFoot σ c ((0 : Fin 0 → ℝ), c s, s) = c s := by
  simp [centreFoot]

/-- **Small bowls**: the members project injectively and transversally onto the planes at their
centres, rise along the rays of these planes, and keep the gaps of their feet. -/
structure IsSmallBowl (σ : PBordSimplex 0 n (d + 1) K l)
    (c : ExtSimplex l → Fin (d + 1) → ℝ) : Prop extends IsBowlFamily σ c where
  /-- The members are transverse to the kernels of the projections. -/
  transverse : ∀ x ∈ σ.M, ∀ v ∈ verticalSpace σ.M x, centreProj σ c x.2.2 v.2 = 0 → v = 0
  /-- The projections are injective on each member. -/
  injective : ∀ x ∈ σ.M, ∀ y ∈ σ.M, x.2.2 = y.2.2 →
    centreFoot σ c x = centreFoot σ c y → x = y
  /-- The last coordinate rises along the rays. -/
  radial : ∀ x ∈ σ.M, x.2.1 ≠ c x.2.2 → ∀ v ∈ verticalSpace σ.M x,
    centreProj σ c x.2.2 v.2 = centreProj σ c x.2.2 (x.2.1 - c x.2.2) → 0 < v.2 (Fin.last d)
  /-- The feet lie in the gaps of the points. -/
  same_gap : ∀ x ∈ σ.M, ∀ i, i ≠ Fin.last d → ∀ j,
    (x.2.1 i < (σ.I i).a j x.2.2 → centreFoot σ c x i < (σ.I i).a j x.2.2) ∧
      ((σ.I i).b j x.2.2 < x.2.1 i → (σ.I i).b j x.2.2 < centreFoot σ c x i)

end TangleGeneral.Higher
