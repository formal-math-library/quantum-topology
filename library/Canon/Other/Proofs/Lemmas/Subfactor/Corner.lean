import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Corners of ⋆-algebras

For projections `p`, `q` the corner `p A q` is the range of `x ↦ p x q`; Murray–von Neumann
equivalent projections give linearly isomorphic corners.
-/

namespace Canon.Subfactor

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]

/-- The corner `p A q`, as a subspace. -/
noncomputable def cornerSubspace (p q : A) : Submodule ℂ A :=
  LinearMap.range ((LinearMap.mulLeft ℂ p).comp (LinearMap.mulRight ℂ q))

omit [StarRing A] in
theorem mem_cornerSubspace_iff {p q x : A} : x ∈ cornerSubspace p q ↔ ∃ y, p * (y * q) = x := by
  simp [cornerSubspace, LinearMap.mem_range]

omit [Algebra ℂ A] in
/-- A partial isometry between two projections may be chosen supported on them. -/
theorem exists_supported_partialIsometry {p q v : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : star v * v = p) (h' : v * star v = q) :
    ∃ w, star w * w = p ∧ w * star w = q ∧ w * p = w ∧ q * w = w := by
  refine ⟨v * p, ?_, ?_, ?_, ?_⟩
  · rw [star_mul, hp.isSelfAdjoint.star_eq,
      show p * star v * (v * p) = p * (star v * v) * p by noncomm_ring, h,
      hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]
  · rw [star_mul, hp.isSelfAdjoint.star_eq,
      show v * p * (p * star v) = v * (p * p) * star v by noncomm_ring,
      hp.isIdempotentElem.eq, ← h,
      show v * (star v * v) * star v = (v * star v) * (v * star v) by noncomm_ring, h',
      hq.isIdempotentElem.eq]
  · rw [mul_assoc, hp.isIdempotentElem.eq]
  · rw [← h', show v * star v * (v * p) = v * ((star v * v) * p) by noncomm_ring, h,
      hp.isIdempotentElem.eq]

/-- Equivalent projections have linearly isomorphic corners. -/
theorem finrank_cornerSubspace_eq {p p' q q' v w : A} (hp : IsStarProjection p)
    (hp' : IsStarProjection p') (hq : IsStarProjection q) (hq' : IsStarProjection q')
    (hv : star v * v = p) (hv' : v * star v = p') (hw : star w * w = q) (hw' : w * star w = q') :
    Module.finrank ℂ (cornerSubspace p q) = Module.finrank ℂ (cornerSubspace p' q') := by
  obtain ⟨v, hv, hv', hvp, hpv⟩ := exists_supported_partialIsometry hp hp' hv hv'
  obtain ⟨w, hw, hw', hwq, hqw⟩ := exists_supported_partialIsometry hq hq' hw hw'
  have hwq' : q * star w = star w := by
    simpa [hq.isSelfAdjoint.star_eq] using congrArg star hwq
  have hvp' : star v * p' = star v := by
    simpa [hp'.isSelfAdjoint.star_eq] using congrArg star hpv
  have hvp'' : p * star v = star v := by
    simpa [hp.isSelfAdjoint.star_eq] using congrArg star hvp
  have hqw' : star w * q' = star w := by
    simpa [hq'.isSelfAdjoint.star_eq] using congrArg star hqw
  have fwd : ∀ x ∈ cornerSubspace p q, v * (x * star w) ∈ cornerSubspace p' q' := by
    intro x hx
    refine mem_cornerSubspace_iff.2 ⟨v * (x * star w), ?_⟩
    rw [show p' * (v * (x * star w) * q') = (p' * v) * (x * (star w * q')) by noncomm_ring,
      hpv, hqw']
  have bwd : ∀ x ∈ cornerSubspace p' q', star v * (x * w) ∈ cornerSubspace p q := by
    intro x hx
    refine mem_cornerSubspace_iff.2 ⟨star v * (x * w), ?_⟩
    rw [show p * (star v * (x * w) * q) = (p * star v) * (x * (w * q)) by noncomm_ring,
      hvp'', hwq]
  refine LinearEquiv.finrank_eq
    { toFun := fun x => ⟨v * ((x : A) * star w), fwd _ x.2⟩
      map_add' := fun x y => Subtype.ext (by simp [add_mul, mul_add])
      map_smul' := fun c x => Subtype.ext (by simp)
      invFun := fun x => ⟨star v * ((x : A) * w), bwd _ x.2⟩
      left_inv := fun x => Subtype.ext ?_
      right_inv := fun x => Subtype.ext ?_ }
  · obtain ⟨y, hy⟩ := mem_cornerSubspace_iff.1 x.2
    show star v * (v * ((x : A) * star w) * w) = (x : A)
    rw [show star v * (v * ((x : A) * star w) * w) = (star v * v) * ((x : A) * (star w * w)) by
      noncomm_ring, hv, hw, ← hy,
      show p * (p * (y * q) * q) = (p * p) * (y * (q * q)) by noncomm_ring,
      hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]
  · obtain ⟨y, hy⟩ := mem_cornerSubspace_iff.1 x.2
    show v * (star v * ((x : A) * w) * star w) = (x : A)
    rw [show v * (star v * ((x : A) * w) * star w) = (v * star v) * ((x : A) * (w * star w)) by
      noncomm_ring, hv', hw', ← hy,
      show p' * (p' * (y * q') * q') = (p' * p') * (y * (q' * q')) by noncomm_ring,
      hp'.isIdempotentElem.eq, hq'.isIdempotentElem.eq]

end Canon.Subfactor
