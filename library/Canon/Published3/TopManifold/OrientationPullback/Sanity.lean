/-
Tests for the pull-back of an orientation along a local homeomorphism.
-/
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Published3.TopManifold.OrientationPullback
import Canon.TopManifold.ROrientation.Sanity

/-!
# Tests for `Published3.pullbackOrientation`

* The value at a point is computed in every open set on which the local homeomorphism is injective
  (`map_eq_pullbackOrientation_iff`), and this determines the pull-back
  (`eq_pullbackOrientation_iff`).
* The identity pulls every orientation back to itself (`pullbackOrientation_id`), and pull-backs
  compose (`pullbackOrientation_comp`).  So the deck transformations of a covering preserve the
  orientation pulled back from the base (`pullbackOrientation_deck`).
* A reflection of Euclidean space pulls an orientation back to its negative, another orientation
  (`pullbackOrientation_reflect`).
-/

namespace Published3

open AlgebraicTopology DoubleModels Set Topology TopManifold

section General

variable {R : Type} [CommRing R] {n : ℕ} {N M : Type} [TopologicalSpace N] [TopologicalSpace M]
  [T3Space M] {p : N → M}

/-- **Characterisation.**  Let `U` be an open set on which `p` is injective.  A class of
`H_n(U | x; R)` is the value of the pull-back at `x` exactly when `p` carries it to the value of the
given orientation at `p x`. -/
theorem map_eq_pullbackOrientation_iff (hp : IsLocalHomeomorph p) (μ : ROrientation R n M)
    {U : Set N} (hU : IsOpen U) (hi : InjOn p U) (x : U) (α : homologyAlong R ({x} : Set U) n) :
    (homologyAlong.map R (Subtype.val : U → N) continuous_subtype_val Subtype.val_injective x
        n).hom α = ((pullbackOrientation hp μ).toFun x).val ↔
      (homologyAlong.map R (fun y : U => p y) (hp.continuous.comp continuous_subtype_val)
        hi.injective x n).hom α = (μ.toFun (p x)).val :=
  (LinearEquiv.eq_symm_apply _).trans (by rw [localHomologyEquiv_map R hp hU hi x n α])

/-- The isomorphism of local homology carries the values of the pull-back to those of the given
orientation. -/
theorem localHomologyEquiv_pullbackOrientation (hp : IsLocalHomeomorph p) (μ : ROrientation R n M)
    (x : N) :
    localHomologyEquiv R hp x n ((pullbackOrientation hp μ).toFun x).val = (μ.toFun (p x)).val :=
  LinearEquiv.apply_symm_apply _ _

/-- **Characterisation.**  The pull-back is the only orientation whose values go to those of the
given orientation. -/
theorem eq_pullbackOrientation_iff (hp : IsLocalHomeomorph p) (μ : ROrientation R n M)
    (ν : ROrientation R n N) :
    ν = pullbackOrientation hp μ ↔
      ∀ x, localHomologyEquiv R hp x n (ν.toFun x).val = (μ.toFun (p x)).val := by
  rw [rOrientation_eq_iff]
  exact forall_congr' fun x => LinearEquiv.eq_symm_apply _

/-- **Property.**  The identity pulls an orientation back to itself. -/
theorem pullbackOrientation_id (μ : ROrientation R n M) :
    pullbackOrientation (Homeomorph.refl M).isLocalHomeomorph μ = μ :=
  ((eq_pullbackOrientation_iff _ μ μ).2 fun x =>
    (localHomologyEquiv_apply_of_injective R _ Function.injective_id x n _).trans
      (homologyAlong.map_eq_of_eq_id R id continuous_id Function.injective_id (fun _ => rfl)
        (fun y => (μ.toFun y).val) x)).symm

/-- **Property.**  The pull-back along a composite is the pull-back of the pull-back. -/
theorem pullbackOrientation_comp {L : Type} [TopologicalSpace L] [T3Space L] {q : M → L}
    (hq : IsLocalHomeomorph q) (hp : IsLocalHomeomorph p) (μ : ROrientation R n L) :
    pullbackOrientation (hq.comp hp) μ = pullbackOrientation hp (pullbackOrientation hq μ) := by
  refine ((eq_pullbackOrientation_iff (hq.comp hp) μ _).2 fun x => ?_).symm
  have h := localHomologyEquiv_comp R hq hp x n
    ((pullbackOrientation hp (pullbackOrientation hq μ)).toFun x).val
  rw [localHomologyEquiv_pullbackOrientation, localHomologyEquiv_pullbackOrientation] at h
  exact h

/-- **Property.**  The deck transformations of a covering preserve the orientation that is pulled
back from the base. -/
theorem pullbackOrientation_deck [T3Space N] (hp : IsCoveringMap p) (g : N ≃ₜ N) (hg : p ∘ g = p)
    (μ : ROrientation R n M) :
    pullbackOrientation g.isLocalHomeomorph (pullbackOrientation hp.isLocalHomeomorph μ) =
      pullbackOrientation hp.isLocalHomeomorph μ := by
  rw [← pullbackOrientation_comp]
  congr

end General

section Euclidean

variable {R : Type} [CommRing R] {n : ℕ} [NeZero n]

/-- **Value.**  The reflection of `ℝⁿ` in a coordinate hyperplane pulls every orientation back to
its negative. -/
theorem pullbackOrientation_reflect (μ : ROrientation R n (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ((pullbackOrientation (reflectHomeomorph n).isLocalHomeomorph μ).toFun x).val =
      -(μ.toFun x).val := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  refine Eq.trans ?_ (localHomologyEquiv_apply_of_injective R
    (reflectHomeomorph n).isLocalHomeomorph (reflectHomeomorph n).injective x n _).symm
  rw [map_neg]
  exact (neg_eq_iff_eq_neg.2 ((isLocallyConsistent_val μ).map_reflect x)).symm

/-- **Example.**  The pull-back of an orientation of `ℝⁿ` along a reflection is the other
orientation. -/
theorem pullbackOrientation_reflect_ne (μ : ROrientation ℤ n (EuclideanSpace ℝ (Fin n))) :
    pullbackOrientation (reflectHomeomorph n).isLocalHomeomorph μ ≠ μ :=
  rOrientation_neg_ne (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩) μ _ 0
    (pullbackOrientation_reflect μ 0)

end Euclidean

end Published3
